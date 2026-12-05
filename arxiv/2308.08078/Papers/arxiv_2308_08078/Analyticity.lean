module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Helena J. Nussenzveig Lopes, "Existence and analyticity of solutions of the
   Kuramoto-Sivashinsky equation with singular data", arXiv:2308.08078,
   https://arxiv.org/abs/2308.08078, DOI: https://doi.org/10.1017/prm.2024.106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.Pseudomeasure.StripAnalyticity
public import Papers.arxiv_2308_08078.Pseudomeasure1D
public import Papers.arxiv_2308_08078.Pseudomeasure2D
public import Papers.arxiv_2308_08078.WienerExistence

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Analyticity of Mild Solutions to the Kuramoto-Sivashinsky Equation

Formalizes Section 5 of `arXiv:2308.08078`: Lemmas 8--9, exponential `KSWeight` instances, the
physical-coordinate strip analyticity bridge (`IsPhysicallyAnalyticOnStrip`), Theorems 10--11,
physical-radius
corollaries, and Case A / Case B non-vacuity witnesses.
-/

public section
noncomputable section
open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real
namespace Papers.arxiv_2308_08078
open Fourier

/-! ### 1. Lemma 8 and Lemma 9 -/

section DecayEstimates
variable {n : ℕ} {L : Fin n → ℝ} {M₂ : ℝ}
private theorem norm_intVec_le_pow_four {k : Fin n → ℤ} (hk : k ≠ 0) :
    ‖intVec k‖ ≤ ‖intVec k‖ ^ 4 := by
  have h1 := one_le_norm_intVec_of_ne_zero hk; have h2 : (1 : ℝ) ≤ ‖intVec k‖ ^ 2 := by nlinarith
  nlinarith [show ‖intVec k‖ ^ 4 = (‖intVec k‖ ^ 2) ^ 2 by ring]
private theorem quartic_lin_le {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) (z : ℝ) :
    a * z - γ * z ^ 4 ≤ 3 * γ * (a / (4 * γ)) ^ ((4 : ℝ) / 3) := by
  set r : ℝ := (a / (4 * γ)) ^ ((1 : ℝ) / 3)
  have hr3 : r ^ 3 = a / (4 * γ) := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_mul (by positivity)]; norm_num
  have ha_eq : a = 4 * γ * r ^ 3 := by rw [hr3]; field_simp [show (4 * γ : ℝ) ≠ 0 by positivity]
  have hr4 : r ^ 4 = (a / (4 * γ)) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast r 4, ← Real.rpow_mul (by positivity)]; norm_num
  have hnn : 0 ≤ γ * ((z - r) ^ 2 * ((z + r) ^ 2 + 2 * r ^ 2)) := by positivity
  rw [← hr4]; linarith [show 3 * γ * r ^ 4 - (a * z - γ * z ^ 4) =
    γ * ((z - r) ^ 2 * ((z + r) ^ 2 + 2 * r ^ 2)) by rw [ha_eq]; ring]
private theorem quartic_lin_sub_le {a γ z₁ z₂ : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    (hz₁ : 0 ≤ z₁) (hz : z₁ ≤ z₂) :
    (a * z₂ - γ * z₂ ^ 4) - (a * z₁ - γ * z₁ ^ 4) ≤ 3 * γ * (a / (4 * γ)) ^ ((4 : ℝ) / 3) := by
  by_cases h1 : 0 ≤ a * z₁ - γ * z₁ ^ 4
  · linarith [quartic_lin_le ha hγ z₂]
  · have hlt : a * z₁ < γ * z₁ ^ 4 := by linarith
    have hz₁_pos : 0 < z₁ := lt_of_le_of_ne hz₁ fun h ↦ by simp [← h] at hlt
    have ha_lt : a < γ * z₁ ^ 3 := by nlinarith
    have hsum : z₁ ^ 3 ≤ z₂ ^ 3 + z₂ ^ 2 * z₁ + z₂ * z₁ ^ 2 + z₁ ^ 3 := by
      have hz₂ := hz₁.trans hz; nlinarith [sq_nonneg z₂, sq_nonneg z₁]
    exact ((show (a * z₂ - γ * z₂ ^ 4) - (a * z₁ - γ * z₁ ^ 4) =
      (z₂ - z₁) * (a - γ * (z₂ ^ 3 + z₂ ^ 2 * z₁ + z₂ * z₁ ^ 2 + z₁ ^ 3)) by ring) ▸
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hz) (by nlinarith)).trans (by positivity)
private theorem fourthRoot_sub_decay_omegaI {γ δ a s t : ℝ}
    (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k) (hγ : 0 < γ) (hsplit : γ + δ = M₂)
    (ha : 0 < a) (hs : 0 ≤ s) (hst : s ≤ t) {k : Fin n → ℤ} (hk : k ∈ omegaI L) :
    (a * t ^ ((1 : ℝ) / 4) - a * s ^ ((1 : ℝ) / 4)) * ‖intVec k‖ - (t - s) * ksSymbol L k ≤
      3 * γ * (a / (4 * γ)) ^ ((4 : ℝ) / 3) - δ * (t - s) * ‖intVec k‖ ^ 4 := by
  have ht := hs.trans hst
  set z₁ := s ^ ((1 : ℝ) / 4) * ‖intVec k‖; set z₂ := t ^ ((1 : ℝ) / 4) * ‖intVec k‖
  have hz₁4 : z₁ ^ 4 = s * ‖intVec k‖ ^ 4 := by
    dsimp only [z₁]; rw [mul_pow, ← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs]; norm_num
  have hz₂4 : z₂ ^ 4 = t * ‖intVec k‖ ^ 4 := by
    dsimp only [z₂]; rw [mul_pow, ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht]; norm_num
  have h1 := mul_le_mul_of_nonneg_left (hM₂ k hk).le (sub_nonneg.2 hst)
  have h2 := quartic_lin_sub_le ha hγ (by positivity : 0 ≤ z₁)
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs hst (by norm_num)) (norm_nonneg _))
  linarith [show (a * t ^ ((1 : ℝ) / 4) - a * s ^ ((1 : ℝ) / 4)) * ‖intVec k‖ -
      (t - s) * (M₂ * ‖intVec k‖ ^ 4) =
      ((a * z₂ - γ * z₂ ^ 4) - (a * z₁ - γ * z₁ ^ 4)) - δ * (t - s) * ‖intVec k‖ ^ 4 by
    rw [hz₁4, hz₂4, ← hsplit]; dsimp only [z₁, z₂]; ring]
/-- **Lemma 8(1)**: linear-weight decay on `Ω_I` for `b < M₂ / 2`. -/
theorem goftLinEst_linear (hM₂_pos : 0 < M₂)
    (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k)
    {b t : ℝ} (hb : b < M₂ / 2) (ht : 0 ≤ t) {k : Fin n → ℤ} (hk : k ∈ omegaI L) :
    b * t * ‖intVec k‖ - t * ksSymbol L k ≤ -(M₂ * t / 2) * ‖intVec k‖ ^ 4 := by
  have h1 : b * ‖intVec k‖ ≤ (M₂ / 2) * ‖intVec k‖ ^ 4 :=
    (mul_le_mul_of_nonneg_right hb.le (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (norm_intVec_le_pow_four (mem_omegaI.1 hk).1) (by positivity))
  nlinarith [mul_le_mul_of_nonneg_right h1 ht, (hM₂ k hk).le]
/-- Sharp linear-weight decay on `Ω_I` for all `0 ≤ b < M₂`. -/
theorem goftLinEst_linear_sharp (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k)
    {b t : ℝ} (hb0 : 0 ≤ b) (_hb : b < M₂) (ht : 0 ≤ t) {k : Fin n → ℤ} (hk : k ∈ omegaI L) :
    b * t * ‖intVec k‖ - t * ksSymbol L k ≤ -(M₂ - b) * t * ‖intVec k‖ ^ 4 := by
  nlinarith [mul_le_mul_of_nonneg_left (norm_intVec_le_pow_four (mem_omegaI.1 hk).1)
    (mul_nonneg hb0 ht), (hM₂ k hk).le]
/-- **Lemma 8(2)**: fourth-root-weight decay on `Ω_I` for `a > 0`. -/
theorem goftLinEst_fourthRoot (hM₂_pos : 0 < M₂)
    (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ k ∈ omegaI L,
      a * t ^ ((1 : ℝ) / 4) * ‖intVec k‖ - t * ksSymbol L k ≤ C - (M₂ * t / 2) * ‖intVec k‖ ^ 4 :=
  ⟨3 * (M₂ / 2) * (a / (4 * (M₂ / 2))) ^ ((4 : ℝ) / 3), by positivity, fun t ht k hk ↦ by
    have h := fourthRoot_sub_decay_omegaI (γ := M₂ / 2) (δ := M₂ / 2) hM₂ (half_pos hM₂_pos)
      (by ring) ha le_rfl ht hk
    rw [Real.zero_rpow (by norm_num : ((1 : ℝ) / 4) ≠ 0), mul_zero, sub_zero, sub_zero] at h
    linarith⟩
/-- **Lemma 9(1)**: nonlinear linear-weight decay on `Ω_I`. -/
theorem goftNonLinEst_linear (hM₂_pos : 0 < M₂)
    (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k) {b s t : ℝ} (hb : b < M₂ / 2)
    (_hs : 0 ≤ s) (hst : s ≤ t) {k : Fin n → ℤ} (hk : k ∈ omegaI L) :
    (b * t - b * s) * ‖intVec k‖ - (t - s) * ksSymbol L k ≤ -(M₂ * (t - s) / 2) * ‖intVec k‖ ^ 4 :=
  by linarith [goftLinEst_linear hM₂_pos hM₂ hb (sub_nonneg.2 hst) hk]
/-- Sharp nonlinear linear-weight decay on `Ω_I` for all `0 ≤ b < M₂`. -/
theorem goftNonLinEst_linear_sharp (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k)
    {b s t : ℝ} (hb0 : 0 ≤ b) (hb : b < M₂) (_hs : 0 ≤ s) (hst : s ≤ t) {k : Fin n → ℤ}
    (hk : k ∈ omegaI L) :
    (b * t - b * s) * ‖intVec k‖ - (t - s) * ksSymbol L k ≤ -(M₂ - b) * (t - s) * ‖intVec k‖ ^ 4 :=
  by linarith [goftLinEst_linear_sharp hM₂ hb0 hb (sub_nonneg.2 hst) hk]
/-- **Lemma 9(2)**: nonlinear fourth-root-weight decay on `Ω_I`. -/
theorem goftNonLinEst_fourthRoot (hM₂_pos : 0 < M₂)
    (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ k ∈ omegaI L,
      (a * t ^ ((1 : ℝ) / 4) - a * s ^ ((1 : ℝ) / 4)) * ‖intVec k‖ - (t - s) * ksSymbol L k ≤
        C - (M₂ * (t - s) / 2) * ‖intVec k‖ ^ 4 :=
  ⟨3 * (M₂ / 2) * (a / (4 * (M₂ / 2))) ^ ((4 : ℝ) / 3), by positivity, fun s t hs hst k hk ↦ by
    linarith [fourthRoot_sub_decay_omegaI (γ := M₂ / 2) (δ := M₂ / 2) hM₂ (half_pos hM₂_pos)
      (by ring) ha hs hst hk]⟩
end DecayEstimates

/-! ### 2. `ksRadius` and Exponential `KSWeight` Instances -/

/-- Combined radius of analyticity lower bound `R(t) = max(a t^{1/4}, b t)` from Section 5. -/
def ksRadius (a b : ℝ) (t : NNReal) : ℝ := max (a * (t : ℝ) ^ ((1 : ℝ) / 4)) (b * (t : ℝ))
theorem ksRadius_def (a b : ℝ) (t : NNReal) :
    ksRadius a b t = max (a * (t : ℝ) ^ ((1 : ℝ) / 4)) (b * (t : ℝ)) := by rfl
@[simp] theorem ksRadius_zero (a b : ℝ) : ksRadius a b 0 = 0 := by simp [ksRadius_def]
theorem ksRadius_nonneg {a b : ℝ} (hb : 0 ≤ b) (t : NNReal) :
    0 ≤ ksRadius a b t := le_max_of_le_right (mul_nonneg hb t.coe_nonneg)
theorem ksRadius_pos {a b : ℝ} (hb : 0 < b) {t : NNReal} (ht : 0 < t) :
    0 < ksRadius a b t := lt_max_of_lt_right (mul_pos hb (NNReal.coe_pos.2 ht))
theorem ksRadius_mono {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Monotone (ksRadius a b) :=
  fun s t hst ↦ max_le_max
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow s.coe_nonneg hst (by norm_num)) ha)
    (mul_le_mul_of_nonneg_left hst hb)

private theorem max_sub_max_le (x₁ x₂ y₁ y₂ : ℝ) :
    max x₁ x₂ - max y₁ y₂ ≤ max (x₁ - y₁) (x₂ - y₂) :=
  sub_le_iff_le_add.2 (max_le (by linarith [le_max_left (x₁ - y₁) (x₂ - y₂), le_max_left y₁ y₂])
    (by linarith [le_max_right (x₁ - y₁) (x₂ - y₂), le_max_right y₁ y₂]))
private def radialKSWeight {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (g : NNReal → ℝ) (hg0 : g 0 = 0)
    (hgnonneg : ∀ t, 0 ≤ g t) (hgmono : Monotone g) (hgmeas : Measurable fun t : ℝ ↦ g t.toNNReal)
    (C₂ : ℝ) (hC₂ : 0 ≤ C₂) (δ : ℝ) (hδ : 0 < δ)
    (hdecay : ∀ {s t : NNReal}, s ≤ t → (t : ℝ≥0∞) ≤ T → ∀ k ∈ omegaI L,
      (g t - g s) * ‖intVec k‖ - ((t : ℝ) - s) * ksSymbol L k ≤
        C₂ - δ * ((t : ℝ) - s) * ‖intVec k‖ ^ 4) : KSWeight L T :=
  let hM₁ := exists_M1 hL hCase.symm; let hM₃ := exists_M3 hL
  { w := fun t k ↦ g t * ‖intVec k‖, w_zero := fun _ ↦ by simp [hg0]
    w_nonneg := fun t _ ↦ mul_nonneg (hgnonneg t) (norm_nonneg _)
    w_subadd := fun s k j ↦ by
      have h : intVec k = intVec (k - j) + intVec j := by ext i; simp [intVec_apply]
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (h ▸ norm_add_le _ _) (hgnonneg s)
    w_measurable := fun k ↦ hgmeas.mul_const ‖intVec k‖
    C₁ := max (Real.exp C₂) (Real.exp (g T.toNNReal * hM₃.choose) * hM₁.choose)
    C₁_pos := lt_max_of_lt_left (Real.exp_pos C₂)
    exp_bound := fun {s t} hst ht k hk ↦ by
      by_cases hsym : 0 < ksSymbol L k
      · have hd := hdecay hst ht k (mem_omegaI.2 ⟨hk, hsym⟩)
        have hts : 0 ≤ (t : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
        have hq : 0 ≤ δ * ((t : ℝ) - s) * ‖intVec k‖ ^ 4 := by positivity
        exact (Real.exp_le_exp.2 (by linarith)).trans (le_max_left _ _)
      · have hkF := mem_omegaF.2 ⟨hk, not_lt.1 hsym⟩
        have ht_le : t ≤ T.toNNReal := ENNReal.coe_le_coe.1
          (ht.trans_eq (ENNReal.coe_toNNReal (lt_top_of_mem_omegaF hL hCase hkF).ne).symm)
        have hdiff : g t - g s ≤ g T.toNNReal := by linarith [hgnonneg s, hgmono ht_le]
        have hprod := (mul_le_mul_of_nonneg_right hdiff (norm_nonneg ‖intVec k‖ |> fun _ ↦
          norm_nonneg _)).trans (mul_le_mul_of_nonneg_left (hM₃.choose_spec.2 k hkF) (hgnonneg _))
        have hexp_sym : Real.exp (-((t : ℝ) - s) * ksSymbol L k) ≤ hM₁.choose := by
          have hb := hM₁.choose_spec.2 (t - s) ((ENNReal.coe_le_coe.2 tsub_le_self).trans ht) k hk
          rwa [NNReal.coe_sub hst] at hb
        rw [show g t * ‖intVec k‖ - g s * ‖intVec k‖ - ((t : ℝ) - s) * ksSymbol L k =
            (g t - g s) * ‖intVec k‖ + (-((t : ℝ) - s) * ksSymbol L k) by ring, Real.exp_add]
        exact (mul_le_mul (Real.exp_le_exp.2 hprod) hexp_sym (Real.exp_pos _).le
          (Real.exp_pos _).le).trans (le_max_right _ _)
    C₂ := C₂, C₂_nonneg := hC₂, δ := δ, δ_pos := hδ
    decay_omegaI := fun {s t} hst ht k hk ↦ by linarith [hdecay hst ht k hk] }
private theorem maxWeight_decay_omegaI {n : ℕ} {L : Fin n → ℝ} {M₂ a b : ℝ}
    (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k) (ha : 0 < a) (hb0 : 0 < b)
    (hb : b < M₂) {s t : NNReal} (hst : s ≤ t) {k : Fin n → ℤ} (hk : k ∈ omegaI L) :
    (ksRadius a b t - ksRadius a b s) * ‖intVec k‖ - ((t : ℝ) - (s : ℝ)) * ksSymbol L k ≤
      3 * ((M₂ + b) / 2) * (a / (4 * ((M₂ + b) / 2))) ^ ((4 : ℝ) / 3) -
        ((M₂ - b) / 2) * ((t : ℝ) - (s : ℝ)) * ‖intVec k‖ ^ 4 := by
  set δ := (M₂ - b) / 2; set γ := (M₂ + b) / 2
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  have hst' := NNReal.coe_le_coe.2 hst
  have hmax := max_sub_max_le (a * (t : ℝ) ^ ((1 : ℝ) / 4)) (b * (t : ℝ))
    (a * (s : ℝ) ^ ((1 : ℝ) / 4)) (b * (s : ℝ))
  have h1 := fourthRoot_sub_decay_omegaI (γ := γ) (δ := δ) hM₂ hγ (by dsimp only [γ, δ]; ring)
    ha s.coe_nonneg hst' hk
  have h2 := goftNonLinEst_linear_sharp hM₂ hb0.le hb s.coe_nonneg hst' hk
  have hC₂ : 0 ≤ 3 * γ * (a / (4 * γ)) ^ ((4 : ℝ) / 3) := by positivity
  rw [ksRadius_def, ksRadius_def]
  rcases max_choice (a * (t : ℝ) ^ ((1 : ℝ) / 4) - a * (s : ℝ) ^ ((1 : ℝ) / 4))
      (b * (t : ℝ) - b * (s : ℝ)) with hbr | hbr
  · linarith [mul_le_mul_of_nonneg_right (hmax.trans_eq hbr) (norm_nonneg (intVec k))]
  · have hle := mul_le_mul_of_nonneg_right (hmax.trans_eq hbr) (norm_nonneg (intVec k))
    have hq : 0 ≤ ((t : ℝ) - s) * ‖intVec k‖ ^ 4 := mul_nonneg (sub_nonneg.2 hst') (by positivity)
    nlinarith [show δ ≤ M₂ - b by dsimp only [δ]; linarith]
private theorem maxWeight_C₂_nonneg {M₂ a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb : b < M₂) :
    0 ≤ 3 * ((M₂ + b) / 2) * (a / (4 * ((M₂ + b) / 2))) ^ ((4 : ℝ) / 3) := by
  have : 0 < (M₂ + b) / 2 := (by linarith); positivity
private theorem linear_decay_omegaI {n : ℕ} {L : Fin n → ℝ} {M₂ b : ℝ}
    (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k)
    (hb0 : 0 < b) (hb : b < M₂) {s t : NNReal} (hst : s ≤ t) {k : Fin n → ℤ} (hk : k ∈ omegaI L) :
    (b * (t : ℝ) - b * (s : ℝ)) * ‖intVec k‖ - ((t : ℝ) - (s : ℝ)) * ksSymbol L k ≤
      0 - (M₂ - b) * ((t : ℝ) - (s : ℝ)) * ‖intVec k‖ ^ 4 := by
  have h := goftNonLinEst_linear_sharp hM₂ hb0.le hb s.coe_nonneg (NNReal.coe_le_coe.2 hst) hk
  rw [zero_sub]; exact h.trans_eq (by ring)

namespace KSWeight
variable {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} {M₂ a b : ℝ}
/-- Combined exponential weight `w(t, k) = max(a t^{1/4}, b t) |k|` (`a > 0`, `0 < b < M₂`). -/
def maxWeight (hL : ∀ j, 0 < L j) (hCase : IsCaseA L ∨ T < ⊤)
    (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k)
    (ha : 0 < a) (hb0 : 0 < b) (hb : b < M₂) : KSWeight L T :=
  have hcoe : Continuous fun t : ℝ ↦ (t.toNNReal : ℝ) :=
    NNReal.continuous_coe.comp continuous_real_toNNReal
  radialKSWeight hL hCase (ksRadius a b) (ksRadius_zero a b) (ksRadius_nonneg hb0.le)
    (ksRadius_mono ha.le hb0.le)
    ((continuous_const.mul (hcoe.rpow_const fun _ ↦ Or.inr (by norm_num))).max
      (continuous_const.mul hcoe)).measurable
    (3 * ((M₂ + b) / 2) * (a / (4 * ((M₂ + b) / 2))) ^ ((4 : ℝ) / 3))
    (maxWeight_C₂_nonneg ha hb0 hb) ((M₂ - b) / 2) (by linarith)
    fun hst _ _ hk ↦ maxWeight_decay_omegaI hM₂ ha hb0 hb hst hk
@[simp] theorem maxWeight_w (hL : ∀ j, 0 < L j) (hCase : IsCaseA L ∨ T < ⊤)
    (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k) (ha : 0 < a) (hb0 : 0 < b)
    (hb : b < M₂) (t : NNReal) (k : Fin n → ℤ) :
    (maxWeight hL hCase hM₂ ha hb0 hb).w t k = ksRadius a b t * ‖intVec k‖ := by rfl
/-- Linear exponential weight `w(t, k) = b t |k|` for `0 < b < M₂`. -/
def linear (hL : ∀ j, 0 < L j) (hCase : IsCaseA L ∨ T < ⊤)
    (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k) (hb0 : 0 < b) (hb : b < M₂) :
    KSWeight L T :=
  radialKSWeight hL hCase (fun t ↦ b * (t : ℝ)) (by simp) (fun t ↦ by positivity)
    (fun _ _ hst ↦ mul_le_mul_of_nonneg_left hst hb0.le)
    (continuous_const.mul (NNReal.continuous_coe.comp continuous_real_toNNReal)).measurable
    0 le_rfl (M₂ - b) (sub_pos.2 hb) fun hst _ _ hk ↦ linear_decay_omegaI hM₂ hb0 hb hst hk
@[simp] theorem linear_w (hL : ∀ j, 0 < L j) (hCase : IsCaseA L ∨ T < ⊤)
    (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k)
    (hb0 : 0 < b) (hb : b < M₂) (t : NNReal) (k : Fin n → ℤ) :
    (linear hL hCase hM₂ hb0 hb).w t k = b * (t : ℝ) * ‖intVec k‖ := by rfl
/-- Fourth-root exponential weight `w(t, k) = a t^{1/4} |k|` for `a > 0`. -/
def fourthRoot (hL : ∀ j, 0 < L j) (hCase : IsCaseA L ∨ T < ⊤) (hM₂_pos : 0 < M₂)
    (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k) (ha : 0 < a) : KSWeight L T :=
  have hγ : 0 < M₂ / 2 := half_pos hM₂_pos
  radialKSWeight hL hCase (fun t ↦ a * (t : ℝ) ^ ((1 : ℝ) / 4)) (by simp) (fun t ↦ by positivity)
    (fun s t hst ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow s.coe_nonneg hst (by norm_num))
      ha.le)
    (continuous_const.mul ((NNReal.continuous_coe.comp continuous_real_toNNReal).rpow_const
      fun _ ↦ Or.inr (by norm_num))).measurable
    (3 * (M₂ / 2) * (a / (4 * (M₂ / 2))) ^ ((4 : ℝ) / 3)) (by positivity) (M₂ / 2) hγ
    fun {s _} hst _ _ hk ↦ fourthRoot_sub_decay_omegaI (γ := M₂ / 2) (δ := M₂ / 2) hM₂ hγ (by ring)
      ha s.coe_nonneg (NNReal.coe_le_coe.2 hst) hk
@[simp] theorem fourthRoot_w (hL : ∀ j, 0 < L j) (hCase : IsCaseA L ∨ T < ⊤) (hM₂_pos : 0 < M₂)
    (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k) (ha : 0 < a) (t : NNReal)
    (k : Fin n → ℤ) :
    (fourthRoot hL hCase hM₂_pos hM₂ ha).w t k = a * (t : ℝ) ^ ((1 : ℝ) / 4) * ‖intVec k‖ := by rfl
end KSWeight

/-! ### 3. Exponential Decay and Physical-Coordinate Strip Analyticity Bridge -/

section StripBridge
variable {n : ℕ}

/-- Weighted Fourier bound with `|k|^m e^{R |k|}` (`m ≥ -1`) implies `HasExpFourierDecay R u`. -/
theorem hasExpFourierDecay_of_unweight_bound {R m M : ℝ} {u : PeriodicDist n ℂ}
    (hR : 0 < R) (hm : -1 ≤ m) (hM : 0 ≤ M)
    (h : ∀ k : Fin n → ℤ, k ≠ 0 →
      ‖intVec k‖ ^ m * Real.exp (R * ‖intVec k‖) * ‖fourierCoeffDist u k‖ ≤ M) :
    HasExpFourierDecay R u := by
  refine hasExpFourierDecay_iff.2 ⟨hR, fun ρ _ hρR ↦ ?_⟩
  set δ := R - ρ; have hδ : 0 < δ := sub_pos.2 hρR
  refine ⟨M / δ, by positivity, fun k hk ↦ ?_⟩
  set x := ‖intVec k‖; have hx1 := one_le_norm_intVec_of_ne_zero hk
  have hrpow : x ^ (-m) ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq (Real.rpow_one x)
  have hexp : x ≤ δ⁻¹ * Real.exp (δ * x) :=
    (by rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul] : x = δ⁻¹ * (δ * x)).trans_le <|
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (δ * x)]) (by positivity)
  have hmul : x ^ (-m) * Real.exp (-R * x) ≤ δ⁻¹ * Real.exp (-ρ * x) :=
    (mul_le_mul_of_nonneg_right (hrpow.trans hexp) (Real.exp_pos _).le).trans_eq <| by
      rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [δ]; ring
  have h1 : (x ^ (-m) * Real.exp (-R * x)) * (x ^ m * Real.exp (R * x)) = 1 := by
    rw [show (x ^ (-m) * Real.exp (-R * x)) * (x ^ m * Real.exp (R * x)) =
      (x ^ (-m) * x ^ m) * (Real.exp (-R * x) * Real.exp (R * x)) by ring,
      ← Real.rpow_add (zero_lt_one.trans_le hx1), ← Real.exp_add]; simp
  calc ‖fourierCoeffDist u k‖
      = (x ^ (-m) * Real.exp (-R * x)) * (x ^ m * Real.exp (R * x) * ‖fourierCoeffDist u k‖) := by
        rw [← mul_assoc, h1, one_mul]
    _ ≤ (δ⁻¹ * Real.exp (-ρ * x)) * M := mul_le_mul hmul (h k hk) (by positivity) (by positivity)
    _ = M / δ * Real.exp (-ρ * x) := by rw [div_eq_mul_inv]; ring
/-- Coordinate rescaling `z ↦ ((2π / L_j) z_j)_j` mapping physical to `2π`-torus coordinates. -/
def physToTwoPi (L : Fin n → ℝ) : CVec n →L[ℂ] CVec n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun j ↦ ((2 * π / L j : ℝ) : ℂ) * z.ofLp j
      map_add' := fun _ _ ↦ by ext j; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext j; simp; ring }
theorem physToTwoPi_def (L : Fin n → ℝ) :
    (physToTwoPi L : CVec n → CVec n) =
      fun z ↦ WithLp.toLp 2 fun j ↦ ((2 * π / L j : ℝ) : ℂ) * z.ofLp j := by rfl
@[simp] theorem physToTwoPi_apply (L : Fin n → ℝ) (z : CVec n) (j : Fin n) :
    (physToTwoPi L z).ofLp j = ((2 * π / L j : ℝ) : ℂ) * z.ofLp j := by rfl
/-- Holomorphic extension of `u` in physical coordinates on `∏_j [0, L_j]`. -/
def physHolomorphicExt (L : Fin n → ℝ) (u : PeriodicDist n ℂ) (z : CVec n) : ℂ :=
  holomorphicExt u (physToTwoPi L z)
theorem physHolomorphicExt_def (L : Fin n → ℝ) (u : PeriodicDist n ℂ) :
    physHolomorphicExt L u = fun z ↦ holomorphicExt u (physToTwoPi L z) := by rfl
@[simp] theorem physHolomorphicExt_apply (L : Fin n → ℝ) (u : PeriodicDist n ℂ) (z : CVec n) :
    physHolomorphicExt L u z = holomorphicExt u (physToTwoPi L z) := by rfl
/-- Physical-coordinate open tube domain corresponding to `periodicStrip n R`. -/
def physPeriodicStrip (L : Fin n → ℝ) (R : ℝ) : Set (CVec n) :=
  {z : CVec n | physToTwoPi L z ∈ periodicStrip n R}
theorem physPeriodicStrip_def (L : Fin n → ℝ) (R : ℝ) :
    physPeriodicStrip L R = {z : CVec n | physToTwoPi L z ∈ periodicStrip n R} := by rfl
@[simp] theorem mem_physPeriodicStrip_iff {L : Fin n → ℝ} {R : ℝ} {z : CVec n} :
    z ∈ physPeriodicStrip L R ↔ physToTwoPi L z ∈ periodicStrip n R := by rfl
/-- Inclusion `periodicStrip n ((sideMin L / (2π)) * R) ⊆ physPeriodicStrip L R`. -/
theorem periodicStrip_subset_physPeriodicStrip [NeZero n] {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) (R : ℝ) :
    periodicStrip n ((sideMin L / (2 * π)) * R) ⊆ physPeriodicStrip L R := by
  intro z hz
  rw [mem_periodicStrip_iff] at hz; rw [mem_physPeriodicStrip_iff, mem_periodicStrip_iff]
  have hsmin := sideMin_pos hL
  have hsq : ‖imVec (physToTwoPi L z)‖ ^ 2 ≤ ((2 * π / sideMin L) * ‖imVec z‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [show (imVec (physToTwoPi L z)).ofLp j = (2 * π / L j) * (imVec z).ofLp j by
      simp [imVec_apply, physToTwoPi_apply, Complex.mul_im],
      mul_pow, ← ksScaleMax_eq_two_pi_div_sideMin_sq hL]
    exact mul_le_mul_of_nonneg_right (le_ksScaleMax L j) (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (by positivity) (norm_nonneg _))).2.trans_lt <|
    (mul_lt_mul_of_pos_left hz (by positivity)).trans_eq
      (by field_simp [hsmin.ne', Real.two_pi_pos.ne'])
/-- Physical-coordinate strip analyticity on `∏_j [0, L_j]` at rescaled strip width `R`. -/
def IsPhysicallyAnalyticOnStrip [NeZero n] (L : Fin n → ℝ) (R : ℝ) (u : PeriodicDist n ℂ) : Prop :=
  AnalyticOnNhd ℂ (physHolomorphicExt L u) (physPeriodicStrip L R) ∧
  AnalyticOnNhd ℂ (physHolomorphicExt L u) (periodicStrip n ((sideMin L / (2 * π)) * R)) ∧
  (∀ z ∈ physPeriodicStrip L R, ∀ m : Fin n → ℤ,
    physHolomorphicExt L u (z + WithLp.toLp 2 fun j ↦ ((L j * (m j : ℝ) : ℝ) : ℂ)) =
      physHolomorphicExt L u z) ∧
  AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ physHolomorphicExt L u (ofRealVec x))
    Set.univ ∧
  ∃ hf : Integrable (fun q : TwoPiTorus n ↦ physHolomorphicExt L u
      (WithLp.toLp 2 fun j ↦ ((L j / (2 * π) : ℝ) : ℂ) * (twoPiLift q).ofLp j))
    (twoPiHaarMeasure n), PeriodicDist.ofIntegrableFun hf = u
theorem isPhysicallyAnalyticOnStrip_def [NeZero n] (L : Fin n → ℝ) (R : ℝ) (u : PeriodicDist n ℂ) :
    IsPhysicallyAnalyticOnStrip L R u ↔
      AnalyticOnNhd ℂ (physHolomorphicExt L u) (physPeriodicStrip L R) ∧
      AnalyticOnNhd ℂ (physHolomorphicExt L u) (periodicStrip n ((sideMin L / (2 * π)) * R)) ∧
      (∀ z ∈ physPeriodicStrip L R, ∀ m : Fin n → ℤ,
        physHolomorphicExt L u (z + WithLp.toLp 2 fun j ↦ ((L j * (m j : ℝ) : ℝ) : ℂ)) =
          physHolomorphicExt L u z) ∧
      AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ physHolomorphicExt L u (ofRealVec x))
        Set.univ ∧
      ∃ hf : Integrable (fun q : TwoPiTorus n ↦ physHolomorphicExt L u
          (WithLp.toLp 2 fun j ↦ ((L j / (2 * π) : ℝ) : ℂ) * (twoPiLift q).ofLp j))
        (twoPiHaarMeasure n), PeriodicDist.ofIntegrableFun hf = u := by rfl
private def physToTwoPiReal (L : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun j ↦ (2 * π / L j) * x.ofLp j
      map_add' := fun _ _ ↦ by ext j; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext j; simp; ring }
/-- `HasExpFourierDecay R u` implies `IsPhysicallyAnalyticOnStrip L R u` on `∏_j [0, L_j]`. -/
theorem isPhysicallyAnalyticOnStrip_of_hasExpFourierDecay [NeZero n] {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {R : ℝ} {u : PeriodicDist n ℂ} (hu : HasExpFourierDecay R u) :
    IsPhysicallyAnalyticOnStrip L R u := by
  have hAn1 : AnalyticOnNhd ℂ (physHolomorphicExt L u) (physPeriodicStrip L R) :=
    hu.analyticOnNhd_holomorphicExt.comp ((physToTwoPi L).analyticOnNhd _) fun _ hz ↦ hz
  refine ⟨hAn1, hAn1.mono (periodicStrip_subset_physPeriodicStrip hL R), fun z _ m ↦ ?_, ?_, ?_⟩
  · rw [physHolomorphicExt_apply, physHolomorphicExt_apply,
      show physToTwoPi L (z + WithLp.toLp 2 fun j ↦ ((L j * (m j : ℝ) : ℝ) : ℂ)) =
        physToTwoPi L z + (2 * π : ℂ) • ofRealVec (intVec m) by
        ext j; simp only [physToTwoPi_apply, PiLp.add_apply, PiLp.smul_apply, ofRealVec_apply,
          intVec_apply, smul_eq_mul, mul_add]; congr 1
        exact_mod_cast (by field_simp [(hL j).ne'] : (2 * π / L j) * (L j * (m j : ℝ)) = _)]
    exact holomorphicExt_add_two_pi_intVec u (physToTwoPi L z) m
  · rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ physHolomorphicExt L u (ofRealVec x)) =
        (fun y : EuclideanSpace ℝ (Fin n) ↦ evalTorus u (twoPiQuot y)) ∘ physToTwoPiReal L by
      ext x; rw [Function.comp_apply, physHolomorphicExt_apply,
        show physToTwoPi L (ofRealVec x) = ofRealVec (physToTwoPiReal L x) by
          ext j; simp [physToTwoPi_apply, physToTwoPiReal, ofRealVec_apply],
        holomorphicExt_ofRealVec]]
    exact hu.analyticOnNhd_evalTorus_twoPiQuot.comp
      ((physToTwoPiReal L).analyticOnNhd Set.univ) (fun _ _ ↦ mem_univ _)
  · rw [show (fun q : TwoPiTorus n ↦ physHolomorphicExt L u
        (WithLp.toLp 2 fun j ↦ ((L j / (2 * π) : ℝ) : ℂ) * (twoPiLift q).ofLp j)) = evalTorus u by
      ext q; rw [physHolomorphicExt_apply, show physToTwoPi L
          (WithLp.toLp 2 fun j ↦ ((L j / (2 * π) : ℝ) : ℂ) * (twoPiLift q).ofLp j) = twoPiLift q by
        ext j; have hc : ((2 * π / L j : ℝ) : ℂ) * ((L j / (2 * π) : ℝ) : ℂ) = 1 := by
          exact_mod_cast (by field_simp [(hL j).ne', Real.two_pi_pos.ne'] :
            (2 * π / L j) * (L j / (2 * π)) = 1)
        simp only [physToTwoPi_apply, ← mul_assoc, hc, one_mul]]
      let x := WithLp.toLp 2 fun j ↦ (AddCircle.equivIco (2 * π) 0 (q j) : ℝ)
      rw [show twoPiLift q = ofRealVec x from rfl, holomorphicExt_ofRealVec,
        show twoPiQuot x = q by ext j; simp [x, AddCircle.coe_equivIco]]]
    exact ⟨evalTorus_integrable hu, ofIntegrableFun_evalTorus hu⟩
end StripBridge

/-! ### 4. Theorems 10 & 11 (`firstAnalyticityTheorem`, `secondAnalyticityTheorem`) -/

section MainTheorems
variable {n : ℕ} [NeZero n] {L : Fin n → ℝ} {M₂ p a b : ℝ}
private theorem decay_and_analyticity_of_unweight (hL : ∀ j, 0 < L j) {R m M : ℝ} (hR : 0 < R)
    (hm : -1 ≤ m) (hM : 0 ≤ M) {u : PeriodicDist n ℂ} (v : PeriodicDist n ℂ)
    (hunw : ∀ k : Fin n → ℤ, k ≠ 0 →
      fourierCoeffDist u k = ((Real.exp (-(R * ‖intVec k‖)) : ℝ) : ℂ) * fourierCoeffDist v k)
    (hbdd : ∀ k : Fin n → ℤ, k ≠ 0 → ‖intVec k‖ ^ m * ‖fourierCoeffDist v k‖ ≤ M) :
    HasExpFourierDecay R u ∧ AnalyticOnNhd ℂ (holomorphicExt u) (periodicStrip n R) ∧
      IsPhysicallyAnalyticOnStrip L R u := by
  have hdec : HasExpFourierDecay R u := hasExpFourierDecay_of_unweight_bound hR hm hM fun k hk ↦ by
    rw [hunw k hk, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    exact hbdd k hk
  exact ⟨hdec, hdec.analyticOnNhd_holomorphicExt,
    isPhysicallyAnalyticOnStrip_of_hasExpFourierDecay hL hdec⟩
/-- **Theorem 10**: small-data mild solutions with
`ℙ φ₀ ∈ Y^{-1}` are analytic on `(0, T]` with rescaled strip width ≥ `max(a t^{1/4}, b t)`. -/
theorem firstAnalyticityTheorem (hL : ∀ j, 0 < L j) (T : ℝ≥0∞) (hCase : IsCaseA L ∨ T < ⊤)
    (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k)
    (ha : 0 < a) (hb0 : 0 < b) (hb : b < M₂) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ φ₀ : PeriodicDist n ℂ,
      MemWiener (-1) (meanZeroProj φ₀) → wienerNorm (-1) (meanZeroProj φ₀) < ε →
      ∃ φ : NNReal → PeriodicDist n ℂ,
        MemY (-1) (fun t ↦ meanZeroProj (φ t)) ∧ MemX T 3 (fun t ↦ meanZeroProj (φ t)) ∧
        IsMildKSSolution L T φ₀ φ ∧ ∀ t : NNReal, 0 < t → (t : ℝ≥0∞) ≤ T →
          HasExpFourierDecay (ksRadius a b t) (φ t) ∧
          AnalyticOnNhd ℂ (holomorphicExt (φ t)) (periodicStrip n (ksRadius a b t)) ∧
          IsPhysicallyAnalyticOnStrip L (ksRadius a b t) (φ t) := by
  let W := KSWeight.maxWeight hL hCase hM₂ ha hb0 hb
  let η := (2 : ℝ)⁻¹ * (wienerBilinYConst L W + wienerBilinXConst hL W)
  let C_lin := W.C₁ + wienerLinXConst hL W
  have hη : 0 < η := by
    have := wienerBilinYConst_pos hL W; have := wienerBilinXConst_pos hL W; positivity
  have hClin : 0 < C_lin := add_pos W.C₁_pos (wienerLinXConst_pos hL W)
  refine ⟨1 / (4 * η * C_lin), by positivity, fun φ₀ hmem hnorm ↦ ?_⟩
  let ψ₀ : ZeroMeanWiener n (-1) := ⟨meanZeroProj φ₀, fourierCoeffDist_meanZeroProj_zero φ₀, hmem⟩
  have hψ₀ : ‖ψ₀‖ < 1 / (4 * η * C_lin) := by
    simpa [ψ₀, ZeroMeanWiener.norm_eq_wienerNorm] using hnorm
  have h2 : 4 * η * ‖ksWeightedSemigroupYX hL hCase W ψ₀‖ ≤ (4 * η * C_lin) * ‖ψ₀‖ := by
    linarith [mul_le_mul_of_nonneg_left (norm_ksWeightedSemigroupYX_le hL hCase W ψ₀)
      (by positivity : 0 ≤ 4 * η)]
  obtain ⟨V, ⟨hV_eq, _⟩, _⟩ := ksWeightedSolYX_exists hL hCase W ψ₀
    (h2.trans_lt ((lt_div_iff₀' (by positivity)).1 hψ₀))
  obtain ⟨hY, hX, hmild⟩ := ksWeightedSolYX_mild hL W φ₀ fun t _ k _ ↦ by
    simpa [ψ₀] using congrArg (fun u : SpaceTimeYX n T (-1) 3 ↦ fourierCoeffDist (u t) k) hV_eq
  refine ⟨liftZeroMeanTraj L T φ₀ (unweightYX W V).toFun, hY, hX, hmild, fun t ht0 _ ↦
    decay_and_analyticity_of_unweight hL (ksRadius_pos hb0 ht0) le_rfl
      (normY_nonneg (-1) V.toFun) (V t) (fun k hk ↦ ?_) (fun k hk ↦ ?_)⟩
  · rw [fourierCoeffDist_liftZeroMeanTraj_ne_zero L T φ₀ _ t hk, SpaceTimeYX.toFun_eq_coe,
      fourierCoeffDist_unweightYX, KSWeight.maxWeight_w]
  · simpa [freqWeight_of_ne_zero (-1) hk] using SpaceTimeYX.freqWeight_mul_norm_le_normY V t k
/-- **Theorem 11 (1D)** (`\label{secondAnalyticityTheorem}`, $n = 1$): spatial analyticity of
small-data mild solutions in `\mathcal{PM}^{-p} \cap \mathcal{X}^{2+p}` ($0 < p < 1/2$). -/
theorem secondAnalyticityTheorem_1D {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j) (T : ℝ≥0∞)
    (hCase : IsCaseA L ∨ T < ⊤)
    (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k)
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (ha : 0 < a) (hb0 : 0 < b) (hb : b < M₂) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (φ₀ : PeriodicDist 1 ℂ) (hφ₀ : MemPseudomeasure (-p) (meanZeroProj φ₀)),
      ‖(⟨meanZeroProj φ₀, fourierCoeffDist_meanZeroProj_zero φ₀, hφ₀⟩ : ZeroMeanPM 1 ℂ (-p))‖ < ε →
      ∃ φ : NNReal → PeriodicDist 1 ℂ,
        MemPM (-p) (fun t ↦ meanZeroProj (φ t)) ∧ MemX T (2 + p) (fun t ↦ meanZeroProj (φ t)) ∧
        IsMildKSSolution L T φ₀ φ ∧ ∀ t : NNReal, 0 < t → (t : ℝ≥0∞) ≤ T →
          HasExpFourierDecay (ksRadius a b t) (φ t) ∧
          AnalyticOnNhd ℂ (holomorphicExt (φ t)) (periodicStrip 1 (ksRadius a b t)) ∧
          IsPhysicallyAnalyticOnStrip L (ksRadius a b t) (φ t) := by
  let W := KSWeight.maxWeight hL hCase hM₂ ha hb0 hb
  obtain ⟨ε, hε, hex⟩ := ksWeightedSolPMX_1D_exists hL hCase W hp0 hp1
  refine ⟨ε, hε, fun φ₀ hφ₀ hnorm ↦ ?_⟩
  let ψ₀ : ZeroMeanPM 1 ℂ (-p) := ⟨meanZeroProj φ₀, fourierCoeffDist_meanZeroProj_zero φ₀, hφ₀⟩
  obtain ⟨V, hV_eq, _⟩ := hex ψ₀ hnorm
  have hmild := ksWeightedSolPMX_1D_mild hL hCase W hp0 hp1 φ₀ ψ₀
    (fun k hk ↦ (fourierCoeffDist_meanZeroProj_of_ne φ₀ hk).symm) hV_eq
  let ψ := unweightPMX W V
  have hproj : (fun t ↦ meanZeroProj (liftZeroMeanTraj L T φ₀ ψ.toFun t)) = ψ.toFun :=
    funext fun t ↦ meanZeroProj_liftZeroMeanTraj L T φ₀ ψ.mean_zero t
  refine ⟨liftZeroMeanTraj L T φ₀ ψ.toFun, hproj.symm ▸ ψ.mem_PM, hproj.symm ▸ ψ.mem_X, hmild,
    fun t ht0 _ ↦ decay_and_analyticity_of_unweight (m := -p) hL (ksRadius_pos hb0 ht0)
      (by linarith) (normPM_nonneg (-p) V.toFun) (V t) (fun k hk ↦ ?_)
      (fun k hk ↦ SpaceTimePMX.rpow_mul_norm_le_normPM V t hk)⟩
  rw [fourierCoeffDist_liftZeroMeanTraj_ne_zero L T φ₀ _ t hk, SpaceTimePMX.toFun_eq_coe,
    fourierCoeffDist_unweightPMX, KSWeight.maxWeight_w]
/-- **Theorem 11 (2D)** (`\label{secondAnalyticityTheorem}`, $n = 2$): spatial analyticity of
small-data mild solutions in `\mathcal{PM}^{1-p} \cap \mathcal{X}^{2+p}` ($0 < p < 1/2$). -/
theorem secondAnalyticityTheorem_2D {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j) (T : ℝ≥0∞)
    (hCase : IsCaseA L ∨ T < ⊤)
    (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k)
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (ha : 0 < a) (hb0 : 0 < b) (hb : b < M₂) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (φ₀ : PeriodicDist 2 ℂ) (hφ₀ : MemPseudomeasure (1 - p) (meanZeroProj φ₀)),
      ‖(⟨meanZeroProj φ₀, fourierCoeffDist_meanZeroProj_zero φ₀, hφ₀⟩ :
          ZeroMeanPM 2 ℂ (1 - p))‖ < ε →
      ∃ φ : NNReal → PeriodicDist 2 ℂ,
        MemPM (1 - p) (fun t ↦ meanZeroProj (φ t)) ∧ MemX T (2 + p) (fun t ↦ meanZeroProj (φ t)) ∧
        IsMildKSSolution L T φ₀ φ ∧ ∀ t : NNReal, 0 < t → (t : ℝ≥0∞) ≤ T →
          HasExpFourierDecay (ksRadius a b t) (φ t) ∧
          AnalyticOnNhd ℂ (holomorphicExt (φ t)) (periodicStrip 2 (ksRadius a b t)) ∧
          IsPhysicallyAnalyticOnStrip L (ksRadius a b t) (φ t) := by
  let W := KSWeight.maxWeight hL hCase hM₂ ha hb0 hb
  let C := W.C₁ + ksKernelSumConst hL W (1 + 2 * p)
  have hC : 0 < C := add_pos W.C₁_pos
    (ksKernelSumConst_pos hL W (by norm_num; linarith : (1 + 2 * p) - 4 < -((2 : ℕ) : ℝ)))
  have hscale := ksScaleMax_pos hL
  let K := 2 * 2 ^ p * ksScaleMax L * C ^ 2; have hK : 0 < K := by positivity
  refine ⟨1 / K, by positivity, fun φ₀ hφ₀ hnorm ↦ ?_⟩
  let ψ₀ : ZeroMeanPM 2 ℂ (1 - p) := ⟨meanZeroProj φ₀, fourierCoeffDist_meanZeroProj_zero φ₀, hφ₀⟩
  obtain ⟨V, hV_eq, _⟩ := ksWeightedSolPMX_2D_exists hL hCase W hp0 hp1 ψ₀
    ((lt_div_iff₀' hK).1 hnorm)
  obtain ⟨hPM, hX, hmild⟩ := ksWeightedSolPMX_2D_mild hL hCase W hp0 hp1 φ₀ rfl hV_eq
  refine ⟨liftZeroMeanTraj L T φ₀ (unweightPMX W V).toFun, hPM, hX, hmild,
    fun t ht0 _ ↦ decay_and_analyticity_of_unweight (m := 1 - p) hL (ksRadius_pos hb0 ht0)
      (by linarith) (normPM_nonneg (1 - p) V.toFun) (V t) (fun k hk ↦ ?_)
      (fun k hk ↦ SpaceTimePMX.rpow_mul_norm_le_normPM V t hk)⟩
  rw [fourierCoeffDist_liftZeroMeanTraj_ne_zero L T φ₀ _ t hk, SpaceTimePMX.toFun_eq_coe,
    fourierCoeffDist_unweightPMX, KSWeight.maxWeight_w]
/-- **Theorem 11**: unified statement for `n ∈ {1, 2}` and
`0 < p < 1 / 2` with initial data in `PM^{(n-1)-p}`. -/
theorem secondAnalyticityTheorem (hn : n = 1 ∨ n = 2) (hL : ∀ j, 0 < L j) (T : ℝ≥0∞)
    (hCase : IsCaseA L ∨ T < ⊤)
    (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k)
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (ha : 0 < a) (hb0 : 0 < b) (hb : b < M₂) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (φ₀ : PeriodicDist n ℂ)
      (hφ₀ : MemPseudomeasure ((n : ℝ) - 1 - p) (meanZeroProj φ₀)),
      ‖(⟨meanZeroProj φ₀, fourierCoeffDist_meanZeroProj_zero φ₀, hφ₀⟩ :
          ZeroMeanPM n ℂ ((n : ℝ) - 1 - p))‖ < ε →
      ∃ φ : NNReal → PeriodicDist n ℂ,
        MemPM ((n : ℝ) - 1 - p) (fun t ↦ meanZeroProj (φ t)) ∧
        MemX T (2 + p) (fun t ↦ meanZeroProj (φ t)) ∧ IsMildKSSolution L T φ₀ φ ∧
        ∀ t : NNReal, 0 < t → (t : ℝ≥0∞) ≤ T →
          HasExpFourierDecay (ksRadius a b t) (φ t) ∧
          AnalyticOnNhd ℂ (holomorphicExt (φ t)) (periodicStrip n (ksRadius a b t)) ∧
          IsPhysicallyAnalyticOnStrip L (ksRadius a b t) (φ t) := by
  rcases hn with rfl | rfl
  · rw [show ((1 : ℕ) : ℝ) - 1 - p = -p by norm_num]
    exact secondAnalyticityTheorem_1D hL T hCase hM₂ hp0 hp1 ha hb0 hb
  · rw [show ((2 : ℕ) : ℝ) - 1 - p = 1 - p by norm_num]
    exact secondAnalyticityTheorem_2D hL T hCase hM₂ hp0 hp1 ha hb0 hb
private theorem phys_scale_lt (hL : ∀ j, 0 < L j) (hb : b < (sideMin L / (2 * π)) * M₂) :
    (2 * π / sideMin L) * b < M₂ := by
  have hsmin := sideMin_pos hL
  exact (mul_lt_mul_of_pos_left hb (by positivity)).trans_eq
    (by field_simp [hsmin.ne', Real.two_pi_pos.ne'])
private theorem physRadius_of_strip (hL : ∀ j, 0 < L j) {u : PeriodicDist n ℂ} {t : NNReal}
    (h : IsPhysicallyAnalyticOnStrip L (ksRadius ((2 * π / sideMin L) * a)
      ((2 * π / sideMin L) * b) t) u) :
    AnalyticOnNhd ℂ (physHolomorphicExt L u) (periodicStrip n (ksRadius a b t)) := by
  have hsmin := sideMin_pos hL
  have hsc : (sideMin L / (2 * π)) *
      ksRadius ((2 * π / sideMin L) * a) ((2 * π / sideMin L) * b) t = ksRadius a b t := by
    rw [ksRadius_def, ksRadius_def, mul_max_of_nonneg _ _ (by positivity : 0 ≤ sideMin L / (2 * π))]
    congr 1 <;> (field_simp [hsmin.ne', Real.two_pi_pos.ne'])
  simpa only [hsc] using h.2.1
/-- Sharp physical-coordinate strip-radius corollary of Theorem 10 (`a > 0`,
`0 < b < (sideMin L / (2π)) * M₂`). -/
theorem firstAnalyticityTheorem_physicalRadius (hL : ∀ j, 0 < L j) (T : ℝ≥0∞)
    (hCase : IsCaseA L ∨ T < ⊤)
    (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k)
    (ha : 0 < a) (hb0 : 0 < b) (hb : b < (sideMin L / (2 * π)) * M₂) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ φ₀ : PeriodicDist n ℂ,
      MemWiener (-1) (meanZeroProj φ₀) → wienerNorm (-1) (meanZeroProj φ₀) < ε →
      ∃ φ : NNReal → PeriodicDist n ℂ,
        MemY (-1) (fun t ↦ meanZeroProj (φ t)) ∧ MemX T 3 (fun t ↦ meanZeroProj (φ t)) ∧
        IsMildKSSolution L T φ₀ φ ∧ ∀ t : NNReal, 0 < t → (t : ℝ≥0∞) ≤ T →
          AnalyticOnNhd ℂ (physHolomorphicExt L (φ t)) (periodicStrip n (ksRadius a b t)) := by
  have hc : 0 < 2 * π / sideMin L := div_pos Real.two_pi_pos (sideMin_pos hL)
  obtain ⟨ε, hε, hex⟩ := firstAnalyticityTheorem hL T hCase hM₂
    (mul_pos hc ha) (mul_pos hc hb0) (phys_scale_lt hL hb)
  exact ⟨ε, hε, fun φ₀ hmem hnorm ↦ let ⟨φ, hY, hX, hmild, han⟩ := hex φ₀ hmem hnorm
    ⟨φ, hY, hX, hmild, fun t ht0 htT ↦ physRadius_of_strip hL (han t ht0 htT).2.2⟩⟩
/-- Sharp physical-coordinate strip-radius corollary of Theorem 11 (`n ∈ {1, 2}`, `0 < p < 1/2`,
`a > 0`, `0 < b < (sideMin L / (2π)) * M₂`). -/
theorem secondAnalyticityTheorem_physicalRadius (hn : n = 1 ∨ n = 2) (hL : ∀ j, 0 < L j)
    (T : ℝ≥0∞) (hCase : IsCaseA L ∨ T < ⊤)
    (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (ha : 0 < a) (hb0 : 0 < b) (hb : b < (sideMin L / (2 * π)) * M₂) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (φ₀ : PeriodicDist n ℂ)
      (hφ₀ : MemPseudomeasure ((n : ℝ) - 1 - p) (meanZeroProj φ₀)),
      ‖(⟨meanZeroProj φ₀, fourierCoeffDist_meanZeroProj_zero φ₀, hφ₀⟩ :
          ZeroMeanPM n ℂ ((n : ℝ) - 1 - p))‖ < ε →
      ∃ φ : NNReal → PeriodicDist n ℂ,
        MemPM ((n : ℝ) - 1 - p) (fun t ↦ meanZeroProj (φ t)) ∧
        MemX T (2 + p) (fun t ↦ meanZeroProj (φ t)) ∧ IsMildKSSolution L T φ₀ φ ∧
        ∀ t : NNReal, 0 < t → (t : ℝ≥0∞) ≤ T →
          AnalyticOnNhd ℂ (physHolomorphicExt L (φ t)) (periodicStrip n (ksRadius a b t)) := by
  have hc : 0 < 2 * π / sideMin L := div_pos Real.two_pi_pos (sideMin_pos hL)
  obtain ⟨ε, hε, hex⟩ := secondAnalyticityTheorem hn hL T hCase hM₂ hp0 hp1
    (mul_pos hc ha) (mul_pos hc hb0) (phys_scale_lt hL hb)
  exact ⟨ε, hε, fun φ₀ hφ₀ hnorm ↦ let ⟨φ, hPM, hX, hmild, han⟩ := hex φ₀ hφ₀ hnorm
    ⟨φ, hPM, hX, hmild, fun t ht0 htT ↦ physRadius_of_strip hL (han t ht0 htT).2.2⟩⟩
end MainTheorems

/-! ### 5. Unconditional Case A and Case B Joint Non-Vacuity Witnesses -/

section NonVacuity
private abbrev e0 (n : ℕ) [NeZero n] : Fin n → ℤ := Pi.single 0 (1 : ℤ)
private def cosineDatum (n : ℕ) [NeZero n] (c : ℝ) : PeriodicDist n ℂ :=
  PeriodicDist.ofFourierCoeffs (fun k ↦ if k = e0 n ∨ k = -e0 n then (c : ℂ) else 0)
    (isTemperateFourier_of_rpow_norm_le (a := 0) (M := |c|) fun _ _ ↦ by
      split_ifs <;> simp [abs_nonneg])
variable {n : ℕ} [NeZero n]
private theorem e0_ne : e0 n ≠ 0 := fun h ↦ by have := congrFun h 0; simp [e0] at this
private theorem norm_intVec_e0 : ‖intVec (e0 n)‖ = 1 := by
  have hsq : ‖intVec (e0 n)‖ ^ 2 = 1 := by
    rw [norm_intVec_sq, Finset.sum_eq_single (0 : Fin n) (fun _ _ hj ↦ by simp [e0, hj]) (by simp)]
    simp [e0]
  nlinarith [norm_nonneg (intVec (e0 n))]
private theorem cosineDatum_props {c : ℝ} (hc : 0 < c) :
    cosineDatum n c ≠ 0 ∧ fourierCoeffDist (cosineDatum n c) 0 = 0 ∧
      (∀ k, fourierCoeffDist (cosineDatum n c) (-k) =
        starRingEnd ℂ (fourierCoeffDist (cosineDatum n c) k)) := by
  have hfc : ∀ k, fourierCoeffDist (cosineDatum n c) k =
      if k = e0 n ∨ k = -e0 n then (c : ℂ) else 0 := fun _ ↦ by simp [cosineDatum]
  refine ⟨fun h ↦ by
      have h0 := congrArg (fun u ↦ fourierCoeffDist u (e0 n)) h
      rw [hfc, fourierCoeffDist_zero] at h0; simp [hc.ne'] at h0,
    by rw [hfc]; simp [(e0_ne (n := n)).symm, (neg_ne_zero.2 (e0_ne (n := n))).symm], fun k ↦ ?_⟩
  rw [hfc, hfc]
  have hiff : (-k = e0 n ∨ -k = -e0 n) ↔ (k = e0 n ∨ k = -e0 n) := by
    constructor <;> rintro (h | h) <;> [exact Or.inr (neg_eq_iff_eq_neg.1 h);
      exact Or.inl (neg_inj.1 h); exact Or.inr (by rw [h]); exact Or.inl (by rw [h, neg_neg])]
  by_cases hk : k = e0 n ∨ k = -e0 n <;>
    simp only [hiff, hk, ↓reduceIte, Complex.conj_ofReal, map_zero]
private theorem cosineDatum_wiener (m : ℝ) {c : ℝ} (hc : 0 < c) :
    MemWiener m (cosineDatum n c) ∧ wienerNorm m (cosineDatum n c) = 2 * c := by
  classical
  have hne2 : e0 n ≠ -e0 n := fun h ↦ by have := congrFun h 0; simp [e0] at this
  have hsupp : ∀ k ∉ ({e0 n, -e0 n} : Finset (Fin n → ℤ)),
      freqWeight m k * ‖fourierCoeffDist (cosineDatum n c) k‖ = 0 := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [cosineDatum, hk.1, hk.2]
  refine ⟨memWiener_def.2 (summable_of_ne_finset_zero hsupp), ?_⟩
  rw [wienerNorm_def, tsum_eq_sum hsupp, Finset.sum_pair hne2, freqWeight_of_ne_zero m e0_ne,
    freqWeight_of_ne_zero m (neg_ne_zero.2 e0_ne), intVec_neg, norm_neg, norm_intVec_e0,
    Real.one_rpow, one_mul, one_mul]
  simp only [cosineDatum, fourierCoeffDist_ofFourierCoeffs, true_or, or_true, ↓reduceIte,
    Complex.norm_real, Real.norm_of_nonneg hc.le]; ring
private theorem cosineDatum_pm (m : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ hmem : MemPseudomeasure m (cosineDatum n c),
      ‖(⟨cosineDatum n c, (cosineDatum_props hc).2.1, hmem⟩ : ZeroMeanPM n ℂ m)‖ ≤ c := by
  have hpt : ∀ k : Fin n → ℤ, ‖intVec k‖ ^ m * ‖fourierCoeffDist (cosineDatum n c) k‖ ≤ c := by
    intro k; simp only [cosineDatum, fourierCoeffDist_ofFourierCoeffs]
    split_ifs with h
    · rcases h with rfl | rfl <;>
        simp [intVec_neg, norm_intVec_e0, Complex.norm_real, Real.norm_of_nonneg hc.le]
    · simp [hc.le]
  exact ⟨⟨c, by rintro _ ⟨k, rfl⟩; exact hpt k⟩,
    by rw [ZeroMeanPM.norm_def]; exact csSup_le (range_nonempty _) fun _ ⟨k, hk⟩ ↦ hk ▸ hpt k⟩
private theorem omegaF_four_pi_nonempty : (omegaF (fun _ : Fin n ↦ 4 * π)).Nonempty := by
  refine ⟨e0 n, mem_omegaF.2 ⟨e0_ne, ?_⟩⟩
  rw [ksSymbol_def, ksFreqSq_def, Finset.sum_eq_single (0 : Fin n) (fun _ _ hj ↦ by simp [e0, hj])
    (by simp)]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  simp only [e0, Pi.single_eq_same, Int.cast_one, one_pow, mul_one]
  have h1 : (2 * π / (4 * π)) ^ 2 = (1 / 4 : ℝ) := by field_simp; norm_num
  rw [h1]; norm_num
private abbrev NonVacCase (L : Fin n → ℝ) (T : ℝ≥0∞) : Prop :=
  ∃ φ₀ : PeriodicDist n ℂ, φ₀ ≠ 0 ∧ fourierCoeffDist φ₀ 0 = 0 ∧
    (∀ k, fourierCoeffDist φ₀ (-k) = starRingEnd ℂ (fourierCoeffDist φ₀ k)) ∧
    ∃ φ : NNReal → PeriodicDist n ℂ, IsMildKSSolution L T φ₀ φ ∧ φ 0 = φ₀ ∧
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ t : NNReal, 0 < t → (t : ℝ≥0∞) ≤ T →
        IsPhysicallyAnalyticOnStrip L (ksRadius a b t) (φ t)
private theorem nonvacuity_wiener_case {L : Fin n → ℝ} (hL : ∀ j, 0 < L j) (T : ℝ≥0∞)
    (hCase : IsCaseA L ∨ T < ⊤) : NonVacCase L T := by
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := exists_M2 hL
  obtain ⟨ε, hε, hex⟩ := firstAnalyticityTheorem hL T hCase hM₂
    zero_lt_one (half_pos hM₂_pos) (half_lt_self hM₂_pos)
  have hc : 0 < ε / 4 := by positivity
  obtain ⟨hne, h0, hreal⟩ := cosineDatum_props (n := n) hc
  obtain ⟨hmem, hwn⟩ := cosineDatum_wiener (n := n) (-1) hc
  have hmz := meanZeroProj_eq_self h0
  obtain ⟨φ, _, _, hmild, han⟩ := hex _ (hmz.symm ▸ hmem) (by rw [hmz, hwn]; linarith)
  exact ⟨_, hne, h0, hreal, φ, hmild, hmild.eval_zero, 1, M₂ / 2, zero_lt_one, half_pos hM₂_pos,
    fun t ht0 htT ↦ (han t ht0 htT).2.2⟩
private theorem nonvacuity_pm_case (hn : n = 1 ∨ n = 2) {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    (T : ℝ≥0∞) (hCase : IsCaseA L ∨ T < ⊤) : NonVacCase L T := by
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := exists_M2 hL
  obtain ⟨ε, hε, hex⟩ := secondAnalyticityTheorem hn hL T hCase hM₂
    (p := 1 / 4) (by norm_num) (by norm_num) zero_lt_one (half_pos hM₂_pos) (half_lt_self hM₂_pos)
  have hc : 0 < ε / 2 := by positivity
  obtain ⟨hne, h0, hreal⟩ := cosineDatum_props (n := n) hc
  obtain ⟨hmem, hpm⟩ := cosineDatum_pm (n := n) ((n : ℝ) - 1 - 1 / 4) hc
  have hmz := meanZeroProj_eq_self h0
  have hmem' : MemPseudomeasure ((n : ℝ) - 1 - 1 / 4) (meanZeroProj (cosineDatum n (ε / 2))) :=
    hmz.symm ▸ hmem
  have heq : (⟨meanZeroProj (cosineDatum n (ε / 2)), fourierCoeffDist_meanZeroProj_zero _, hmem'⟩ :
      ZeroMeanPM n ℂ ((n : ℝ) - 1 - 1 / 4)) = ⟨cosineDatum n (ε / 2), h0, hmem⟩ := by
    ext1; exact hmz
  obtain ⟨φ, _, _, hmild, han⟩ := hex _ hmem' (by rw [heq]; linarith)
  exact ⟨_, hne, h0, hreal, φ, hmild, hmild.eval_zero, 1, M₂ / 2, zero_lt_one, half_pos hM₂_pos,
    fun t ht0 htT ↦ (han t ht0 htT).2.2⟩
end NonVacuity

/-- Unconditional Case A (`L = 1`, `T = ⊤`) and Case B (`L = 4π`, `T = 1`, `Ω_F` nonempty)
joint non-vacuity witness for Theorem 10 (`firstAnalyticityTheorem`). -/
theorem nonvacuity_firstAnalyticityTheorem (n : ℕ) [NeZero n] :
    (∃ φ₀ : PeriodicDist n ℂ, φ₀ ≠ 0 ∧ fourierCoeffDist φ₀ 0 = 0 ∧
      (∀ k, fourierCoeffDist φ₀ (-k) = starRingEnd ℂ (fourierCoeffDist φ₀ k)) ∧
      ∃ φ : NNReal → PeriodicDist n ℂ, IsMildKSSolution (fun _ : Fin n ↦ (1 : ℝ)) ⊤ φ₀ φ ∧
        φ 0 = φ₀ ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ t : NNReal, 0 < t → (t : ℝ≥0∞) ≤ ⊤ →
          IsPhysicallyAnalyticOnStrip (fun _ : Fin n ↦ (1 : ℝ)) (ksRadius a b t) (φ t)) ∧
    ((omegaF (fun _ : Fin n ↦ 4 * π)).Nonempty ∧ ∃ φ₀ : PeriodicDist n ℂ, φ₀ ≠ 0 ∧
      fourierCoeffDist φ₀ 0 = 0 ∧
      (∀ k, fourierCoeffDist φ₀ (-k) = starRingEnd ℂ (fourierCoeffDist φ₀ k)) ∧
      ∃ φ : NNReal → PeriodicDist n ℂ, IsMildKSSolution (fun _ : Fin n ↦ 4 * π) 1 φ₀ φ ∧
        φ 0 = φ₀ ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ t : NNReal, 0 < t → (t : ℝ≥0∞) ≤ 1 →
          IsPhysicallyAnalyticOnStrip (fun _ : Fin n ↦ 4 * π) (ksRadius a b t) (φ t)) :=
  ⟨nonvacuity_wiener_case (fun _ ↦ zero_lt_one) ⊤
      (Or.inl ((isCaseA_def _).2 fun _ ↦ by linarith [Real.two_le_pi])),
   omegaF_four_pi_nonempty,
   nonvacuity_wiener_case (fun _ ↦ by positivity) 1 (Or.inr ENNReal.one_lt_top)⟩

/-- Unconditional Case A (`L = 1`, `T = ⊤`) and Case B (`L = 4π`, `T = 1`, `Ω_F` nonempty)
joint non-vacuity witness for Theorem 11 (`secondAnalyticityTheorem`, `n ∈ {1, 2}`, `p = 1/4`). -/
theorem nonvacuity_secondAnalyticityTheorem {n : ℕ} [NeZero n] (hn : n = 1 ∨ n = 2) :
    (∃ φ₀ : PeriodicDist n ℂ, φ₀ ≠ 0 ∧ fourierCoeffDist φ₀ 0 = 0 ∧
      (∀ k, fourierCoeffDist φ₀ (-k) = starRingEnd ℂ (fourierCoeffDist φ₀ k)) ∧
      ∃ φ : NNReal → PeriodicDist n ℂ, IsMildKSSolution (fun _ : Fin n ↦ (1 : ℝ)) ⊤ φ₀ φ ∧
        φ 0 = φ₀ ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ t : NNReal, 0 < t → (t : ℝ≥0∞) ≤ ⊤ →
          IsPhysicallyAnalyticOnStrip (fun _ : Fin n ↦ (1 : ℝ)) (ksRadius a b t) (φ t)) ∧
    ((omegaF (fun _ : Fin n ↦ 4 * π)).Nonempty ∧ ∃ φ₀ : PeriodicDist n ℂ, φ₀ ≠ 0 ∧
      fourierCoeffDist φ₀ 0 = 0 ∧
      (∀ k, fourierCoeffDist φ₀ (-k) = starRingEnd ℂ (fourierCoeffDist φ₀ k)) ∧
      ∃ φ : NNReal → PeriodicDist n ℂ, IsMildKSSolution (fun _ : Fin n ↦ 4 * π) 1 φ₀ φ ∧
        φ 0 = φ₀ ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ t : NNReal, 0 < t → (t : ℝ≥0∞) ≤ 1 →
          IsPhysicallyAnalyticOnStrip (fun _ : Fin n ↦ 4 * π) (ksRadius a b t) (φ t)) :=
  ⟨nonvacuity_pm_case hn (fun _ ↦ zero_lt_one) ⊤
      (Or.inl ((isCaseA_def _).2 fun _ ↦ by linarith [Real.two_le_pi])),
   omegaF_four_pi_nonempty,
   nonvacuity_pm_case hn (fun _ ↦ by positivity) 1 (Or.inr ENNReal.one_lt_top)⟩

end Papers.arxiv_2308_08078
