/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andersen Ang, Hans De Sterck, Stephen
   Vavasis, "MGProx: A Nonsmooth Multigrid Proximal Gradient Method with Adaptive Restriction
   for Strongly Convex Optimization", arXiv:2302.04077, https://arxiv.org/abs/2302.04077, DOI:
   https://doi.org/10.1137/23m1552140. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04077.EstimateSequence
public import Papers.arxiv_2302_04077.SublinearConvergence

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Strong

/-!
# Nesterov-Accelerated Multigrid Proximal Gradient (`FastMGProx`)

Section 3 (`3NesterovMGProx.tex:1–106`) and Appendix B Corollary B.5 (`appendix_FMGProx.tex`) of
Ang, De Sterck, and Vavasis (`arXiv:2302.04077`) under standard Lean axioms.

* **Convergence**: `IsFastMGProxSeq`, `fastMgproxTwoLevelIter`,
  `isFastMGProxSeq_fastMgproxTwoLevelIter`, `compositeObj_fastMgproxTwoLevelIter_sub_le`,
  `compositeObj_fastMgproxTwoLevelIter_sub_le_shifted`,
  `fastMgproxTwoLevelIter_fin2_to_fin1_accelerated_witness`.
* **Source & errata**: `fastMgprox_literal_z_step_counterexample`
  (Step (iv)) and `fastMgprox_literal_denominator_counterexample` (Theorem 3.1 / Corollary B.5).
-/

public section
noncomputable section
open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2302_04077

/-! ### 1. Abstract `FastMGProx` trajectory contract and $\mathcal{O}(1 / k^2)$ convergence -/

section TrajectoryContract
variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]

/-- Trajectory predicate for Nesterov-accelerated `FastMGProx`. -/
def IsFastMGProxSeq (f₀ : H₀ → ℝ) (grad_f₀ : H₀ → H₀) (ψ₀ : H₀ → EReal) (L₀ γ₀ : ℝ) (γStep : ℝ≥0)
    (x y z xTilde : ℕ → H₀) : Prop :=
  (z 0 = x 0 ∧ ψ₀ (x 0) ≠ ⊤) ∧ ∀ k : ℕ,
    y k = fastAlphaSeq L₀ γ₀ k • z k + (1 - fastAlphaSeq L₀ γ₀ k) • x k ∧
    xTilde k = TauCeti.proxGradStep grad_f₀ ψ₀ γStep (y k) ∧ ψ₀ (x (k + 1)) ≠ ⊤ ∧
    TauCeti.compositeObj f₀ ψ₀ (x (k + 1)) ≤ TauCeti.compositeObj f₀ ψ₀ (xTilde k) ∧
    z (k + 1) = z k - (fastAlphaSeq L₀ γ₀ k / fastGammaSeq L₀ γ₀ (k + 1)) •
      TauCeti.gradMapping grad_f₀ ψ₀ γStep (y k)
theorem isFastMGProxSeq_def (f₀ : H₀ → ℝ) (grad_f₀ : H₀ → H₀) (ψ₀ : H₀ → EReal) (L₀ γ₀ : ℝ)
    (γStep : ℝ≥0) (x y z xTilde : ℕ → H₀) :
    IsFastMGProxSeq f₀ grad_f₀ ψ₀ L₀ γ₀ γStep x y z xTilde = ((z 0 = x 0 ∧ ψ₀ (x 0) ≠ ⊤) ∧
      ∀ k : ℕ, y k = fastAlphaSeq L₀ γ₀ k • z k + (1 - fastAlphaSeq L₀ γ₀ k) • x k ∧
        xTilde k = TauCeti.proxGradStep grad_f₀ ψ₀ γStep (y k) ∧ ψ₀ (x (k + 1)) ≠ ⊤ ∧
        TauCeti.compositeObj f₀ ψ₀ (x (k + 1)) ≤ TauCeti.compositeObj f₀ ψ₀ (xTilde k) ∧
        z (k + 1) = z k - (fastAlphaSeq L₀ γ₀ k / fastGammaSeq L₀ γ₀ (k + 1)) •
          TauCeti.gradMapping grad_f₀ ψ₀ γStep (y k)) := by rfl
@[simp, grind =] theorem isFastMGProxSeq_iff {f₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {ψ₀ : H₀ → EReal}
    {L₀ γ₀ : ℝ} {γStep : ℝ≥0} {x y z xTilde : ℕ → H₀} :
    IsFastMGProxSeq f₀ grad_f₀ ψ₀ L₀ γ₀ γStep x y z xTilde ↔ (z 0 = x 0 ∧ ψ₀ (x 0) ≠ ⊤) ∧
      ∀ k : ℕ, y k = fastAlphaSeq L₀ γ₀ k • z k + (1 - fastAlphaSeq L₀ γ₀ k) • x k ∧
        xTilde k = TauCeti.proxGradStep grad_f₀ ψ₀ γStep (y k) ∧ ψ₀ (x (k + 1)) ≠ ⊤ ∧
        TauCeti.compositeObj f₀ ψ₀ (x (k + 1)) ≤ TauCeti.compositeObj f₀ ψ₀ (xTilde k) ∧
        z (k + 1) = z k - (fastAlphaSeq L₀ γ₀ k / fastGammaSeq L₀ γ₀ (k + 1)) •
          TauCeti.gradMapping grad_f₀ ψ₀ γStep (y k) := by rfl

section Accessors
variable {f₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {ψ₀ : H₀ → EReal} {L₀ γ₀ : ℝ} {γStep : ℝ≥0}
  {x y z xTilde : ℕ → H₀}
theorem IsFastMGProxSeq.z_zero (h : IsFastMGProxSeq f₀ grad_f₀ ψ₀ L₀ γ₀ γStep x y z xTilde) :
    z 0 = x 0 := h.1.1
theorem IsFastMGProxSeq.psi_x_ne_top (h : IsFastMGProxSeq f₀ grad_f₀ ψ₀ L₀ γ₀ γStep x y z xTilde) :
    ∀ k : ℕ, ψ₀ (x k) ≠ ⊤ | 0 => h.1.2 | k + 1 => (h.2 k).2.2.1
theorem IsFastMGProxSeq.y_eq (h : IsFastMGProxSeq f₀ grad_f₀ ψ₀ L₀ γ₀ γStep x y z xTilde)
    (k : ℕ) : y k = fastAlphaSeq L₀ γ₀ k • z k + (1 - fastAlphaSeq L₀ γ₀ k) • x k := (h.2 k).1
theorem IsFastMGProxSeq.xTilde_eq (h : IsFastMGProxSeq f₀ grad_f₀ ψ₀ L₀ γ₀ γStep x y z xTilde)
    (k : ℕ) : xTilde k = TauCeti.proxGradStep grad_f₀ ψ₀ γStep (y k) := (h.2 k).2.1
theorem IsFastMGProxSeq.compositeObj_x_succ_le_xTilde
    (h : IsFastMGProxSeq f₀ grad_f₀ ψ₀ L₀ γ₀ γStep x y z xTilde) (k : ℕ) :
    TauCeti.compositeObj f₀ ψ₀ (x (k + 1)) ≤ TauCeti.compositeObj f₀ ψ₀ (xTilde k) :=
  (h.2 k).2.2.2.1
theorem IsFastMGProxSeq.z_succ_eq (h : IsFastMGProxSeq f₀ grad_f₀ ψ₀ L₀ γ₀ γStep x y z xTilde)
    (k : ℕ) : z (k + 1) = z k - (fastAlphaSeq L₀ γ₀ k / fastGammaSeq L₀ γ₀ (k + 1)) •
      TauCeti.gradMapping grad_f₀ ψ₀ γStep (y k) := (h.2 k).2.2.2.2
/-- Identification of the auxiliary iterate `z^k` with `canonicalZ`. -/
theorem IsFastMGProxSeq.z_eq_canonicalZ
    (h : IsFastMGProxSeq f₀ grad_f₀ ψ₀ L₀ γ₀ γStep x y z xTilde) (k : ℕ) :
    z k = canonicalZ (x 0) γ₀ (fastAlphaSeq L₀ γ₀)
      (fun m ↦ TauCeti.gradMapping grad_f₀ ψ₀ γStep (y m)) k := by
  induction k with
  | zero => rw [h.z_zero, canonicalZ_zero]
  | succ k ih => rw [h.z_succ_eq k, ih, canonicalZ_succ, fastGammaSeq_eq_canonicalGamma]
end Accessors
end TrajectoryContract

section AbstractConvergence
variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {f₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {ψ₀ : H₀ → EReal} {L₀ γ₀ : ℝ} {γStep : ℝ≥0}
  {x y z xTilde : ℕ → H₀}

/-- Combined proximal-gradient and multigrid sufficient descent when `ψ₀(y^k) ≠ ⊤`. -/
theorem IsFastMGProxSeq.compositeObj_x_succ_le_sub_gradMapping_sq
    (hseq : IsFastMGProxSeq f₀ grad_f₀ ψ₀ L₀ γ₀ γStep x y z xTilde) (hψ₀ : TauCeti.IsProper ψ₀)
    (hlsc : LowerSemicontinuous ψ₀) (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2})
    (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀) (hL₀ : 0 < L₀)
    (hγStep : (γStep : ℝ) = 1 / L₀) {k : ℕ} (hy : ψ₀ (y k) ≠ ⊤) :
    TauCeti.compositeObj f₀ ψ₀ (x (k + 1)) ≤ TauCeti.compositeObj f₀ ψ₀ (y k) -
      1 / (2 * L₀) * ‖TauCeti.gradMapping grad_f₀ ψ₀ γStep (y k)‖ ^ 2 :=
  (hseq.compositeObj_x_succ_le_xTilde k).trans <| hseq.xTilde_eq k ▸
    compositeObj_proxGradStep_le_sub_gradMapping_sq hψ₀ hlsc hconv hf₀_lip hL₀ hγStep hy

/-- Core Nesterov lower-model invariant `F₀(x^k) ≤ canonicalPhiBar ... k` for all `k : ℕ`. -/
theorem IsFastMGProxSeq.compositeObj_le_canonicalPhiBar
    (hseq : IsFastMGProxSeq f₀ grad_f₀ ψ₀ L₀ γ₀ γStep x y z xTilde) (hψ₀ : TauCeti.IsProper ψ₀)
    (hlsc : LowerSemicontinuous ψ₀) (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2})
    (hf₀_conv : ConvexOn ℝ univ f₀) (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀) (hγStep : (γStep : ℝ) = 1 / L₀) (k : ℕ) :
    let F₀ := TauCeti.compositeObj f₀ ψ₀
    F₀ (x k) ≤ canonicalPhiBar (F₀ (x 0)) L₀ γ₀ (fastAlphaSeq L₀ γ₀) (x 0) y
      (fun m ↦ F₀ (xTilde m)) (fun m ↦ TauCeti.gradMapping grad_f₀ ψ₀ γStep (y m)) k := by
  dsimp only; set F₀ := TauCeti.compositeObj f₀ ψ₀
  induction k with
  | zero => simp
  | succ k ih =>
    rw [canonicalPhiBar_succ, ← hseq.z_eq_canonicalZ k]
    set αk := fastAlphaSeq L₀ γ₀ k; set gk := TauCeti.gradMapping grad_f₀ ψ₀ γStep (y k)
    have hα_mem : αk ∈ Ioo 0 1 := fastAlphaSeq_mem_Ioo hL₀ hγ₀ k
    have hprox : F₀ (xTilde k) + ⟪gk, x k - y k⟫_ℝ + 1 / (2 * L₀) * ‖gk‖ ^ 2 ≤ F₀ (x k) := by
      dsimp only [F₀, gk]; rw [hseq.xTilde_eq k]
      exact compositeObj_proxGradStep_add_gradMapping_le hψ₀ hlsc hconv hf₀_conv hf₀_lip
        hL₀ hγStep (y k) (hseq.psi_x_ne_top k)
    have hγk1 : canonicalGamma γ₀ (fastAlphaSeq L₀ γ₀) (k + 1) = L₀ * αk ^ 2 := by
      rw [← fastGammaSeq_eq_canonicalGamma, ← mul_sq_fastAlphaSeq_eq_fastGammaSeq_succ hL₀ hγ₀ k]
    have hcoeff : (1 - αk) * (1 / (2 * L₀)) +
        (αk / 2) * (1 / L₀ - αk / canonicalGamma γ₀ (fastAlphaSeq L₀ γ₀) (k + 1)) = 0 := by
      rw [hγk1]; have : L₀ ≠ 0 := hL₀.ne'; have : αk ≠ 0 := hα_mem.1.ne'; field_simp; ring
    have hinner : (1 - αk) * ⟪gk, x k - y k⟫_ℝ + αk * ⟪gk, z k - y k⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
        show (1 - αk) • (x k - y k) + αk • (z k - y k) = 0 by rw [hseq.y_eq k]; dsimp [αk]; module,
        inner_zero_right]
    linear_combination hseq.compositeObj_x_succ_le_xTilde k +
      mul_le_mul_of_nonneg_left hprox (sub_nonneg.2 hα_mem.2.le) +
      mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hα_mem.2.le) - ‖gk‖ ^ 2 * hcoeff - hinner

/-- Multiplicative `estimateLambda` suboptimality bound for any `IsFastMGProxSeq` trajectory. -/
theorem IsFastMGProxSeq.compositeObj_sub_le_mul_estimateLambda
    (hseq : IsFastMGProxSeq f₀ grad_f₀ ψ₀ L₀ γ₀ γStep x y z xTilde) (hψ₀ : TauCeti.IsProper ψ₀)
    (hlsc : LowerSemicontinuous ψ₀) (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2})
    (hf₀_conv : ConvexOn ℝ univ f₀) (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀) (hγStep : (γStep : ℝ) = 1 / L₀) {xStar : H₀}
    (hxStar : ψ₀ xStar ≠ ⊤) (k : ℕ) :
    let F₀ := TauCeti.compositeObj f₀ ψ₀
    F₀ (x k) - F₀ xStar ≤ estimateLambda (fastAlphaSeq L₀ γ₀) k *
      (F₀ (x 0) - F₀ xStar + γ₀ / 2 * ‖x 0 - xStar‖ ^ 2) := by
  dsimp only; set F₀ := TauCeti.compositeObj f₀ ψ₀; have hα_mem := fastAlphaSeq_mem_Ioo hL₀ hγ₀
  have hES := isEstimateSequenceOn_estimatePhi (φ₀ := fun u ↦ F₀ (x 0) + γ₀ / 2 * ‖u - x 0‖ ^ 2)
    hψ₀ hlsc hconv hf₀_conv hf₀_lip hL₀ hγStep hα_mem (not_summable_fastAlphaSeq hL₀ hγ₀)
    hseq.xTilde_eq (fun _ ↦ rfl)
  exact sub_le_mul_estimateLambda_of_isEstimateSequenceOn hES hxStar
    (hseq.compositeObj_le_canonicalPhiBar hψ₀ hlsc hconv hf₀_conv hf₀_lip hL₀ hγ₀ hγStep)
    (fun m w _ ↦ (isLeast_range_estimatePhi_canonical F₀ (x 0) y xTilde _ hγ₀
      (fun i ↦ (hα_mem i).2) m).2 ⟨w, rfl⟩) k

/-- Optimal global $\mathcal{O}(1 / k^2)$ functional convergence for `IsFastMGProxSeq`. -/
theorem IsFastMGProxSeq.compositeObj_sub_le
    (hseq : IsFastMGProxSeq f₀ grad_f₀ ψ₀ L₀ γ₀ γStep x y z xTilde) (hψ₀ : TauCeti.IsProper ψ₀)
    (hlsc : LowerSemicontinuous ψ₀) (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2})
    (hf₀_conv : ConvexOn ℝ univ f₀) (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀) (hγStep : (γStep : ℝ) = 1 / L₀) {xStar : H₀}
    (hxStar : ψ₀ xStar ≠ ⊤)
    (hxStar_min : ∀ w, ψ₀ w ≠ ⊤ → TauCeti.compositeObj f₀ ψ₀ xStar ≤ TauCeti.compositeObj f₀ ψ₀ w) :
    let F₀ := TauCeti.compositeObj f₀ ψ₀
    (∀ k : ℕ, 0 ≤ F₀ (x k) - F₀ xStar ∧ F₀ (x k) - F₀ xStar ≤
      4 * L₀ * (F₀ (x 0) - F₀ xStar + γ₀ / 2 * ‖x 0 - xStar‖ ^ 2) /
        (2 * √L₀ + √γ₀ * (k : ℝ)) ^ 2) ∧
      Tendsto (fun k ↦ F₀ (x k)) atTop (𝓝 (F₀ xStar)) := by
  dsimp only; set F₀ := TauCeti.compositeObj f₀ ψ₀
  set C₀ := F₀ (x 0) - F₀ xStar + γ₀ / 2 * ‖x 0 - xStar‖ ^ 2
  have hnonneg : ∀ k, 0 ≤ F₀ (x k) - F₀ xStar :=
    fun k ↦ sub_nonneg.2 (hxStar_min (x k) (hseq.psi_x_ne_top k))
  have hC₀ : 0 ≤ C₀ := add_nonneg (hnonneg 0) (by positivity)
  refine ⟨fun k ↦ ⟨hnonneg k, ?_⟩, ?_⟩
  · have hlam := (hseq.compositeObj_sub_le_mul_estimateLambda hψ₀ hlsc hconv hf₀_conv hf₀_lip
      hL₀ hγ₀ hγStep hxStar k).trans
      (mul_le_mul_of_nonneg_right (estimateLambda_fastAlphaSeq_le hL₀ hγ₀ k).2 hC₀)
    rwa [div_mul_eq_mul_div] at hlam
  · have hlim_lam : Tendsto (fun k ↦ estimateLambda (fastAlphaSeq L₀ γ₀) k * C₀) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_estimateLambda_atTop_zero
        (fastAlphaSeq_mem_Ioo hL₀ hγ₀) (not_summable_fastAlphaSeq hL₀ hγ₀)).mul_const C₀
    simpa only [sub_add_cancel, zero_add] using (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hlim_lam hnonneg (hseq.compositeObj_sub_le_mul_estimateLambda hψ₀ hlsc
        hconv hf₀_conv hf₀_lip hL₀ hγ₀ hγStep hxStar)).add_const (F₀ xStar)

/-- Repaired expanded-denominator $\mathcal{O}(1 / k^2)$ bound (`0 < 2 * √L₀ + √γ₀ * (k - 1)`). -/
theorem IsFastMGProxSeq.compositeObj_sub_le_shifted
    (hseq : IsFastMGProxSeq f₀ grad_f₀ ψ₀ L₀ γ₀ γStep x y z xTilde) (hψ₀ : TauCeti.IsProper ψ₀)
    (hlsc : LowerSemicontinuous ψ₀) (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2})
    (hf₀_conv : ConvexOn ℝ univ f₀) (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀) (hγStep : (γStep : ℝ) = 1 / L₀) {xStar : H₀}
    (hxStar : ψ₀ xStar ≠ ⊤)
    (hxStar_min : ∀ w, ψ₀ w ≠ ⊤ → TauCeti.compositeObj f₀ ψ₀ xStar ≤ TauCeti.compositeObj f₀ ψ₀ w)
    {k : ℕ} (hden : 0 < 2 * √L₀ + √γ₀ * ((k : ℝ) - 1)) :
    let F₀ := TauCeti.compositeObj f₀ ψ₀
    F₀ (x k) - F₀ xStar ≤ 4 * L₀ * (F₀ (x 0) - F₀ xStar + γ₀ / 2 * ‖x 0 - xStar‖ ^ 2) /
      ((2 * √L₀ - √γ₀) ^ 2 + 2 * √γ₀ * (2 * √L₀ - √γ₀) * (k : ℝ) + γ₀ * (k : ℝ) ^ 2) := by
  dsimp only; have hC₀ : 0 ≤ TauCeti.compositeObj f₀ ψ₀ (x 0) - TauCeti.compositeObj f₀ ψ₀ xStar +
      γ₀ / 2 * ‖x 0 - xStar‖ ^ 2 :=
    add_nonneg (sub_nonneg.2 (hxStar_min (x 0) (hseq.psi_x_ne_top 0))) (by positivity)
  have hlam := (hseq.compositeObj_sub_le_mul_estimateLambda hψ₀ hlsc hconv hf₀_conv hf₀_lip
    hL₀ hγ₀ hγStep hxStar k).trans
    (mul_le_mul_of_nonneg_right (estimateLambda_fastAlphaSeq_lt_shifted hL₀ hγ₀ hden).le hC₀)
  rwa [div_mul_eq_mul_div] at hlam

/-- Real-valued nonsmooth regularizer specialization (`g₀ : H₀ → ℝ`) of `compositeObj_sub_le`. -/
theorem IsFastMGProxSeq.add_sub_le {g₀ : H₀ → ℝ}
    (hseq : IsFastMGProxSeq f₀ grad_f₀ (fun w ↦ (g₀ w : EReal)) L₀ γ₀ γStep x y z xTilde)
    (hf₀_conv : ConvexOn ℝ univ f₀) (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hg₀_conv : ConvexOn ℝ univ g₀) (hg₀_lsc : LowerSemicontinuous g₀)
    (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀) (hγStep : (γStep : ℝ) = 1 / L₀)
    {xStar : H₀} (hxStar_min : IsMinOn (fun w ↦ f₀ w + g₀ w) univ xStar) (k : ℕ) :
    (f₀ (x k) + g₀ (x k)) - (f₀ xStar + g₀ xStar) ≤
      4 * L₀ * ((f₀ (x 0) + g₀ (x 0)) - (f₀ xStar + g₀ xStar) + γ₀ / 2 * ‖x 0 - xStar‖ ^ 2) /
        (2 * √L₀ + √γ₀ * (k : ℝ)) ^ 2 := by
  let ψ₀ : H₀ → EReal := fun w ↦ (g₀ w : EReal)
  have hψ₀_lsc := continuous_coe_real_ereal.comp_lowerSemicontinuous hg₀_lsc
    EReal.coe_strictMono.monotone
  have hψ₀_conv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2} := by
    simpa only [ψ₀, mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hg₀_conv
  simpa only [ψ₀, TauCeti.compositeObj_coe] using ((hseq.compositeObj_sub_le
    (TauCeti.isProper_coe g₀) hψ₀_lsc hψ₀_conv hf₀_conv hf₀_lip hL₀ hγ₀ hγStep (EReal.coe_ne_top _)
    fun w _ ↦ by simpa only [ψ₀, TauCeti.compositeObj_coe] using
      isMinOn_univ_iff.1 hxStar_min w).1 k).2

/-- Strongly convex composite problem corollary supplying the unique global minimizer `xStar`. -/
theorem IsFastMGProxSeq.existsUnique_isMinOn_and_sub_le {μ₀ : ℝ} {g₀ : H₀ → ℝ}
    (hseq : IsFastMGProxSeq f₀ grad_f₀ (fun w ↦ (g₀ w : EReal)) L₀ γ₀ γStep x y z xTilde)
    (hμ₀ : 0 < μ₀) (hf₀_sc : StrongConvexOn univ μ₀ f₀)
    (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀) (hg₀_conv : ConvexOn ℝ univ g₀)
    (hg₀_lsc : LowerSemicontinuous g₀) (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀)
    (hγStep : (γStep : ℝ) = 1 / L₀) :
    ∃! xStar : H₀, IsMinOn (fun w ↦ f₀ w + g₀ w) univ xStar ∧
      ∀ k : ℕ, (f₀ (x k) + g₀ (x k)) - (f₀ xStar + g₀ xStar) ≤
        4 * L₀ * ((f₀ (x 0) + g₀ (x 0)) - (f₀ xStar + g₀ xStar) + γ₀ / 2 * ‖x 0 - xStar‖ ^ 2) /
          (2 * √L₀ + √γ₀ * (k : ℝ)) ^ 2 := by
  obtain ⟨xStar, hmin, huniq⟩ := existsUnique_isMinOn_composite_of_lsc hμ₀ hf₀_sc
    hf₀_lip.continuous.lowerSemicontinuous hg₀_conv hg₀_lsc
  exact ⟨xStar, ⟨hmin, hseq.add_sub_le (hf₀_sc.convexOn fun _ ↦ by positivity) hf₀_lip
    hg₀_conv hg₀_lsc hL₀ hγ₀ hγStep hmin⟩, fun w hw ↦ huniq w hw.1⟩
end AbstractConvergence

/-! ### 2. Executable two-level `FastMGProx` (`fastMgproxTwoLevelIter`) -/

section ExecutableFastMGProx
section Defs
variable {ι H₁ : Type*} [Fintype ι] [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] (f₀ : EuclideanSpace ℝ ι → ℝ)
  (grad_f₀ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g₀_coord : ι → ℝ → ℝ) (L₀ γ₀ : ℝ)
  (γStep : ℝ≥0) (c : ℝ) (Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁) (F₁ : H₁ → ℝ) (N : ℕ)

private def fastMgproxPairAux (x_init : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  | 0 => (x_init, x_init)
  | k + 1 =>
    let ψ₀ := separableERealObj (fun i s ↦ (g₀_coord i s : EReal))
    let pz := fastMgproxPairAux x_init k; let αk := fastAlphaSeq L₀ γ₀ k
    let yk := αk • pz.2 + (1 - αk) • pz.1
    (mgproxTwoLevelStepExec f₀ grad_f₀ g₀_coord γStep c Rbar F₁ N
      (TauCeti.proxGradStep grad_f₀ ψ₀ γStep yk),
      pz.2 - (αk / fastGammaSeq L₀ γ₀ (k + 1)) • TauCeti.gradMapping grad_f₀ ψ₀ γStep yk)
/-- Executable two-level `FastMGProx` primal iterate sequence `x^k`. -/
def fastMgproxTwoLevelIter (x_init : EuclideanSpace ℝ ι) (k : ℕ) : EuclideanSpace ℝ ι :=
  (fastMgproxPairAux f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init k).1
/-- Executable two-level `FastMGProx` auxiliary center sequence `z^k`. -/
def fastMgproxAuxZ (x_init : EuclideanSpace ℝ ι) (k : ℕ) : EuclideanSpace ℝ ι :=
  (fastMgproxPairAux f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init k).2
/-- Executable two-level `FastMGProx` Nesterov extrapolated sequence `y^k`. -/
def fastMgproxExtrapY (x_init : EuclideanSpace ℝ ι) (k : ℕ) : EuclideanSpace ℝ ι :=
  fastAlphaSeq L₀ γ₀ k • fastMgproxAuxZ f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init k +
    (1 - fastAlphaSeq L₀ γ₀ k) •
      fastMgproxTwoLevelIter f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init k
/-- Executable two-level `FastMGProx` intermediate proximal-gradient point `x̃^k`. -/
def fastMgproxProxTilde (x_init : EuclideanSpace ℝ ι) (k : ℕ) : EuclideanSpace ℝ ι :=
  TauCeti.proxGradStep grad_f₀ (separableERealObj (fun i s ↦ (g₀_coord i s : EReal))) γStep
    (fastMgproxExtrapY f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init k)
@[simp, grind =] theorem fastMgproxTwoLevelIter_zero (x_init : EuclideanSpace ℝ ι) :
    fastMgproxTwoLevelIter f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init 0 = x_init := by rfl
@[simp, grind =] theorem fastMgproxAuxZ_zero (x_init : EuclideanSpace ℝ ι) :
    fastMgproxAuxZ f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init 0 = x_init := by rfl
theorem fastMgproxExtrapY_def (x_init : EuclideanSpace ℝ ι) :
    fastMgproxExtrapY f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init = fun k ↦
      fastAlphaSeq L₀ γ₀ k • fastMgproxAuxZ f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init k +
        (1 - fastAlphaSeq L₀ γ₀ k) •
          fastMgproxTwoLevelIter f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init k := by rfl
@[simp, grind =] theorem fastMgproxExtrapY_apply (x_init : EuclideanSpace ℝ ι) (k : ℕ) :
    fastMgproxExtrapY f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init k =
      fastAlphaSeq L₀ γ₀ k • fastMgproxAuxZ f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init k +
        (1 - fastAlphaSeq L₀ γ₀ k) •
          fastMgproxTwoLevelIter f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init k := by rfl
theorem fastMgproxProxTilde_def (x_init : EuclideanSpace ℝ ι) :
    fastMgproxProxTilde f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init = fun k ↦
      TauCeti.proxGradStep grad_f₀ (separableERealObj (fun i s ↦ (g₀_coord i s : EReal))) γStep
        (fastMgproxExtrapY f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init k) := by rfl
@[simp, grind =] theorem fastMgproxProxTilde_apply (x_init : EuclideanSpace ℝ ι) (k : ℕ) :
    fastMgproxProxTilde f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init k =
      TauCeti.proxGradStep grad_f₀ (separableERealObj (fun i s ↦ (g₀_coord i s : EReal))) γStep
        (fastMgproxExtrapY f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init k) := by rfl
@[simp, grind =] theorem fastMgproxTwoLevelIter_succ (x_init : EuclideanSpace ℝ ι) (k : ℕ) :
    fastMgproxTwoLevelIter f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init (k + 1) =
      mgproxTwoLevelStepExec f₀ grad_f₀ g₀_coord γStep c Rbar F₁ N
        (fastMgproxProxTilde f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init k) := by rfl
theorem fastMgproxTwoLevelIter_def (x_init : EuclideanSpace ℝ ι) (k : ℕ) :
    fastMgproxTwoLevelIter f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init k =
      Nat.casesOn k x_init (fun m ↦ mgproxTwoLevelStepExec f₀ grad_f₀ g₀_coord γStep c Rbar F₁ N
        (fastMgproxProxTilde f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init m)) := by
  cases k <;> rfl
@[simp, grind =] theorem fastMgproxAuxZ_succ (x_init : EuclideanSpace ℝ ι) (k : ℕ) :
    fastMgproxAuxZ f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init (k + 1) =
      fastMgproxAuxZ f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init k -
        (fastAlphaSeq L₀ γ₀ k / fastGammaSeq L₀ γ₀ (k + 1)) •
          TauCeti.gradMapping grad_f₀ (separableERealObj (fun i s ↦ (g₀_coord i s : EReal))) γStep
            (fastMgproxExtrapY f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init k) := by rfl
theorem fastMgproxAuxZ_def (x_init : EuclideanSpace ℝ ι) (k : ℕ) :
    fastMgproxAuxZ f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init k =
      Nat.casesOn k x_init (fun m ↦
        fastMgproxAuxZ f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init m -
          (fastAlphaSeq L₀ γ₀ m / fastGammaSeq L₀ γ₀ (m + 1)) •
            TauCeti.gradMapping grad_f₀ (separableERealObj (fun i s ↦ (g₀_coord i s : EReal)))
              γStep (fastMgproxExtrapY f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init m)) := by
  cases k <;> rfl
end Defs

section Properties
variable {ι H₁ : Type*} [Fintype ι] [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] {f₀ : EuclideanSpace ℝ ι → ℝ}
  {grad_f₀ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {g₀_coord : ι → ℝ → ℝ}
  {L₀ γ₀ : ℝ} {γStep : ℝ≥0}

private lemma separableERealObj_regularity (hg₀_conv : ∀ i : ι, ConvexOn ℝ univ (g₀_coord i)) :
    let ψ₀ := separableERealObj (fun i s ↦ (g₀_coord i s : EReal))
    ConvexOn ℝ univ (separableObj g₀_coord) ∧ Continuous (separableObj g₀_coord) ∧
      TauCeti.IsProper ψ₀ ∧ LowerSemicontinuous ψ₀ ∧
      Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | ψ₀ p.1 ≤ p.2} := by
  dsimp only; have hconv : ConvexOn ℝ univ (separableObj g₀_coord) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [separableObj_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
          (hg₀_conv i).2 (mem_univ (x i)) (mem_univ (y i)) ha hb hab⟩
  have hcont : Continuous (separableObj g₀_coord) :=
    PaperLib.Optimization.continuous_of_isWeaklyConvexOn_finiteDimensional (ρ := 0) <|
      PaperLib.Optimization.isWeaklyConvexOn_iff.2
        ⟨le_rfl, by simpa only [zero_div, zero_mul, add_zero] using hconv⟩
  rw [show separableERealObj (fun i s ↦ (g₀_coord i s : EReal)) =
    fun u ↦ (separableObj g₀_coord u : EReal) from funext (separableERealObj_coe g₀_coord)]
  exact ⟨hconv, hcont, TauCeti.isProper_coe _, continuous_coe_real_ereal.comp_lowerSemicontinuous
    hcont.lowerSemicontinuous EReal.coe_strictMono.monotone,
    by simpa only [mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hconv⟩

/-- Every single step `mgproxTwoLevelStepExec` is monotone nonincreasing on `compositeObj`. -/
theorem compositeObj_mgproxTwoLevelStepExec_le (c : ℝ) (Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁)
    (F₁ : H₁ → ℝ) (N : ℕ) (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hg₀_conv : ∀ i : ι, ConvexOn ℝ univ (g₀_coord i)) (hL₀ : 0 < L₀)
    (hγStep : (γStep : ℝ) = 1 / L₀) (w : EuclideanSpace ℝ ι) :
    let ψ₀ := separableERealObj (fun i s ↦ (g₀_coord i s : EReal))
    TauCeti.compositeObj f₀ ψ₀ (mgproxTwoLevelStepExec f₀ grad_f₀ g₀_coord γStep c Rbar F₁ N w) ≤
      TauCeti.compositeObj f₀ ψ₀ w := by
  dsimp only; obtain ⟨-, -, hprop, hlsc, hconv⟩ := separableERealObj_regularity hg₀_conv
  obtain ⟨y₀, z₀, hseq⟩ :=
    isMGProxIterSeq_mgproxTwoLevelIter f₀ grad_f₀ g₀_coord γStep c Rbar F₁ N w
  have hchain := (hseq.compositeObj_chain_and_descent hprop hlsc hconv hf₀_lip hL₀ hγStep (k := 0)
    (by rw [separableERealObj_coe]; exact EReal.coe_ne_top _)).2.2.2.2
  rw [mgproxTwoLevelIter_succ, mgproxTwoLevelIter_zero] at hchain
  linarith [show 0 ≤ L₀ / 2 * (‖y₀ 0 - w‖ ^ 2 +
    ‖mgproxTwoLevelStepExec f₀ grad_f₀ g₀_coord γStep c Rbar F₁ N w - z₀ 0‖ ^ 2) by positivity]

/-- The executable two-level `FastMGProx` sequences satisfy `IsFastMGProxSeq`. -/
theorem isFastMGProxSeq_fastMgproxTwoLevelIter (c : ℝ) (Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁)
    (F₁ : H₁ → ℝ) (N : ℕ) (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hg₀_conv : ∀ i : ι, ConvexOn ℝ univ (g₀_coord i)) (hL₀ : 0 < L₀)
    (hγStep : (γStep : ℝ) = 1 / L₀) (x_init : EuclideanSpace ℝ ι) :
    IsFastMGProxSeq f₀ grad_f₀ (separableERealObj (fun i s ↦ (g₀_coord i s : EReal))) L₀ γ₀ γStep
      (fastMgproxTwoLevelIter f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init)
      (fastMgproxExtrapY f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init)
      (fastMgproxAuxZ f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init)
      (fastMgproxProxTilde f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init) := by
  refine ⟨⟨rfl, by rw [separableERealObj_coe]; exact EReal.coe_ne_top _⟩, fun k ↦
    ⟨rfl, rfl, by rw [separableERealObj_coe]; exact EReal.coe_ne_top _, ?_, rfl⟩⟩
  rw [fastMgproxTwoLevelIter_succ]
  exact compositeObj_mgproxTwoLevelStepExec_le c Rbar F₁ N hf₀_lip hg₀_conv hL₀ hγStep _

/-- Fixed-point preservation at any global minimizer `xStar`. -/
theorem fastMgproxTwoLevelIter_eq_self_of_isMinOn {μ₁ : ℝ} (c : ℝ)
    (Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁) {F₁ : H₁ → ℝ} (N : ℕ) {xStar : EuclideanSpace ℝ ι}
    (hf₀_conv : ConvexOn ℝ univ f₀) (hf₀_deriv : HasFDerivAt f₀ (innerSL ℝ (grad_f₀ xStar)) xStar)
    (hg₀_conv : ∀ i : ι, ConvexOn ℝ univ (g₀_coord i)) (hγStep : 0 < γStep) (hμ₁ : 0 < μ₁)
    (hF₁_sc : StrongConvexOn univ μ₁ F₁) (hF₁_cont : Continuous F₁)
    (hmin : IsMinOn (fun x ↦ f₀ x + separableObj g₀_coord x) univ xStar) (k : ℕ) :
    fastMgproxTwoLevelIter f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N xStar k = xStar ∧
      fastMgproxAuxZ f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N xStar k = xStar := by
  let ψ₀ := separableERealObj (fun i s ↦ (g₀_coord i s : EReal))
  have hψ₀_eq : ψ₀ = fun u ↦ (separableObj g₀_coord u : EReal) :=
    funext (separableERealObj_coe g₀_coord)
  have hprox_fp : TauCeti.proxGradStep grad_f₀ ψ₀ γStep xStar = xStar :=
    hψ₀_eq ▸ proxGradStep_eq_self_of_isMinOn_composite hf₀_conv hf₀_deriv
      (separableERealObj_regularity hg₀_conv).1 hγStep hmin
  have hgmap_zero := (TauCeti.proxGradStep_eq_self_iff_gradMapping_eq_zero grad_f₀ ψ₀ hγStep
    xStar).1 hprox_fp
  have hmg_fp := mgproxTwoLevelStepExec_eq_self_of_isMinOn c Rbar N hf₀_conv hf₀_deriv hg₀_conv
    hγStep hμ₁ hF₁_sc hF₁_cont hmin
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have hyk : fastMgproxExtrapY f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N xStar k = xStar := by
      rw [fastMgproxExtrapY_apply, ih.1, ih.2]; module
    exact ⟨by rw [fastMgproxTwoLevelIter_succ, fastMgproxProxTilde_apply, hyk, hprox_fp, hmg_fp],
      by rw [fastMgproxAuxZ_succ, ih.2, hyk, hgmap_zero, smul_zero, sub_zero]⟩

/-- End-to-end unconditional $\mathcal{O}(1 / k^2)$ functional convergence directly on
`fastMgproxTwoLevelIter` (with zero abstract trajectory binders). -/
theorem compositeObj_fastMgproxTwoLevelIter_sub_le (c : ℝ) (Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁)
    (F₁ : H₁ → ℝ) (N : ℕ) (hf₀_conv : ConvexOn ℝ univ f₀)
    (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hg₀_conv : ∀ i : ι, ConvexOn ℝ univ (g₀_coord i)) (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀)
    (hγStep : (γStep : ℝ) = 1 / L₀) {xStar : EuclideanSpace ℝ ι}
    (hxStar_min : IsMinOn (fun x ↦ f₀ x + separableObj g₀_coord x) univ xStar)
    (x_init : EuclideanSpace ℝ ι) (k : ℕ) :
    let ψ₀ := separableERealObj (fun i s ↦ (g₀_coord i s : EReal))
    TauCeti.compositeObj f₀ ψ₀
        (fastMgproxTwoLevelIter f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init k) -
      TauCeti.compositeObj f₀ ψ₀ xStar ≤
      4 * L₀ * (TauCeti.compositeObj f₀ ψ₀ x_init - TauCeti.compositeObj f₀ ψ₀ xStar +
        γ₀ / 2 * ‖x_init - xStar‖ ^ 2) / (2 * √L₀ + √γ₀ * (k : ℝ)) ^ 2 := by
  dsimp only; obtain ⟨hg_conv, hg_cont, -, -, -⟩ := separableERealObj_regularity hg₀_conv
  have hseq := isFastMGProxSeq_fastMgproxTwoLevelIter (γ₀ := γ₀) c Rbar F₁ N hf₀_lip hg₀_conv
    hL₀ hγStep x_init
  have hψ₀ : separableERealObj (fun i s ↦ (g₀_coord i s : EReal)) = _ :=
    funext (separableERealObj_coe g₀_coord)
  rw [hψ₀] at hseq ⊢; simpa only [fastMgproxTwoLevelIter_zero, TauCeti.compositeObj_coe] using
    hseq.add_sub_le hf₀_conv hf₀_lip hg_conv hg_cont.lowerSemicontinuous hL₀ hγ₀ hγStep hxStar_min k

/-- End-to-end repaired expanded-denominator $\mathcal{O}(1 / k^2)$ bound on
`fastMgproxTwoLevelIter` whenever `0 < 2 * √L₀ + √γ₀ * (k - 1)`. -/
theorem compositeObj_fastMgproxTwoLevelIter_sub_le_shifted (c : ℝ)
    (Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁) (F₁ : H₁ → ℝ) (N : ℕ) (hf₀_conv : ConvexOn ℝ univ f₀)
    (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hg₀_conv : ∀ i : ι, ConvexOn ℝ univ (g₀_coord i)) (hL₀ : 0 < L₀) (hγ₀ : 0 < γ₀)
    (hγStep : (γStep : ℝ) = 1 / L₀) {xStar : EuclideanSpace ℝ ι}
    (hxStar_min : IsMinOn (fun x ↦ f₀ x + separableObj g₀_coord x) univ xStar)
    (x_init : EuclideanSpace ℝ ι) {k : ℕ} (hden : 0 < 2 * √L₀ + √γ₀ * ((k : ℝ) - 1)) :
    let ψ₀ := separableERealObj (fun i s ↦ (g₀_coord i s : EReal))
    TauCeti.compositeObj f₀ ψ₀
        (fastMgproxTwoLevelIter f₀ grad_f₀ g₀_coord L₀ γ₀ γStep c Rbar F₁ N x_init k) -
      TauCeti.compositeObj f₀ ψ₀ xStar ≤
      4 * L₀ * (TauCeti.compositeObj f₀ ψ₀ x_init - TauCeti.compositeObj f₀ ψ₀ xStar +
        γ₀ / 2 * ‖x_init - xStar‖ ^ 2) /
        ((2 * √L₀ - √γ₀) ^ 2 + 2 * √γ₀ * (2 * √L₀ - √γ₀) * (k : ℝ) + γ₀ * (k : ℝ) ^ 2) := by
  dsimp only; obtain ⟨-, -, hprop, hlsc, hconv⟩ := separableERealObj_regularity hg₀_conv
  have hψ₀_eq : separableERealObj (fun i s ↦ (g₀_coord i s : EReal)) = _ :=
    funext (separableERealObj_coe g₀_coord)
  have hseq := isFastMGProxSeq_fastMgproxTwoLevelIter (γ₀ := γ₀) c Rbar F₁ N hf₀_lip hg₀_conv
    hL₀ hγStep x_init
  simpa only [fastMgproxTwoLevelIter_zero] using hseq.compositeObj_sub_le_shifted hprop hlsc hconv
    hf₀_conv hf₀_lip hL₀ hγ₀ hγStep (by rw [separableERealObj_coe]; exact EReal.coe_ne_top _)
    (fun w _ ↦ by rw [hψ₀_eq, TauCeti.compositeObj_coe, TauCeti.compositeObj_coe]
                  exact isMinOn_univ_iff.1 hxStar_min w) hden
end Properties

section TwoLevelWitness
/-- Concrete nontrivial `Fin 2 → Fin 1` nonsmooth $\ell_1$ witness for `fastMgproxTwoLevelIter`. -/
theorem fastMgproxTwoLevelIter_fin2_to_fin1_accelerated_witness :
    ∃ (f₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (grad_f₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (g₀_coord : Fin 2 → ℝ → ℝ)
      (Rbar : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (F₁ : EuclideanSpace ℝ (Fin 1) → ℝ) (x_init xStar : EuclideanSpace ℝ (Fin 2)),
      let ψ₀ := separableERealObj (fun i s ↦ (g₀_coord i s : EReal))
      let xSeq := fastMgproxTwoLevelIter f₀ grad_f₀ g₀_coord 1 1 1 1 Rbar F₁ 50 x_init
      xSeq 0 ≠ xSeq 1 ∧ IsMinOn (fun x ↦ f₀ x + separableObj g₀_coord x) univ xStar ∧
        (∀ k : ℕ, fastMgproxTwoLevelIter f₀ grad_f₀ g₀_coord 1 1 1 1 Rbar F₁ 50 xStar k = xStar) ∧
        ∀ k : ℕ, TauCeti.compositeObj f₀ ψ₀ (xSeq k) - TauCeti.compositeObj f₀ ψ₀ xStar ≤
          4 * 1 * (TauCeti.compositeObj f₀ ψ₀ x_init - TauCeti.compositeObj f₀ ψ₀ xStar +
            1 / 2 * ‖x_init - xStar‖ ^ 2) / (2 * √1 + √1 * (k : ℝ)) ^ 2 := by
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let grad_f₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let g₀_coord : Fin 2 → ℝ → ℝ := fun _ s ↦ |s|
  let x_init : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let Rbar : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    LinearMap.toContinuousLinearMap ⟨⟨fun x ↦ WithLp.toLp 2 ![x 0 + x 1],
      fun x y ↦ by ext i; fin_cases i; simp; ring⟩, fun r x ↦ by ext i; fin_cases i; simp; ring⟩
  let F₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + |u 0|
  have hconv_abs : ConvexOn ℝ univ (abs : ℝ → ℝ) := ⟨convex_univ, fun _ _ _ _ a c ha hc _ ↦
    (abs_add_le _ _).trans (by simp [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc])⟩
  have hf₀_sc : StrongConvexOn univ 1 f₀ := strongConvexOn_iff_convex.2 <| by
    simpa only [f₀, one_div, sub_self] using convexOn_const (0 : ℝ) convex_univ
  have hf₀_conv : ConvexOn ℝ univ f₀ := hf₀_sc.convexOn fun _ ↦ by positivity
  have hf₀_lip : TauCeti.HasLipschitzGrad 1 f₀ grad_f₀ := ⟨zero_le_one, fun x ↦
    (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv <| by
      ext v; simp [grad_f₀, innerSL_apply_apply]), fun _ _ ↦ by simp [grad_f₀]⟩
  have hF₁_sc : StrongConvexOn univ 1 F₁ := strongConvexOn_add_of_convexOn
    (strongConvexOn_iff_convex.2 <| by
      simpa only [one_div, sub_self] using convexOn_const (0 : ℝ) convex_univ)
    ⟨convex_univ, fun u _ v _ a c ha hc hac ↦ by
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        hconv_abs.2 (mem_univ (u 0)) (mem_univ (v 0)) ha hc hac⟩
  have hF₁_cont : Continuous F₁ := ((continuous_norm.pow 2).const_mul (1 / 2 : ℝ)).add
    (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0))
  have hg_nn : ∀ z : EuclideanSpace ℝ (Fin 2), 0 ≤ separableObj g₀_coord z := fun z ↦ by
    rw [separableObj_apply]; exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (z i)
  have hx0_val : f₀ 0 + separableObj g₀_coord 0 = 0 := by simp [f₀, g₀_coord, separableObj_apply]
  have hxStar_min : IsMinOn (fun x ↦ f₀ x + separableObj g₀_coord x) univ 0 :=
    isMinOn_univ_iff.2 fun x ↦ by rw [hx0_val]; exact add_nonneg (by positivity) (hg_nn x)
  obtain ⟨-, -, hψ₀_prop, hψ₀_lsc, hψ₀_conv⟩ :=
    separableERealObj_regularity (g₀_coord := g₀_coord) (fun _ ↦ hconv_abs)
  let ψ₀ := separableERealObj (fun i s ↦ (g₀_coord i s : EReal))
  have hx_init_ne : x_init ≠ 0 := fun h0 ↦ by
    have : (2 : ℝ) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; norm_num at this
  have htilde_ne : TauCeti.proxGradStep grad_f₀ ψ₀ 1 x_init ≠ x_init := fun hfp ↦ by
    have hmin_init := (TauCeti.proxGradStep_eq_self_iff_forall_erealCompositeObj_le hψ₀_prop
      hψ₀_lsc hψ₀_conv one_pos hf₀_conv hf₀_lip.hasFDerivAt x_init).1 hfp 0
    rw [funext (separableERealObj_coe g₀_coord), TauCeti.erealCompositeObj_coe,
      TauCeti.erealCompositeObj_coe, EReal.coe_le_coe_iff, hx0_val] at hmin_init
    have hf_pos : 0 < f₀ x_init := mul_pos (by norm_num) (pow_pos (norm_pos_iff.2 hx_init_ne) 2)
    linarith [hg_nn x_init]
  have hx0_ne_x1 : fastMgproxTwoLevelIter f₀ grad_f₀ g₀_coord 1 1 1 1 Rbar F₁ 50 x_init 0 ≠
      fastMgproxTwoLevelIter f₀ grad_f₀ g₀_coord 1 1 1 1 Rbar F₁ 50 x_init 1 := by
    have hlt_tilde := compositeObj_proxGradStep_lt_of_ne hψ₀_prop hψ₀_lsc hψ₀_conv hf₀_lip
      zero_lt_one (by norm_num) (by rw [separableERealObj_coe]; exact EReal.coe_ne_top _) htilde_ne
    have hx1_le : TauCeti.compositeObj f₀ ψ₀
        (fastMgproxTwoLevelIter f₀ grad_f₀ g₀_coord 1 1 1 1 Rbar F₁ 50 x_init 1) ≤
        TauCeti.compositeObj f₀ ψ₀ (TauCeti.proxGradStep grad_f₀ ψ₀ 1 x_init) := by
      rw [fastMgproxTwoLevelIter_succ, fastMgproxProxTilde_apply,
        show fastMgproxExtrapY f₀ grad_f₀ g₀_coord 1 1 1 1 Rbar F₁ 50 x_init 0 = x_init by
          rw [fastMgproxExtrapY_apply, fastMgproxAuxZ_zero, fastMgproxTwoLevelIter_zero]; module]
      exact compositeObj_mgproxTwoLevelStepExec_le 1 Rbar F₁ 50 hf₀_lip (fun _ ↦ hconv_abs)
        zero_lt_one (by norm_num) _
    intro heq; rw [fastMgproxTwoLevelIter_zero] at heq; rw [← heq] at hx1_le; linarith
  exact ⟨f₀, grad_f₀, g₀_coord, Rbar, F₁, x_init, 0, hx0_ne_x1, hxStar_min,
    fun k ↦ (fastMgproxTwoLevelIter_eq_self_of_isMinOn 1 Rbar 50 hf₀_conv (hf₀_lip.hasFDerivAt 0)
      (fun _ ↦ hconv_abs) one_pos zero_lt_one hF₁_sc hF₁_cont hxStar_min k).1,
    fun k ↦ compositeObj_fastMgproxTwoLevelIter_sub_le (γ₀ := 1) 1 Rbar F₁ 50 hf₀_conv hf₀_lip
      (fun _ ↦ hconv_abs) zero_lt_one zero_lt_one (by norm_num) hxStar_min x_init k⟩
end TwoLevelWitness
end ExecutableFastMGProx

/-! ### 3. Erratum counterexamples for literal denominator and Step (iv) division -/

section ErrataCounterexamples
private lemma eq_proxGradStep_of_isMinOn_compositeQuadOverestimator {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (grad_f : H → H)
    {ψ : H → EReal} {L : ℝ} {γ : ℝ≥0} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hL : 0 < L) (hγ : (γ : ℝ) = 1 / L) (y u : H)
    (hu_dom : ψ u ≠ ⊤)
    (hu_min : IsMinOn (compositeQuadOverestimator f grad_f ψ L y) {x | ψ x ≠ ⊤} u) :
    TauCeti.proxGradStep grad_f ψ γ y = u := by
  obtain ⟨_, -, huniq⟩ := existsUnique_isMinOn_compositeQuadOverestimator f grad_f hψ hlsc hconv
    hL hγ y
  exact (huniq _ ⟨TauCeti.apply_proxGradStep_ne_top grad_f hψ hlsc hconv (NNReal.coe_pos.1
    (hγ ▸ one_div_pos.2 hL)) y, isMinOn_compositeQuadOverestimator_proxGradStep f grad_f hψ hlsc
    hconv hL hγ y⟩).trans (huniq u ⟨hu_dom, hu_min⟩).symm
private lemma mgproxBacktrackStep_eq_self_of_forall_le {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (F : H → ℝ) (y d : H) (hle : ∀ α : ℝ, F y ≤ F (mgproxTrialPt y d α)) :
    ∀ N : ℕ, mgproxBacktrackStep F y d N = y
  | 0 => rfl
  | n + 1 => by
    rw [mgproxBacktrackStep_succ, mgproxBacktrackStep_eq_self_of_forall_le F y d hle n]
    simp only [lt_irrefl, ↓reduceIte, not_lt.2 (hle _)]

/-- Genuine two-level nonsmooth `fastMgproxTwoLevelIter` counterexample (`Fin 2 → Fin 1`) refuting
the literal denominator at `k = 1`, `L₀ = 100`, `γ₀ = 100`, `x_init = (1, 0)`, `xStar = 0`. -/
theorem fastMgprox_literal_denominator_counterexample :
    let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (1 / 2 : ℝ) * (u 0) ^ 2 + 50 * (u 1) ^ 2
    let grad_f₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ WithLp.toLp 2 ![u 0, 100 * u 1]
    let g₀_coord : Fin 2 → ℝ → ℝ := ![fun s : ℝ ↦ 20 * |s|, fun _ : ℝ ↦ 0]
    let Rbar : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      LinearMap.toContinuousLinearMap ⟨⟨fun u ↦ WithLp.toLp 2 ![u 1],
        fun u v ↦ by ext i; fin_cases i; simp⟩, fun r u ↦ by ext i; fin_cases i; simp⟩
    let F₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ 50 * (w 0) ^ 2
    let x_init : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let L₀ : ℝ := 100; let γ₀ : ℝ := 100; let γStep : ℝ≥0 := (1 / 100 : ℝ≥0)
    let ψ₀ := separableERealObj (fun i s ↦ (g₀_coord i s : EReal))
    let xStar : EuclideanSpace ℝ (Fin 2) := 0; let F₀ := TauCeti.compositeObj f₀ ψ₀
    let xSeq := fastMgproxTwoLevelIter f₀ grad_f₀ g₀_coord L₀ γ₀ γStep 1 Rbar F₁ 50 x_init
    let d_lit := (2 * √L₀ - √γ₀) ^ 2 + 2 * γ₀ * (2 * √L₀ - 1) * (1 : ℝ) + γ₀ * (1 : ℝ) ^ 2
    StrongConvexOn univ 1 f₀ ∧ TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀ ∧
      (∀ i : Fin 2, ConvexOn ℝ univ (g₀_coord i)) ∧ StrongConvexOn univ 100 F₁ ∧
      IsMinOn (fun u ↦ f₀ u + separableObj g₀_coord u) univ xStar ∧ 0 < d_lit ∧
      4 * L₀ * (F₀ x_init - F₀ xStar + γ₀ / 2 * ‖x_init - xStar‖ ^ 2) / d_lit <
        F₀ (xSeq 1) - F₀ xStar ∧
      F₀ (xSeq 1) - F₀ xStar ≤ 4 * L₀ * (F₀ x_init - F₀ xStar + γ₀ / 2 * ‖x_init - xStar‖ ^ 2) /
        (2 * √L₀ + √γ₀ * (1 : ℝ)) ^ 2 := by
  intro f₀ grad_f₀ g₀_coord Rbar F₁ x_init L₀ γ₀ γStep ψ₀ xStar F₀ xSeq d_lit
  have hf₀_sc : StrongConvexOn univ 1 f₀ := strongConvexOn_iff_convex.2
    ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
      simp only [f₀, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      have hb_eq : b = 1 - a := by linarith
      suffices 0 ≤ (99 / 2 : ℝ) * a * b * (u 1 - v 1) ^ 2 by rw [hb_eq] at this ⊢; linarith
      positivity⟩
  have hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀ := by
    refine ⟨by norm_num [L₀], fun u ↦ ?_, fun u v ↦ ?_⟩
    · let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
      let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
      refine ((((hasDerivAt_pow 2 (u 0)).hasFDerivAt.comp u p0.hasFDerivAt).const_mul (1 / 2)).add
        (((hasDerivAt_pow 2 (u 1)).hasFDerivAt.comp u p1.hasFDerivAt).const_mul 50)).congr_fderiv ?_
      ext w; simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, PiLp.inner_apply,
        Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, grad_f₀, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul]
      rw [show p0 w = w.ofLp 0 from rfl, show p1 w = w.ofLp 1 from rfl]; push_cast; ring
    · rw [← Real.sqrt_sq (norm_nonneg _),
        ← Real.sqrt_sq (mul_nonneg (by norm_num [L₀]) (norm_nonneg _))]
      refine Real.sqrt_le_sqrt <| by
        rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [grad_f₀, L₀, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [sq_nonneg (u 0 - v 0)]
  have hg₀_conv : ∀ i : Fin 2, ConvexOn ℝ univ (g₀_coord i) := fun i ↦ by
    fin_cases i
    · refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
      have habs := abs_add_le (a * x) (b * y)
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at habs
      change 20 * |a * x + b * y| ≤ a * (20 * |x|) + b * (20 * |y|); linarith
    · exact convexOn_const 0 convex_univ
  have hF₁_sc : StrongConvexOn univ 100 F₁ := strongConvexOn_iff_convex.2 <|
    (convexOn_const (0 : ℝ) convex_univ).congr fun w _ ↦ by
      simp only [F₁, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; ring
  have hF₀_val : ∀ u : EuclideanSpace ℝ (Fin 2),
      F₀ u = (1 / 2 : ℝ) * (u 0) ^ 2 + 50 * (u 1) ^ 2 + 20 * |u 0| := fun u ↦ by
    dsimp only [F₀, ψ₀, f₀, g₀_coord]; rw [TauCeti.compositeObj_def, separableERealObj_coe,
      EReal.toReal_coe, separableObj_apply, Fin.sum_univ_two]; simp
  have hxStar_min : IsMinOn (fun u ↦ f₀ u + separableObj g₀_coord u) univ xStar :=
    isMinOn_univ_iff.2 fun u ↦ by
      have hsep : ∀ w, f₀ w + separableObj g₀_coord w = F₀ w := fun w ↦ by
        dsimp only [F₀, ψ₀]; rw [TauCeti.compositeObj_def, separableERealObj_coe, EReal.toReal_coe]
      rw [hsep, hsep, hF₀_val, hF₀_val, show xStar 0 = 0 from rfl, show xStar 1 = 0 from rfl,
        abs_zero]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), abs_nonneg (u 0)]
  obtain ⟨-, -, hψ₀_prop, hψ₀_lsc, hψ₀_conv⟩ := separableERealObj_regularity hg₀_conv
  have hγStep_coe : (γStep : ℝ) = 1 / L₀ := by norm_num [γStep, L₀]
  have hprox_axis : ∀ {r : ℝ}, 20 / 99 < r →
      TauCeti.proxGradStep grad_f₀ ψ₀ γStep (WithLp.toLp 2 ![r, 0]) =
        WithLp.toLp 2 ![(99 / 100 : ℝ) * r - 1 / 5, 0] := fun {r} hr ↦ by
    set w := WithLp.toLp 2 ![r, 0]; set s := (99 / 100 : ℝ) * r - 1 / 5
    refine eq_proxGradStep_of_isMinOn_compositeQuadOverestimator f₀ grad_f₀ hψ₀_prop hψ₀_lsc
      hψ₀_conv (by norm_num [L₀] : (0 : ℝ) < L₀) hγStep_coe w _
      (by rw [separableERealObj_coe]; exact EReal.coe_ne_top _) (isMinOn_iff.2 fun u _ ↦ ?_)
    have hM : ∀ v : EuclideanSpace ℝ (Fin 2), compositeQuadOverestimator f₀ grad_f₀ ψ₀ L₀ w v =
        (1 / 2 : ℝ) * r ^ 2 + r * (v 0 - r) + 50 * ((v 0 - r) ^ 2 + (v 1) ^ 2) + 20 * |v 0| := by
      intro v; rw [compositeQuadOverestimator_apply, smoothQuadOverestimator_apply]
      dsimp only [ψ₀]; rw [separableERealObj_coe, EReal.toReal_coe, separableObj_apply,
        Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.inner_apply,
        Fin.sum_univ_two]
      simp only [f₀, grad_f₀, g₀_coord, L₀, w, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]; ring
    rw [hM, hM, show (WithLp.toLp 2 ![s, 0] : EuclideanSpace ℝ (Fin 2)) 0 = s from rfl,
      show (WithLp.toLp 2 ![s, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 from rfl,
      abs_of_pos (by dsimp only [s]; linarith)]
    nlinarith [show r + 100 * (s - r) = -20 by dsimp only [s]; ring,
      show 50 * (u 0 - r) ^ 2 - 50 * (s - r) ^ 2 =
        50 * (u 0 - s) ^ 2 + 100 * (s - r) * (u 0 - s) by ring,
      sq_nonneg (u 0 - s), sq_nonneg (u 1), le_abs_self (u 0)]
  have hxTilde0 : fastMgproxProxTilde f₀ grad_f₀ g₀_coord L₀ γ₀ γStep 1 Rbar F₁ 50 x_init 0 =
      WithLp.toLp 2 ![(79 / 100 : ℝ), 0] := by
    rw [fastMgproxProxTilde_apply, show fastMgproxExtrapY f₀ grad_f₀ g₀_coord L₀ γ₀ γStep 1 Rbar
      F₁ 50 x_init 0 = x_init by
      rw [fastMgproxExtrapY_apply, fastMgproxAuxZ_zero, fastMgproxTwoLevelIter_zero]; module]
    exact (hprox_axis (r := 1) (by norm_num)).trans (by ext i; fin_cases i <;> norm_num)
  set y_mg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(5821 / 10000 : ℝ), 0]
  have hy_mg : TauCeti.proxGradStep grad_f₀ ψ₀ γStep (WithLp.toLp 2 ![(79 / 100 : ℝ), 0]) = y_mg :=
    (hprox_axis (r := 79 / 100) (by norm_num)).trans (by ext i; fin_cases i <;> norm_num [y_mg])
  have hcoarse_mg : mgproxTwoLevelCoarseStep f₀ g₀_coord 1 Rbar F₁ 50 y_mg = y_mg := by
    rw [mgproxTwoLevelCoarseStep_def]; dsimp only
    let g₀_ext : Fin 2 → ℝ → EReal := fun i s ↦ (g₀_coord i s : EReal)
    let R := adaptiveRestriction Rbar g₀_ext y_mg
    refine mgproxBacktrackStep_eq_self_of_forall_le F₀ y_mg _ (fun α ↦ ?_) 50
    set d := mgproxCoarseDir (mgproxProlongation 1 R) (R y_mg) _
    have hd0 : d 0 = 0 := by
      have hRe0 : R (WithLp.toLp 2 ![1, 0]) = 0 := by
        ext i; fin_cases i; rw [adaptiveRestriction_apply]
        change (activeCoordProj (smoothCoordSet g₀_ext y_mg) (WithLp.toLp 2 ![1, 0])) 1 = 0
        rw [activeCoordProj_def]; split_ifs <;> rfl
      rw [show d 0 = ⟪WithLp.toLp 2 ![1, 0], d⟫_ℝ by simp [PiLp.inner_apply, Fin.sum_univ_two],
        show d = mgproxProlongation 1 R _ from rfl, inner_mgproxProlongation_right, hRe0,
        inner_zero_left, mul_zero]
    rw [hF₀_val, hF₀_val, show (mgproxTrialPt y_mg d α) 0 = y_mg 0 by
      simp [mgproxTrialPt_apply, hd0], show y_mg 1 = 0 from rfl]
    nlinarith [sq_nonneg ((mgproxTrialPt y_mg d α) 1)]
  have hx1_eq : xSeq 1 = WithLp.toLp 2 ![(376279 / 1000000 : ℝ), 0] := by
    dsimp only [xSeq]; rw [fastMgproxTwoLevelIter_succ, hxTilde0, mgproxTwoLevelStepExec_def]
    change TauCeti.proxGradStep grad_f₀ ψ₀ γStep (mgproxTwoLevelCoarseStep f₀ g₀_coord 1 Rbar F₁
      50 (TauCeti.proxGradStep grad_f₀ ψ₀ γStep (WithLp.toLp 2 ![(79 / 100 : ℝ), 0]))) = _
    rw [hy_mg, hcoarse_mg]
    exact (hprox_axis (r := 5821 / 10000) (by norm_num)).trans (by ext i; fin_cases i <;> norm_num)
  have hd_lit_val : d_lit = 4000 := by
    dsimp only [d_lit, L₀, γ₀]; rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hF₀_x1 : 1519 / 200 < F₀ (xSeq 1) := by rw [hx1_eq, hF₀_val]; norm_num
  refine ⟨hf₀_sc, hf₀_lip, hg₀_conv, hF₁_sc, hxStar_min, by rw [hd_lit_val]; norm_num, ?_, ?_⟩
  · rw [hd_lit_val, show F₀ x_init = 41 / 2 by rw [hF₀_val]; norm_num [x_init],
      show F₀ xStar = 0 by rw [hF₀_val]; norm_num [xStar],
      show ‖x_init - xStar‖ ^ 2 = 1 by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [x_init, xStar]]
    dsimp only [L₀, γ₀]; linarith
  · simpa only [Nat.cast_one] using compositeObj_fastMgproxTwoLevelIter_sub_le (γ₀ := γ₀) 1 Rbar
      F₁ 50 (hf₀_sc.convexOn fun _ ↦ by positivity) hf₀_lip hg₀_conv (by norm_num [L₀])
      (by norm_num [γ₀]) hγStep_coe hxStar_min x_init 1

/-- Concrete `L₀`-smooth strongly convex counterexample on `ℝ` refuting literal Step (iv) at
`k = 2`. -/
theorem fastMgprox_literal_z_step_counterexample :
    let f₀ : ℝ → ℝ := fun x ↦ (1 / 16 : ℝ) * x ^ 2; let grad_f₀ : ℝ → ℝ := fun x ↦ (1 / 8 : ℝ) * x
    let L₀ : ℝ := 1 / 4; let γ₀ : ℝ := 9 / 16; let γStep : ℝ≥0 := 4
    let ψ₀ : ℝ → EReal := fun _ ↦ 0
    let xz_lit : ℕ → ℝ × ℝ := fun k ↦ Nat.recOn k (1, 1) fun m pz ↦
      let αm := fastAlphaSeq L₀ γ₀ m; let ym := αm * pz.2 + (1 - αm) * pz.1
      let xm1 := TauCeti.proxGradStep grad_f₀ ψ₀ γStep ym
      (xm1, pz.2 - (αm / fastGammaSeq L₀ γ₀ (m + 1)) * ((ym - xm1) / L₀))
    let x_lit : ℕ → ℝ := fun k ↦ (xz_lit k).1
    StrongConvexOn univ (1 / 8) f₀ ∧ TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀ ∧
      IsMinOn f₀ univ (0 : ℝ) ∧
      4 * L₀ * (f₀ (x_lit 0) - f₀ 0 + γ₀ / 2 * ‖x_lit 0 - 0‖ ^ 2) /
          (2 * √L₀ + √γ₀ * (2 : ℝ)) ^ 2 < f₀ (x_lit 2) - f₀ 0 := by
  intro f₀ grad_f₀ L₀ γ₀ γStep ψ₀ xz_lit x_lit
  have hf₀_sc : StrongConvexOn univ (1 / 8) f₀ := strongConvexOn_iff_convex.2 <|
    (convexOn_const (0 : ℝ) convex_univ).congr fun x _ ↦ by
      simp only [f₀, Real.norm_eq_abs, sq_abs]; ring
  have hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀ := by
    refine ⟨by norm_num [L₀], fun x ↦ (((hasDerivAt_pow 2 x).const_mul
      (1 / 16 : ℝ)).hasFDerivAt).congr_fderiv (by ext; simp only [
        ContinuousLinearMap.toSpanSingleton_apply, one_smul, innerSL_apply_apply,
        RCLike.inner_apply, conj_trivial, grad_f₀]; ring), fun x y ↦ ?_⟩
    simp only [grad_f₀, L₀, Real.norm_eq_abs]
    rw [show (1 / 8 : ℝ) * x - (1 / 8) * y = (1 / 8) * (x - y) by ring, abs_mul,
      abs_of_nonneg (by norm_num)]; linarith [abs_nonneg (x - y)]
  have hprox : ∀ y : ℝ, TauCeti.proxGradStep grad_f₀ ψ₀ γStep y = y / 2 := fun y ↦ by
    have hψ_eq : ψ₀ = fun _ : ℝ ↦ ((0 : ℝ) : EReal) := rfl
    refine eq_proxGradStep_of_isMinOn_compositeQuadOverestimator (γ := γStep) f₀ grad_f₀
      (hψ_eq ▸ TauCeti.isProper_coe _) (hψ_eq ▸ continuous_const.lowerSemicontinuous)
      (by simpa only [ψ₀, EReal.coe_zero, mem_univ, ↓reduceIte] using
        TauCeti.convexOn_iff_convex_epigraph_ite.1 (convexOn_const (0 : ℝ) convex_univ))
      (by norm_num [L₀] : (0 : ℝ) < L₀) (by norm_num [γStep, L₀]) y (y / 2)
      (EReal.coe_ne_top 0) (isMinOn_iff.2 fun u _ ↦ ?_)
    simp only [compositeQuadOverestimator_apply, smoothQuadOverestimator_apply, ψ₀,
      EReal.toReal_zero, add_zero, f₀, grad_f₀, L₀, RCLike.inner_apply, conj_trivial,
      Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (u - y / 2)]
  have hα0 : fastAlphaSeq L₀ γ₀ 0 = 3 / 4 := by
    rw [fastAlphaSeq_def, fastGammaSeq_zero, fastAlpha_def]; dsimp only [L₀, γ₀]
    rw [show (9 / 16 : ℝ) ^ 2 + 4 * (1 / 4) * (9 / 16) = (15 / 16) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hγ1 : fastGammaSeq L₀ γ₀ 1 = 9 / 64 := by
    rw [fastGammaSeq_succ, hα0, fastGammaSeq_zero]; norm_num [γ₀]
  have hxz1 : xz_lit 1 = (1 / 2, -29 / 3) := by
    change (let αm := fastAlphaSeq L₀ γ₀ 0; let ym := αm * 1 + (1 - αm) * 1
      let xm1 := TauCeti.proxGradStep grad_f₀ ψ₀ γStep ym
      (xm1, 1 - (αm / fastGammaSeq L₀ γ₀ 1) * ((ym - xm1) / L₀))) = _
    rw [hα0, hγ1]; dsimp only [L₀]; rw [hprox]; norm_num
  have hα1_gt : 1 / 2 < fastAlphaSeq L₀ γ₀ 1 := by
    rw [fastAlphaSeq_def, hγ1, fastAlpha_def]; dsimp only [L₀]
    set s := √((9 / 64 : ℝ) ^ 2 + 4 * (1 / 4) * (9 / 64))
    have hdisc : 25 / 64 < s := by dsimp only [s]; rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [show (-(9 / 64 : ℝ) + s) / (2 * (1 / 4)) = -9 / 32 + 2 * s by ring]; linarith
  have hx2_lt : x_lit 2 < -2 := by
    dsimp only [x_lit]; change (let pz := xz_lit 1; let αm := fastAlphaSeq L₀ γ₀ 1
      TauCeti.proxGradStep grad_f₀ ψ₀ γStep (αm * pz.2 + (1 - αm) * pz.1)) < -2
    rw [hxz1]; dsimp only; rw [hprox]; linarith
  refine ⟨hf₀_sc, hf₀_lip, isMinOn_univ_iff.2 fun x ↦ by dsimp only [f₀]; nlinarith [sq_nonneg x],
    ?_⟩
  rw [show x_lit 0 = 1 from rfl, show √L₀ = 1 / 2 by
      dsimp [L₀]; rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    show √γ₀ = 3 / 4 by
      dsimp [γ₀]; rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    Real.norm_eq_abs]; dsimp only [f₀, L₀, γ₀]
  have hfx2 : 1 / 4 < (1 / 16 : ℝ) * (x_lit 2) ^ 2 := by nlinarith [hx2_lt]
  norm_num at hfx2 ⊢; linarith

end ErrataCounterexamples
end Papers.arxiv_2302_04077
end
end
