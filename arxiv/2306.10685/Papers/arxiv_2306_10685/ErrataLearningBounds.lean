module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dixi Wang, Cheng Yu, "Learning operators
   for identifying weak solutions to the Navier-Stokes equations", arXiv:2306.10685,
   https://arxiv.org/abs/2306.10685. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10685.Defs

import Mathlib.Data.Matrix.Mul

/-!
# Counterexamples for Network Domain and Depth-2 Bias Discrepancies (`arXiv:2306.10685`)

This module formalizes the genuine-carrier counterexamples documented under
`## Formalization Notes` in `Papers/arxiv-2306.10685/README.md`:

* **Erratum 5 (`lop83.tex:764,775,1119-1126,1142,1151`, Lemma 3.5 & Theorems 2.7–2.8)**:
  `disproof_literal_input_box_radius` shows `encoderH` does not map `closedBall 0 R` into
  `[-R/√dH, R/√dH]^{dH}` for `dH ≥ 2`; `disproof_literal_unsquared_lipschitz_step` refutes the
  unsquared `L` factor in Lemma 3.5's proof for `L > 1` (and the final bound for `L > 2`).
* **Erratum 6 (`lop83.tex:809-815,1304,1329-1332`, Theorem 2.9 & Section 4)**:
  `biaslessDepth2Relu` is positively 1-homogeneous around `0` (`biaslessDepth2Relu_smul_sub_zero`),
  and `disproof_biasless_depth2_universal_approx` proves no biasless depth-2 ReLU network can
  uniformly approximate `a ↦ ‖a‖² • e₀` on `[-M, M]^{dH}` within `M² / 8`.
-/

public section

noncomputable section

open Metric Set
open scoped ENNReal InnerProductSpace NNReal Real UnitAddTorus

namespace Papers.arxiv_2306_10685

/-! ### 1. Input Box Radius and Unsquared Lipschitz Step (`lop83.tex:1119-1151`) -/

section Erratum5

/-- Erratum 5(a) (`lop83.tex:764,775,1119,1151`): for `d ≥ 2`, `dH ≥ 2`, and `R > 0`,
`encoderH d hd dH` does NOT map `closedBall 0 R ⊆ H d` into `[-R/√dH, R/√dH]^{dH}`. -/
theorem disproof_literal_input_box_radius (d : ℕ) (hd : 2 ≤ d) {dH : ℕ} (hdH : 2 ≤ dH)
    {R : ℝ} (hR : 0 < R) :
    ∃ x : H d, x ∈ Metric.closedBall (0 : H d) R ∧
      encoderH d hd dH x ∉ NeuralNetwork.closedEuclidBox dH (R / Real.sqrt (dH : ℝ)) := by
  let x : H d := R • UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) 0
  have hw₀ : ‖UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) 0‖ = 1 :=
    (UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi)).orthonormal.1 0
  refine ⟨x, ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right, norm_smul, hw₀, mul_one, Real.norm_of_nonneg hR.le]
  · rw [NeuralNetwork.mem_closedEuclidBox_iff]
    intro hbox
    have h0 := (hbox ⟨0, by omega⟩).2
    rw [encoderH_apply, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hw₀,
      one_pow, mul_one] at h0
    have hsqrt_gt : 1 < Real.sqrt (dH : ℝ) := by
      rw [Real.lt_sqrt zero_le_one, one_pow]
      exact_mod_cast (show 1 < dH by omega)
    have hdiv_lt : R / Real.sqrt (dH : ℝ) < R := div_lt_self hR hsqrt_gt
    linarith

/-- Erratum 5(b) (`lop83.tex:1141-1142`, Lemma 3.5): for any `L > 1` and `R > 0`, there exists an
`L`-Lipschitz operator `Ψ : H d → Y d T` and `x ∈ closedBall 0 R` where the unsquared Lipschitz
step `2 ‖Π_{dY} Ψ(Π_{dH} x) - Π_{dY} Ψ(x)‖² ≤ 2 L ‖Π_{dH} x - x‖²` fails (`2 L² R² > 2 L R²`),
and for `L > 2` even `‖Ψ_Δ x - Ψ x‖² > 2 L ‖Π_{dH} x - x‖² + 2 ‖Π_{dY} Ψ(x) - Ψ(x)‖²`. -/
theorem disproof_literal_unsquared_lipschitz_step (d : ℕ) (hd : 2 ≤ d) {T : ℝ} (hT : 0 < T)
    (dH : ℕ) {dY : ℕ} (hdY : 1 ≤ dY) {L R : ℝ} (hL : 1 < L) (hR : 0 < R) :
    ∃ (Ψ : H d → Y d T) (x : H d),
      LipschitzWith L.toNNReal Ψ ∧
      x ∈ Metric.closedBall (0 : H d) R ∧
      2 * L * ‖projH d hd dH x - x‖ ^ 2 + 2 * ‖projY d hd T hT dY (Ψ x) - Ψ x‖ ^ 2 <
        2 * ‖projY d hd T hT dY (Ψ (projH d hd dH x)) - projY d hd T hT dY (Ψ x)‖ ^ 2 ∧
      (2 < L →
        2 * L * ‖projH d hd dH x - x‖ ^ 2 + 2 * ‖projY d hd T hT dY (Ψ x) - Ψ x‖ ^ 2 <
          ‖psiApprox d hd T hT dH dY Ψ x - Ψ x‖ ^ 2) := by
  let w : H d := UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) dH
  let e : Y d T := yBasis d hd T hT 0
  have hw_norm : ‖w‖ = 1 := (UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi)).orthonormal.1 dH
  have he_norm : ‖e‖ = 1 := (yBasis d hd T hT).orthonormal.1 0
  let Ψ : H d → Y d T := fun z ↦ (L * ⟪z, w⟫_ℝ) • e
  let x : H d := R • w
  have hL0 : 0 ≤ L := by linarith
  have hlip : LipschitzWith L.toNNReal Ψ := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [Real.coe_toNNReal L hL0, dist_eq_norm, dist_eq_norm]
    have hsub : Ψ z₁ - Ψ z₂ = (L * ⟪z₁ - z₂, w⟫_ℝ) • e := by
      simp only [Ψ, ← sub_smul, ← mul_sub, ← inner_sub_left]
    rw [hsub, norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hL0]
    have hcs := abs_real_inner_le_norm (z₁ - z₂) w
    rw [hw_norm, mul_one] at hcs
    exact mul_le_mul_of_nonneg_left hcs hL0
  have hprojH_x : projH d hd dH x = 0 := by
    rw [projH_def, decoderH_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [encoderH_apply]
    have hne : dH ≠ i.1 := ne_of_gt i.2
    have horth := (orthonormal_iff_ite.1
      (UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi)).orthonormal) dH i.1
    rw [inner_smul_left, conj_trivial, horth,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero, zero_smul]
  have hΨx : Ψ x = (L * R) • e := by
    simp only [Ψ, x, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hw_norm, one_pow,
      mul_one]
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
  have hprojY_Ψx : projY d hd T hT dY (Ψ x) = Ψ x := by
    rw [hΨx, projY_def, decoderY_def, Finset.sum_eq_single ⟨0, hdY⟩]
    · rw [encoderY_apply, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, he_norm,
        one_pow, mul_one]
    · intro i _ hi
      have hne : (0 : ℕ) ≠ i.1 := fun h ↦ hi (Fin.ext h.symm)
      have horth := (orthonormal_iff_ite.1 (yBasis d hd T hT).orthonormal) 0 i.1
      rw [encoderY_apply, inner_smul_left, conj_trivial, horth,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hprojY_0 : projY d hd T hT dY 0 = 0 := by simp [projY_def, decoderY_def]
  have hpsiApprox_x : psiApprox d hd T hT dH dY Ψ x = 0 := by
    rw [psiApprox_def, psiReduced_def, ← projH_def, hprojH_x, hΨ0, ← projY_def, hprojY_0]
  have hx_norm : ‖x‖ = R := by
    rw [norm_smul, hw_norm, mul_one, Real.norm_of_nonneg hR.le]
  have hΨx_norm : ‖Ψ x‖ = L * R := by
    rw [hΨx, norm_smul, he_norm, mul_one, Real.norm_of_nonneg (by positivity)]
  have hLL : L < L ^ 2 := by nlinarith
  refine ⟨Ψ, x, hlip, ?_, ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right, hx_norm]
  · rw [hprojH_x, zero_sub, norm_neg, hx_norm, hΨ0, hprojY_0, hprojY_Ψx, sub_self, norm_zero,
      zero_pow (by norm_num), mul_zero, add_zero, zero_sub, norm_neg, hΨx_norm, mul_pow]
    nlinarith [sq_pos_of_pos hR, hLL]
  · intro hL2
    rw [hprojH_x, zero_sub, norm_neg, hx_norm, hprojY_Ψx, sub_self, norm_zero,
      zero_pow (by norm_num), mul_zero, add_zero, hpsiApprox_x, zero_sub, norm_neg, hΨx_norm,
      mul_pow]
    have h2L : 2 * L < L ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hR, h2L]

end Erratum5

/-! ### 2. Biasless Depth-2 ReLU Network Failure (`lop83.tex:809-815,1304,1329-1332`) -/

section Erratum6

/-- Literal biasless hidden-layer depth-2 ReLU map `a ↦ W₂ σ(W₁ a) + b₂` printed in
`lop83.tex:811,1304,1329`. -/
def biaslessDepth2Relu (dH dY k : ℕ)
    (W₁ : Matrix (Fin k) (Fin dH) ℝ) (W₂ : Matrix (Fin dY) (Fin k) ℝ)
    (b₂ : EuclideanSpace ℝ (Fin dY)) (a : EuclideanSpace ℝ (Fin dH)) :
    EuclideanSpace ℝ (Fin dY) :=
  WithLp.toLp 2 (W₂.mulVec fun i ↦ NeuralNetwork.relu ((W₁.mulVec a.ofLp) i)) + b₂

/-- Definitional unfolding of `biaslessDepth2Relu`. -/
theorem biaslessDepth2Relu_def (dH dY k : ℕ)
    (W₁ : Matrix (Fin k) (Fin dH) ℝ) (W₂ : Matrix (Fin dY) (Fin k) ℝ)
    (b₂ : EuclideanSpace ℝ (Fin dY)) (a : EuclideanSpace ℝ (Fin dH)) :
    biaslessDepth2Relu dH dY k W₁ W₂ b₂ a =
      WithLp.toLp 2 (W₂.mulVec fun i ↦ NeuralNetwork.relu ((W₁.mulVec a.ofLp) i)) + b₂ := by
  rfl

/-- Coordinate formula for `biaslessDepth2Relu`. -/
@[simp]
theorem biaslessDepth2Relu_apply (dH dY k : ℕ)
    (W₁ : Matrix (Fin k) (Fin dH) ℝ) (W₂ : Matrix (Fin dY) (Fin k) ℝ)
    (b₂ : EuclideanSpace ℝ (Fin dY)) (a : EuclideanSpace ℝ (Fin dH)) (j : Fin dY) :
    biaslessDepth2Relu dH dY k W₁ W₂ b₂ a j =
      (W₂.mulVec fun i ↦ NeuralNetwork.relu ((W₁.mulVec a.ofLp) i)) j + b₂ j := by
  rfl

/-- Positive homogeneity of `a ↦ biaslessDepth2Relu ... a - biaslessDepth2Relu ... 0` for
`t ≥ 0`. -/
theorem biaslessDepth2Relu_smul_sub_zero (dH dY k : ℕ)
    (W₁ : Matrix (Fin k) (Fin dH) ℝ) (W₂ : Matrix (Fin dY) (Fin k) ℝ)
    (b₂ : EuclideanSpace ℝ (Fin dY)) {t : ℝ} (ht : 0 ≤ t) (a : EuclideanSpace ℝ (Fin dH)) :
    biaslessDepth2Relu dH dY k W₁ W₂ b₂ (t • a) - biaslessDepth2Relu dH dY k W₁ W₂ b₂ 0 =
      t • (biaslessDepth2Relu dH dY k W₁ W₂ b₂ a - biaslessDepth2Relu dH dY k W₁ W₂ b₂ 0) := by
  have hzero : biaslessDepth2Relu dH dY k W₁ W₂ b₂ 0 = b₂ := by
    ext j
    rw [biaslessDepth2Relu_apply]
    have h1 : (fun i ↦ NeuralNetwork.relu ((W₁.mulVec (0 : EuclideanSpace ℝ (Fin dH)).ofLp) i)) =
        0 := by
      funext i
      change NeuralNetwork.relu ((W₁.mulVec (0 : Fin dH → ℝ)) i) = 0
      rw [Matrix.mulVec_zero]
      simp [NeuralNetwork.relu_def]
    rw [h1, Matrix.mulVec_zero]
    simp
  rw [hzero]
  ext j
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, biaslessDepth2Relu_apply,
    add_sub_cancel_right]
  have hsmul_in : (fun i ↦ NeuralNetwork.relu ((W₁.mulVec (t • a).ofLp) i)) =
      t • fun i ↦ NeuralNetwork.relu ((W₁.mulVec a.ofLp) i) := by
    funext i
    have hlin : (W₁.mulVec (t • a).ofLp) i = t * (W₁.mulVec a.ofLp) i := by
      change (W₁.mulVec (t • a.ofLp)) i = _
      rw [Matrix.mulVec_smul]; rfl
    rw [hlin, Pi.smul_apply, smul_eq_mul, NeuralNetwork.relu_def, NeuralNetwork.relu_def]
    by_cases h0 : 0 ≤ (W₁.mulVec a.ofLp) i
    · rw [max_eq_left h0, max_eq_left (mul_nonneg ht h0)]
    · push Not at h0
      rw [max_eq_right h0.le, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht h0.le), mul_zero]
  rw [hsmul_in, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- Erratum 6 (`lop83.tex:809-815,1304,1329-1332`, Thm. 2.9 & Sec. 4): no biasless hidden-layer
depth-2 ReLU network `W₂ σ(W₁ a) + b₂` can uniformly approximate the smooth quadratic map
`a ↦ ‖a‖² • e₀` within `M² / 8` on the symmetric box `[-M, M]^{dH}` (`M > 0`). -/
theorem disproof_biasless_depth2_universal_approx {dH dY : ℕ} (hdH : 1 ≤ dH) (hdY : 1 ≤ dY)
    {M : ℝ} (hM : 0 < M) (k : ℕ)
    (W₁ : Matrix (Fin k) (Fin dH) ℝ) (W₂ : Matrix (Fin dY) (Fin k) ℝ)
    (b₂ : EuclideanSpace ℝ (Fin dY)) :
    ¬ ∀ a ∈ NeuralNetwork.closedEuclidBox dH M,
        ‖(‖a‖ ^ 2) • EuclideanSpace.single ⟨0, hdY⟩ (1 : ℝ) -
          biaslessDepth2Relu dH dY k W₁ W₂ b₂ a‖ < M ^ 2 / 8 := by
  intro happrox
  let eH : EuclideanSpace ℝ (Fin dH) := EuclideanSpace.single ⟨0, hdH⟩ (1 : ℝ)
  let eY : EuclideanSpace ℝ (Fin dY) := EuclideanSpace.single ⟨0, hdY⟩ (1 : ℝ)
  let a : EuclideanSpace ℝ (Fin dH) := M • eH
  let f := biaslessDepth2Relu dH dY k W₁ W₂ b₂
  let g : EuclideanSpace ℝ (Fin dH) → EuclideanSpace ℝ (Fin dY) := fun x ↦ (‖x‖ ^ 2) • eY
  have ha_mem : a ∈ NeuralNetwork.closedEuclidBox dH M := by
    rw [NeuralNetwork.mem_closedEuclidBox_iff]
    intro i
    by_cases hi : i = ⟨0, hdH⟩
    · subst hi
      simp only [a, eH, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul,
        mul_one, mem_Icc]
      exact ⟨by linarith, le_rfl⟩
    · simp only [a, eH, PiLp.smul_apply, PiLp.single_apply, hi, ↓reduceIte, smul_eq_mul,
        mul_zero, mem_Icc]
      exact ⟨by linarith, hM.le⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin dH)) ∈ NeuralNetwork.closedEuclidBox dH M := by
    rw [NeuralNetwork.mem_closedEuclidBox_iff]
    intro i
    simp only [PiLp.zero_apply, mem_Icc]
    exact ⟨by linarith, hM.le⟩
  have hhalf_mem : ((1 / 2 : ℝ) • a) ∈ NeuralNetwork.closedEuclidBox dH M := by
    rw [NeuralNetwork.mem_closedEuclidBox_iff]
    intro i
    by_cases hi : i = ⟨0, hdH⟩
    · subst hi
      simp only [a, eH, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul,
        mul_one, mem_Icc]
      constructor <;> linarith
    · simp only [a, eH, PiLp.smul_apply, PiLp.single_apply, hi, ↓reduceIte, smul_eq_mul,
        mul_zero, mem_Icc]
      exact ⟨by linarith, hM.le⟩
  have hf_hom : f ((1 / 2 : ℝ) • a) - (1 / 2 : ℝ) • f 0 - (1 / 2 : ℝ) • f a = 0 := by
    have h1 := biaslessDepth2Relu_smul_sub_zero dH dY k W₁ W₂ b₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) a
    change f ((1 / 2 : ℝ) • a) - f 0 = (1 / 2 : ℝ) • (f a - f 0) at h1
    rw [smul_sub] at h1
    have h2 : f ((1 / 2 : ℝ) • a) = (1 / 2 : ℝ) • f a + (1 / 2 : ℝ) • f 0 := by
      have : f 0 = (1 / 2 : ℝ) • f 0 + (1 / 2 : ℝ) • f 0 := by
        rw [← add_smul]; norm_num
      calc f ((1 / 2 : ℝ) • a) = (f ((1 / 2 : ℝ) • a) - f 0) + f 0 := by abel
        _ = ((1 / 2 : ℝ) • f a - (1 / 2 : ℝ) • f 0) + ((1 / 2 : ℝ) • f 0 + (1 / 2 : ℝ) • f 0) := by
          rw [h1]; nth_rw 2 [this]
        _ = (1 / 2 : ℝ) • f a + (1 / 2 : ℝ) • f 0 := by abel
    rw [h2]; abel
  have ha_norm : ‖a‖ = M := by
    simp [a, eH, norm_smul, Real.norm_of_nonneg hM.le]
  have hhalf_norm : ‖(1 / 2 : ℝ) • a‖ = M / 2 := by
    rw [norm_smul, ha_norm, Real.norm_of_nonneg (by norm_num)]; ring
  have hg_comb : g ((1 / 2 : ℝ) • a) - (1 / 2 : ℝ) • g 0 - (1 / 2 : ℝ) • g a =
      (-(M ^ 2 / 4)) • eY := by
    simp only [g, hhalf_norm, ha_norm, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      zero_smul, smul_zero, sub_zero, smul_smul, ← sub_smul]
    congr 1; ring
  have hg_comb_norm : ‖g ((1 / 2 : ℝ) • a) - (1 / 2 : ℝ) • g 0 - (1 / 2 : ℝ) • g a‖ =
    M ^ 2 / 4 := by
    rw [hg_comb, norm_smul, show ‖eY‖ = 1 by simp [eY], mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity)]
  have hrewrite : g ((1 / 2 : ℝ) • a) - (1 / 2 : ℝ) • g 0 - (1 / 2 : ℝ) • g a =
      (g ((1 / 2 : ℝ) • a) - f ((1 / 2 : ℝ) • a)) -
        (1 / 2 : ℝ) • (g 0 - f 0) - (1 / 2 : ℝ) • (g a - f a) := by
    calc g ((1 / 2 : ℝ) • a) - (1 / 2 : ℝ) • g 0 - (1 / 2 : ℝ) • g a
        = (g ((1 / 2 : ℝ) • a) - (1 / 2 : ℝ) • g 0 - (1 / 2 : ℝ) • g a) -
            (f ((1 / 2 : ℝ) • a) - (1 / 2 : ℝ) • f 0 - (1 / 2 : ℝ) • f a) := by
          rw [hf_hom, sub_zero]
      _ = (g ((1 / 2 : ℝ) • a) - f ((1 / 2 : ℝ) • a)) -
            (1 / 2 : ℝ) • (g 0 - f 0) - (1 / 2 : ℝ) • (g a - f a) := by
          simp only [smul_sub]; abel
  have htri : M ^ 2 / 4 ≤
      ‖g ((1 / 2 : ℝ) • a) - f ((1 / 2 : ℝ) • a)‖ +
        (1 / 2 : ℝ) * ‖g 0 - f 0‖ + (1 / 2 : ℝ) * ‖g a - f a‖ := by
    rw [← hg_comb_norm, hrewrite]
    calc ‖(g ((1 / 2 : ℝ) • a) - f ((1 / 2 : ℝ) • a)) -
            (1 / 2 : ℝ) • (g 0 - f 0) - (1 / 2 : ℝ) • (g a - f a)‖
        ≤ ‖(g ((1 / 2 : ℝ) • a) - f ((1 / 2 : ℝ) • a)) - (1 / 2 : ℝ) • (g 0 - f 0)‖ +
            ‖(1 / 2 : ℝ) • (g a - f a)‖ := norm_sub_le _ _
      _ ≤ (‖g ((1 / 2 : ℝ) • a) - f ((1 / 2 : ℝ) • a)‖ + ‖(1 / 2 : ℝ) • (g 0 - f 0)‖) +
            ‖(1 / 2 : ℝ) • (g a - f a)‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖g ((1 / 2 : ℝ) • a) - f ((1 / 2 : ℝ) • a)‖ +
            (1 / 2 : ℝ) * ‖g 0 - f 0‖ + (1 / 2 : ℝ) * ‖g a - f a‖ := by
          simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h1 := happrox _ hhalf_mem
  have h2 := happrox _ h0_mem
  have h3 := happrox _ ha_mem
  linarith

end Erratum6

end Papers.arxiv_2306_10685
