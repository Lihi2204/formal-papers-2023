module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Granet, "Wavelet representation of
   hardcore bosons", arXiv:2303.17494 (v2), https://arxiv.org/abs/2303.17494, DOI:
   https://doi.org/10.1088/1742-5468/ad082c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.UnitaryPropagator
public import PaperLib.Analysis.SymmetricFock.NumberOperator
public import PaperLib.LinearAlgebra.Determinant.Andreief
public import Papers.arxiv_2303_17494.Overlaps

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Form Factors of the Time Evolution Operator (Theorem 1 & Lemma 2)

Formalizes Sections 2.3 and 3.2 of Etienne Granet, *"Wavelet representation of hardcore bosons"*,
`arXiv:2303.17494v2`, under standard Lean axioms.

## Source correspondence

In `main.tex` (`arXiv:2303.17494v2`):
* §2.3 (`\label{protocol}`, L360–380) & §3.1 (`\label{timeout}`, L396):
  `expectation_wavelet_expansion`.
* §3.2, Theorem 1 (`\label{eith}`, Eqs. 470–490): `theorem_formFactor_evolution`; Lemma 2
  (`\label{andreief}`, L513–518) reused from `PaperLib.LinearAlgebra.Determinant.Andreief`.
* Trotter recurrence (`\label{rec}`, Eq. 502; `\label{diff}`, Eq. 529; Eqs. 543, 555):
  `trotterFormFactor_eq_det`, `freeGreen_unitary_tsum`, `tildeTrotterKernel_succ`.

## Formalization Notes

* `main.tex` L509 writes `\langle \bar{\alpha} |` instead of `\langle \bar{\gamma} |` in the
  intermediate resolution of identity; L521 & Eq. (529) reverse `\varphi(\lambda, \bar{\alpha})`
  arguments relative to Eq. (410).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set PaperLib
open scoped Real Topology ENNReal InnerProductSpace TensorProduct

namespace Papers.arxiv_2303_17494

/-! ### 1. Free Single-Particle Propagator and Unitarity of `freeGreen` -/

private lemma norm_exp_neg_I_mul (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma inner_equiv_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) (x y : E) : ⟪x, U y⟫_ℂ = ⟪U.symm x, y⟫_ℂ := by
  simpa [U.apply_symm_apply] using U.inner_map_map (U.symm x) y

private lemma inner_equiv_symm_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) (x y : E) : ⟪x, U.symm y⟫_ℂ = ⟪U x, y⟫_ℂ := by
  simpa [U.symm_apply_apply] using U.symm.inner_map_map (U x) y

private lemma tri_eps3 {E : Type*} [NormedAddCommGroup E] (a b c d : E) {ε : ℝ}
    (h1 : ‖a - b‖ < ε / 3) (h2 : ‖b - c‖ < ε / 3) (h3 : ‖c - d‖ < ε / 3) : ‖a - d‖ < ε := by
  rw [show a - d = (a - b) + (b - c) + (c - d) by abel]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt (by linarith)

private lemma lp_norm_sq_summable {ι : Type*} (ψ : lp (fun _ : ι ↦ ℂ) 2) :
    Summable fun i : ι ↦ ‖ψ i‖ ^ 2 := by
  have h := lp.memℓp ψ; rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at h
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h

private def lpPhaseEquiv {ι : Type*} (θ : ι → ℝ) :
    lp (fun _ : ι ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι ↦ ℂ) 2 where
  toFun c := ⟨fun i ↦ Complex.exp (-Complex.I * (θ i : ℂ)) * c i,
    c.2.mono' fun i ↦ by rw [norm_mul, norm_exp_neg_I_mul, one_mul]⟩
  invFun c := ⟨fun i ↦ Complex.exp (-Complex.I * ((-θ i : ℝ) : ℂ)) * c i,
    c.2.mono' fun i ↦ by rw [norm_mul, norm_exp_neg_I_mul, one_mul]⟩
  map_add' _ _ := by ext i; simp [mul_add]; rfl
  map_smul' _ _ := by ext i; simp [lp.coeFn_smul, smul_eq_mul]; ring
  left_inv c := by ext i; dsimp; rw [← mul_assoc, ← Complex.exp_add]; simp
  right_inv c := by ext i; dsimp; rw [← mul_assoc, ← Complex.exp_add]; simp
  norm_map' c := le_antisymm
    (lp.norm_mono (by norm_num) fun i ↦ by dsimp; rw [norm_mul, norm_exp_neg_I_mul, one_mul])
    (lp.norm_mono (by norm_num) fun i ↦ by dsimp; rw [norm_mul, norm_exp_neg_I_mul, one_mul])

private lemma continuous_lpPhaseEquiv_apply {ι : Type*} (ω : ι → ℝ)
    (c : lp (fun _ : ι ↦ ℂ) 2) : Continuous fun t : ℝ ↦ lpPhaseEquiv (fun i ↦ t * ω i) c := by
  classical
  rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) c)
    (ε / 3) (by positivity)
  let c₀ : lp (fun _ : ι ↦ ℂ) 2 := ∑ i ∈ s₀, lp.single 2 i (c i)
  have hdist : ‖c - c₀‖ < ε / 3 := by simpa [dist_eq_norm, norm_sub_rev, c₀] using hs₀ s₀ le_rfl
  have hsum (t : ℝ) : lpPhaseEquiv (fun i ↦ t * ω i) c₀ = ∑ i ∈ s₀, Complex.exp
      (-Complex.I * ((t * ω i : ℝ) : ℂ)) • (lp.single 2 i (c i) : lp (fun _ : ι ↦ ℂ) 2) :=
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ by
      ext k; change Complex.exp _ * lp.single (E := fun _ ↦ ℂ) 2 i (c i) k = _
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
      split_ifs <;> simp [*])
  have hcont₀ : Continuous fun t : ℝ ↦ lpPhaseEquiv (fun i ↦ t * ω i) c₀ := by
    simp_rw [hsum]; exact continuous_finsetSum s₀ fun i _ ↦ by fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont₀.continuousAt (x := t₀))
    (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩; rw [dist_eq_norm]
  exact tri_eps3 _ (lpPhaseEquiv (fun i ↦ t * ω i) c₀) (lpPhaseEquiv (fun i ↦ t₀ * ω i) c₀) _
    (by rw [← map_sub, LinearIsometryEquiv.norm_map]; exact hdist)
    (by simpa [dist_eq_norm] using hball ht)
    (by rw [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev]; exact hdist)

/-- Canonical unit basis vector `δ_w` in `WaveletSpace n = ℓ²(WaveletMode n, ℂ)`. -/
def waveletBasisVec {n : ℕ} (w : WaveletMode n) : WaveletSpace n := lp.single 2 w (1 : ℂ)
theorem waveletBasisVec_def {n : ℕ} (w : WaveletMode n) :
    waveletBasisVec w = lp.single 2 w (1 : ℂ) := by rfl
@[simp, grind =] theorem waveletBasisVec_apply {n : ℕ} (u w : WaveletMode n) :
    waveletBasisVec w u = if u = w then (1 : ℂ) else 0 := by
  rw [waveletBasisVec_def, lp.single_apply, Pi.single_apply]
@[simp] theorem norm_waveletBasisVec {n : ℕ} (w : WaveletMode n) : ‖waveletBasisVec w‖ = 1 := by
  rw [waveletBasisVec_def, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
@[simp] theorem inner_waveletBasisVec_left {n : ℕ} (u : WaveletMode n) (ψ : WaveletSpace n) :
    ⟪waveletBasisVec u, ψ⟫_ℂ = ψ u := by
  rw [waveletBasisVec_def, lp.inner_single_left, RCLike.inner_apply', map_one, one_mul]
@[simp] theorem inner_waveletBasisVec_right {n : ℕ} (u : WaveletMode n) (ψ : WaveletSpace n) :
    ⟪ψ, waveletBasisVec u⟫_ℂ = starRingEnd ℂ (ψ u) := by
  rw [← inner_conj_symm, inner_waveletBasisVec_left]

/-- Free single-particle evolution `e^{-i t H_0}` on `RingSpace`. -/
def freeRingPhaseEquiv (L t : ℝ) : RingSpace ≃ₗᵢ[ℂ] RingSpace :=
  lpPhaseEquiv fun m ↦ t * ringMomentum L m ^ 2
@[simp, grind =] theorem freeRingPhaseEquiv_apply (L t : ℝ) (c : RingSpace) (m : ℤ) :
    freeRingPhaseEquiv L t c m =
      Complex.exp (-Complex.I * (t : ℂ) * ((ringMomentum L m : ℂ) ^ 2)) * c m := by
  change Complex.exp _ * c m = _; congr 2; push_cast; ring
@[simp] theorem freeRingPhaseEquiv_zero (L : ℝ) :
    freeRingPhaseEquiv L 0 = LinearIsometryEquiv.refl ℂ RingSpace := by ext c m; simp
@[simp] theorem freeRingPhaseEquiv_symm (L t : ℝ) :
    (freeRingPhaseEquiv L t).symm = freeRingPhaseEquiv L (-t) := by
  ext c m; change Complex.exp _ * c m = _; rw [freeRingPhaseEquiv_apply]; congr 2; push_cast; ring
theorem freeRingPhaseEquiv_add (L s t : ℝ) (c : RingSpace) :
    freeRingPhaseEquiv L (s + t) c = freeRingPhaseEquiv L s (freeRingPhaseEquiv L t c) := by
  ext m; simp only [freeRingPhaseEquiv_apply, ← mul_assoc, ← Complex.exp_add]; congr 2
  push_cast; ring

/-- Free single-particle unitary evolution `G_t` on `WaveletSpace n`. -/
def freeWaveletOp (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (t : ℝ) :
    WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n :=
  (overlapIsometryEquiv hL hn).trans
    ((freeRingPhaseEquiv L t).trans (overlapIsometryEquiv hL hn).symm)
theorem freeWaveletOp_def (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (t : ℝ) :
    freeWaveletOp L hL hn t = (overlapIsometryEquiv hL hn).trans
      ((freeRingPhaseEquiv L t).trans (overlapIsometryEquiv hL hn).symm) := by rfl
@[simp] theorem freeWaveletOp_zero (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) :
    freeWaveletOp L hL hn 0 = LinearIsometryEquiv.refl ℂ (WaveletSpace n) := by
  ext ψ w; simp [freeWaveletOp_def]
@[simp] theorem freeWaveletOp_symm (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (t : ℝ) :
    (freeWaveletOp L hL hn t).symm = freeWaveletOp L hL hn (-t) := by
  ext ψ w; simp [freeWaveletOp_def]
theorem freeWaveletOp_add (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (s t : ℝ)
    (ψ : WaveletSpace n) : freeWaveletOp L hL hn (s + t) ψ =
      freeWaveletOp L hL hn s (freeWaveletOp L hL hn t ψ) := by
  simp [freeWaveletOp_def, freeRingPhaseEquiv_add]
@[simp, grind =] theorem freeWaveletOp_basis_apply (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    (t : ℝ) (u w : WaveletMode n) :
    freeWaveletOp L hL hn t (waveletBasisVec w) u = freeGreen L t u w := by
  rw [freeWaveletOp_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    overlapIsometryEquiv_symm_apply, freeGreen_def]
  refine tsum_congr fun m ↦ ?_
  rw [freeRingPhaseEquiv_apply, overlapIsometryEquiv_apply,
    tsum_eq_single w fun γ hγ ↦ by rw [waveletBasisVec_apply, ite_eq_right (fun h ↦ hγ h),
      mul_zero], waveletBasisVec_apply, ite_eq_left rfl, mul_one]; ring
theorem inner_basis_freeWaveletOp_basis (L : ℝ) {n : ℕ} (hL : 0 < L)
    (hn : 0 < n) (t : ℝ) (u w : WaveletMode n) :
    ⟪waveletBasisVec u, freeWaveletOp L hL hn t (waveletBasisVec w)⟫_ℂ = freeGreen L t u w := by
  rw [inner_waveletBasisVec_left, freeWaveletOp_basis_apply]
theorem freeGreen_conj_symm {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) (t : ℝ)
    (u w : WaveletMode n) : freeGreen L (-t) u w = starRingEnd ℂ (freeGreen L t w u) := by
  rw [← inner_basis_freeWaveletOp_basis L hL hn (-t) u w,
    ← inner_basis_freeWaveletOp_basis L hL hn t w u, inner_conj_symm, ← freeWaveletOp_symm,
    inner_equiv_symm_right]
theorem norm_freeGreen_le_one {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) (t : ℝ)
    (u w : WaveletMode n) : ‖freeGreen L t u w‖ ≤ 1 := by
  rw [← inner_basis_freeWaveletOp_basis L hL hn t u w]
  exact (norm_inner_le_norm _ _).trans_eq (by simp)
theorem summable_norm_freeGreen_sq_left {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) (t : ℝ)
    (w : WaveletMode n) : Summable fun u : WaveletMode n ↦ ‖freeGreen L t u w‖ ^ 2 :=
  (lp_norm_sq_summable (freeWaveletOp L hL hn t (waveletBasisVec w))).congr fun u ↦ by
    rw [freeWaveletOp_basis_apply]
theorem summable_norm_freeGreen_sq_right {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) (t : ℝ)
    (u : WaveletMode n) : Summable fun w : WaveletMode n ↦ ‖freeGreen L t u w‖ ^ 2 :=
  (summable_norm_freeGreen_sq_left hL hn (-t) u).congr fun w ↦ by
    rw [freeGreen_conj_symm hL hn t w u, Complex.norm_conj]
theorem freeGreen_group {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) (s t : ℝ)
    (u w : WaveletMode n) :
    (∑' γ : WaveletMode n, freeGreen L s u γ * freeGreen L t γ w) = freeGreen L (s + t) u w := by
  have hip : ⟪freeWaveletOp L hL hn (-s) (waveletBasisVec u),
      freeWaveletOp L hL hn t (waveletBasisVec w)⟫_ℂ = freeGreen L (s + t) u w := by
    rw [← freeWaveletOp_symm, ← inner_equiv_right, ← freeWaveletOp_add,
      inner_basis_freeWaveletOp_basis]
  rw [← hip, lp.inner_eq_tsum]; exact tsum_congr fun γ ↦ by
    rw [RCLike.inner_apply', freeWaveletOp_basis_apply, freeWaveletOp_basis_apply,
      ← freeGreen_conj_symm hL hn (-s) u γ, neg_neg]
/-- **Unitarity of `freeGreen` (`Eq. 543`)**: `∑' γ, G_t(u, γ) * G_{-t}(γ, w) = δ_{u, w}`. -/
theorem freeGreen_unitary_tsum {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) (t : ℝ)
    (u w : WaveletMode n) : (∑' γ : WaveletMode n, freeGreen L t u γ * freeGreen L (-t) γ w) =
      if u = w then 1 else 0 := by
  rw [freeGreen_group hL hn t (-t) u w, add_neg_cancel, freeGreen_zero hL hn u w]
theorem tsum_norm_freeGreen_sq_left {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) (t : ℝ)
    (w : WaveletMode n) : (∑' u : WaveletMode n, ‖freeGreen L t u w‖ ^ 2) = 1 := by
  have h := freeGreen_unitary_tsum hL hn (-t) w w; simp only [↓reduceIte, neg_neg] at h
  have hpt (u) : freeGreen L (-t) w u * freeGreen L t u w = ((‖freeGreen L t u w‖ ^ 2 : ℝ) : ℂ) :=
    by rw [freeGreen_conj_symm hL hn t w u, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre := congrArg Complex.re h
  rw [Complex.one_re, ← Complex.reCLM_apply, Complex.reCLM.map_tsum (by
    simp_rw [hpt]; exact Complex.summable_ofReal.mpr (summable_norm_freeGreen_sq_left hL hn t w))]
    at hre
  exact (tsum_congr fun u ↦ by rw [Complex.reCLM_apply, hpt, Complex.ofReal_re]).trans hre
theorem continuous_freeRingPhaseEquiv_apply (L : ℝ) (c : RingSpace) :
    Continuous fun t : ℝ ↦ freeRingPhaseEquiv L t c :=
  continuous_lpPhaseEquiv_apply (fun m ↦ ringMomentum L m ^ 2) c
theorem continuous_freeWaveletOp_apply (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    (ψ : WaveletSpace n) : Continuous fun t : ℝ ↦ freeWaveletOp L hL hn t ψ := by
  simp_rw [freeWaveletOp_def, LinearIsometryEquiv.trans_apply]
  exact (overlapIsometryEquiv hL hn).symm.continuous.comp
    (continuous_freeRingPhaseEquiv_apply L (overlapIsometryEquiv hL hn ψ))

/-! ### 2. Interaction-Picture Operator `U_t` and Strong Unitary Dyson Propagator `ψ̃_t` -/

/-- Interaction-picture box-potential generator `U_t = G_{-t} V(t) G_t` (`Eq. 487`). -/
def interactionOp (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (v : ℝ → Fin n → ℝ) (t : ℝ) :
    WaveletSpace n →L[ℂ] WaveletSpace n :=
  (freeWaveletOp L hL hn (-t)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((boxPotentialOp v t).comp
      (freeWaveletOp L hL hn t).toContinuousLinearEquiv.toContinuousLinearMap)
theorem interactionOp_def (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (v : ℝ → Fin n → ℝ)
    (t : ℝ) : interactionOp L hL hn v t =
      (freeWaveletOp L hL hn (-t)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((boxPotentialOp v t).comp
          (freeWaveletOp L hL hn t).toContinuousLinearEquiv.toContinuousLinearMap) := by rfl
@[simp] theorem interactionOp_apply (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    (v : ℝ → Fin n → ℝ) (t : ℝ) (ψ : WaveletSpace n) : interactionOp L hL hn v t ψ =
      freeWaveletOp L hL hn (-t) (boxPotentialOp v t (freeWaveletOp L hL hn t ψ)) := by rfl
theorem boxPotentialOp_adjoint {n : ℕ} (v : ℝ → Fin n → ℝ) (t : ℝ) :
    (boxPotentialOp v t).adjoint = boxPotentialOp v t := by
  refine ContinuousLinearMap.ext fun _ ↦ ext_inner_right ℂ fun _ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun _ ↦ by simp [boxPotentialOp_apply_apply]; ring
theorem interactionOp_adjoint (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (v : ℝ → Fin n → ℝ)
    (t : ℝ) : (interactionOp L hL hn v t).adjoint = interactionOp L hL hn v t := by
  refine ContinuousLinearMap.ext fun _ ↦ ext_inner_right ℂ fun _ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, interactionOp_apply, interactionOp_apply,
    ← freeWaveletOp_symm L hL hn t, LinearIsometryEquiv.inner_map_eq_flip,
    ← ContinuousLinearMap.adjoint_inner_right, boxPotentialOp_adjoint,
    ← LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
theorem norm_boxPotentialOp_le {n : ℕ} (v : ℝ → Fin n → ℝ) (t : ℝ) :
    ‖boxPotentialOp v t‖ ≤ ∑ b : Fin n, |v t b| := by
  have hS : 0 ≤ ∑ b : Fin n, |v t b| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hS fun ψ ↦ (lp.norm_mono (by norm_num)
    (x := boxPotentialOp v t ψ) (y := (∑ b : Fin n, |v t b|) • ψ) fun γ ↦ ?_).trans_eq
    (by rw [norm_smul, Real.norm_of_nonneg hS])
  simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, boxPotentialOp_apply_apply, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hS]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun b _ ↦ abs_nonneg (v t b))
    (Finset.mem_univ γ.box)) (norm_nonneg _)
theorem norm_interactionOp_le (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (v : ℝ → Fin n → ℝ)
    (t : ℝ) : ‖interactionOp L hL hn v t‖ ≤ ∑ b : Fin n, |v t b| :=
  ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun ψ ↦ by
    rw [interactionOp_apply, LinearIsometryEquiv.norm_map]
    exact ((boxPotentialOp v t).le_opNorm _).trans ((mul_le_mul_of_nonneg_right
      (norm_boxPotentialOp_le v t) (norm_nonneg _)).trans_eq
      (by rw [LinearIsometryEquiv.norm_map]))
theorem inner_basis_interactionOp_basis (L : ℝ) {n : ℕ} (hL : 0 < L)
    (hn : 0 < n) (v : ℝ → Fin n → ℝ) (t : ℝ) (u w : WaveletMode n) :
    ⟪waveletBasisVec u, interactionOp L hL hn v t (waveletBasisVec w)⟫_ℂ =
      interactionKernel L v t u w := by
  rw [interactionOp_apply, ← freeWaveletOp_symm L hL hn t, inner_equiv_right,
    LinearIsometryEquiv.symm_symm, lp.inner_eq_tsum, interactionKernel_def]
  exact tsum_congr fun γ ↦ by
    rw [RCLike.inner_apply', boxPotentialOp_apply_apply, freeWaveletOp_basis_apply,
      freeWaveletOp_basis_apply, freeGreen_conj_symm hL hn t u γ]; ring

private lemma continuous_clm_apply_of_strong {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {M : ℝ → H →L[ℂ] H} (hM : ∀ x : H, Continuous fun s ↦ M s x)
    (hbd : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |s| ≤ R → ‖M s‖ ≤ C)
    {y : ℝ → H} (hy : Continuous y) : Continuous fun s ↦ M s (y s) := by
  rw [continuous_iff_continuousAt]; intro s₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨C, _, hC⟩ := hbd (|s₀| + 1)
  have h1 : ∀ᶠ s in 𝓝 s₀, ‖y s - y s₀‖ * (C + 1) < ε / 2 :=
    ((by simpa using (((hy.tendsto s₀).sub_const (y s₀)).norm).mul_const (C + 1) :
      Tendsto (fun s ↦ ‖y s - y s₀‖ * (C + 1)) (𝓝 s₀) (𝓝 0)).eventually
      (gt_mem_nhds (half_pos hε)))
  have h2 : ∀ᶠ s in 𝓝 s₀, ‖M s (y s₀) - M s₀ (y s₀)‖ < ε / 2 :=
    (((hM (y s₀)).tendsto s₀).eventually (Metric.ball_mem_nhds _ (half_pos hε))).mono
      fun _ hs ↦ by simpa [dist_eq_norm] using hs
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun {s} hs ↦ ?_⟩
  have hsR : |s| ≤ |s₀| + 1 := ((abs_add_le (s - s₀) s₀).trans' (by simp)).trans
    (by linarith [show |s - s₀| < 1 by simpa [Real.dist_eq] using hs.trans_le (min_le_right _ _)])
  rcases hball (hs.trans_le (min_le_left _ _)) with ⟨_, _⟩
  rw [dist_eq_norm, show M s (y s) - M s₀ (y s₀) =
    M s (y s - y s₀) + (M s (y s₀) - M s₀ (y s₀)) by rw [map_sub]; abel]
  have hb : ‖M s (y s - y s₀)‖ ≤ (C + 1) * ‖y s - y s₀‖ := ((M s).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((hC s hsR).trans (by linarith)) (norm_nonneg _))
  exact (norm_add_le _ _).trans_lt (by linarith [mul_comm ‖y s - y s₀‖ (C + 1)])

theorem continuous_boxPotentialOp {n : ℕ} {v : ℝ → Fin n → ℝ} (hv : Continuous v) :
    Continuous (boxPotentialOp v) := by
  rw [show boxPotentialOp v = fun t ↦ ∑ b : Fin n, (v t b : ℂ) • boxProjOp b from
    funext (boxPotentialOp_def v)]
  exact continuous_finsetSum Finset.univ fun b _ ↦
    (Complex.continuous_ofReal.comp ((continuous_apply b).comp hv)).smul continuous_const
theorem continuous_interactionOp_apply (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (ψ : WaveletSpace n) :
    Continuous fun t : ℝ ↦ interactionOp L hL hn v t ψ := by
  rw [show (fun t ↦ interactionOp L hL hn v t ψ) = fun t ↦
      (freeWaveletOp L hL hn (-t)).toContinuousLinearEquiv.toContinuousLinearMap
        ((boxPotentialOp v t) (freeWaveletOp L hL hn t ψ)) from
    funext (interactionOp_apply L hL hn v · ψ)]
  exact continuous_clm_apply_of_strong
    (fun φ ↦ (continuous_freeWaveletOp_apply L hL hn φ).comp continuous_neg)
    (fun _ ↦ ⟨1, zero_le_one, fun _ _ ↦ LinearIsometry.norm_toContinuousLinearMap_le _⟩)
    ((continuous_boxPotentialOp hv).clm_apply (continuous_freeWaveletOp_apply L hL hn ψ))

section StrongPropagator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]

/-- Iterated strong Bochner integral `I_k(t, s₀) x` for strongly continuous `M`. -/
def strongDysonFun (M : ℝ → H →L[ℂ] H) (s₀ : ℝ) : ℕ → ℝ → H → H
  | 0, _, x => x
  | k + 1, t, x => ∫ s in s₀..t, M s (strongDysonFun M s₀ k s x)

variable [CompleteSpace H]

private lemma strongDysonFun_props {M : ℝ → H →L[ℂ] H} (hM : ∀ x : H, Continuous fun s ↦ M s x)
    (hbd : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |s| ≤ R → ‖M s‖ ≤ C) (s₀ : ℝ) :
    ∀ k : ℕ, (∀ x : H, Continuous fun t ↦ strongDysonFun M s₀ k t x) ∧
      (∀ t x y, strongDysonFun M s₀ k t (x + y) =
        strongDysonFun M s₀ k t x + strongDysonFun M s₀ k t y) ∧
      (∀ t (c : ℂ) x, strongDysonFun M s₀ k t (c • x) = c • strongDysonFun M s₀ k t x) ∧
      (∀ {R C : ℝ}, 0 ≤ C → |s₀| ≤ R → (∀ s, |s| ≤ R → ‖M s‖ ≤ C) → ∀ t, |t| ≤ R → ∀ x : H,
        ‖strongDysonFun M s₀ k t x‖ ≤ ((C * |t - s₀|) ^ k / (k.factorial : ℝ)) * ‖x‖)
  | 0 => ⟨fun _ ↦ continuous_const, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
      fun _ _ _ _ _ x ↦ by simp [strongDysonFun]⟩
  | k + 1 => by
      rcases strongDysonFun_props hM hbd s₀ k with ⟨hc, ha, hs, hn⟩
      have hci (x : H) : Continuous fun s ↦ M s (strongDysonFun M s₀ k s x) :=
        continuous_clm_apply_of_strong hM hbd (hc x)
      refine ⟨fun x ↦ continuous_iff_continuousAt.mpr fun t ↦
          ((hci x).integral_hasStrictDerivAt s₀ t).hasDerivAt.continuousAt,
        fun t x y ↦ by simp only [strongDysonFun, show (fun s ↦
          M s (strongDysonFun M s₀ k s (x + y))) = fun s ↦ M s (strongDysonFun M s₀ k s x) +
          M s (strongDysonFun M s₀ k s y) from funext fun s ↦ by rw [ha, map_add],
          intervalIntegral.integral_add ((hci x).intervalIntegrable _ _)
            ((hci y).intervalIntegrable _ _)],
        fun t c x ↦ by simp only [strongDysonFun, show (fun s ↦
          M s (strongDysonFun M s₀ k s (c • x))) = fun s ↦ c • M s (strongDysonFun M s₀ k s x)
          from funext fun s ↦ by rw [hs, map_smul], intervalIntegral.integral_smul],
        fun {R C} hC0 hs₀ hC t ht x ↦ ?_⟩
      have hu : ∀ s ∈ Set.uIcc s₀ t, |s| ≤ R := fun s hs ↦ by
        rw [abs_le] at hs₀ ht ⊢; rcases Set.mem_uIcc.mp hs with ⟨_, _⟩ | ⟨_, _⟩ <;>
          constructor <;> linarith
      refine (intervalIntegral.norm_integral_le_abs_of_norm_le
        (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ by
          have hsR := hu s (Set.uIoc_subset_uIcc hs)
          exact ((M s).le_opNorm _).trans ((mul_le_mul (hC s hsR)
            (hn hC0 hs₀ hC s hsR x) (norm_nonneg _) hC0).trans_eq
            (by rw [mul_pow, pow_succ']; ring)))
        ((by fun_prop : Continuous fun s : ℝ ↦ (C ^ (k + 1) * ‖x‖ / (k.factorial : ℝ)) *
          |s - s₀| ^ k).intervalIntegrable s₀ t)).trans_eq ?_
      rw [intervalIntegral.integral_const_mul, abs_mul, intervalIntegral.abs_intervalIntegral_eq,
        integral_pow_abs_sub_uIoc, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
        Nat.factorial_succ, mul_pow]
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      push_cast; field_simp [show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity, hkf]

/-- `k`-th strong Dyson iterated operator `strongDysonTerm M s₀ k t : H →L[ℂ] H`. -/
def strongDysonTerm (M : ℝ → H →L[ℂ] H) (hM : ∀ x : H, Continuous fun s ↦ M s x)
    (hbd : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |s| ≤ R → ‖M s‖ ≤ C) (s₀ : ℝ) (k : ℕ) (t : ℝ) :
    H →L[ℂ] H :=
  let h := strongDysonFun_props hM hbd s₀ k
  LinearMap.mkContinuous
    { toFun := strongDysonFun M s₀ k t, map_add' := h.2.1 t, map_smul' := h.2.2.1 t }
    (((hbd (max |s₀| |t|)).choose * |t - s₀|) ^ k / (k.factorial : ℝ)) fun x ↦
    h.2.2.2 (hbd (max |s₀| |t|)).choose_spec.1 (le_max_left _ _)
      (hbd (max |s₀| |t|)).choose_spec.2 t (le_max_right _ _) x
@[simp] theorem strongDysonTerm_apply (M : ℝ → H →L[ℂ] H)
    (hM : ∀ x : H, Continuous fun s ↦ M s x)
    (hbd : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |s| ≤ R → ‖M s‖ ≤ C) (s₀ : ℝ) (k : ℕ) (t : ℝ)
    (x : H) : strongDysonTerm M hM hbd s₀ k t x = strongDysonFun M s₀ k t x := by rfl
theorem norm_strongDysonTerm_le {M : ℝ → H →L[ℂ] H} (hM : ∀ x : H, Continuous fun s ↦ M s x)
    (hbd : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |s| ≤ R → ‖M s‖ ≤ C) {s₀ R C : ℝ} (hC0 : 0 ≤ C)
    (hs₀ : |s₀| ≤ R) (hC : ∀ s, |s| ≤ R → ‖M s‖ ≤ C) (k : ℕ) {t : ℝ} (ht : |t| ≤ R) :
    ‖strongDysonTerm M hM hbd s₀ k t‖ ≤ (C * |t - s₀|) ^ k / (k.factorial : ℝ) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
    (strongDysonFun_props hM hbd s₀ k).2.2.2 hC0 hs₀ hC t ht x
theorem summable_strongDysonTerm {M : ℝ → H →L[ℂ] H} (hM : ∀ x : H, Continuous fun s ↦ M s x)
    (hbd : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |s| ≤ R → ‖M s‖ ≤ C) (s₀ t : ℝ) :
    Summable fun k : ℕ ↦ strongDysonTerm M hM hbd s₀ k t := by
  obtain ⟨C, hC0, hC⟩ := hbd (max |s₀| |t|)
  exact .of_norm_bounded (Real.summable_pow_div_factorial (C * |t - s₀|)) fun k ↦
    norm_strongDysonTerm_le hM hbd hC0 (le_max_left _ _) hC k (le_max_right _ _)
private lemma summable_strongDysonFun {M : ℝ → H →L[ℂ] H} (hM : ∀ x : H, Continuous fun s ↦ M s x)
    (hbd : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |s| ≤ R → ‖M s‖ ≤ C) (s₀ t : ℝ) (x : H) :
    Summable fun k : ℕ ↦ strongDysonFun M s₀ k t x :=
  ((summable_strongDysonTerm hM hbd s₀ t).mapL (ContinuousLinearMap.apply ℂ H x)).congr
    fun _ ↦ rfl

/-- Strong two-parameter Dyson propagator `U(t, s₀) = ∑' k, I_k(t, s₀)`. -/
def strongPropagator (M : ℝ → H →L[ℂ] H) (hM : ∀ x : H, Continuous fun s ↦ M s x)
    (hbd : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |s| ≤ R → ‖M s‖ ≤ C) (t s₀ : ℝ) : H →L[ℂ] H :=
  ∑' k : ℕ, strongDysonTerm M hM hbd s₀ k t
theorem strongPropagator_apply {M : ℝ → H →L[ℂ] H} (hM : ∀ x : H, Continuous fun s ↦ M s x)
    (hbd : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |s| ≤ R → ‖M s‖ ≤ C) (t s₀ : ℝ) (x : H) :
    strongPropagator M hM hbd t s₀ x = ∑' k : ℕ, strongDysonFun M s₀ k t x := by
  simpa [strongPropagator] using
    (ContinuousLinearMap.apply ℂ H x).map_tsum (summable_strongDysonTerm hM hbd s₀ t)
@[simp] theorem strongPropagator_self {M : ℝ → H →L[ℂ] H} (hM : ∀ x : H, Continuous fun s ↦ M s x)
    (hbd : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |s| ≤ R → ‖M s‖ ≤ C) (s₀ : ℝ) :
    strongPropagator M hM hbd s₀ s₀ = ContinuousLinearMap.id ℂ H := by
  ext x; rw [strongPropagator_apply, ContinuousLinearMap.id_apply]
  exact HasSum.tsum_eq (hasSum_single 0 fun k hk ↦ by
    rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨m, rfl⟩; simp [strongDysonFun])
theorem hasDerivAt_strongPropagator_apply {M : ℝ → H →L[ℂ] H}
    (hM : ∀ x : H, Continuous fun s ↦ M s x)
    (hbd : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |s| ≤ R → ‖M s‖ ≤ C) (s₀ : ℝ) (x : H) (t : ℝ) :
    HasDerivAt (fun τ ↦ strongPropagator M hM hbd τ s₀ x)
      (M t (strongPropagator M hM hbd t s₀ x)) t := by
  have hfun : (fun τ ↦ strongPropagator M hM hbd τ s₀ x) =
      fun τ ↦ x + ∑' k : ℕ, strongDysonFun M s₀ (k + 1) τ x := funext fun τ ↦
    (strongPropagator_apply hM hbd τ s₀ x).trans
      (summable_strongDysonFun hM hbd s₀ τ x).tsum_eq_zero_add
  set R := max |s₀| |t| + 1; obtain ⟨C, hC0, hC⟩ := hbd R
  have htR : t ∈ Metric.ball (0 : ℝ) R := by
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, R]
    linarith [le_max_right |s₀| |t|]
  have hds := hasDerivAt_tsum_of_isPreconnected
    ((Real.summable_pow_div_factorial (C * (2 * R))).mul_left (C * ‖x‖))
    Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
    (fun k τ _ ↦ ((continuous_clm_apply_of_strong hM hbd
      ((strongDysonFun_props hM hbd s₀ k).1 x)).integral_hasStrictDerivAt s₀ τ).hasDerivAt)
    (fun k τ hτ ↦ by
      have hτR : |τ| ≤ R := by simpa [Real.dist_eq] using (Metric.mem_ball.mp hτ).le
      have hdiff : |τ - s₀| ≤ 2 * R := (abs_sub τ s₀).trans (by linarith [le_max_left |s₀| |t|])
      refine ((M τ).le_opNorm _).trans ((mul_le_mul (hC τ hτR)
        ((strongDysonFun_props hM hbd s₀ k).2.2.2 hC0 (le_trans (le_max_left _ _) (by linarith))
          hC τ hτR x) (norm_nonneg _) hC0).trans ?_)
      have : (C * |τ - s₀|) ^ k / (k.factorial : ℝ) * ‖x‖ ≤
          (C * (2 * R)) ^ k / (k.factorial : ℝ) * ‖x‖ := by gcongr
      nlinarith)
    htR ((summable_nat_add_iff 1).mpr (summable_strongDysonFun hM hbd s₀ t x)) htR
  rw [hfun, strongPropagator_apply, (M t).map_tsum (summable_strongDysonFun hM hbd s₀ t x)]
  exact hds.const_add x

private lemma eq_const_norm_sq_of_skew {M : ℝ → H →L[ℂ] H}
    (hskew : ∀ t : ℝ, (M t).adjoint = -(M t)) {w : ℝ → H}
    (hw : ∀ t : ℝ, HasDerivAt w (M t (w t)) t) (t s : ℝ) : ‖w t‖ ^ 2 = ‖w s‖ ^ 2 :=
  have hd (τ : ℝ) : HasDerivAt (fun u ↦ ‖w u‖ ^ 2) 0 τ := by
    have h0 : ⟪w τ, M τ (w τ)⟫_ℂ + ⟪M τ (w τ), w τ⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hskew τ, neg_apply, inner_neg_right,
        add_neg_cancel]
    simpa [Function.comp_def, inner_self_eq_norm_sq (𝕜 := ℂ), ← Complex.ofReal_pow,
      Complex.ofReal_re, h0] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ
        ((hw τ).inner ℂ (hw τ))
  is_const_of_deriv_eq_zero (fun τ ↦ (hd τ).differentiableAt) (fun τ ↦ (hd τ).deriv) t s

theorem eq_strongPropagator_of_hasDerivAt {M : ℝ → H →L[ℂ] H}
    (hM : ∀ x : H, Continuous fun s ↦ M s x)
    (hbd : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |s| ≤ R → ‖M s‖ ≤ C)
    (hskew : ∀ t : ℝ, (M t).adjoint = -(M t)) {w : ℝ → H}
    (hw : ∀ t : ℝ, HasDerivAt w (M t (w t)) t) (s₀ t : ℝ) :
    w t = strongPropagator M hM hbd t s₀ (w s₀) := by
  simpa [sub_eq_zero] using eq_const_norm_sq_of_skew hskew (fun τ ↦
    ((hw τ).sub (hasDerivAt_strongPropagator_apply hM hbd s₀ (w s₀) τ)).congr_deriv
      (by dsimp; rw [map_sub])) t s₀
theorem strongPropagator_comp {M : ℝ → H →L[ℂ] H} (hM : ∀ x : H, Continuous fun s ↦ M s x)
    (hbd : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |s| ≤ R → ‖M s‖ ≤ C)
    (hskew : ∀ t : ℝ, (M t).adjoint = -(M t)) (t s₁ s₀ : ℝ) (x : H) :
    strongPropagator M hM hbd t s₁ (strongPropagator M hM hbd s₁ s₀ x) =
      strongPropagator M hM hbd t s₀ x :=
  (eq_strongPropagator_of_hasDerivAt hM hbd hskew
    (fun τ ↦ hasDerivAt_strongPropagator_apply hM hbd s₀ x τ) s₁ t).symm

/-- Unitary `LinearIsometryEquiv` for `strongPropagator M t s₀` with skew-adjoint `M`. -/
def strongPropagatorEquiv (M : ℝ → H →L[ℂ] H) (hM : ∀ x : H, Continuous fun s ↦ M s x)
    (hbd : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |s| ≤ R → ‖M s‖ ≤ C)
    (hskew : ∀ t : ℝ, (M t).adjoint = -(M t)) (t s₀ : ℝ) : H ≃ₗᵢ[ℂ] H where
  toLinearEquiv :=
    { toFun := strongPropagator M hM hbd t s₀, invFun := strongPropagator M hM hbd s₀ t
      map_add' := map_add _, map_smul' := map_smul _
      left_inv := fun x ↦ by simp [strongPropagator_comp hM hbd hskew]
      right_inv := fun x ↦ by simp [strongPropagator_comp hM hbd hskew] }
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simpa using eq_const_norm_sq_of_skew hskew
      (fun τ ↦ hasDerivAt_strongPropagator_apply hM hbd s₀ x τ) t s₀
@[simp] theorem strongPropagatorEquiv_apply {M : ℝ → H →L[ℂ] H}
    (hM : ∀ x : H, Continuous fun s ↦ M s x)
    (hbd : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |s| ≤ R → ‖M s‖ ≤ C)
    (hskew : ∀ t : ℝ, (M t).adjoint = -(M t)) (t s₀ : ℝ) (x : H) :
    strongPropagatorEquiv M hM hbd hskew t s₀ x = strongPropagator M hM hbd t s₀ x := by rfl
@[simp] theorem strongPropagatorEquiv_symm {M : ℝ → H →L[ℂ] H}
    (hM : ∀ x : H, Continuous fun s ↦ M s x)
    (hbd : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |s| ≤ R → ‖M s‖ ≤ C)
    (hskew : ∀ t : ℝ, (M t).adjoint = -(M t)) (t s₀ : ℝ) :
    (strongPropagatorEquiv M hM hbd hskew t s₀).symm =
      strongPropagatorEquiv M hM hbd hskew s₀ t := by rfl

/-- Bridge to `TauCeti.dysonSeriesLeft`: when `M` is norm-continuous and skew-adjoint,
`strongPropagator M t 0` equals `TauCeti.dysonSeriesLeft`. -/
theorem strongPropagator_eq_dysonSeriesLeft [IsScalarTower ℝ ℂ H] {M : ℝ → H →L[ℂ] H}
    (hM_norm : Continuous M) (hskew : ∀ t : ℝ, (M t).adjoint = -(M t)) (t : ℝ) :
    (strongPropagator M (fun x ↦ hM_norm.clm_apply continuous_const) (fun R ↦ by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hM_norm.continuousOn (s := Icc (-R) R))
      exact ⟨max C 0, le_max_right _ _, fun s hs ↦ (hC s (abs_le.mp hs)).trans (le_max_left _ _)⟩)
      t 0).restrictScalars ℝ = TauCeti.dysonSeriesLeft (fun s ↦ (M s).restrictScalars ℝ) t := by
  have hcontR : Continuous (fun s : ℝ ↦ (M s).restrictScalars ℝ) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ H H ℝ ℝ).continuous.comp hM_norm
  ext x; symm
  have heq := eq_strongPropagator_of_hasDerivAt (fun x ↦ hM_norm.clm_apply continuous_const)
    (fun R ↦ by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hM_norm.continuousOn (s := Icc (-R) R))
      exact ⟨max C 0, le_max_right _ _, fun s hs ↦ (hC s (abs_le.mp hs)).trans (le_max_left _ _)⟩)
    hskew (fun τ ↦ TauCeti.hasDerivAt_dysonSeriesLeft_apply hcontR x τ) 0 t
  rw [TauCeti.dysonSeriesLeft_zero, one_apply_eq_self] at heq; exact heq

end StrongPropagator

private lemma negI_interactionOp_strongCont (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (ψ : WaveletSpace n) :
    Continuous fun t : ℝ ↦ ((-Complex.I) • interactionOp L hL hn v t) ψ :=
  (continuous_interactionOp_apply L hL hn hv ψ).const_smul (-Complex.I)
private lemma negI_interactionOp_localBound (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |s| ≤ R → ‖(-Complex.I) • interactionOp L hL hn v s‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_finsetSum Finset.univ fun b _ ↦ ((continuous_apply b).comp hv).abs).continuousOn
      (s := Icc (-R) R))
  refine ⟨max C 0, le_max_right _ _, fun s hs ↦ ?_⟩
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hb : ∑ b : Fin n, |v s b| ≤ C := by
    simpa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] using
      hC s (abs_le.mp hs)
  exact (norm_interactionOp_le L hL hn v s).trans (hb.trans (le_max_left C 0))
private lemma negI_interactionOp_skew (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    (v : ℝ → Fin n → ℝ) (t : ℝ) : ((-Complex.I) • interactionOp L hL hn v t).adjoint =
      -((-Complex.I) • interactionOp L hL hn v t) := by
  rw [ContinuousLinearMap.adjoint.map_smulₛₗ, map_neg, Complex.conj_I, interactionOp_adjoint,
    neg_neg]; exact eq_neg_of_add_eq_zero_left (by rw [← add_smul, add_neg_cancel, zero_smul])

/-- Single-particle interaction-picture unitary propagator `ψ̃_t` (`Eq. 483`, `Eq. 489`). -/
def tildePsiOp (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) {v : ℝ → Fin n → ℝ}
    (hv : Continuous v) (t : ℝ) : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n :=
  strongPropagatorEquiv (fun s ↦ (-Complex.I) • interactionOp L hL hn v s)
    (negI_interactionOp_strongCont L hL hn hv) (negI_interactionOp_localBound L hL hn hv)
    (negI_interactionOp_skew L hL hn v) t 0
/-- Matrix element `ψ̃_t(u, w)` (`Eq. 483`) of the interaction-picture propagator. -/
def tildePsi (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) {v : ℝ → Fin n → ℝ}
    (hv : Continuous v) (t : ℝ) (u w : WaveletMode n) : ℂ :=
  ⟪waveletBasisVec u, tildePsiOp L hL hn hv t (waveletBasisVec w)⟫_ℂ
theorem tildePsi_def (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) {v : ℝ → Fin n → ℝ}
    (hv : Continuous v) (t : ℝ) (u w : WaveletMode n) : tildePsi L hL hn hv t u w =
      ⟪waveletBasisVec u, tildePsiOp L hL hn hv t (waveletBasisVec w)⟫_ℂ := by rfl
@[simp, grind =] theorem tildePsi_zero (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (u w : WaveletMode n) :
    tildePsi L hL hn hv 0 u w = if u = w then 1 else 0 := by
  simp [tildePsi_def, tildePsiOp, eq_comm]
theorem hasDerivAt_tildePsiOp_apply (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (ψ : WaveletSpace n) (t : ℝ) :
    HasDerivAt (fun τ ↦ tildePsiOp L hL hn hv τ ψ)
      ((-Complex.I) • interactionOp L hL hn v t (tildePsiOp L hL hn hv t ψ)) t :=
  hasDerivAt_strongPropagator_apply (negI_interactionOp_strongCont L hL hn hv)
    (negI_interactionOp_localBound L hL hn hv) 0 ψ t
/-- **Interaction-picture ODE (`Eq. 483`)**:
`∂_t ψ̃_t(u, w) = -i ∑'_ν U_t(u, ν) ψ̃_t(ν, w)`. -/
theorem hasDerivAt_tildePsi (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) {v : ℝ → Fin n → ℝ}
    (hv : Continuous v) (u w : WaveletMode n) (t : ℝ) :
    HasDerivAt (fun τ ↦ tildePsi L hL hn hv τ u w)
      (-Complex.I * ∑' ν : WaveletMode n,
        interactionKernel L v t u ν * tildePsi L hL hn hv t ν w) t := by
  have hd := ((innerSL ℂ (waveletBasisVec u)).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_tildePsiOp_apply L hL hn hv (waveletBasisVec w) t))
  simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    innerSL_apply_apply] at hd
  refine hd.congr_deriv ?_; rw [inner_smul_right]; congr 1
  rw [← ContinuousLinearMap.adjoint_inner_left, interactionOp_adjoint, lp.inner_eq_tsum]
  exact tsum_congr fun ν ↦ by
    rw [RCLike.inner_apply', ← inner_waveletBasisVec_left ν (tildePsiOp L hL hn hv t _),
      ← tildePsi_def, ← inner_waveletBasisVec_left ν (interactionOp L hL hn v t _),
      inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, interactionOp_adjoint,
      inner_basis_interactionOp_basis]

/-! ### 3. Dressed Single-Particle Propagator `ψ_t` and Trotter Convergence -/

/-- Dressed single-particle unitary propagator `ψ_t = G_t ∘ ψ̃_t` (`Eq. 475`). -/
def dressedPsiOp (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) {v : ℝ → Fin n → ℝ}
    (hv : Continuous v) (t : ℝ) : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n :=
  (tildePsiOp L hL hn hv t).trans (freeWaveletOp L hL hn t)
theorem dressedPsiOp_def (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) {v : ℝ → Fin n → ℝ}
    (hv : Continuous v) (t : ℝ) : dressedPsiOp L hL hn hv t =
      (tildePsiOp L hL hn hv t).trans (freeWaveletOp L hL hn t) := by rfl
@[simp] theorem dressedPsiOp_zero (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) {v : ℝ → Fin n → ℝ}
    (hv : Continuous v) :
    dressedPsiOp L hL hn hv 0 = LinearIsometryEquiv.refl ℂ (WaveletSpace n) := by
  ext ψ w; simp [dressedPsiOp_def, tildePsiOp]
theorem dressedPsiOp_symm_of_const (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (hconst : ∀ s : ℝ, v s = v 0) (t : ℝ) :
    (dressedPsiOp L hL hn hv t).symm = dressedPsiOp L hL hn hv (-t) := by
  have hinv (φ : WaveletSpace n) :
      dressedPsiOp L hL hn hv (-t) (dressedPsiOp L hL hn hv t φ) = φ := by
    let y : ℝ → WaveletSpace n :=
      fun τ ↦ freeWaveletOp L hL hn t (tildePsiOp L hL hn hv (τ + t) φ)
    have hyd (τ : ℝ) : HasDerivAt y ((-Complex.I) • interactionOp L hL hn v τ (y τ)) τ := by
      have hd0 := ((hasDerivAt_tildePsiOp_apply L hL hn hv φ (τ + t)).scomp τ
        ((hasDerivAt_id' τ).add_const t)).congr_deriv (one_smul _ _)
      let gL := (freeWaveletOp L hL hn t).toContinuousLinearEquiv.toContinuousLinearMap
      refine ((gL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ hd0).congr_deriv ?_
      change freeWaveletOp L hL hn t ((-Complex.I) • interactionOp L hL hn v (τ + t)
        (tildePsiOp L hL hn hv (τ + t) φ)) = _
      rw [LinearIsometryEquiv.map_smul, interactionOp_apply, interactionOp_apply,
        ← freeWaveletOp_add, show t + -(τ + t) = -τ by ring, show boxPotentialOp v (τ + t) =
          boxPotentialOp v τ by rw [boxPotentialOp_def, boxPotentialOp_def, hconst, hconst τ]]
      congr 3; dsimp [y]; rw [← freeWaveletOp_add, add_comm τ t]
    have hyeq := eq_strongPropagator_of_hasDerivAt (negI_interactionOp_strongCont L hL hn hv)
      (negI_interactionOp_localBound L hL hn hv) (negI_interactionOp_skew L hL hn v) hyd 0 (-t)
    rw [show y 0 = dressedPsiOp L hL hn hv t φ from by dsimp [y]; rw [zero_add]; rfl,
      show y (-t) = freeWaveletOp L hL hn t φ from by
        dsimp [y]; rw [neg_add_cancel]; change freeWaveletOp L hL hn t (tildePsiOp L hL hn hv 0 φ)
          = _; simp [tildePsiOp]] at hyeq
    rw [dressedPsiOp_def, LinearIsometryEquiv.trans_apply]
    change freeWaveletOp L hL hn (-t) (tildePsiOp L hL hn hv (-t) _) = _
    rw [tildePsiOp, strongPropagatorEquiv_apply, ← hyeq, ← freeWaveletOp_symm,
      LinearIsometryEquiv.symm_apply_apply]
  exact LinearIsometryEquiv.ext fun ψ ↦ by
    simpa [LinearIsometryEquiv.apply_symm_apply] using
      (hinv ((dressedPsiOp L hL hn hv t).symm ψ)).symm

/-- Matrix element `ψ_t(u, w) = ⟨δ_u, dressedPsiOp ... t δ_w⟩` (`Eq. 470`, `Eq. 475`). -/
def dressedPsi (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) {v : ℝ → Fin n → ℝ}
    (hv : Continuous v) (t : ℝ) (u w : WaveletMode n) : ℂ :=
  ⟪waveletBasisVec u, dressedPsiOp L hL hn hv t (waveletBasisVec w)⟫_ℂ
theorem dressedPsi_def (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) {v : ℝ → Fin n → ℝ}
    (hv : Continuous v) (t : ℝ) (u w : WaveletMode n) : dressedPsi L hL hn hv t u w =
      ⟪waveletBasisVec u, dressedPsiOp L hL hn hv t (waveletBasisVec w)⟫_ℂ := by rfl
@[simp, grind =] theorem dressedPsi_zero (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (u w : WaveletMode n) :
    dressedPsi L hL hn hv 0 u w = if u = w then 1 else 0 := by simp [dressedPsi_def, eq_comm]
/-- **Dressed kernel expansion (`Eq. 475`)**: `ψ_t(u, w) = ∑' γ, G_t(u, γ) ψ̃_t(γ, w)`. -/
theorem dressedPsi_eq_tsum (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) {v : ℝ → Fin n → ℝ}
    (hv : Continuous v) (t : ℝ) (u w : WaveletMode n) : dressedPsi L hL hn hv t u w =
      ∑' γ : WaveletMode n, freeGreen L t u γ * tildePsi L hL hn hv t γ w := by
  rw [dressedPsi_def, dressedPsiOp_def, LinearIsometryEquiv.trans_apply, inner_equiv_right,
    freeWaveletOp_symm, lp.inner_eq_tsum]; refine tsum_congr fun γ ↦ ?_
  rw [RCLike.inner_apply', freeWaveletOp_basis_apply, ← freeGreen_conj_symm hL hn (-t) u γ,
    neg_neg, ← inner_waveletBasisVec_left γ (tildePsiOp L hL hn hv t _), ← tildePsi_def]
theorem summable_norm_dressedPsi_sq_left (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ) (w : WaveletMode n) :
    Summable fun u : WaveletMode n ↦ ‖dressedPsi L hL hn hv t u w‖ ^ 2 :=
  (lp_norm_sq_summable (dressedPsiOp L hL hn hv t (waveletBasisVec w))).congr fun u ↦ by
    rw [dressedPsi_def, inner_waveletBasisVec_left]
theorem summable_norm_dressedPsi_sq_right (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ) (u : WaveletMode n) :
    Summable fun w : WaveletMode n ↦ ‖dressedPsi L hL hn hv t u w‖ ^ 2 :=
  (lp_norm_sq_summable ((dressedPsiOp L hL hn hv t).symm (waveletBasisVec u))).congr fun w ↦ by
    rw [← inner_waveletBasisVec_left w ((dressedPsiOp L hL hn hv t).symm _),
      inner_equiv_symm_right, ← inner_conj_symm, Complex.norm_conj, dressedPsi_def]
/-- **Column unitarity of `dressedPsi` (`Eq. 674`)**. -/
theorem dressedPsi_unitary_left (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ) (u w : WaveletMode n) :
    (∑' γ : WaveletMode n,
      starRingEnd ℂ (dressedPsi L hL hn hv t γ u) * dressedPsi L hL hn hv t γ w) =
      if u = w then 1 else 0 := by
  have hip : ⟪dressedPsiOp L hL hn hv t (waveletBasisVec u),
      dressedPsiOp L hL hn hv t (waveletBasisVec w)⟫_ℂ = if u = w then 1 else 0 := by
    rw [LinearIsometryEquiv.inner_map_map, inner_waveletBasisVec_left, waveletBasisVec_apply,
      eq_comm]
  rw [← hip, lp.inner_eq_tsum]; exact tsum_congr fun γ ↦ by
    simp only [RCLike.inner_apply', ← inner_waveletBasisVec_left γ (dressedPsiOp L hL hn hv t _),
      ← dressedPsi_def]
/-- **Row unitarity of `dressedPsi` (`Eq. 674`)**. -/
theorem dressedPsi_unitary_right (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ) (u w : WaveletMode n) :
    (∑' γ : WaveletMode n,
      dressedPsi L hL hn hv t u γ * starRingEnd ℂ (dressedPsi L hL hn hv t w γ)) =
      if u = w then 1 else 0 := by
  have hip : ⟪(dressedPsiOp L hL hn hv t).symm (waveletBasisVec u),
      (dressedPsiOp L hL hn hv t).symm (waveletBasisVec w)⟫_ℂ = if u = w then 1 else 0 := by
    rw [LinearIsometryEquiv.inner_map_map, inner_waveletBasisVec_left, waveletBasisVec_apply,
      eq_comm]
  rw [← hip, lp.inner_eq_tsum]; refine tsum_congr fun γ ↦ ?_
  have hconj (z : WaveletMode n) : (dressedPsiOp L hL hn hv t).symm (waveletBasisVec z) γ =
      starRingEnd ℂ (dressedPsi L hL hn hv t z γ) := by
    rw [← inner_waveletBasisVec_left γ _, inner_equiv_symm_right, ← inner_conj_symm,
      dressedPsi_def]
  rw [RCLike.inner_apply', hconj u, hconj w, starRingEnd_self_apply]

/-- Diagonal potential phase unitary `e^{-i δt V(s)}` on `WaveletSpace n`. -/
def boxPhaseOp {n : ℕ} (v : ℝ → Fin n → ℝ) (dt s : ℝ) :
    WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n := lpPhaseEquiv fun w ↦ dt * v s w.box
@[simp, grind =] theorem boxPhaseOp_apply {n : ℕ} (v : ℝ → Fin n → ℝ) (dt s : ℝ)
    (ψ : WaveletSpace n) (w : WaveletMode n) : boxPhaseOp v dt s ψ w =
      Complex.exp (-Complex.I * ((dt * v s w.box : ℝ) : ℂ)) * ψ w := by rfl
theorem boxPhaseOp_eq_exp {n : ℕ} (v : ℝ → Fin n → ℝ) (dt s : ℝ) :
    (boxPhaseOp v dt s).toContinuousLinearEquiv.toContinuousLinearMap =
      NormedSpace.exp ((-Complex.I * (dt : ℂ)) • boxPotentialOp v s) := by
  let A : WaveletSpace n →L[ℂ] WaveletSpace n := (-Complex.I * (dt : ℂ)) • boxPotentialOp v s
  have hpow (k : ℕ) (ψ : WaveletSpace n) (w : WaveletMode n) :
      ((A ^ k) ψ) w = (-Complex.I * ((dt * v s w.box : ℝ) : ℂ)) ^ k * ψ w := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']; change (A ((A ^ k) ψ)) w = _; dsimp [A]
      rw [smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, boxPotentialOp_apply_apply, ih,
        pow_succ']; push_cast; ring
  have hsum : Summable fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • A ^ k :=
    (NormedSpace.expSeries_summable A).congr fun k ↦ NormedSpace.expSeries_apply_eq A k
  ext ψ w; change (boxPhaseOp v dt s ψ) w = ((NormedSpace.exp A) ψ) w
  rw [boxPhaseOp_apply, NormedSpace.exp_eq_tsum ℂ]
  let ev : (WaveletSpace n →L[ℂ] WaveletSpace n) →L[ℂ] ℂ :=
    (innerSL ℂ (waveletBasisVec w)).comp (ContinuousLinearMap.apply ℂ (WaveletSpace n) ψ)
  have hev : ev (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • A ^ k) =
      ((∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • A ^ k) ψ) w := by simp [ev]
  rw [← hev, ← (hsum.hasSum.mapL ev).tsum_eq]
  simp_rw [show ∀ k : ℕ, ev (((k.factorial : ℂ)⁻¹) • A ^ k) =
      ((k.factorial : ℂ)⁻¹ • (-Complex.I * ((dt * v s w.box : ℝ) : ℂ)) ^ k) * ψ w from
    fun k ↦ by simp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      smul_apply, innerSL_apply_apply, inner_waveletBasisVec_left, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, hpow k ψ w]; ring, tsum_mul_right, Complex.exp_eq_exp_ℂ,
    NormedSpace.exp_eq_tsum ℂ]

/-- Single Trotter step `e^{-i δt H_0} e^{-i δt V(s)}` on `WaveletSpace n`. -/
def trotterStepOp (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (v : ℝ → Fin n → ℝ)
    (dt s : ℝ) : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n :=
  (boxPhaseOp v dt s).trans (freeWaveletOp L hL hn dt)
/-- Unitary `m`-step Trotter product on `WaveletSpace n`. -/
def trotterEquiv (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (v : ℝ → Fin n → ℝ)
    (dt : ℝ) : ℕ → WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n
  | 0 => LinearIsometryEquiv.refl ℂ (WaveletSpace n)
  | m + 1 => (trotterEquiv L hL hn v dt m).trans (trotterStepOp L hL hn v dt ((m + 1 : ℕ) * dt))
/-- `m`-step Trotter evolution operator as a continuous linear map on `WaveletSpace n`. -/
def trotterOp (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (v : ℝ → Fin n → ℝ)
    (dt : ℝ) (m : ℕ) : WaveletSpace n →L[ℂ] WaveletSpace n :=
  (trotterEquiv L hL hn v dt m).toContinuousLinearEquiv.toContinuousLinearMap
theorem trotterOp_apply (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (v : ℝ → Fin n → ℝ)
    (dt : ℝ) (m : ℕ) (ψ : WaveletSpace n) :
    trotterOp L hL hn v dt m ψ = trotterEquiv L hL hn v dt m ψ := by rfl
theorem trotterOp_eq_leftOrderedProd (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    (v : ℝ → Fin n → ℝ) (dt : ℝ) (m : ℕ) :
    trotterOp L hL hn v dt m = TauCeti.leftOrderedProd m fun k ↦ (trotterStepOp L hL hn v dt
      ((k + 1 : ℕ) * dt)).toContinuousLinearEquiv.toContinuousLinearMap := by
  induction m with
  | zero => rw [TauCeti.leftOrderedProd_zero, trotterOp, trotterEquiv]; rfl
  | succ k ih => rw [TauCeti.leftOrderedProd_succ, ← ih, trotterOp, trotterEquiv]; ext ψ; rfl

/-- `m`-step Trotter single-particle kernel `ψ_t^{(m)}(u, w)` (`Eq. 502`, `Eq. 529`). -/
def trotterKernel (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (v : ℝ → Fin n → ℝ)
    (dt : ℝ) (m : ℕ) (u w : WaveletMode n) : ℂ :=
  ⟪waveletBasisVec u, trotterOp L hL hn v dt m (waveletBasisVec w)⟫_ℂ
theorem trotterKernel_def (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (v : ℝ → Fin n → ℝ)
    (dt : ℝ) (m : ℕ) (u w : WaveletMode n) : trotterKernel L hL hn v dt m u w =
      ⟪waveletBasisVec u, trotterOp L hL hn v dt m (waveletBasisVec w)⟫_ℂ := by rfl
@[simp, grind =] theorem trotterKernel_zero (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    (v : ℝ → Fin n → ℝ) (dt : ℝ) (u w : WaveletMode n) :
    trotterKernel L hL hn v dt 0 u w = if u = w then 1 else 0 := by
  simp [trotterKernel_def, trotterOp_apply, trotterEquiv, eq_comm]
/-- **Trotter single-particle recurrence (`Eq. 529`)**. -/
theorem trotterKernel_succ (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (v : ℝ → Fin n → ℝ)
    (dt : ℝ) (m : ℕ) (u w : WaveletMode n) :
    trotterKernel L hL hn v dt (m + 1) u w = ∑' γ : WaveletMode n, freeGreen L dt u γ *
      Complex.exp (-Complex.I * ((dt * v (((m + 1 : ℕ) : ℝ) * dt) γ.box : ℝ) : ℂ)) *
      trotterKernel L hL hn v dt m γ w := by
  rw [trotterKernel_def, trotterOp_apply, trotterEquiv]
  change ⟪waveletBasisVec u, freeWaveletOp L hL hn dt (boxPhaseOp v dt (((m + 1 : ℕ) : ℝ) * dt)
      (trotterOp L hL hn v dt m (waveletBasisVec w)))⟫_ℂ = _
  rw [inner_equiv_right, freeWaveletOp_symm, lp.inner_eq_tsum]; refine tsum_congr fun γ ↦ ?_
  rw [RCLike.inner_apply', freeWaveletOp_basis_apply, ← freeGreen_conj_symm hL hn (-dt) u γ,
    neg_neg, boxPhaseOp_apply, ← inner_waveletBasisVec_left γ (trotterOp L hL hn v dt m _),
    ← trotterKernel_def]; ring

/-- Interaction-picture `m`-step Trotter unitary `G_{-m δt} ∘ trotterEquiv m`. -/
def tildeTrotterOp (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (v : ℝ → Fin n → ℝ)
    (dt : ℝ) (m : ℕ) : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n :=
  (trotterEquiv L hL hn v dt m).trans (freeWaveletOp L hL hn (-((m : ℝ) * dt)))
/-- Interaction-picture `m`-step Trotter kernel `ψ̃_t^{(m)}(u, w)` (`Eq. 539`). -/
def tildeTrotterKernel (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (v : ℝ → Fin n → ℝ)
    (dt : ℝ) (m : ℕ) (u w : WaveletMode n) : ℂ :=
  ∑' γ : WaveletMode n, freeGreen L (-((m : ℝ) * dt)) u γ * trotterKernel L hL hn v dt m γ w
theorem tildeTrotterKernel_eq_inner (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    (v : ℝ → Fin n → ℝ) (dt : ℝ) (m : ℕ) (u w : WaveletMode n) :
    tildeTrotterKernel L hL hn v dt m u w =
      ⟪waveletBasisVec u, tildeTrotterOp L hL hn v dt m (waveletBasisVec w)⟫_ℂ := by
  rw [tildeTrotterOp, LinearIsometryEquiv.trans_apply, inner_equiv_right,
    freeWaveletOp_symm, neg_neg, lp.inner_eq_tsum, tildeTrotterKernel]
  exact tsum_congr fun γ ↦ by
    rw [RCLike.inner_apply', freeWaveletOp_basis_apply,
      ← freeGreen_conj_symm hL hn ((m : ℝ) * dt) u γ,
      ← inner_waveletBasisVec_left γ (trotterEquiv L hL hn v dt m (waveletBasisVec w)),
      ← trotterOp_apply, ← trotterKernel_def]
private lemma tildeTrotterOp_succ (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    (v : ℝ → Fin n → ℝ) (dt : ℝ) (m : ℕ) (ψ : WaveletSpace n) :
    tildeTrotterOp L hL hn v dt (m + 1) ψ = freeWaveletOp L hL hn (-((m : ℝ) * dt))
      (boxPhaseOp v dt (((m + 1 : ℕ) : ℝ) * dt)
        (freeWaveletOp L hL hn ((m : ℝ) * dt) (tildeTrotterOp L hL hn v dt m ψ))) := by
  simp only [tildeTrotterOp, trotterEquiv, trotterStepOp, LinearIsometryEquiv.trans_apply]
  rw [← freeWaveletOp_symm L hL hn ((m : ℝ) * dt), LinearIsometryEquiv.apply_symm_apply,
    freeWaveletOp_symm, ← freeWaveletOp_add]; congr 2; push_cast; ring
/-- **Interaction-picture Trotter recurrence (`Eq. 555`)**. -/
theorem tildeTrotterKernel_succ (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (v : ℝ → Fin n → ℝ)
    (dt : ℝ) (m : ℕ) (u w : WaveletMode n) :
    tildeTrotterKernel L hL hn v dt (m + 1) u w = ∑' ν : WaveletMode n,
      (∑' γ : WaveletMode n, freeGreen L (-((m : ℝ) * dt)) u γ *
        Complex.exp (-Complex.I * ((dt * v (((m + 1 : ℕ) : ℝ) * dt) γ.box : ℝ) : ℂ)) *
        freeGreen L ((m : ℝ) * dt) γ ν) * tildeTrotterKernel L hL hn v dt m ν w := by
  let A : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n := (freeWaveletOp L hL hn ((m : ℝ) * dt)).trans
    ((boxPhaseOp v dt (((m + 1 : ℕ) : ℝ) * dt)).trans (freeWaveletOp L hL hn (-((m : ℝ) * dt))))
  rw [tildeTrotterKernel_eq_inner, show tildeTrotterOp L hL hn v dt (m + 1) (waveletBasisVec w) =
    A (tildeTrotterOp L hL hn v dt m (waveletBasisVec w)) from
      tildeTrotterOp_succ L hL hn v dt m _, inner_equiv_right, lp.inner_eq_tsum]
  refine tsum_congr fun ν ↦ ?_
  have hcoef : starRingEnd ℂ (A.symm (waveletBasisVec u) ν) = ∑' γ : WaveletMode n,
      freeGreen L (-((m : ℝ) * dt)) u γ *
        Complex.exp (-Complex.I * ((dt * v (((m + 1 : ℕ) : ℝ) * dt) γ.box : ℝ) : ℂ)) *
        freeGreen L ((m : ℝ) * dt) γ ν := by
    rw [← inner_waveletBasisVec_left ν (A.symm (waveletBasisVec u)), inner_equiv_symm_right,
      ← inner_conj_symm, starRingEnd_self_apply]
    change ⟪waveletBasisVec u, freeWaveletOp L hL hn (-((m : ℝ) * dt))
      (boxPhaseOp v dt (((m + 1 : ℕ) : ℝ) * dt)
        (freeWaveletOp L hL hn ((m : ℝ) * dt) (waveletBasisVec ν)))⟫_ℂ = _
    rw [inner_equiv_right, freeWaveletOp_symm, neg_neg, lp.inner_eq_tsum]
    exact tsum_congr fun γ ↦ by
      rw [RCLike.inner_apply', freeWaveletOp_basis_apply,
        ← freeGreen_conj_symm hL hn ((m : ℝ) * dt) u γ, boxPhaseOp_apply,
        freeWaveletOp_basis_apply]; ring
  rw [RCLike.inner_apply', hcoef, ← inner_waveletBasisVec_left ν
    (tildeTrotterOp L hL hn v dt m (waveletBasisVec w)), ← tildeTrotterKernel_eq_inner]

private lemma norm_boxPhase_linear_approx {n : ℕ} (v : ℝ → Fin n → ℝ) (δ tk tk1 B dB : ℝ)
    (hB0 : 0 ≤ B) (hB : ∑ b : Fin n, |v tk1 b| ≤ B) (hdB : ∑ b : Fin n, |v tk1 b - v tk b| ≤ dB)
    (hδB : |δ| * B ≤ 1) (χ : WaveletSpace n) :
    ‖boxPhaseOp v δ tk1 χ - χ + (Complex.I * (δ : ℂ)) • boxPotentialOp v tk χ‖ ≤
      (δ ^ 2 * B ^ 2 + |δ| * dB) * ‖χ‖ := by
  have hc0 : 0 ≤ δ ^ 2 * B ^ 2 + |δ| * dB := add_nonneg (by positivity) (mul_nonneg (abs_nonneg _)
    ((Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans hdB))
  refine (lp.norm_mono (by norm_num) (x := _) (y := ((δ ^ 2 * B ^ 2 + |δ| * dB : ℝ) : ℂ) • χ)
    fun w ↦ ?_).trans_eq (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc0])
  simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, boxPhaseOp_apply, boxPotentialOp_apply_apply]
  rw [show Complex.exp (-Complex.I * ((δ * v tk1 w.box : ℝ) : ℂ)) * χ w - χ w +
      Complex.I * (δ : ℂ) * ((v tk w.box : ℂ) * χ w) = ((Complex.exp (Complex.I *
        ((-δ * v tk1 w.box : ℝ) : ℂ)) - 1 - Complex.I * ((-δ * v tk1 w.box : ℝ) : ℂ)) +
      Complex.I * ((δ * (v tk w.box - v tk1 w.box) : ℝ) : ℂ)) * χ w by
      rw [show -Complex.I * ((δ * v tk1 w.box : ℝ) : ℂ) =
        Complex.I * ((-δ * v tk1 w.box : ℝ) : ℂ) by push_cast; ring]; push_cast; ring,
    norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
  · have hvw := (Finset.single_le_sum (fun b _ ↦ abs_nonneg (v tk1 b))
      (Finset.mem_univ w.box)).trans hB
    have hz : ‖Complex.I * ((-δ * v tk1 w.box : ℝ) : ℂ)‖ ≤ 1 := by
      simpa [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_mul] using
        (mul_le_mul_of_nonneg_left hvw (abs_nonneg _)).trans hδB
    exact (Complex.norm_exp_sub_one_sub_id_le hz).trans (by
      simpa [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow] using
        mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hvw.trans_eq (abs_of_nonneg hB0).symm))
          (sq_nonneg _))
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_sub_comm]
    exact mul_le_mul_of_nonneg_left
      ((Finset.single_le_sum (fun b _ ↦ abs_nonneg (v tk1 b - v tk b))
        (Finset.mem_univ w.box)).trans hdB) (abs_nonneg δ)

private lemma tildeTrotterOp_step_bound {L : ℝ} {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (ψ : WaveletSpace n) (δ B r : ℝ) (k : ℕ)
    (hB0 : 0 ≤ B) (hr0 : 0 ≤ r) (hδB : |δ| * B ≤ 1)
    (hBle : ∑ b : Fin n, |v (((k + 1 : ℕ) : ℝ) * δ) b| ≤ B)
    (hvsum : ∑ b : Fin n, |v (((k + 1 : ℕ) : ℝ) * δ) b - v ((k : ℝ) * δ) b| ≤ r / (‖ψ‖ + 1))
    (hFc : Continuous fun s ↦
      ((-Complex.I) • interactionOp L hL hn v s) (tildePsiOp L hL hn hv s ψ))
    (hFe : ∀ s ∈ Set.uIoc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ),
      ‖((-Complex.I) • interactionOp L hL hn v s) (tildePsiOp L hL hn hv s ψ) -
        ((-Complex.I) • interactionOp L hL hn v ((k : ℝ) * δ))
          (tildePsiOp L hL hn hv ((k : ℝ) * δ) ψ)‖ ≤ r) :
    ‖tildeTrotterOp L hL hn v δ (k + 1) ψ -
        tildePsiOp L hL hn hv (((k + 1 : ℕ) : ℝ) * δ) ψ‖ ≤
      ‖tildeTrotterOp L hL hn v δ k ψ - tildePsiOp L hL hn hv ((k : ℝ) * δ) ψ‖ +
        (2 * (|δ| * r) + δ ^ 2 * B ^ 2 * ‖ψ‖) := by
  set tk : ℝ := (k : ℝ) * δ; set tk1 : ℝ := ((k + 1 : ℕ) : ℝ) * δ
  let F : ℝ → WaveletSpace n :=
    fun s ↦ ((-Complex.I) • interactionOp L hL hn v s) (tildePsiOp L hL hn hv s ψ)
  let S : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n :=
    (freeWaveletOp L hL hn tk).trans ((boxPhaseOp v δ tk1).trans (freeWaveletOp L hL hn (-tk)))
  set φ := tildePsiOp L hL hn hv tk ψ; set χ := freeWaveletOp L hL hn tk φ
  have hsub : tk1 - tk = δ := by dsimp [tk, tk1]; push_cast; ring
  have hint : (∫ s in tk..tk1, F s) = tildePsiOp L hL hn hv tk1 ψ - φ := by
    simpa only [F, smul_apply] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_tildePsiOp_apply L hL hn hv ψ s) (hFc.intervalIntegrable tk tk1)
  have hbe : ‖tildePsiOp L hL hn hv tk1 ψ - φ - δ • F tk‖ ≤ |δ| * r := by
    rw [show tildePsiOp L hL hn hv tk1 ψ - φ - δ • F tk = ∫ s in tk..tk1, (F s - F tk) by
      rw [intervalIntegral.integral_sub (hFc.intervalIntegrable tk tk1)
        (continuous_const.intervalIntegrable tk tk1), hint, intervalIntegral.integral_const,
        hsub]]
    exact (intervalIntegral.norm_integral_le_abs_of_norm_le (μ := volume)
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc hFe)
      (continuous_const.intervalIntegrable tk tk1)).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, abs_mul, hsub, abs_of_nonneg hr0])
  have hSdiff : S φ - φ - δ • F tk = freeWaveletOp L hL hn (-tk)
      (boxPhaseOp v δ tk1 χ - χ + (Complex.I * (δ : ℂ)) • boxPotentialOp v tk χ) := by
    have hFtk : δ • F tk = freeWaveletOp L hL hn (-tk)
        ((-Complex.I * (δ : ℂ)) • boxPotentialOp v tk χ) := by
      dsimp [F, χ]; rw [smul_apply, ← algebraMap_smul ℂ δ,
        show algebraMap ℝ ℂ δ = (δ : ℂ) from rfl, smul_smul, interactionOp_apply,
        mul_comm (δ : ℂ), ← (freeWaveletOp L hL hn (-tk)).map_smul]
    rw [hFtk, show φ = freeWaveletOp L hL hn (-tk) χ from by
      dsimp [χ]; rw [← freeWaveletOp_symm, LinearIsometryEquiv.symm_apply_apply]]
    simp only [S, LinearIsometryEquiv.trans_apply, ← freeWaveletOp_symm,
      LinearIsometryEquiv.apply_symm_apply, ← map_sub]
    congr 1; ext w; simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hbS : ‖S φ - φ - δ • F tk‖ ≤ δ ^ 2 * B ^ 2 * ‖ψ‖ + |δ| * r := by
    rw [hSdiff, LinearIsometryEquiv.norm_map]
    have hχn : ‖χ‖ = ‖ψ‖ := ((freeWaveletOp L hL hn tk).norm_map φ).trans
      ((tildePsiOp L hL hn hv tk).norm_map ψ)
    have hnz : ‖ψ‖ + 1 ≠ 0 := by positivity
    have h1 := norm_boxPhase_linear_approx v δ tk tk1 B (r / (‖ψ‖ + 1)) hB0 hBle hvsum hδB χ
    rw [hχn, add_mul, show |δ| * (r / (‖ψ‖ + 1)) * ‖ψ‖ =
      (|δ| * r) * (‖ψ‖ / (‖ψ‖ + 1)) by field_simp] at h1
    have hmul := mul_le_of_le_one_right (by positivity : 0 ≤ |δ| * r)
      ((div_le_one (by positivity : 0 < ‖ψ‖ + 1)).mpr (le_add_of_nonneg_right zero_le_one))
    linarith
  have htri : ‖S φ - tildePsiOp L hL hn hv tk1 ψ‖ ≤ 2 * (|δ| * r) + δ ^ 2 * B ^ 2 * ‖ψ‖ := by
    rw [show S φ - tildePsiOp L hL hn hv tk1 ψ =
      (S φ - φ - δ • F tk) - (tildePsiOp L hL hn hv tk1 ψ - φ - δ • F tk) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [show tildeTrotterOp L hL hn v δ (k + 1) ψ - tildePsiOp L hL hn hv tk1 ψ =
      S (tildeTrotterOp L hL hn v δ k ψ - φ) + (S φ - tildePsiOp L hL hn hv tk1 ψ) by
    rw [tildeTrotterOp_succ L hL hn v δ k ψ]
    change S (tildeTrotterOp L hL hn v δ k ψ) - tildePsiOp L hL hn hv tk1 ψ = _
    rw [map_sub]; abel]
  exact (norm_add_le _ _).trans (by rw [S.norm_map]; linarith)

/-- **Single-particle Trotter convergence (`Eq. 494`)**: for continuous `v : ℝ → Fin n → ℝ`,
`t : ℝ`, and every `ψ : WaveletSpace n`, `trotterOp ... (t / T) T ψ → dressedPsiOp ... t ψ`
in `WaveletSpace n` as `T → ∞`. -/
theorem tendsto_trotterOp_apply (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ) (ψ : WaveletSpace n) :
    Filter.Tendsto (fun T : ℕ ↦ trotterOp L hL hn v (t / (T : ℝ)) T ψ)
      Filter.atTop (𝓝 (dressedPsiOp L hL hn hv t ψ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let F : ℝ → WaveletSpace n :=
    fun s ↦ ((-Complex.I) • interactionOp L hL hn v s) (tildePsiOp L hL hn hv s ψ)
  have hFc : Continuous F := continuous_clm_apply_of_strong
    (negI_interactionOp_strongCont L hL hn hv) (negI_interactionOp_localBound L hL hn hv)
    (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_tildePsiOp_apply L hL hn hv ψ s).continuousAt)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_finsetSum Finset.univ fun b _ ↦ ((continuous_apply b).comp hv).abs).continuousOn
      (s := Icc (-|t|) |t|))
  set B₀ := max B 0
  have hBle (s : ℝ) (hs : s ∈ Icc (-|t|) |t|) : ∑ b : Fin n, |v s b| ≤ B₀ := by
    have hb : ∑ b : Fin n, |v s b| ≤ B := by
      simpa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] using hB s hs
    exact hb.trans (le_max_left B 0)
  have hε1 : 0 < ε / (3 * (|t| + 1)) := by positivity
  obtain ⟨η₁, hη₁, hFu⟩ := (Metric.uniformContinuousOn_iff.mp ((isCompact_Icc (a := -|t|)
    (b := |t|)).uniformContinuousOn_of_continuous hFc.continuousOn)) _ hε1
  obtain ⟨η₂, hη₂, hvu⟩ := (Metric.uniformContinuousOn_iff.mp ((isCompact_Icc (a := -|t|)
    (b := |t|)).uniformContinuousOn_of_continuous hv.continuousOn)) _
    (by positivity : 0 < ε / (3 * (|t| + 1) * (‖ψ‖ + 1) * (n + 1)))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (|t| / min η₁ η₂)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (t ^ 2 * B₀ ^ 2 * (‖ψ‖ + 1) / (ε / 3))
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (|t| * B₀)
  refine ⟨max (max 1 N₃) (max N₁ N₂), fun T hT ↦ ?_⟩
  have hTpos : (0 : ℝ) < T := by
    have : (1 : ℝ) ≤ T := by exact_mod_cast (le_max_left 1 N₃).trans ((le_max_left _ _).trans hT)
    linarith
  have hTN1 : |t| / min η₁ η₂ < T :=
    hN₁.trans_le (by exact_mod_cast (le_max_left N₁ N₂).trans ((le_max_right _ _).trans hT))
  have hTN2 : t ^ 2 * B₀ ^ 2 * (‖ψ‖ + 1) / (ε / 3) < T :=
    hN₂.trans_le (by exact_mod_cast (le_max_right N₁ N₂).trans ((le_max_right _ _).trans hT))
  have hTN3 : |t| * B₀ ≤ T :=
    hN₃.le.trans (by exact_mod_cast (le_max_right 1 N₃).trans ((le_max_left _ _).trans hT))
  set δ : ℝ := t / T
  have hδη : |δ| < min η₁ η₂ := by
    rw [abs_div, abs_of_pos hTpos]
    exact (div_lt_iff₀ hTpos).mpr
      (((div_lt_iff₀ (lt_min hη₁ hη₂)).mp hTN1).trans_eq (mul_comm _ _))
  have hδB : |δ| * B₀ ≤ 1 := by
    rw [abs_div, abs_of_pos hTpos, div_mul_eq_mul_div, div_le_one hTpos]; exact hTN3
  have hmem (k : ℕ) (hk : k ≤ T) : ((k : ℝ) * δ) ∈ Icc (-|t|) |t| := abs_le.mp (by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k), show δ = t / T by rfl, abs_div,
      abs_of_pos hTpos, show (k : ℝ) * (|t| / T) = ((k : ℝ) / T) * |t| by ring]
    exact mul_le_of_le_one_left (abs_nonneg t) ((div_le_one hTpos).mpr (by exact_mod_cast hk)))
  have hrec (m : ℕ) (hm : m ≤ T) :
      ‖tildeTrotterOp L hL hn v δ m ψ - tildePsiOp L hL hn hv ((m : ℝ) * δ) ψ‖ ≤
        (m : ℝ) * (2 * (|δ| * (ε / (3 * (|t| + 1)))) + δ ^ 2 * B₀ ^ 2 * ‖ψ‖) := by
    induction m with
    | zero => simp [tildeTrotterOp, trotterEquiv, tildePsiOp]
    | succ k ih =>
      set tk : ℝ := (k : ℝ) * δ; set tk1 : ℝ := ((k + 1 : ℕ) : ℝ) * δ
      have htk := hmem k (Nat.le_of_succ_le hm); have htk1 := hmem (k + 1) hm
      have hsub : tk1 - tk = δ := by dsimp [tk, tk1]; push_cast; ring
      have hv_sum : ∑ b : Fin n, |v tk1 b - v tk b| ≤ ε / (3 * (|t| + 1)) / (‖ψ‖ + 1) := by
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        have hlt2 : dist tk1 tk < η₂ := by
          rw [Real.dist_eq, hsub]; exact lt_of_lt_of_le hδη (min_le_right _ _)
        have hsum_le : ∑ b : Fin n, |v tk1 b - v tk b| ≤
            ∑ _ : Fin n, (ε / (3 * (|t| + 1) * (‖ψ‖ + 1) * (n + 1))) :=
          Finset.sum_le_sum fun b _ ↦ ((norm_le_pi_norm (v tk1 - v tk) b).trans
            (hvu tk1 htk1 tk htk hlt2).le)
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_le
        refine hsum_le.trans ?_
        rw [show (n : ℝ) * (ε / (3 * (|t| + 1) * (‖ψ‖ + 1) * (n + 1))) =
            ((n : ℝ) / ((n : ℝ) + 1)) * (ε / (3 * (|t| + 1)) / (‖ψ‖ + 1)) by field_simp [hn1]]
        exact mul_le_of_le_one_left (by positivity)
          ((div_le_one (by positivity)).mpr (by linarith))
      have hstep := tildeTrotterOp_step_bound hL hn hv ψ δ B₀ (ε / (3 * (|t| + 1))) k
        (le_max_right _ _) hε1.le hδB (hBle tk1 htk1) hv_sum hFc fun s hs ↦ by
          have hs_dist : |s - tk| ≤ |tk1 - tk| := by
            rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hs) with ⟨_, _⟩ | ⟨_, _⟩ <;>
              [rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)];
               rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]] <;> linarith
          rw [← dist_eq_norm]
          exact (hFu s (Set.uIcc_subset_Icc htk htk1 (Set.uIoc_subset_uIcc hs)) tk htk
            ((hs_dist.trans_eq (by rw [hsub])).trans_lt (hδη.trans_le (min_le_left _ _)))).le
      have ih' := ih (Nat.le_of_succ_le hm)
      dsimp only [tk, tk1] at hstep ih' ⊢; push_cast at hstep ⊢; linarith
  have hTmul : (T : ℝ) * δ = t := mul_div_cancel₀ t hTpos.ne'
  have hT_abs : (T : ℝ) * |δ| = |t| := by
    rw [show δ = t / T by rfl, abs_div, abs_of_pos hTpos]; exact mul_div_cancel₀ |t| hTpos.ne'
  have hTeq : trotterOp L hL hn v δ T ψ =
      freeWaveletOp L hL hn t (tildeTrotterOp L hL hn v δ T ψ) := by
    rw [tildeTrotterOp, LinearIsometryEquiv.trans_apply, ← hTmul, ← freeWaveletOp_symm,
      LinearIsometryEquiv.apply_symm_apply]; rfl
  have hquad : (T : ℝ) * (δ ^ 2 * B₀ ^ 2 * ‖ψ‖) < ε / 3 := by
    have h1 : (T : ℝ) * (δ ^ 2 * B₀ ^ 2 * ‖ψ‖) ≤ t ^ 2 * B₀ ^ 2 * (‖ψ‖ + 1) / T := by
      have hsq : (T : ℝ) * ((t / T) ^ 2 * B₀ ^ 2 * ‖ψ‖) = t ^ 2 * B₀ ^ 2 * ‖ψ‖ / T := by
        field_simp [hTpos.ne']
      dsimp [δ]; rw [hsq]; gcongr; linarith
    exact h1.trans_lt ((div_lt_iff₀ hTpos).mpr
      (by linarith [(div_lt_iff₀ (by positivity : 0 < ε / 3)).mp hTN2]))
  rw [dist_eq_norm, hTeq, dressedPsiOp_def, LinearIsometryEquiv.trans_apply, ← map_sub,
    LinearIsometryEquiv.norm_map]
  have hTrec := hrec T le_rfl; rw [hTmul] at hTrec
  refine hTrec.trans_lt ?_; rw [mul_add, show (T : ℝ) * (2 * (|δ| * (ε / (3 * (|t| + 1))))) =
    2 * ((T : ℝ) * |δ| * (ε / (3 * (|t| + 1)))) by ring, hT_abs]
  have hlin1 : |t| * (ε / (3 * (|t| + 1))) < ε / 3 := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 3 * (|t| + 1))]; nlinarith
  linarith

/-- Matrix-element Trotter convergence (`Eq. 494`). -/
theorem tendsto_trotterKernel (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ) (u w : WaveletMode n) :
    Filter.Tendsto (fun T : ℕ ↦ trotterKernel L hL hn v (t / (T : ℝ)) T u w)
      Filter.atTop (𝓝 (dressedPsi L hL hn hv t u w)) :=
  ((innerSL ℂ (waveletBasisVec u)).continuous.tendsto _).comp
    (tendsto_trotterOp_apply L hL hn hv t (waveletBasisVec w))

/-! ### 4. Antisymmetric Slater Sector, Hardcore-Boson Fock Sector, and Theorem 1 -/

private lemma dense_span_hilbertBasis {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) : Dense (Submodule.span ℂ (Set.range b) : Set E) :=
  (Submodule.dense_iff_topologicalClosure_eq_top (s := Submodule.span ℂ (Set.range b))).mpr
    b.dense_span
private lemma ext_hilbertBasis_inner {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) {S T : E →L[ℂ] E}
    (h : ∀ i j : ι, ⟪b i, S (b j)⟫_ℂ = ⟪b i, T (b j)⟫_ℂ) : S = T :=
  ContinuousLinearMap.ext_on (dense_span_hilbertBasis b) fun _ ⟨j, hj⟩ ↦ by
    subst hj; apply b.repr.injective; ext i; simp [b.repr_apply_apply, h i j]
private lemma submodule_orthogonal_eq_bot_of_closure {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Submodule ℂ E) (v : ι → E)
    (hS : S = (Submodule.span ℂ (Set.range v)).topologicalClosure) (hv : ∀ i : ι, v i ∈ S) :
    (Submodule.span ℂ (Set.range fun i ↦ (⟨v i, hv i⟩ : S)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  have horth : ∀ i : ι, ⟪(x : E), v i⟫_ℂ = 0 := fun i ↦ inner_eq_zero_symm.mp
    ((Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨i, rfl⟩))
  have hker := Submodule.topologicalClosure_minimal (Submodule.span ℂ (Set.range v))
    (t := (innerSL ℂ (x : E)).ker) (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ by
      rw [← hi, SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply]; exact horth i)
    (isClosed_singleton.preimage (innerSL ℂ (x : E)).continuous :
      IsClosed (((innerSL ℂ (x : E)).ker : Submodule ℂ E) : Set E))
  rw [← hS] at hker; exact Subtype.ext (inner_self_eq_zero.mp (hker x.2))
private lemma mem_closure_of_basis_inner_eq {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (S : Submodule ℂ E)
    (hS : IsClosed (S : Set E)) (b : HilbertBasis ι ℂ S) (v : E)
    (hsum : ⟪v, v⟫_ℂ = ∑' i : ι, ⟪v, (b i : E)⟫_ℂ * ⟪(b i : E), v⟫_ℂ) : v ∈ S := by
  have : CompleteSpace S := hS.completeSpace_coe
  have : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  set p : S := S.orthogonalProjectionOnto v
  have hp : ⟪(p : E), (p : E)⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [hsum, ← Submodule.coe_inner S p p, ← (b.hasSum_inner_mul_inner p p).tsum_eq]
    exact tsum_congr fun i ↦ by
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact (S.mem_iff_norm_starProjection v).mpr ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <|
    by rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
        Submodule.starProjection_apply]; exact congrArg Complex.re hp)

section SlaterSector

/-- Ordered pure `N`-particle tensor `f 0 ⊗ ... ⊗ f (N - 1)` in `SymmetricFock.TensorPow H N`. -/
def pureTensor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ∀ {N : ℕ}, (Fin N → H) → SymmetricFock.TensorPow H N
  | 0, _ => SymmetricFock.TensorPow.zeroEquiv.symm 1
  | _ + 1, f => SymmetricFock.TensorPow.succIncl _ (f 0 ⊗ₜ[ℂ] pureTensor (fun i ↦ f i.succ))
private lemma inner_pureTensor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ∀ {N : ℕ} (f g : Fin N → H), ⟪pureTensor f, pureTensor g⟫_ℂ = ∏ i : Fin N, ⟪f i, g i⟫_ℂ
  | 0, _, _ => by simp [pureTensor]
  | _ + 1, f, g => by
    simp only [pureTensor, LinearIsometry.inner_map_map, TensorProduct.inner_tmul,
      inner_pureTensor, Fin.prod_univ_succ]
private lemma mapPow_pureTensor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) : ∀ {N : ℕ} (f : Fin N → H),
      SymmetricFock.TensorPow.mapPow T N (pureTensor f) = pureTensor (T ∘ f)
  | 0, _ => by simp [pureTensor]
  | _ + 1, f => by simp [pureTensor, mapPow_pureTensor T, Function.comp_def]
private lemma continuous_pureTensor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {N : ℕ} : Continuous (pureTensor (H := H) (N := N)) := by
  induction N with
  | zero => exact continuous_const
  | succ n ih =>
    exact (SymmetricFock.TensorPow.succIncl n).continuous.comp
      (((TensorProduct.mkL ℂ H (SymmetricFock.TensorPow H n)).continuous.comp
        (continuous_apply 0)).clm_apply (ih.comp (continuous_pi fun i ↦ continuous_apply i.succ)))

/-- Normalized antisymmetric Slater wedge `f 0 ∧ ... ∧ f (N - 1)` in `TensorPow H N`. -/
def slaterTensor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {N : ℕ}
    (f : Fin N → H) : SymmetricFock.TensorPow H N :=
  ((1 / Real.sqrt (N.factorial : ℝ) : ℝ) : ℂ) • ∑ σ : Equiv.Perm (Fin N),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) • pureTensor (f ∘ σ)
private lemma mapPow_slaterTensor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) {N : ℕ} (f : Fin N → H) :
    SymmetricFock.TensorPow.mapPow T N (slaterTensor f) = slaterTensor (T ∘ f) := by
  simp only [slaterTensor, map_smul, map_sum, mapPow_pureTensor]; rfl
private lemma continuous_slaterTensor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {N : ℕ} : Continuous (slaterTensor (H := H) (N := N)) :=
  (continuous_finsetSum _ fun σ _ ↦ (continuous_pureTensor.comp
    (continuous_pi fun i ↦ continuous_apply (σ i))).const_smul _).const_smul _

/-- Determinant inner-product formula `⟪slaterTensor f, slaterTensor g⟫ = det [⟪f i, g j⟫]`. -/
theorem inner_slaterTensor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {N : ℕ} (f g : Fin N → H) :
    ⟪slaterTensor f, slaterTensor g⟫_ℂ = (Matrix.of fun i j : Fin N ↦ ⟪f i, g j⟫_ℂ).det := by
  simp only [slaterTensor, inner_smul_left, inner_smul_right, inner_sum, sum_inner,
    Complex.conj_ofReal, inner_pureTensor, Function.comp_apply]
  have hpre : ((1 / Real.sqrt (N.factorial : ℝ) : ℝ) : ℂ) *
      ((1 / Real.sqrt (N.factorial : ℝ) : ℝ) : ℂ) = (N.factorial : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, one_div]
  have hτ (τ : Equiv.Perm (Fin N)) : ((Equiv.Perm.sign τ : ℤ) : ℂ) *
      (((1 / Real.sqrt (N.factorial : ℝ) : ℝ) : ℂ) * ∑ σ : Equiv.Perm (Fin N),
        starRingEnd ℂ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin N, ⟪f (σ j), g (τ j)⟫_ℂ) =
      ((1 / Real.sqrt (N.factorial : ℝ) : ℝ) : ℂ) *
        (Matrix.of fun i j : Fin N ↦ ⟪f i, g j⟫_ℂ).det := by
    have hdet : (∑ σ : Equiv.Perm (Fin N), starRingEnd ℂ ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ j : Fin N, ⟪f (σ j), g (τ j)⟫_ℂ)) =
        (Matrix.of fun i j : Fin N ↦ ⟪f i, g j⟫_ℂ).det := by
      rw [← Equiv.sum_comp (Equiv.mulRight τ), Matrix.det_apply]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      simp only [Equiv.coe_mulRight, map_intCast, Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
      have hs : (((Equiv.Perm.sign (ρ * τ) : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) =
          ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
        rw [map_mul, Units.val_mul, Int.cast_mul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      rw [← mul_assoc, hs]; congr 1; exact Equiv.prod_comp τ (fun k ↦ ⟪f (ρ k), g k⟫_ℂ)
    rw [← hdet, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
  simp_rw [hτ]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_left_comm (N.factorial : ℂ), ← mul_assoc, hpre,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))]

/-- Determinant matrix element for `TensorPow.mapPow T N` on `slaterTensor`. -/
theorem inner_slaterTensor_mapPow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) {N : ℕ} (f g : Fin N → H) :
    ⟪slaterTensor f, SymmetricFock.TensorPow.mapPow T N (slaterTensor g)⟫_ℂ =
      (Matrix.of fun i j : Fin N ↦ ⟪f i, T (g j)⟫_ℂ).det := by
  rw [mapPow_slaterTensor, inner_slaterTensor]; rfl

/-- Antisymmetric wavelet basis tensor `slaterWavelet α` in `TensorPow (WaveletSpace n) N`. -/
def slaterWavelet {n N : ℕ} (α : Fin N → WaveletMode n) :
    SymmetricFock.TensorPow (WaveletSpace n) N := slaterTensor fun j ↦ waveletBasisVec (α j)

private lemma strictMono_ne_exists_notMem {ι : Type*} [LinearOrder ι] {N : ℕ}
    {α β : Fin N → ι} (hα : StrictMono α) (hβ : StrictMono β) (hne : α ≠ β) :
    ∃ i₀ : Fin N, ∀ j : Fin N, α i₀ ≠ β j := by
  classical
  by_contra hall; push Not at hall
  have himg : Finset.univ.image α = Finset.univ.image β := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun i _ ↦ let ⟨j, hj⟩ := hall i; Finset.mem_image.mpr
      ⟨j, Finset.mem_univ _, hj.symm⟩)
    (by rw [Finset.card_image_of_injective _ hα.injective,
      Finset.card_image_of_injective _ hβ.injective])
  have hs : (Finset.univ.image α).card = N := by
    rw [Finset.card_image_of_injective _ hα.injective, Finset.card_fin]
  exact hne (funext fun i ↦ (congrFun (Finset.orderEmbOfFin_unique hs
    (fun i ↦ Finset.mem_image_of_mem α (Finset.mem_univ i)) hα) i).trans
    (congrFun (Finset.orderEmbOfFin_unique hs
      (fun i ↦ himg ▸ Finset.mem_image_of_mem β (Finset.mem_univ i)) hβ) i).symm)

private lemma orthonormal_slaterWavelet (n N : ℕ) :
    Orthonormal ℂ (fun α : {α : Fin N → WaveletMode n // StrictMono α} ↦ slaterWavelet α.1) := by
  classical
  rw [orthonormal_iff_ite]; rintro ⟨α, hα⟩ ⟨β, hβ⟩
  rw [slaterWavelet, slaterWavelet, inner_slaterTensor]
  by_cases hab : α = β
  · subst hab; rw [show (Matrix.of fun i j : Fin N ↦
        ⟪waveletBasisVec (α i), waveletBasisVec (α j)⟫_ℂ) = 1 from by
      ext i j; simp [Matrix.one_apply, hα.injective.eq_iff, eq_comm], Matrix.det_one]
    simp
  · obtain ⟨i₀, hi₀⟩ := strictMono_ne_exists_notMem hα hβ hab
    rw [Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ by simp [(hi₀ j).symm]]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext_iff.mp h) hab).symm

/-- Antisymmetric `N`-particle fermionic Slater subspace `SlaterSector n N` inside
`SymmetricFock.TensorPow (WaveletSpace n) N`. -/
def SlaterSector (n N : ℕ) : Submodule ℂ (SymmetricFock.TensorPow (WaveletSpace n) N) :=
  (Submodule.span ℂ (Set.range fun α : {α : Fin N → WaveletMode n // StrictMono α} ↦
    slaterWavelet α.1)).topologicalClosure
/-- Closedness of `SlaterSector n N` in `SymmetricFock.TensorPow (WaveletSpace n) N`. -/
instance instIsClosedSlaterSector (n N : ℕ) :
    IsClosed (SlaterSector n N : Set (SymmetricFock.TensorPow (WaveletSpace n) N)) :=
  Submodule.isClosed_topologicalClosure _
private def slaterVec (n N : ℕ) (α : {α : Fin N → WaveletMode n // StrictMono α}) :
    SlaterSector n N :=
  ⟨slaterWavelet α.1, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨α, rfl⟩)⟩
private lemma orthonormal_slaterVec (n N : ℕ) : Orthonormal ℂ (slaterVec n N) := by
  rw [orthonormal_iff_ite]; intro α β
  exact (orthonormal_iff_ite.mp (orthonormal_slaterWavelet n N)) α β
/-- Complete orthonormal Hilbert basis `{|ᾱ⟩_Slater | StrictMono ᾱ}` of `SlaterSector n N`. -/
def slaterBasis (n N : ℕ) :
    HilbertBasis {α : Fin N → WaveletMode n // StrictMono α} ℂ (SlaterSector n N) :=
  have := (instIsClosedSlaterSector n N).completeSpace_coe
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_slaterVec n N)
    (submodule_orthogonal_eq_bot_of_closure (SlaterSector n N)
      (fun α ↦ (slaterVec n N α : SymmetricFock.TensorPow (WaveletSpace n) N))
      rfl fun α ↦ (slaterVec n N α).2)
@[simp] theorem coe_slaterBasis (n N : ℕ) (α : {α : Fin N → WaveletMode n // StrictMono α}) :
    (slaterBasis n N α : SymmetricFock.TensorPow (WaveletSpace n) N) = slaterWavelet α.1 := by
  rw [slaterBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]; rfl

private lemma slaterTensor_mem_slaterSector {n N : ℕ} (f : Fin N → WaveletSpace n) :
    slaterTensor f ∈ SlaterSector n N := by
  refine mem_closure_of_basis_inner_eq (SlaterSector n N) (instIsClosedSlaterSector n N)
    (slaterBasis n N) (slaterTensor f) ?_
  have hf_sq (i : Fin N) := lp_norm_sq_summable (f i)
  have hsum := Matrix.tsum_det_mul_det_eq_det_tsum_of_sq (fun i w ↦ starRingEnd ℂ (f i w))
    (fun w j ↦ f j w) (fun i ↦ (hf_sq i).congr fun w ↦ by rw [Complex.norm_conj]) hf_sq
  have hmat : (Matrix.of fun i j : Fin N ↦ ∑' w, starRingEnd ℂ (f i w) * f j w).det =
      ⟪slaterTensor f, slaterTensor f⟫_ℂ := by
    rw [inner_slaterTensor]; congr 1; ext i j
    rw [Matrix.of_apply, Matrix.of_apply, lp.inner_eq_tsum]
    exact tsum_congr fun w ↦ (RCLike.inner_apply' _ _).symm
  rw [← hmat, ← hsum]; exact tsum_congr fun α ↦ by
    simp [coe_slaterBasis, slaterWavelet, inner_slaterTensor]

private lemma mapPow_mem_slaterSector {n N : ℕ} (T : WaveletSpace n →L[ℂ] WaveletSpace n)
    {x : SymmetricFock.TensorPow (WaveletSpace n) N} (hx : x ∈ SlaterSector n N) :
    SymmetricFock.TensorPow.mapPow T N x ∈ SlaterSector n N :=
  Submodule.topologicalClosure_minimal
    (Submodule.span ℂ (Set.range fun α : {α : Fin N → WaveletMode n // StrictMono α} ↦
      slaterWavelet α.1))
    (t := (SlaterSector n N).comap (SymmetricFock.TensorPow.mapPow T N).toLinearMap)
    (Submodule.span_le.mpr fun _ ⟨α, hα⟩ ↦ by
      rw [← hα, SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe]
      change SymmetricFock.TensorPow.mapPow T N (slaterWavelet α.1) ∈ SlaterSector n N
      rw [slaterWavelet, mapPow_slaterTensor]; exact slaterTensor_mem_slaterSector _)
    ((instIsClosedSlaterSector n N).preimage (SymmetricFock.TensorPow.mapPow T N).continuous) hx

/-- Functorial `N`-particle map `T^{∧ N}` on `SlaterSector n N`. -/
def slaterMap {n N : ℕ} (T : WaveletSpace n →L[ℂ] WaveletSpace n) :
    SlaterSector n N →L[ℂ] SlaterSector n N :=
  (SymmetricFock.TensorPow.mapPow T N).restrict fun _ hx ↦ mapPow_mem_slaterSector T hx
@[simp] theorem coe_slaterMap {n N : ℕ} (T : WaveletSpace n →L[ℂ] WaveletSpace n)
    (ψ : SlaterSector n N) : (slaterMap T ψ : SymmetricFock.TensorPow (WaveletSpace n) N) =
      SymmetricFock.TensorPow.mapPow T N (ψ : SymmetricFock.TensorPow (WaveletSpace n) N) := by
  rw [slaterMap, ContinuousLinearMap.restrict_apply]
theorem norm_slaterMap_le {n N : ℕ} (T : WaveletSpace n →L[ℂ] WaveletSpace n) :
    ‖slaterMap (N := N) T‖ ≤ ‖T‖ ^ N :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦ by
    change ‖((slaterMap T ψ : SlaterSector n N) : SymmetricFock.TensorPow (WaveletSpace n) N)‖ ≤ _
    rw [coe_slaterMap]; exact ((SymmetricFock.TensorPow.mapPow T N).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (SymmetricFock.TensorPow.norm_mapPow_le T N) (norm_nonneg _))
private lemma slaterMap_id (n N : ℕ) :
    slaterMap (N := N) (ContinuousLinearMap.id ℂ (WaveletSpace n)) =
      ContinuousLinearMap.id ℂ (SlaterSector n N) :=
  ContinuousLinearMap.ext_on (dense_span_hilbertBasis (slaterBasis n N)) fun _ ⟨α, hα⟩ ↦ by
    subst hα; ext; simp [slaterWavelet, mapPow_slaterTensor]
private lemma slaterMap_comp {n N : ℕ} (S T : WaveletSpace n →L[ℂ] WaveletSpace n) :
    slaterMap (N := N) (S ∘L T) = slaterMap S ∘L slaterMap T :=
  ContinuousLinearMap.ext_on (dense_span_hilbertBasis (slaterBasis n N)) fun _ ⟨α, hα⟩ ↦ by
    subst hα; ext; simp [slaterWavelet, mapPow_slaterTensor]; rfl

/-- Unitary `N`-particle map `U^{∧ N}` on `SlaterSector n N`. -/
def slaterMapEquiv {n N : ℕ} (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n) :
    SlaterSector n N ≃ₗᵢ[ℂ] SlaterSector n N := by
  let S := slaterMap (N := N) U.toContinuousLinearEquiv.toContinuousLinearMap
  let T := slaterMap (N := N) U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hnorm (V : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n) :
      ‖slaterMap (N := N) V.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
    (norm_slaterMap_le _).trans ((pow_le_pow_left₀ (norm_nonneg _)
      V.toLinearIsometry.norm_toContinuousLinearMap_le N).trans_eq (one_pow N))
  have hinv (V W : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n) (hVW : ∀ x, V (W x) = x)
      (ψ : SlaterSector n N) : slaterMap V.toContinuousLinearEquiv.toContinuousLinearMap
        (slaterMap W.toContinuousLinearEquiv.toContinuousLinearMap ψ) = ψ := by
    have hid : V.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        W.toContinuousLinearEquiv.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ (WaveletSpace n) := ContinuousLinearMap.ext hVW
    simpa [slaterMap_comp, hid, slaterMap_id] using DFunLike.congr_fun (slaterMap_comp (N := N)
      V.toContinuousLinearEquiv.toContinuousLinearMap
      W.toContinuousLinearEquiv.toContinuousLinearMap).symm ψ
  have hleft := hinv U.symm U U.symm_apply_apply
  exact
    { toLinearEquiv :=
        { toFun := S, invFun := T, map_add' := map_add S, map_smul' := map_smul S
          left_inv := hleft, right_inv := hinv U U.symm U.apply_symm_apply }
      norm_map' := fun ψ ↦ le_antisymm
        ((S.le_opNorm ψ).trans (mul_le_of_le_one_left (norm_nonneg ψ) (hnorm U)))
        ((congrArg norm (hleft ψ).symm).trans_le
          ((T.le_opNorm (S ψ)).trans (mul_le_of_le_one_left (norm_nonneg _) (hnorm U.symm)))) }
@[simp] theorem slaterMapEquiv_apply {n N : ℕ} (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (ψ : SlaterSector n N) : slaterMapEquiv U ψ =
      slaterMap U.toContinuousLinearEquiv.toContinuousLinearMap ψ := by rfl
theorem slaterMapEquiv_trans {n N : ℕ} (U V : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n) :
    slaterMapEquiv (N := N) (U.trans V) = (slaterMapEquiv U).trans (slaterMapEquiv V) := by
  ext1 ψ; exact DFunLike.congr_fun (slaterMap_comp (N := N)
    V.toContinuousLinearEquiv.toContinuousLinearMap
    U.toContinuousLinearEquiv.toContinuousLinearMap) ψ
theorem slaterMapEquiv_basis_det {n N : ℕ} (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (α β : {α : Fin N → WaveletMode n // StrictMono α}) :
    ⟪slaterBasis n N α, slaterMapEquiv U (slaterBasis n N β)⟫_ℂ = (Matrix.of fun i j : Fin N ↦
      ⟪waveletBasisVec (α.1 i), U (waveletBasisVec (β.1 j))⟫_ℂ).det := by
  change ⟪(slaterBasis n N α : SymmetricFock.TensorPow (WaveletSpace n) N),
    (slaterMap _ (slaterBasis n N β) : SymmetricFock.TensorPow (WaveletSpace n) N)⟫_ℂ = _
  rw [coe_slaterBasis, coe_slaterMap, coe_slaterBasis, slaterWavelet, slaterWavelet,
    inner_slaterTensor_mapPow]; rfl

theorem tendsto_slaterMap_of_strong {n N : ℕ}
    {T : ℕ → WaveletSpace n →L[ℂ] WaveletSpace n} {Tlim : WaveletSpace n →L[ℂ] WaveletSpace n}
    (hT_bd : ∀ m : ℕ, ‖T m‖ ≤ 1) (hlim_bd : ‖Tlim‖ ≤ 1)
    (hstrong : ∀ x : WaveletSpace n, Filter.Tendsto (fun m ↦ T m x) Filter.atTop (𝓝 (Tlim x)))
    (Ψ : SlaterSector n N) : Filter.Tendsto (fun m ↦ slaterMap (N := N) (T m) Ψ) Filter.atTop
      (𝓝 (slaterMap (N := N) Tlim Ψ)) := by
  have hbas (α : {α : Fin N → WaveletMode n // StrictMono α}) :
      Filter.Tendsto (fun m ↦ slaterMap (N := N) (T m) (slaterBasis n N α)) Filter.atTop
        (𝓝 (slaterMap (N := N) Tlim (slaterBasis n N α))) := by
    rw [tendsto_subtype_rng]; simp only [coe_slaterMap, coe_slaterBasis, slaterWavelet,
      mapPow_slaterTensor]
    exact continuous_slaterTensor.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun j ↦ hstrong (waveletBasisVec (α.1 j)))
  have hspan : ∀ Φ ∈ Submodule.span ℂ (Set.range (slaterBasis n N)),
      Filter.Tendsto (fun m ↦ slaterMap (N := N) (T m) Φ) Filter.atTop
        (𝓝 (slaterMap (N := N) Tlim Φ)) := fun Φ hΦ ↦
    Submodule.span_induction (by rintro _ ⟨α, rfl⟩; exact hbas α) (by simp)
      (fun _ _ _ _ h1 h2 ↦ by simp only [map_add]; exact h1.add h2)
      (fun c _ _ h1 ↦ by simp only [map_smul]; exact tendsto_const_nhds.smul h1) hΦ
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨Φ, hΦ_mem, hΦ_dist⟩ := Metric.mem_closure_iff.mp
    (dense_span_hilbertBasis (slaterBasis n N) Ψ) (ε / 3) (by positivity)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hspan Φ hΦ_mem) (ε / 3) (by positivity)
  have hbd (S : WaveletSpace n →L[ℂ] WaveletSpace n) (hS : ‖S‖ ≤ 1) :
      ‖slaterMap (N := N) S‖ ≤ 1 := (norm_slaterMap_le S).trans
    ((pow_le_pow_left₀ (norm_nonneg _) hS N).trans_eq (one_pow N))
  refine ⟨M, fun m hm ↦ ?_⟩; rw [dist_eq_norm]
  refine tri_eps3 _ _ _ _ ?_ (by simpa only [dist_eq_norm] using hM m hm) ?_
  · rw [← map_sub]; exact ((slaterMap (T m)).le_opNorm _).trans_lt ((mul_le_of_le_one_left
      (norm_nonneg _) (hbd _ (hT_bd m))).trans_lt (by simpa only [dist_eq_norm] using hΦ_dist))
  · rw [← map_sub]; exact ((slaterMap Tlim).le_opNorm _).trans_lt ((mul_le_of_le_one_left
      (norm_nonneg _) (hbd _ hlim_bd)).trans_lt
      (by simpa only [dist_eq_norm, norm_sub_rev] using hΦ_dist))

end SlaterSector

end Papers.arxiv_2303_17494

end
