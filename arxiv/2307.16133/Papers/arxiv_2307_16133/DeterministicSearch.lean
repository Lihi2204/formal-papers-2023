module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingwen Wang, Ying Jiang, Shiguang Feng,
   Lvzhou Li, "Universal approach to deterministic spatial search via alternating quantum
   walks", arXiv:2307.16133v4, https://arxiv.org/abs/2307.16133. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16133.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact Deterministic Quantum Search with Fixed Diffusion Phase (Lemma 1)

Analysis of Lemma 1 (`main.tex:100-105`) from Wang, Jiang, Feng, and Li
(`arXiv:2307.16133v4`): alternating `U₁(π) = I - 2 |s⟩⟨s|` and `U₂(β) = I - (1 - e^{-iβ}) |m⟩⟨m|`.

## Mathematical findings

1. **Counterexample at `|⟨m|s⟩| = 1 / √2`**: The literal statement of Lemma 1 (`main.tex:100-105`)
   claims deterministic preparation for every positive `|⟨m|s⟩|`. At `|⟨m|s⟩| = 1 / √2`, `U₁(π)`
   swaps the two basis coordinates (up to sign) in the `{|m⟩, |s⊥⟩}` basis, so `|⟨m|ψ⟩| = 1 / √2`
   is invariant for every finite product `∏_{k=1}^p U₁(π) U₂(β_k) |s⟩`. Moreover, as
   `|⟨m|s⟩| → 1 / √2`, the minimum iteration count diverges as `Ω(1 / |π/4 - arcsin |⟨m|s⟩||)`,
   so no uniform `O(1 / |⟨m|s⟩|)` bound holds across `(0, 1] \ {1 / √2}`.
2. **Sharp characterization and query bounds**: Exact deterministic preparation holds **if and
   only if** `|⟨m|s⟩| ≠ 1 / √2` (for unit states with `0 < |⟨m|s⟩| ≤ 1`), with explicit bounds:
   * `0 < |⟨m|s⟩| ≤ 1/2`: `p ≤ 1 / |⟨m|s⟩|` (and `2p + 1 ≤ 2 / |⟨m|s⟩|` when `|⟨m|s⟩| ≤ 1/5`,
     `2p + 1 ≤ 5 / (2 |⟨m|s⟩|)` for all `|⟨m|s⟩| ≤ 1/2`),
   * `√3 / 2 ≤ |⟨m|s⟩| < 1`: `p = 2` (so `2p + 1 = 5`),
   * `|⟨m|s⟩| = 1`: `p = 1` with `β₁ = 0`,
   * general `||⟨m|s⟩|² - 1/2| ≥ δ > 0`: `2p + 1 ≤ (π / (3 δ) + 5) / |⟨m|s⟩|`.
3. **Dual formulation and `1 / √2` quarter-turn bypass**: Reversing Lemma 1 yields the exact
   dual operator product used in Eqs. (5), (7), and (10) of `main.tex`. When `|⟨m|s⟩| = 1 / √2`
   and a quarter-turn `diag(1, -i)` is available instead of `U₁(π)`, one call suffices.

## Main results

* `Papers.arxiv_2307_16133.lemma1_impossible_of_inner_eq_inv_sqrt_two`
* `Papers.arxiv_2307_16133.lemma1_counterexample_fin_two`
* `Papers.arxiv_2307_16133.lemma1_no_uniform_O_bound`
* `Papers.arxiv_2307_16133.lemma1_iff_ne_inv_sqrt_two`
* `Papers.arxiv_2307_16133.lemma1_of_le_half`
* `Papers.arxiv_2307_16133.lemma1_of_ge_sqrt_three_div_two`
* `Papers.arxiv_2307_16133.lemma1_of_bounded_away_from_inv_sqrt_two`
* `Papers.arxiv_2307_16133.lemma1_dual_of_le_half`
* `Papers.arxiv_2307_16133.lemma1_dual_of_ge_sqrt_three_div_two`
* `Papers.arxiv_2307_16133.lemma1_dual_of_ne_inv_sqrt_two`
* `Papers.arxiv_2307_16133.lemma1_dual_of_bounded_away_from_inv_sqrt_two`
* `Papers.arxiv_2307_16133.long_one_step_inv_sqrt_two`
-/

public section

open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open Cslib.Quantum

namespace Papers.arxiv_2307_16133

/-! ### 1. Complex Phase Alignment and 2D Frame Reduction -/

section TwoDimFrame

private lemma exists_unit_phase_eq (z : ℂ) :
    ∃ α : ℝ, z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (α : ℂ)) := by
  refine ⟨z.arg, ?_⟩
  rw [mul_comm Complex.I (z.arg : ℂ), Complex.norm_mul_exp_arg_mul_I]

private lemma norm_exp_neg_I_mul_real (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-r)

private lemma rot2d_norm_sq (θ : ℝ) (z w : ℂ) :
    ‖(Real.cos (2 * θ) : ℂ) * z - (Real.sin (2 * θ) : ℂ) * w‖ ^ 2 +
      ‖-(Real.sin (2 * θ) : ℂ) * z - (Real.cos (2 * θ) : ℂ) * w‖ ^ 2 =
    ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  have hsc : Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * θ)
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (z.re ^ 2 + z.im ^ 2 + w.re ^ 2 + w.im ^ 2) * hsc

private lemma abs_cos_two_mul_eq_cos_min {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) :
    |Real.cos (2 * θ)| = Real.cos (min (2 * θ) (Real.pi - 2 * θ)) := by
  rcases le_total θ (Real.pi / 4) with h | h
  · rw [min_eq_left (by linarith),
      abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)]
  · rw [min_eq_right (by linarith), Real.cos_pi_sub,
      abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))]

private lemma sin_two_mul_eq_sin_min {θ : ℝ} :
    Real.sin (2 * θ) = Real.sin (min (2 * θ) (Real.pi - 2 * θ)) := by
  rcases le_total θ (Real.pi / 4) with h | h
  · rw [min_eq_left (by linarith)]
  · rw [min_eq_right (by linarith), Real.sin_pi_sub]

private lemma min_two_mul_le_pi_div_two (θ : ℝ) :
    min (2 * θ) (Real.pi - 2 * θ) ≤ Real.pi / 2 := by
  rcases le_total θ (Real.pi / 4) with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

private lemma inner_norm_le_one {V : Type*} [Fintype V]
    {s m : EuclideanSpace ℂ V} (hs : ‖s‖ = 1) (hm : ‖m‖ = 1) :
    ‖⟪m, s⟫_ℂ‖ ≤ 1 := by
  calc ‖⟪m, s⟫_ℂ‖ ≤ ‖m‖ * ‖s‖ := norm_inner_le_norm m s
    _ = 1 := by rw [hm, hs, mul_one]

/-- Construct an orthonormal 2D basis `{e₁, e₂}` with `e₁ = u • m` (`‖u‖ = 1`) and
`s = sin θ • e₁ + cos θ • e₂` whenever `0 < ‖⟪m, s⟫‖ < 1`. -/
private lemma exists_orthonormal_frame {V : Type*} [Fintype V]
    {s m : EuclideanSpace ℂ V} (hs : ‖s‖ = 1) (hm : ‖m‖ = 1)
    (hpos : 0 < ‖⟪m, s⟫_ℂ‖) (hlt : ‖⟪m, s⟫_ℂ‖ < 1) :
    ∃ (u : ℂ) (e₁ e₂ : EuclideanSpace ℂ V),
      ‖u‖ = 1 ∧ e₁ = u • m ∧ ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℂ = 0 ∧
      s = (Real.sin (Real.arcsin ‖⟪m, s⟫_ℂ‖) : ℂ) • e₁ +
          (Real.cos (Real.arcsin ‖⟪m, s⟫_ℂ‖) : ℂ) • e₂ := by
  set x : ℝ := ‖⟪m, s⟫_ℂ‖
  set θ : ℝ := Real.arcsin x
  have hsin : Real.sin θ = x := Real.sin_arcsin (by linarith) hlt.le
  have hcos_pos : 0 < Real.cos θ := by
    rw [Real.cos_arcsin]
    exact Real.sqrt_pos.mpr (by nlinarith)
  have hcos_sq : Real.cos θ ^ 2 = 1 - x ^ 2 := by
    rw [Real.cos_arcsin, Real.sq_sqrt (by nlinarith)]
  set u : ℂ := ⟪m, s⟫_ℂ / (x : ℂ)
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact div_self hpos.ne'
  set e₁ : EuclideanSpace ℂ V := u • m
  have he₁ : ‖e₁‖ = 1 := by rw [norm_smul, hu, hm, one_mul]
  have he₁_inner_self : ⟪e₁, e₁⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he₁]; norm_num
  have hinner_e₁_s : ⟪e₁, s⟫_ℂ = (x : ℂ) := by
    simp only [e₁, inner_smul_left, u]
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul', sq]
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    exact mul_div_cancel_left₀ (x : ℂ) hx_ne
  set w : EuclideanSpace ℂ V := s - (x : ℂ) • e₁
  have hw_orth : ⟪e₁, w⟫_ℂ = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, hinner_e₁_s, he₁_inner_self, mul_one, sub_self]
  have hw_norm_sq : ‖w‖ ^ 2 = Real.cos θ ^ 2 := by
    have hse₁ : ⟪s, e₁⟫_ℂ = (x : ℂ) := by
      rw [← inner_conj_symm, hinner_e₁_s]; simp
    have h1 : ⟪w, w⟫_ℂ = ((1 - x ^ 2 : ℝ) : ℂ) := by
      calc ⟪w, w⟫_ℂ
          = ⟪s, s⟫_ℂ - (x : ℂ) * ⟪s, e₁⟫_ℂ - (x : ℂ) * ⟪e₁, s⟫_ℂ +
              (x : ℂ) * (x : ℂ) * ⟪e₁, e₁⟫_ℂ := by
            simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
              Complex.conj_ofReal]
            ring
        _ = ((1 - x ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K, hs, he₁_inner_self, hinner_e₁_s, hse₁]
            push_cast; ring
    rw [inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖w‖ ^ 2 = 1 - x ^ 2 :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h1)
    rw [h2, hcos_sq]
  have hw_norm : ‖w‖ = Real.cos θ := by
    nlinarith [norm_nonneg w, hcos_pos]
  set e₂ : EuclideanSpace ℂ V := ((Real.cos θ)⁻¹ : ℂ) • w
  refine ⟨u, e₁, e₂, hu, rfl, he₁, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcos_pos, hw_norm]
    exact inv_mul_cancel₀ hcos_pos.ne'
  · simp only [e₂, inner_smul_right, hw_orth, mul_zero]
  · simp only [e₂, hsin, smul_smul, w]
    have hc_ne : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
    rw [mul_inv_cancel₀ hc_ne, one_smul, add_sub_cancel]

/-- Exact action of one step `U₁(π) U₂(β)` on `a • e₁ + b • e₂`. -/
private lemma grover_step_2d {V : Type*} [Fintype V] [DecidableEq V]
    {s m e₁ e₂ : EuclideanSpace ℂ V} {u : ℂ} {θ : ℝ}
    (hu : ‖u‖ = 1) (he₁_eq : e₁ = u • m)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℂ = 0)
    (hs_eq : s = (Real.sin θ : ℂ) • e₁ + (Real.cos θ : ℂ) • e₂)
    (a b : ℂ) (β : ℝ) :
    Matrix.toEuclideanLin (phaseOp s Real.pi * phaseOp m β) (a • e₁ + b • e₂) =
      ((Real.cos (2 * θ) : ℂ) * (Complex.exp (-Complex.I * (β : ℂ)) * a) -
        (Real.sin (2 * θ) : ℂ) * b) • e₁ +
      (-(Real.sin (2 * θ) : ℂ) * (Complex.exp (-Complex.I * (β : ℂ)) * a) -
        (Real.cos (2 * θ) : ℂ) * b) • e₂ := by
  have he₁₁ : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₁]; norm_num
  have he₂₂ : ⟪e₂, e₂⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₂]; norm_num
  have he₂₁ : ⟪e₂, e₁⟫_ℂ = 0 := by rw [← inner_conj_symm, horth]; simp
  rw [toEuclideanLin_mul_apply, ← phaseOp_smul_unit (u := m) hu β, ← he₁_eq]
  rw [map_add, map_smul, map_smul, toEuclideanLin_phaseOp_self he₁,
    toEuclideanLin_phaseOp_of_inner_eq_zero horth, smul_smul]
  set a' : ℂ := a * Complex.exp (-Complex.I * (β : ℂ))
  have ha' : a' = Complex.exp (-Complex.I * (β : ℂ)) * a := mul_comm _ _
  rw [phaseOp_pi, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    toEuclideanLin_one_apply, toEuclideanLin_rankOneOp]
  have hinner : ⟪s, a' • e₁ + b • e₂⟫_ℂ = (Real.sin θ : ℂ) * a' + (Real.cos θ : ℂ) * b := by
    rw [hs_eq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, he₁₁, he₂₂, horth, he₂₁, mul_one, mul_zero, add_zero, zero_add]
    ring
  rw [hinner, hs_eq, smul_smul, smul_add, smul_smul, smul_smul]
  have hcos2 : (Real.cos (2 * θ) : ℂ) = 1 - 2 * (Real.sin θ : ℂ) ^ 2 := by
    have h : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      linarith [Real.cos_two_mul' θ, Real.sin_sq_add_cos_sq θ]
    exact_mod_cast h
  have hsin2 : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
    exact_mod_cast Real.sin_two_mul θ
  ext i
  simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, ha', hcos2, hsin2]
  have hsc : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  linear_combination -(2 * b * e₂.ofLp i) * hsc

end TwoDimFrame

/-! ### 2. Disproof of Literal Lemma 1 at `|⟨m|s⟩| = 1 / √2` and Near-Singularity Divergence -/

section Disproof

/-- **Disproof of literal Lemma 1 at `|⟨m|s⟩| = 1 / √2` (`main.tex:100-105`)**:
For any unit states `s, m` with `‖⟪m, s⟫_ℂ‖ = 1 / √2`, no finite sequence `β₁, ..., β_p` and
global phase `γ` satisfy `|m⟩ = e^{-iγ} ∏_{k=1}^p U₁(π) U₂(β_k) |s⟩`. -/
theorem lemma1_impossible_of_inner_eq_inv_sqrt_two {V : Type*} [Fintype V] [DecidableEq V]
    {s m : EuclideanSpace ℂ V} (hs : ‖s‖ = 1) (hm : ‖m‖ = 1)
    (hinner : ‖⟪m, s⟫_ℂ‖ = (Real.sqrt 2)⁻¹) :
    ∀ (p : ℕ) (γ : ℝ) (β : Fin p → ℝ),
      m ≠ Complex.exp (-Complex.I * (γ : ℂ)) •
        Matrix.toEuclideanLin (groverPhaseProd s m β) s := by
  have hpos : 0 < ‖⟪m, s⟫_ℂ‖ := by rw [hinner]; positivity
  have hlt : ‖⟪m, s⟫_ℂ‖ < 1 := by
    rw [hinner]
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    exact inv_lt_one_of_one_lt₀ h1
  obtain ⟨u, e₁, e₂, hu, he₁_eq, he₁, he₂, horth, hs_eq⟩ :=
    exists_orthonormal_frame hs hm hpos hlt
  have hθ : Real.arcsin ‖⟪m, s⟫_ℂ‖ = Real.pi / 4 := by
    have hsin4 : Real.sin (Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
      rw [Real.sin_pi_div_four]
      have hsq : Real.sqrt 2 ≠ 0 := by positivity
      field_simp
      rw [Real.sq_sqrt (by norm_num)]
    rw [hinner, ← hsin4, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hsin : Real.sin (Real.arcsin ‖⟪m, s⟫_ℂ‖) = (Real.sqrt 2)⁻¹ := by
    rw [Real.sin_arcsin (by linarith) hlt.le, hinner]
  have hcos : Real.cos (Real.arcsin ‖⟪m, s⟫_ℂ‖) = (Real.sqrt 2)⁻¹ := by
    rw [hθ, Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  have hcos2 : Real.cos (2 * Real.arcsin ‖⟪m, s⟫_ℂ‖) = 0 := by
    rw [hθ, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hsin2 : Real.sin (2 * Real.arcsin ‖⟪m, s⟫_ℂ‖) = 1 := by
    rw [hθ, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hinv : ∀ (p : ℕ) (β : Fin p → ℝ), ∃ a b : ℂ,
      ‖a‖ = (Real.sqrt 2)⁻¹ ∧ ‖b‖ = (Real.sqrt 2)⁻¹ ∧
      Matrix.toEuclideanLin (groverPhaseProd s m β) s = a • e₁ + b • e₂ := by
    intro p
    induction p with
    | zero =>
      intro β
      refine ⟨(Real.sin (Real.arcsin ‖⟪m, s⟫_ℂ‖) : ℂ), (Real.cos (Real.arcsin ‖⟪m, s⟫_ℂ‖) : ℂ),
        ?_, ?_, by rw [groverPhaseProd_zero, toEuclideanLin_one_apply]; exact hs_eq⟩
      · rw [hsin, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      · rw [hcos, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    | succ p ih =>
      intro β
      obtain ⟨a, b, ha, hb, hψ⟩ := ih (fun k ↦ β k.succ)
      rw [groverPhaseProd_succ, toEuclideanLin_mul_apply, hψ,
        grover_step_2d hu he₁_eq he₁ he₂ horth hs_eq, hcos2, hsin2]
      refine ⟨-b, -(Complex.exp (-Complex.I * (β 0 : ℂ)) * a), ?_, ?_, ?_⟩
      · rw [norm_neg, hb]
      · rw [norm_neg, norm_mul, norm_exp_neg_I_mul_real, one_mul, ha]
      · simp
  intro p γ β heq
  obtain ⟨a, b, ha, _, hψ⟩ := hinv p β
  have hinner_eq := congrArg (fun v ↦ ‖⟪e₁, v⟫_ℂ‖) heq
  rw [hψ, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, horth,
    mul_zero, add_zero, inner_self_eq_norm_sq_to_K, he₁] at hinner_eq
  have hlhs : ‖⟪e₁, m⟫_ℂ‖ = 1 := by
    rw [he₁_eq, inner_smul_left, inner_self_eq_norm_sq_to_K, hm]
    simp [hu]
  rw [hlhs, norm_mul, norm_mul, norm_exp_neg_I_mul_real, one_mul, ha] at hinner_eq
  norm_num at hinner_eq

/-- **Concrete counterexample to literal Lemma 1 (`main.tex:100-105`)** on `Fin 2`:
`s = uniformState (Fin 2)` and `m = ket 0` satisfy `‖s‖ = ‖m‖ = 1` and `‖⟪m, s⟫‖ = 1 / √2 > 0`,
yet no finite `(p, γ, β)` prepares `m` from `s` via `∏_{k=1}^p U₁(π) U₂(β_k)`. -/
theorem lemma1_counterexample_fin_two :
    ‖uniformState (Fin 2)‖ = 1 ∧ ‖ket (0 : Fin 2)‖ = 1 ∧
      0 < ‖⟪ket (0 : Fin 2), uniformState (Fin 2)⟫_ℂ‖ ∧
      ∀ (p : ℕ) (γ : ℝ) (β : Fin p → ℝ),
        ket (0 : Fin 2) ≠ Complex.exp (-Complex.I * (γ : ℂ)) •
          Matrix.toEuclideanLin (groverPhaseProd (uniformState (Fin 2)) (ket (0 : Fin 2)) β)
            (uniformState (Fin 2)) := by
  have hinner : ‖⟪ket (0 : Fin 2), uniformState (Fin 2)⟫_ℂ‖ = (Real.sqrt 2)⁻¹ := by
    rw [inner_ket_uniformState, Fintype.card_fin]
    norm_num
  exact ⟨norm_uniformState, norm_ket 0, hinner ▸ by positivity,
    lemma1_impossible_of_inner_eq_inv_sqrt_two norm_uniformState (norm_ket 0) hinner⟩

/-- Single-step drift bound around `φ = π/4`: if `θ ∈ (0, π/2)` and `η = 2 |π/4 - θ|`, then one
step `U₁(π) U₂(β)` changes `|arccos ‖a‖ - π/4|` by at most `η`. -/
private lemma abs_arccos_sub_pi_div_four_step {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    {a b : ℂ} (hnorm : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (β : ℝ) :
    |Real.arccos ‖(Real.cos (2 * θ) : ℂ) * (Complex.exp (-Complex.I * (β : ℂ)) * a) -
        (Real.sin (2 * θ) : ℂ) * b‖ - Real.pi / 4| ≤
      |Real.arccos ‖a‖ - Real.pi / 4| + 2 * |Real.pi / 4 - θ| := by
  set φ : ℝ := Real.arccos ‖a‖
  set γ : ℝ := min (2 * θ) (Real.pi - 2 * θ)
  set η : ℝ := 2 * |Real.pi / 4 - θ|
  set a' : ℂ := (Real.cos (2 * θ) : ℂ) * (Complex.exp (-Complex.I * (β : ℂ)) * a) -
      (Real.sin (2 * θ) : ℂ) * b
  have ha_le : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, norm_nonneg b]
  have hφ_nonneg : 0 ≤ φ := Real.arccos_nonneg _
  have hφ_le : φ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (norm_nonneg a)
  have hcos_φ : Real.cos φ = ‖a‖ := Real.cos_arccos (by linarith [norm_nonneg a]) ha_le
  have hsin_φ : Real.sin φ = ‖b‖ := by
    rw [Real.sin_arccos]
    have hsq : 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq (norm_nonneg b)]
  have hγ_eq : γ = Real.pi / 2 - η := by
    simp only [γ, η]
    rcases le_total θ (Real.pi / 4) with h | h
    · rw [abs_of_nonneg (by linarith), min_eq_left (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]; ring
  have hγ_pos : 0 < γ := by
    simp only [γ]; exact lt_min (by linarith) (by linarith)
  have hγ_le : γ ≤ Real.pi / 2 := min_two_mul_le_pi_div_two θ
  have hcos_γ : |Real.cos (2 * θ)| = Real.cos γ := abs_cos_two_mul_eq_cos_min hθ0 hθ1
  have hsin_γ : Real.sin (2 * θ) = Real.sin γ := sin_two_mul_eq_sin_min
  have hsin_γ_pos : 0 < Real.sin γ :=
    Real.sin_pos_of_pos_of_lt_pi hγ_pos (by linarith [Real.pi_pos])
  have ha'_le : ‖a'‖ ≤ Real.cos (φ - γ) := by
    calc ‖a'‖
        ≤ ‖(Real.cos (2 * θ) : ℂ) * (Complex.exp (-Complex.I * (β : ℂ)) * a)‖ +
            ‖(Real.sin (2 * θ) : ℂ) * b‖ := norm_sub_le _ _
      _ = Real.cos γ * Real.cos φ + Real.sin γ * Real.sin φ := by
            rw [norm_mul, norm_mul, norm_mul, norm_exp_neg_I_mul_real, one_mul,
              Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              hcos_γ, hsin_γ, abs_of_pos hsin_γ_pos, hcos_φ, hsin_φ]
      _ = Real.cos (φ - γ) := by rw [Real.cos_sub]; ring
  have ha'_ge : |Real.cos (φ + γ)| ≤ ‖a'‖ := by
    have hrev := abs_norm_sub_norm_le
      ((Real.cos (2 * θ) : ℂ) * (Complex.exp (-Complex.I * (β : ℂ)) * a))
      ((Real.sin (2 * θ) : ℂ) * b)
    have hnorm1 : ‖(Real.cos (2 * θ) : ℂ) * (Complex.exp (-Complex.I * (β : ℂ)) * a)‖ =
        Real.cos γ * Real.cos φ := by
      rw [norm_mul, norm_mul, norm_exp_neg_I_mul_real, one_mul, Complex.norm_real,
        Real.norm_eq_abs, hcos_γ, hcos_φ]
    have hnorm2 : ‖(Real.sin (2 * θ) : ℂ) * b‖ = Real.sin γ * Real.sin φ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hsin_γ, abs_of_pos hsin_γ_pos, hsin_φ]
    rw [hnorm1, hnorm2] at hrev
    have hcos_add : Real.cos γ * Real.cos φ - Real.sin γ * Real.sin φ = Real.cos (φ + γ) := by
      rw [Real.cos_add]; ring
    rwa [hcos_add] at hrev
  have ha'_le1 : ‖a'‖ ≤ 1 := by
    exact ha'_le.trans (Real.cos_le_one _)
  set φ' : ℝ := Real.arccos ‖a'‖
  have hlo : |φ - γ| ≤ φ' := by
    rw [← Real.arccos_cos (abs_nonneg (φ - γ)) (by
      rw [abs_le]; constructor <;> linarith [hγ_eq, abs_nonneg (Real.pi / 4 - θ)])]
    exact Real.arccos_le_arccos (by rwa [Real.cos_abs])
  have hhi : φ' ≤ min (φ + γ) (Real.pi - (φ + γ)) := by
    have hmin_nonneg : 0 ≤ min (φ + γ) (Real.pi - (φ + γ)) := by
      exact le_min (by linarith) (by linarith [hγ_eq, abs_nonneg (Real.pi / 4 - θ)])
    have hmin_le : min (φ + γ) (Real.pi - (φ + γ)) ≤ Real.pi := by
      exact (min_le_left _ _).trans (by linarith [hγ_eq, abs_nonneg (Real.pi / 4 - θ)])
    have hcos_min : Real.cos (min (φ + γ) (Real.pi - (φ + γ))) = |Real.cos (φ + γ)| := by
      rcases le_total (φ + γ) (Real.pi / 2) with h | h
      · rw [min_eq_left (by linarith), abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
          ⟨by linarith, h⟩)]
      · rw [min_eq_right (by linarith), Real.cos_pi_sub,
          abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le h
            (by linarith [hγ_eq, abs_nonneg (Real.pi / 4 - θ)]))]
    rw [← Real.arccos_cos hmin_nonneg hmin_le, hcos_min]
    exact Real.arccos_le_arccos ha'_ge
  rw [abs_le]
  have h1 : φ' - Real.pi / 4 ≤ |φ - Real.pi / 4| + η := by
    have hle1 : φ' ≤ φ + γ := hhi.trans (min_le_left _ _)
    have hle2 : φ' ≤ Real.pi - (φ + γ) := hhi.trans (min_le_right _ _)
    rcases le_total φ (Real.pi / 4) with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith [hγ_eq]
    · rw [abs_of_nonneg (by linarith)]; linarith [hγ_eq]
  have h2 : -(|φ - Real.pi / 4| + η) ≤ φ' - Real.pi / 4 := by
    have hge1 : φ - γ ≤ φ' := (le_abs_self _).trans hlo
    have hge2 : γ - φ ≤ φ' := by simpa [neg_sub] using (neg_le_abs (φ - γ)).trans hlo
    rcases le_total φ (Real.pi / 4) with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith [hγ_eq]
    · rw [abs_of_nonneg (by linarith)]; linarith [hγ_eq]
  exact ⟨h2, h1⟩

/-- **Near-singularity lower bound**: whenever `0 < ‖⟪m, s⟫_ℂ‖ < 1` and
`|m⟩ = e^{-iγ} ∏_{k=1}^p U₁(π) U₂(β_k) |s⟩`, the step count `p` satisfies
`(2p + 1) |π/4 - arcsin ‖⟪m, s⟫_ℂ‖| ≥ π/4`. -/
theorem lemma1_lower_bound_near_inv_sqrt_two {V : Type*} [Fintype V] [DecidableEq V]
    {s m : EuclideanSpace ℂ V} (hs : ‖s‖ = 1) (hm : ‖m‖ = 1)
    (hpos : 0 < ‖⟪m, s⟫_ℂ‖) (hlt : ‖⟪m, s⟫_ℂ‖ < 1)
    {p : ℕ} {γ : ℝ} {β : Fin p → ℝ}
    (heq : m = Complex.exp (-Complex.I * (γ : ℂ)) •
      Matrix.toEuclideanLin (groverPhaseProd s m β) s) :
    Real.pi / 4 ≤ ((2 * p + 1 : ℕ) : ℝ) * |Real.pi / 4 - Real.arcsin ‖⟪m, s⟫_ℂ‖| := by
  set θ : ℝ := Real.arcsin ‖⟪m, s⟫_ℂ‖
  have hθ0 : 0 < θ := Real.arcsin_pos.mpr hpos
  have hθ1 : θ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hlt
  obtain ⟨u, e₁, e₂, hu, he₁_eq, he₁, he₂, horth, hs_eq⟩ :=
    exists_orthonormal_frame hs hm hpos hlt
  have hind : ∀ (q : ℕ) (β' : Fin q → ℝ), ∃ a b : ℂ,
      ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧
      Matrix.toEuclideanLin (groverPhaseProd s m β') s = a • e₁ + b • e₂ ∧
      |Real.arccos ‖a‖ - Real.pi / 4| ≤ ((2 * q + 1 : ℕ) : ℝ) * |Real.pi / 4 - θ| := by
    intro q
    induction q with
    | zero =>
      intro β'
      refine ⟨(Real.sin θ : ℂ), (Real.cos θ : ℂ), ?_,
        by rw [groverPhaseProd_zero, toEuclideanLin_one_apply, hs_eq], ?_⟩
      · simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact Real.sin_sq_add_cos_sq θ
      · have hsin_pos : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)).le
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsin_pos, ← Real.cos_pi_div_two_sub,
          Real.arccos_cos (by linarith) (by linarith)]
        simp only [mul_zero, zero_add, Nat.cast_one, one_mul]
        rw [show Real.pi / 2 - θ - Real.pi / 4 = Real.pi / 4 - θ by ring]
    | succ q ih =>
      intro β'
      obtain ⟨a, b, hnorm, hψ, hbound⟩ := ih (fun k ↦ β' k.succ)
      rw [groverPhaseProd_succ, toEuclideanLin_mul_apply, hψ,
        grover_step_2d hu he₁_eq he₁ he₂ horth hs_eq]
      refine ⟨_, _, ?_, rfl, ?_⟩
      · rw [rot2d_norm_sq, norm_mul, norm_exp_neg_I_mul_real, one_mul, hnorm]
      · have hstep := abs_arccos_sub_pi_div_four_step hθ0 hθ1 hnorm (β' 0)
        calc _ ≤ |Real.arccos ‖a‖ - Real.pi / 4| + 2 * |Real.pi / 4 - θ| := hstep
          _ ≤ ((2 * q + 1 : ℕ) : ℝ) * |Real.pi / 4 - θ| + 2 * |Real.pi / 4 - θ| := by linarith
          _ = ((2 * (q + 1) + 1 : ℕ) : ℝ) * |Real.pi / 4 - θ| := by push_cast; ring
  obtain ⟨a, b, _, hψ, hbound⟩ := hind p β
  have ha1 : ‖a‖ = 1 := by
    have hinner_eq := congrArg (fun v ↦ ‖⟪e₁, v⟫_ℂ‖) heq
    rw [hψ, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, horth,
      mul_zero, add_zero, inner_self_eq_norm_sq_to_K, he₁] at hinner_eq
    have hlhs : ‖⟪e₁, m⟫_ℂ‖ = 1 := by
      rw [he₁_eq, inner_smul_left, inner_self_eq_norm_sq_to_K, hm]
      simp [hu]
    rw [hlhs, norm_mul, norm_mul, norm_exp_neg_I_mul_real, one_mul] at hinner_eq
    norm_num at hinner_eq
    exact hinner_eq.symm
  rw [ha1, Real.arccos_one, zero_sub, abs_neg, abs_of_pos (by positivity)] at hbound
  exact hbound

/-- **No uniform `O(1 / |⟨m|s⟩|)` bound holds across `(0, 1] \ {1 / √2}`**: even after removing
the exact singularity `|⟨m|s⟩| = 1 / √2`, the minimum iteration count diverges as
`|⟨m|s⟩| → 1 / √2`. -/
theorem lemma1_no_uniform_O_bound :
    ¬ ∃ C : ℝ, ∀ (s m : EuclideanSpace ℂ (Fin 2)),
      ‖s‖ = 1 → ‖m‖ = 1 → 0 < ‖⟪m, s⟫_ℂ‖ → ‖⟪m, s⟫_ℂ‖ ≠ (Real.sqrt 2)⁻¹ →
      ∃ (p : ℕ) (γ : ℝ) (β : Fin p → ℝ),
        (p : ℝ) ≤ C / ‖⟪m, s⟫_ℂ‖ ∧
        m = Complex.exp (-Complex.I * (γ : ℂ)) •
          Matrix.toEuclideanLin (groverPhaseProd s m β) s := by
  rintro ⟨C, hC⟩
  set C' : ℝ := max C 0
  set ε : ℝ := Real.pi / (16 * (C' + 1))
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < Real.pi / 4 := by
    have h1 : (4 : ℝ) < 16 * (C' + 1) := by linarith [le_max_right C 0]
    exact div_lt_div_of_pos_left Real.pi_pos (by positivity) h1
  set θ : ℝ := Real.pi / 4 - ε
  have hθ_def : θ = Real.pi / 4 - ε := rfl
  have hθ0 : 0 < θ := by linarith
  have hθ_lt : θ < Real.pi / 4 := by linarith
  have hθ_lt2 : θ < Real.pi / 2 := by linarith
  let s : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (Real.sin θ : ℂ) else (Real.cos θ : ℂ))
  let m : EuclideanSpace ℂ (Fin 2) := ket 0
  have hs : ‖s‖ = 1 := by
    have hsq : ‖s‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [s, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact Real.sin_sq_add_cos_sq θ
    nlinarith [norm_nonneg s]
  have hm : ‖m‖ = 1 := norm_ket 0
  have hinner : ‖⟪m, s⟫_ℂ‖ = Real.sin θ := by
    have h1 : ⟪m, s⟫_ℂ = (Real.sin θ : ℂ) := by
      simp [m, s, PiLp.inner_apply, ket_apply]
    rw [h1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith))]
  have hpos : 0 < ‖⟪m, s⟫_ℂ‖ := hinner ▸ Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hlt1 : ‖⟪m, s⟫_ℂ‖ < 1 := by
    rw [hinner]
    calc Real.sin θ < Real.sin (Real.pi / 4) :=
          Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hθ_lt
      _ < 1 := by
          rw [Real.sin_pi_div_four]
          have h1 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
          linarith
  have hne : ‖⟪m, s⟫_ℂ‖ ≠ (Real.sqrt 2)⁻¹ := by
    rw [hinner]
    have hlt_sin : Real.sin θ < Real.sin (Real.pi / 4) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hθ_lt
    have hsq : Real.sin (Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
      rw [Real.sin_pi_div_four]
      have h2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp; rw [Real.sq_sqrt (by norm_num)]
    exact ne_of_lt (hsq ▸ hlt_sin)
  obtain ⟨p, γ, β, hp_le, heq⟩ := hC s m hs hm hpos hne
  have hlb := lemma1_lower_bound_near_inv_sqrt_two hs hm hpos hlt1 heq
  rw [hinner, Real.arcsin_sin (by linarith) (by linarith)] at hlb
  have habs : |Real.pi / 4 - θ| = ε := by
    rw [show Real.pi / 4 - θ = ε by linarith, abs_of_pos hε_pos]
  rw [habs] at hlb
  have hsin_ge : (1 / 2 : ℝ) ≤ Real.sin θ := by
    have h1 : Real.pi / 6 ≤ θ := by
      have : ε ≤ Real.pi / 16 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith [le_max_right C 0])
      linarith
    calc (1 / 2 : ℝ) = Real.sin (Real.pi / 6) := Real.sin_pi_div_six.symm
      _ ≤ Real.sin θ := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h1
  have hp_upper : (p : ℝ) ≤ 2 * C' := by
    have hsin_pos : 0 < Real.sin θ := hinner ▸ hpos
    calc (p : ℝ) ≤ C / ‖⟪m, s⟫_ℂ‖ := hp_le
      _ ≤ C' / Real.sin θ := by
          rw [hinner]; exact div_le_div_of_nonneg_right (le_max_left C 0) hsin_pos.le
      _ ≤ C' / (1 / 2) := div_le_div_of_nonneg_left (le_max_right C 0) (by norm_num) hsin_ge
      _ = 2 * C' := by ring
  have hcontra : ((2 * p + 1 : ℕ) : ℝ) * ε < Real.pi / 4 := by
    have h1 : ((2 * p + 1 : ℕ) : ℝ) ≤ 4 * C' + 1 := by push_cast; linarith
    have h2 : (4 * C' + 1) * ε < Real.pi / 4 := by
      simp only [ε]
      have hden : 0 < 16 * (C' + 1) := by positivity
      rw [mul_div_assoc', div_lt_div_iff₀ hden (by norm_num)]
      nlinarith [Real.pi_pos, le_max_right C 0]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 hε_pos.le) h2
  linarith

end Disproof

/-! ### 3. Exact Single-Step Amplitude-Angle Reachability and Sharp Repairs of Lemma 1 -/

section Repairs

/-- Exact 1-step reachability on amplitude angles `φ ∈ [0, π/2]`: from any unit vector
`a • e₁ + b • e₂` with `‖a‖ = cos φ`, `‖b‖ = sin φ`, every angle
`φ' ∈ [|φ - γ_θ|, min (φ + γ_θ) (π - (φ + γ_θ))]` (where `γ_θ = min (2θ) (π - 2θ)`) is
achieved by some `β : ℝ`. -/
private lemma exists_beta_angle_step {V : Type*} [Fintype V] [DecidableEq V]
    {s m e₁ e₂ : EuclideanSpace ℂ V} {u : ℂ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hu : ‖u‖ = 1) (he₁_eq : e₁ = u • m)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℂ = 0)
    (hs_eq : s = (Real.sin θ : ℂ) • e₁ + (Real.cos θ : ℂ) • e₂)
    {a b : ℂ} {φ φ' : ℝ}
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ Real.pi / 2)
    (ha : ‖a‖ = Real.cos φ) (hb : ‖b‖ = Real.sin φ)
    (hφ'0 : 0 ≤ φ') (hφ'1 : φ' ≤ Real.pi / 2)
    (hlo : |φ - min (2 * θ) (Real.pi - 2 * θ)| ≤ φ')
    (hhi : φ' ≤ min (φ + min (2 * θ) (Real.pi - 2 * θ))
        (Real.pi - (φ + min (2 * θ) (Real.pi - 2 * θ)))) :
    ∃ (β : ℝ) (a' b' : ℂ),
      ‖a'‖ = Real.cos φ' ∧ ‖b'‖ = Real.sin φ' ∧
      Matrix.toEuclideanLin (phaseOp s Real.pi * phaseOp m β) (a • e₁ + b • e₂) =
        a' • e₁ + b' • e₂ := by
  set γ : ℝ := min (2 * θ) (Real.pi - 2 * θ)
  have hγ_pos : 0 < γ := lt_min (by linarith) (by linarith)
  have hγ_le : γ ≤ Real.pi / 2 := min_two_mul_le_pi_div_two θ
  have hcos_γ : |Real.cos (2 * θ)| = Real.cos γ := abs_cos_two_mul_eq_cos_min hθ0 hθ1
  have hsin_γ : Real.sin (2 * θ) = Real.sin γ := sin_two_mul_eq_sin_min
  have hsin_γ_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ_pos (by linarith)
  set z₁ : ℂ := (Real.cos (2 * θ) : ℂ) * a
  set z₂ : ℂ := (Real.sin (2 * θ) : ℂ) * b
  have hz₁ : ‖z₁‖ = Real.cos γ * Real.cos φ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hcos_γ, ha]
  have hz₂ : ‖z₂‖ = Real.sin γ * Real.sin φ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hsin_γ, abs_of_pos hsin_γ_pos, hb]
  obtain ⟨α₁, hα₁⟩ := exists_unit_phase_eq z₁
  obtain ⟨α₂, hα₂⟩ := exists_unit_phase_eq z₂
  let f : ℝ → ℝ := fun β ↦ ‖Complex.exp (-Complex.I * (β : ℂ)) * z₁ - z₂‖
  have hf_cont : Continuous f := by
    change Continuous fun β : ℝ ↦ ‖Complex.exp (-Complex.I * (β : ℂ)) * z₁ - z₂‖
    fun_prop
  set β₀ : ℝ := α₁ - α₂
  set β₁ : ℝ := α₁ - α₂ + Real.pi
  have hβ_le : β₀ ≤ β₁ := by linarith [Real.pi_pos]
  have hf₀ : f β₀ = |Real.cos (φ + γ)| := by
    change ‖Complex.exp (-Complex.I * (β₀ : ℂ)) * z₁ - z₂‖ = |Real.cos (φ + γ)|
    conv_lhs => rw [hα₁, hα₂]
    have hmul : Complex.exp (-Complex.I * ((α₁ - α₂ : ℝ) : ℂ)) *
        ((‖z₁‖ : ℂ) * Complex.exp (Complex.I * (α₁ : ℂ))) =
        (‖z₁‖ : ℂ) * Complex.exp (Complex.I * (α₂ : ℂ)) := by
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    change ‖Complex.exp (-Complex.I * ((α₁ - α₂ : ℝ) : ℂ)) *
        ((‖z₁‖ : ℂ) * Complex.exp (Complex.I * (α₁ : ℂ))) -
        (‖z₂‖ : ℂ) * Complex.exp (Complex.I * (α₂ : ℂ))‖ = _
    rw [hmul, ← sub_mul, norm_mul,
      show Complex.I * (α₂ : ℂ) = (α₂ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, hz₁, hz₂]
    have hsub : Real.cos γ * Real.cos φ - Real.sin γ * Real.sin φ = Real.cos (φ + γ) := by
      rw [Real.cos_add]; ring
    rw [hsub]
  have hf₁ : f β₁ = Real.cos (φ - γ) := by
    change ‖Complex.exp (-Complex.I * (β₁ : ℂ)) * z₁ - z₂‖ = Real.cos (φ - γ)
    conv_lhs => rw [hα₁, hα₂]
    have hmul : Complex.exp (-Complex.I * ((α₁ - α₂ + Real.pi : ℝ) : ℂ)) *
        ((‖z₁‖ : ℂ) * Complex.exp (Complex.I * (α₁ : ℂ))) =
        -(‖z₁‖ : ℂ) * Complex.exp (Complex.I * (α₂ : ℂ)) := by
      have hexp : Complex.exp (-Complex.I * ((α₁ - α₂ + Real.pi : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (α₁ : ℂ)) = -Complex.exp (Complex.I * (α₂ : ℂ)) := by
        rw [← Complex.exp_add]
        have harg : -Complex.I * ((α₁ - α₂ + Real.pi : ℝ) : ℂ) + Complex.I * (α₁ : ℂ) =
            Complex.I * (α₂ : ℂ) + -((Real.pi : ℂ) * Complex.I) := by push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
        ring
      calc Complex.exp (-Complex.I * ((α₁ - α₂ + Real.pi : ℝ) : ℂ)) *
              ((‖z₁‖ : ℂ) * Complex.exp (Complex.I * (α₁ : ℂ)))
          = (‖z₁‖ : ℂ) * (Complex.exp (-Complex.I * ((α₁ - α₂ + Real.pi : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (α₁ : ℂ))) := by ring
        _ = (‖z₁‖ : ℂ) * -Complex.exp (Complex.I * (α₂ : ℂ)) := by rw [hexp]
        _ = -(‖z₁‖ : ℂ) * Complex.exp (Complex.I * (α₂ : ℂ)) := by ring
    change ‖Complex.exp (-Complex.I * ((α₁ - α₂ + Real.pi : ℝ) : ℂ)) *
        ((‖z₁‖ : ℂ) * Complex.exp (Complex.I * (α₁ : ℂ))) -
        (‖z₂‖ : ℂ) * Complex.exp (Complex.I * (α₂ : ℂ))‖ = _
    rw [hmul, ← sub_mul, show -(‖z₁‖ : ℂ) - (‖z₂‖ : ℂ) = -((‖z₁‖ + ‖z₂‖ : ℝ) : ℂ) by
      push_cast; ring, norm_mul, norm_neg,
      show Complex.I * (α₂ : ℂ) = (α₂ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), hz₁, hz₂]
    rw [Real.cos_sub]; ring
  have hcos_le_hi : Real.cos φ' ≤ f β₁ := by
    rw [hf₁, ← Real.cos_abs (φ - γ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hlo
  have hcos_ge_lo : f β₀ ≤ Real.cos φ' := by
    rw [hf₀]
    have hcos_min : Real.cos (min (φ + γ) (Real.pi - (φ + γ))) = |Real.cos (φ + γ)| := by
      rcases le_total (φ + γ) (Real.pi / 2) with h | h
      · rw [min_eq_left (by linarith),
          abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, h⟩)]
      · rw [min_eq_right (by linarith), Real.cos_pi_sub,
          abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith))]
    rw [← hcos_min]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hφ'0
      ((min_le_left _ _).trans (by linarith)) hhi
  have hmem : Real.cos φ' ∈ Set.Icc (f β₀) (f β₁) := ⟨hcos_ge_lo, hcos_le_hi⟩
  obtain ⟨β, _, hβ_eq⟩ := intermediate_value_Icc hβ_le hf_cont.continuousOn hmem
  set a' : ℂ := (Real.cos (2 * θ) : ℂ) * (Complex.exp (-Complex.I * (β : ℂ)) * a) -
      (Real.sin (2 * θ) : ℂ) * b
  set b' : ℂ := -(Real.sin (2 * θ) : ℂ) * (Complex.exp (-Complex.I * (β : ℂ)) * a) -
      (Real.cos (2 * θ) : ℂ) * b
  have ha' : ‖a'‖ = Real.cos φ' := by
    have hre : a' = Complex.exp (-Complex.I * (β : ℂ)) * z₁ - z₂ := by
      simp only [a', z₁, z₂]; ring
    rw [hre]; exact hβ_eq
  have hb' : ‖b'‖ = Real.sin φ' := by
    have hrot : ‖a'‖ ^ 2 + ‖b'‖ ^ 2 = ‖Complex.exp (-Complex.I * (β : ℂ)) * a‖ ^ 2 + ‖b‖ ^ 2 :=
      rot2d_norm_sq θ (Complex.exp (-Complex.I * (β : ℂ)) * a) b
    rw [norm_mul, norm_exp_neg_I_mul_real, one_mul, ha, hb, Real.cos_sq_add_sin_sq, ha'] at hrot
    have hsin_sq : ‖b'‖ ^ 2 = Real.sin φ' ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq φ']
    have hsin_nonneg : 0 ≤ Real.sin φ' := Real.sin_nonneg_of_nonneg_of_le_pi hφ'0 (by linarith)
    nlinarith [norm_nonneg b']
  exact ⟨β, a', b', ha', hb', grover_step_2d hu he₁_eq he₁ he₂ horth hs_eq a b β⟩

/-- Final-step lemma: from `a • e₁ + b • e₂` with `‖a‖ = cos γ_θ`, `‖b‖ = sin γ_θ`, one step
`U₁(π) U₂(β)` hits `m` up to a global phase `e^{-iγ}`. -/
private lemma exists_final_beta_hit {V : Type*} [Fintype V] [DecidableEq V]
    {s m e₁ e₂ : EuclideanSpace ℂ V} {u : ℂ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hu : ‖u‖ = 1) (he₁_eq : e₁ = u • m)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℂ = 0)
    (hs_eq : s = (Real.sin θ : ℂ) • e₁ + (Real.cos θ : ℂ) • e₂)
    {a b : ℂ}
    (ha : ‖a‖ = Real.cos (min (2 * θ) (Real.pi - 2 * θ)))
    (hb : ‖b‖ = Real.sin (min (2 * θ) (Real.pi - 2 * θ))) :
    ∃ (β γ : ℝ),
      m = Complex.exp (-Complex.I * (γ : ℂ)) •
        Matrix.toEuclideanLin (phaseOp s Real.pi * phaseOp m β) (a • e₁ + b • e₂) := by
  set γ₀ : ℝ := min (2 * θ) (Real.pi - 2 * θ)
  have hcos_γ : |Real.cos (2 * θ)| = Real.cos γ₀ := abs_cos_two_mul_eq_cos_min hθ0 hθ1
  have hsin_γ : Real.sin (2 * θ) = Real.sin γ₀ := sin_two_mul_eq_sin_min
  obtain ⟨α₁, hα₁⟩ := exists_unit_phase_eq a
  obtain ⟨α₂, hα₂⟩ := exists_unit_phase_eq b
  obtain ⟨αu, hαu⟩ := exists_unit_phase_eq u
  have hu_exp : u = Complex.exp (Complex.I * (αu : ℂ)) := by
    rw [hαu, hu, Complex.ofReal_one, one_mul]
  let σ : ℝ := if θ ≤ Real.pi / 4 then Real.pi else 0
  have hcos_sign : (Real.cos (2 * θ) : ℂ) =
      Complex.exp (-Complex.I * (σ : ℂ)) * (-Real.cos γ₀ : ℂ) := by
    by_cases h : θ ≤ Real.pi / 4
    · simp only [σ, h, ↓reduceIte]
      have hexp : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
        rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
          Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      rw [hexp, ← hcos_γ, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)]
      ring
    · simp only [σ, h, ↓reduceIte, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      rw [← hcos_γ, abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith)
        (by linarith))]
      push_cast; ring
  set β : ℝ := α₁ - α₂ + σ
  have ha_phase : Complex.exp (-Complex.I * (β : ℂ)) * a =
      Complex.exp (Complex.I * (α₂ : ℂ)) *
        (Complex.exp (-Complex.I * (σ : ℂ)) * (Real.cos γ₀ : ℂ)) := by
    rw [hα₁, ha]
    have hexp : Complex.exp (-Complex.I * (β : ℂ)) * Complex.exp (Complex.I * (α₁ : ℂ)) =
        Complex.exp (Complex.I * (α₂ : ℂ)) * Complex.exp (-Complex.I * (σ : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; simp only [β]; push_cast; ring
    calc Complex.exp (-Complex.I * (β : ℂ)) *
            ((Real.cos γ₀ : ℂ) * Complex.exp (Complex.I * (α₁ : ℂ)))
        = (Real.cos γ₀ : ℂ) * (Complex.exp (-Complex.I * (β : ℂ)) *
            Complex.exp (Complex.I * (α₁ : ℂ))) := by ring
      _ = (Real.cos γ₀ : ℂ) * (Complex.exp (Complex.I * (α₂ : ℂ)) *
            Complex.exp (-Complex.I * (σ : ℂ))) := by rw [hexp]
      _ = _ := by ring
  have hstep := grover_step_2d hu he₁_eq he₁ he₂ horth hs_eq a b β
  have hcoeff1 : (Real.cos (2 * θ) : ℂ) * (Complex.exp (-Complex.I * (β : ℂ)) * a) -
      (Real.sin (2 * θ) : ℂ) * b = -Complex.exp (Complex.I * (α₂ : ℂ)) := by
    rw [ha_phase, hα₂, hb, hcos_sign, hsin_γ]
    have h2σ : Complex.exp (-Complex.I * (σ : ℂ)) * Complex.exp (-Complex.I * (σ : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      by_cases h : θ ≤ Real.pi / 4
      · simp only [σ, h, ↓reduceIte]
        rw [show -Complex.I * (Real.pi : ℂ) + -Complex.I * (Real.pi : ℂ) =
            -(2 * Real.pi * Complex.I) by ring,
          Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
      · simp [σ, h]
    have hsc : (Real.cos γ₀ : ℂ) ^ 2 + (Real.sin γ₀ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq γ₀
    calc Complex.exp (-Complex.I * (σ : ℂ)) * (-Real.cos γ₀ : ℂ) *
            (Complex.exp (Complex.I * (α₂ : ℂ)) *
              (Complex.exp (-Complex.I * (σ : ℂ)) * (Real.cos γ₀ : ℂ))) -
            (Real.sin γ₀ : ℂ) * ((Real.sin γ₀ : ℂ) * Complex.exp (Complex.I * (α₂ : ℂ)))
        = -Complex.exp (Complex.I * (α₂ : ℂ)) *
            ((Complex.exp (-Complex.I * (σ : ℂ)) * Complex.exp (-Complex.I * (σ : ℂ))) *
              (Real.cos γ₀ : ℂ) ^ 2 + (Real.sin γ₀ : ℂ) ^ 2) := by ring
      _ = -Complex.exp (Complex.I * (α₂ : ℂ)) := by rw [h2σ, one_mul, hsc, mul_one]
  have hcoeff2 : -(Real.sin (2 * θ) : ℂ) * (Complex.exp (-Complex.I * (β : ℂ)) * a) -
      (Real.cos (2 * θ) : ℂ) * b = 0 := by rw [ha_phase, hα₂, hb, hcos_sign, hsin_γ]; ring
  conv_rhs at hstep => rw [hcoeff1, hcoeff2, zero_smul, add_zero, he₁_eq, hu_exp, smul_smul]
  refine ⟨β, α₂ + αu + Real.pi, ?_⟩
  rw [hstep, smul_smul]
  have hphase : Complex.exp (-Complex.I * ((α₂ + αu + Real.pi : ℝ) : ℂ)) *
      (-Complex.exp (Complex.I * (α₂ : ℂ)) * Complex.exp (Complex.I * (αu : ℂ))) = 1 := by
    have hpi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    have hsplit : Complex.exp (-Complex.I * ((α₂ + αu + Real.pi : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (α₂ : ℂ)) * Complex.exp (-Complex.I * (αu : ℂ)) *
          Complex.exp (-Complex.I * (Real.pi : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have h1 : Complex.exp (-Complex.I * (α₂ : ℂ)) * Complex.exp (Complex.I * (α₂ : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -Complex.I * (α₂ : ℂ) + Complex.I * (α₂ : ℂ) = 0 by ring,
        Complex.exp_zero]
    have h2 : Complex.exp (-Complex.I * (αu : ℂ)) * Complex.exp (Complex.I * (αu : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -Complex.I * (αu : ℂ) + Complex.I * (αu : ℂ) = 0 by ring,
        Complex.exp_zero]
    rw [hsplit, hpi]
    calc Complex.exp (-Complex.I * (α₂ : ℂ)) * Complex.exp (-Complex.I * (αu : ℂ)) * -1 *
            (-Complex.exp (Complex.I * (α₂ : ℂ)) * Complex.exp (Complex.I * (αu : ℂ)))
        = (Complex.exp (-Complex.I * (α₂ : ℂ)) * Complex.exp (Complex.I * (α₂ : ℂ))) *
            (Complex.exp (-Complex.I * (αu : ℂ)) * Complex.exp (Complex.I * (αu : ℂ))) := by ring
      _ = 1 := by rw [h1, h2, mul_one]
  rw [hphase, one_smul]

/-- Chain a sequence of `k` angle steps `φ 0 → φ 1 → ... → φ k` into a `groverPhaseProd`. -/
private lemma groverPhaseProd_chain_angles {V : Type*} [Fintype V] [DecidableEq V]
    {s m e₁ e₂ : EuclideanSpace ℂ V} {u : ℂ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hu : ‖u‖ = 1) (he₁_eq : e₁ = u • m)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℂ = 0)
    (hs_eq : s = (Real.sin θ : ℂ) • e₁ + (Real.cos θ : ℂ) • e₂)
    {k : ℕ} (φ : ℕ → ℝ)
    (hφ_mem : ∀ j ≤ k, 0 ≤ φ j ∧ φ j ≤ Real.pi / 2)
    (hφ_step : ∀ j < k,
      |φ j - min (2 * θ) (Real.pi - 2 * θ)| ≤ φ (j + 1) ∧
      φ (j + 1) ≤ min (φ j + min (2 * θ) (Real.pi - 2 * θ))
        (Real.pi - (φ j + min (2 * θ) (Real.pi - 2 * θ))))
    {a₀ b₀ : ℂ} (ha₀ : ‖a₀‖ = Real.cos (φ 0)) (hb₀ : ‖b₀‖ = Real.sin (φ 0)) :
    ∃ (β : Fin k → ℝ) (a b : ℂ),
      ‖a‖ = Real.cos (φ k) ∧ ‖b‖ = Real.sin (φ k) ∧
      Matrix.toEuclideanLin (groverPhaseProd s m β) (a₀ • e₁ + b₀ • e₂) =
        a • e₁ + b • e₂ := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0, a₀, b₀, ha₀, hb₀, by rw [groverPhaseProd_zero, toEuclideanLin_one_apply]⟩
  | succ k ih =>
    obtain ⟨β_prev, a₁, b₁, ha₁, hb₁, hψ₁⟩ := ih
      (fun j hj ↦ hφ_mem j (Nat.le_succ_of_le hj))
      (fun j hj ↦ hφ_step j (Nat.lt_succ_of_lt hj))
    obtain ⟨β_last, a₂, b₂, ha₂, hb₂, hψ₂⟩ := exists_beta_angle_step hθ0 hθ1 hu he₁_eq he₁ he₂
      horth hs_eq (hφ_mem k (Nat.le_succ k)).1 (hφ_mem k (Nat.le_succ k)).2 ha₁ hb₁
      (hφ_mem (k + 1) le_rfl).1 (hφ_mem (k + 1) le_rfl).2
      (hφ_step k (Nat.lt_succ_self k)).1 (hφ_step k (Nat.lt_succ_self k)).2
    refine ⟨Fin.cons β_last β_prev, a₂, b₂, ha₂, hb₂, ?_⟩
    rw [groverPhaseProd_cons, toEuclideanLin_mul_apply, hψ₁, hψ₂]

/-- Append the final hit step onto a `k`-step angle chain ending at `φ k = γ_θ`, producing a
`(k + 1)`-step exact preparation of `m` from `s`. -/
private lemma groverPhaseProd_of_angle_chain {V : Type*} [Fintype V] [DecidableEq V]
    {s m : EuclideanSpace ℂ V} (hs : ‖s‖ = 1) (hm : ‖m‖ = 1)
    (hpos : 0 < ‖⟪m, s⟫_ℂ‖) (hlt : ‖⟪m, s⟫_ℂ‖ < 1)
    {k : ℕ} (φ : ℕ → ℝ)
    (hφ₀ : φ 0 = Real.pi / 2 - Real.arcsin ‖⟪m, s⟫_ℂ‖)
    (hφk : φ k = min (2 * Real.arcsin ‖⟪m, s⟫_ℂ‖) (Real.pi - 2 * Real.arcsin ‖⟪m, s⟫_ℂ‖))
    (hφ_mem : ∀ j ≤ k, 0 ≤ φ j ∧ φ j ≤ Real.pi / 2)
    (hφ_step : ∀ j < k,
      |φ j - min (2 * Real.arcsin ‖⟪m, s⟫_ℂ‖) (Real.pi - 2 * Real.arcsin ‖⟪m, s⟫_ℂ‖)| ≤
        φ (j + 1) ∧
      φ (j + 1) ≤ min
        (φ j + min (2 * Real.arcsin ‖⟪m, s⟫_ℂ‖) (Real.pi - 2 * Real.arcsin ‖⟪m, s⟫_ℂ‖))
        (Real.pi - (φ j +
          min (2 * Real.arcsin ‖⟪m, s⟫_ℂ‖) (Real.pi - 2 * Real.arcsin ‖⟪m, s⟫_ℂ‖)))) :
    ∃ (γ : ℝ) (β : Fin (k + 1) → ℝ),
      m = Complex.exp (-Complex.I * (γ : ℂ)) •
        Matrix.toEuclideanLin (groverPhaseProd s m β) s := by
  set θ : ℝ := Real.arcsin ‖⟪m, s⟫_ℂ‖
  have hθ0 : 0 < θ := Real.arcsin_pos.mpr hpos
  have hθ1 : θ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hlt
  obtain ⟨u, e₁, e₂, hu, he₁_eq, he₁, he₂, horth, hs_eq⟩ :=
    exists_orthonormal_frame hs hm hpos hlt
  have ha₀ : ‖(Real.sin θ : ℂ)‖ = Real.cos (φ 0) := by
    rw [hφ₀, Real.cos_pi_div_two_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith))]
  have hb₀ : ‖(Real.cos θ : ℂ)‖ = Real.sin (φ 0) := by
    rw [hφ₀, Real.sin_pi_div_two_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩)]
  obtain ⟨β_chain, a, b, ha, hb, hψ⟩ := groverPhaseProd_chain_angles hθ0 hθ1 hu he₁_eq he₁ he₂
    horth hs_eq φ hφ_mem hφ_step ha₀ hb₀
  rw [hφk] at ha hb
  obtain ⟨β_last, γ, hhit⟩ := exists_final_beta_hit hθ0 hθ1 hu he₁_eq he₁ he₂ horth hs_eq ha hb
  have hψs : Matrix.toEuclideanLin (groverPhaseProd s m β_chain) s = a • e₁ + b • e₂ := by
    nth_rw 2 [hs_eq]
    exact hψ
  refine ⟨γ, Fin.cons β_last β_chain, ?_⟩
  rw [groverPhaseProd_cons, toEuclideanLin_mul_apply, hψs]
  exact hhit

/-- **Exact boundary case `‖⟪m, s⟫_ℂ‖ = 1`**: `p = 1` with `β₁ = 0` prepares `m` from `s`. -/
theorem lemma1_of_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {s m : EuclideanSpace ℂ V} (hs : ‖s‖ = 1) (hm : ‖m‖ = 1)
    (hinner : ‖⟪m, s⟫_ℂ‖ = 1) :
    ∃ (γ : ℝ),
      m = Complex.exp (-Complex.I * (γ : ℂ)) •
        Matrix.toEuclideanLin (groverPhaseProd s m (fun _ : Fin 1 ↦ (0 : ℝ))) s := by
  set u : ℂ := ⟪m, s⟫_ℂ
  have hu : ‖u‖ = 1 := hinner
  have hdiff : ‖s - u • m‖ ^ 2 = 0 := by
    have hsm : ⟪s, m⟫_ℂ = star u := by rw [← inner_conj_symm]; rfl
    have h1 : ⟪s - u • m, s - u • m⟫_ℂ = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_left,
        inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        hs, hm, hsm]
      have huu : starRingEnd ℂ u * u = 1 := by
        rw [Complex.conj_mul', hu]; norm_num
      change ((1 : ℝ) : ℂ) ^ 2 - u * starRingEnd ℂ u -
          (starRingEnd ℂ u * u - starRingEnd ℂ u * (u * ((1 : ℝ) : ℂ) ^ 2)) = 0
      simp only [Complex.ofReal_one, one_pow, mul_one]
      linear_combination -huu
    rw [inner_self_eq_norm_sq_to_K] at h1
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h1)
  have hsu : s = u • m := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (s - u • m)]))
  obtain ⟨α, hα⟩ := exists_unit_phase_eq u
  rw [hu, Complex.ofReal_one, one_mul] at hα
  have hprod : groverPhaseProd s m (fun _ : Fin 1 ↦ (0 : ℝ)) = phaseOp s Real.pi := by
    rw [groverPhaseProd_one, phaseOp_zero, Matrix.mul_one]
  refine ⟨α + Real.pi, ?_⟩
  rw [hprod, toEuclideanLin_phaseOp_self hs, hsu, smul_smul, smul_smul, hα]
  have hphase : Complex.exp (-Complex.I * ((α + Real.pi : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * (Real.pi : ℂ)) * Complex.exp (Complex.I * (α : ℂ)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have harg : -Complex.I * ((α + Real.pi : ℝ) : ℂ) +
        -Complex.I * (Real.pi : ℂ) + Complex.I * (α : ℂ) =
        -(2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [hphase, one_smul]

/-- **Sharp Repaired Lemma 1 (`0 < |⟨m|s⟩| ≤ 1/2`)**: deterministic search succeeds with
`1 ≤ p`, `(p : ℝ) ≤ 1 / ‖⟪m, s⟫_ℂ‖`, `2p + 1 ≤ 5 / (2 ‖⟪m, s⟫_ℂ‖)`, and whenever
`‖⟪m, s⟫_ℂ‖ ≤ 1/5` the literal constant-1 bound `(2p + 1 : ℝ) ≤ 2 / ‖⟪m, s⟫_ℂ‖`. -/
theorem lemma1_of_le_half {V : Type*} [Fintype V] [DecidableEq V]
    {s m : EuclideanSpace ℂ V} (hs : ‖s‖ = 1) (hm : ‖m‖ = 1)
    (hpos : 0 < ‖⟪m, s⟫_ℂ‖) (hle : ‖⟪m, s⟫_ℂ‖ ≤ 1 / 2) :
    ∃ (p : ℕ) (γ : ℝ) (β : Fin p → ℝ),
      1 ≤ p ∧
      (p : ℝ) ≤ 1 / ‖⟪m, s⟫_ℂ‖ ∧
      ((2 * p + 1 : ℕ) : ℝ) ≤ 5 / (2 * ‖⟪m, s⟫_ℂ‖) ∧
      (‖⟪m, s⟫_ℂ‖ ≤ 1 / 5 → ((2 * p + 1 : ℕ) : ℝ) ≤ 2 / ‖⟪m, s⟫_ℂ‖) ∧
      m = Complex.exp (-Complex.I * (γ : ℂ)) •
        Matrix.toEuclideanLin (groverPhaseProd s m β) s := by
  set x : ℝ := ‖⟪m, s⟫_ℂ‖
  set θ : ℝ := Real.arcsin x
  have hlt1 : x < 1 := by linarith
  have hθ0 : 0 < θ := Real.arcsin_pos.mpr hpos
  have hθ_le : θ ≤ Real.pi / 6 := by
    have hpi6 : Real.arcsin (1 / 2) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])]
    rw [← hpi6]
    exact Real.arcsin_le_arcsin hle
  have hγ_eq : min (2 * Real.arcsin ‖⟪m, s⟫_ℂ‖) (Real.pi - 2 * Real.arcsin ‖⟪m, s⟫_ℂ‖) =
      2 * θ := min_eq_left (by linarith)
  have hsin_le_θ : x ≤ θ := by
    have h1 := Real.sin_le hθ0.le
    rwa [Real.sin_arcsin (by linarith) hlt1.le] at h1
  by_cases hθ_eq : θ = Real.pi / 6
  · have hx_eq : x = 1 / 2 := by
      have := congrArg Real.sin hθ_eq
      rwa [Real.sin_arcsin (by linarith) hlt1.le, Real.sin_pi_div_six] at this
    obtain ⟨γ, β, heq⟩ := groverPhaseProd_of_angle_chain hs hm hpos hlt1
      (k := 0) (fun _ ↦ Real.pi / 3)
      (by linarith [hθ_eq])
      (by rw [hγ_eq, hθ_eq]; ring)
      (fun _ _ ↦ ⟨by positivity, by linarith [Real.pi_pos]⟩)
      (fun j hj ↦ absurd hj (Nat.not_lt_zero j))
    refine ⟨1, γ, β, le_rfl, ?_, ?_, ?_, heq⟩
    · rw [hx_eq]; norm_num
    · rw [hx_eq]; norm_num
    · intro h5; linarith
  · have hθ_lt : θ < Real.pi / 6 := lt_of_le_of_ne hθ_le hθ_eq
    by_cases hθ8 : Real.pi / 8 ≤ θ
    · -- `θ ∈ [π/8, π/6)`: `p = 2` (1 step `φ₀ → 2θ`, 1 step `2θ → 0`).
      let φ : ℕ → ℝ := fun j ↦ if j = 0 then Real.pi / 2 - θ else 2 * θ
      obtain ⟨γ, β, heq⟩ := groverPhaseProd_of_angle_chain hs hm hpos hlt1
        (k := 1) φ rfl (by simp [φ, hγ_eq])
        (fun j hj ↦ by
          interval_cases j <;> simp only [φ, ↓reduceIte, one_ne_zero] <;>
            constructor <;> linarith)
        (fun j hj ↦ by
          have hj0 : j = 0 := Nat.lt_one_iff.mp hj
          subst hj0
          simp only [φ, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, hγ_eq]
          constructor
          · rw [abs_le]; constructor <;> linarith
          · exact le_min (by linarith) (by linarith))
      refine ⟨2, γ, β, by omega, ?_, ?_, ?_, heq⟩
      · rw [le_div_iff₀ hpos]; push_cast; linarith
      · rw [le_div_iff₀ (by positivity)]; push_cast; linarith
      · intro h5
        have hsin8 : (1 / 5 : ℝ) < Real.sin (Real.pi / 8) := by
          have h2 : (3 : ℝ) < Real.pi := Real.pi_gt_three
          have h3 : (3 / 8 : ℝ) < Real.pi / 8 := by linarith
          have h4 := Real.sin_gt_sub_cube (by positivity : (0 : ℝ) < Real.pi / 8)
          have h5' : Real.pi / 8 - (Real.pi / 8) ^ 3 / 6 > 1 / 5 := by
            have h6 : Real.pi / 8 < 1 / 2 := by linarith [Real.pi_lt_four]
            have hcube : (Real.pi / 8) ^ 3 < 1 / 8 := by nlinarith [sq_nonneg (Real.pi / 8)]
            linarith
          linarith
        have hsin_le : Real.sin (Real.pi / 8) ≤ x := by
          have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hθ8
          rwa [Real.sin_arcsin (by linarith) hlt1.le] at this
        linarith
    · -- `θ ∈ (0, π/8)`: step down by `2θ` `k` times into `[2θ, 4θ]`, then 1 step to `2θ`, 1 to `0`.
      push Not at hθ8
      set k : ℕ := Nat.floor ((Real.pi / 2 - 3 * θ) / (2 * θ))
      have hk_nonneg : 0 ≤ (Real.pi / 2 - 3 * θ) / (2 * θ) :=
        div_nonneg (by linarith) (by positivity)
      have hk_le : (k : ℝ) ≤ (Real.pi / 2 - 3 * θ) / (2 * θ) := Nat.floor_le hk_nonneg
      have hmul_le : (k : ℝ) * (2 * θ) ≤ Real.pi / 2 - 3 * θ :=
        (le_div_iff₀ (by positivity)).mp hk_le
      have hmul_gt : Real.pi / 2 - 5 * θ < (k : ℝ) * (2 * θ) := by
        have h1 : (Real.pi / 2 - 3 * θ) / (2 * θ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 := (div_lt_iff₀ (by positivity)).mp h1
        linarith
      let φ : ℕ → ℝ := fun j ↦ if j ≤ k then Real.pi / 2 - (2 * (j : ℝ) + 1) * θ else 2 * θ
      obtain ⟨γ, β, heq⟩ := groverPhaseProd_of_angle_chain hs hm hpos hlt1
        (k := k + 1) φ
        (by simp [φ, θ, x])
        (by simp [φ, hγ_eq])
        (fun j hj ↦ by
          by_cases hjk : j ≤ k
          · simp only [φ, hjk, ↓reduceIte]
            have hj_le : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
            constructor <;> nlinarith
          · simp only [φ, hjk, ↓reduceIte]
            constructor <;> linarith)
        (fun j hj ↦ by
          rw [hγ_eq]
          by_cases hjk : j < k
          · have h1 : j ≤ k := hjk.le
            have h2 : j + 1 ≤ k := hjk
            simp only [φ, h1, h2, ↓reduceIte]
            have hdiff : Real.pi / 2 - (2 * (j : ℝ) + 1) * θ - 2 * θ =
                Real.pi / 2 - (2 * ((j + 1 : ℕ) : ℝ) + 1) * θ := by push_cast; ring
            have hj_le : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h2
            have hnonneg : 0 ≤ Real.pi / 2 - (2 * ((j + 1 : ℕ) : ℝ) + 1) * θ := by
              push_cast; nlinarith
            rw [hdiff, abs_of_nonneg hnonneg]
            refine ⟨le_rfl, le_min (by push_cast; linarith) (by push_cast; nlinarith)⟩
          · have hjeq : j = k := by omega
            subst hjeq
            simp only [φ, le_rfl, ↓reduceIte, show ¬ (k + 1 ≤ k) by omega]
            constructor
            · rw [abs_le]; constructor <;> linarith
            · exact le_min (by linarith) (by linarith))
      have hp_bound : ((k + 2 : ℕ) : ℝ) ≤ Real.pi / (4 * θ) + 1 / 2 := by
        have h1 : (k : ℝ) ≤ Real.pi / (4 * θ) - 3 / 2 := by
          have : (Real.pi / 2 - 3 * θ) / (2 * θ) = Real.pi / (4 * θ) - 3 / 2 := by
            field_simp; ring
          linarith
        push_cast; linarith
      have hp_inv : ((k + 2 : ℕ) : ℝ) ≤ 1 / x := by
        have hpi4 : Real.pi / (4 * θ) ≤ Real.pi / (4 * x) :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
        have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
        have hx_lt : x < 0.4 := by
          have h1 : x < Real.pi / 8 := lt_of_le_of_lt hsin_le_θ hθ8
          linarith [Real.pi_lt_d2]
        have hmain : Real.pi / (4 * x) + 1 / 2 ≤ 1 / x := by
          rw [div_add_div _ _ (by positivity) (by norm_num), div_le_div_iff₀ (by positivity) hpos]
          nlinarith
        linarith
      refine ⟨k + 2, γ, β, by omega, hp_inv, ?_, ?_, heq⟩
      · have h2p : ((2 * (k + 2) + 1 : ℕ) : ℝ) ≤ 2 / x + 1 := by
          have hcast : ((2 * (k + 2) + 1 : ℕ) : ℝ) = 2 * ((k + 2 : ℕ) : ℝ) + 1 := by
            push_cast; ring
          have h2x : 2 * (1 / x) = 2 / x := by ring
          linarith
        have h1 : 2 / x + 1 ≤ 5 / (2 * x) := by
          rw [show (2 : ℝ) / x + 1 = (2 + x) / x by field_simp,
            div_le_div_iff₀ hpos (by positivity)]
          nlinarith
        linarith
      · intro h5
        have h2p : ((2 * (k + 2) + 1 : ℕ) : ℝ) ≤ Real.pi / (2 * x) + 2 := by
          have hpi2 : Real.pi / (2 * θ) ≤ Real.pi / (2 * x) :=
            div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
          have hhalf : 2 * (Real.pi / (4 * θ)) = Real.pi / (2 * θ) := by ring
          have hcast : ((2 * (k + 2) + 1 : ℕ) : ℝ) = 2 * ((k + 2 : ℕ) : ℝ) + 1 := by
            push_cast; ring
          linarith
        have hmain : Real.pi / (2 * x) + 2 ≤ 2 / x := by
          have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
          rw [show Real.pi / (2 * x) + 2 = (Real.pi + 4 * x) / (2 * x) by field_simp; ring,
            div_le_div_iff₀ (by positivity) hpos]
          nlinarith
        linarith

/-- **Sharp Repaired Lemma 1 (`√3 / 2 ≤ |⟨m|s⟩| < 1`)**: `p = 2` steps always suffice. -/
theorem lemma1_of_ge_sqrt_three_div_two {V : Type*} [Fintype V] [DecidableEq V]
    {s m : EuclideanSpace ℂ V} (hs : ‖s‖ = 1) (hm : ‖m‖ = 1)
    (hge : Real.sqrt 3 / 2 ≤ ‖⟪m, s⟫_ℂ‖) (hlt : ‖⟪m, s⟫_ℂ‖ < 1) :
    ∃ (γ : ℝ) (β : Fin 2 → ℝ),
      m = Complex.exp (-Complex.I * (γ : ℂ)) •
        Matrix.toEuclideanLin (groverPhaseProd s m β) s := by
  set x : ℝ := ‖⟪m, s⟫_ℂ‖
  set θ : ℝ := Real.arcsin x
  have hpos : 0 < x := lt_of_lt_of_le (by positivity) hge
  have hθ_ge : Real.pi / 3 ≤ θ := by
    have hpi3 : Real.arcsin (Real.sqrt 3 / 2) = Real.pi / 3 := by
      rw [← Real.sin_pi_div_three, Real.arcsin_sin (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])]
    rw [← hpi3]
    exact Real.arcsin_le_arcsin hge
  have hθ1 : θ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hlt
  have hγ_eq : min (2 * Real.arcsin ‖⟪m, s⟫_ℂ‖) (Real.pi - 2 * Real.arcsin ‖⟪m, s⟫_ℂ‖) =
      Real.pi - 2 * θ := min_eq_right (by linarith)
  let φ : ℕ → ℝ := fun j ↦ if j = 0 then Real.pi / 2 - θ else Real.pi - 2 * θ
  exact groverPhaseProd_of_angle_chain hs hm hpos hlt
    (k := 1) φ rfl (by simp [φ, hγ_eq])
    (fun j hj ↦ by
      interval_cases j <;> simp only [φ, ↓reduceIte, one_ne_zero] <;> constructor <;> linarith)
    (fun j hj ↦ by
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      simp only [φ, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, hγ_eq]
      constructor
      · rw [abs_le]; constructor <;> linarith
      · exact le_min (by linarith) (by linarith))

/-- **Quantitative Repaired Lemma 1 away from `1 / √2`**: whenever
`δ ≤ |‖⟪m, s⟫_ℂ‖² - 1 / 2|` (`δ > 0`), exact preparation holds with explicit uniform bound
`2p + 1 ≤ (π / (3 δ) + 5) / ‖⟪m, s⟫_ℂ‖`. -/
theorem lemma1_of_bounded_away_from_inv_sqrt_two {V : Type*} [Fintype V] [DecidableEq V]
    {s m : EuclideanSpace ℂ V} (hs : ‖s‖ = 1) (hm : ‖m‖ = 1)
    (hpos : 0 < ‖⟪m, s⟫_ℂ‖) {δ : ℝ} (hδ : 0 < δ)
    (haway : δ ≤ |‖⟪m, s⟫_ℂ‖ ^ 2 - 1 / 2|) :
    ∃ (p : ℕ) (γ : ℝ) (β : Fin p → ℝ),
      1 ≤ p ∧
      ((2 * p + 1 : ℕ) : ℝ) ≤ (Real.pi / (3 * δ) + 5) / ‖⟪m, s⟫_ℂ‖ ∧
      m = Complex.exp (-Complex.I * (γ : ℂ)) •
        Matrix.toEuclideanLin (groverPhaseProd s m β) s := by
  set x : ℝ := ‖⟪m, s⟫_ℂ‖
  have hle1 : x ≤ 1 := inner_norm_le_one hs hm
  have hpi3 : 0 < Real.pi / (3 * δ) := by positivity
  by_cases hx1 : x = 1
  · obtain ⟨γ, heq⟩ := lemma1_of_eq_one hs hm hx1
    refine ⟨1, γ, fun _ ↦ 0, le_rfl, ?_, heq⟩
    rw [hx1, div_one]; norm_num; linarith
  · have hlt1 : x < 1 := lt_of_le_of_ne hle1 hx1
    by_cases hx_lo : x ≤ 1 / 2
    · obtain ⟨p, γ, β, hp1, _, h2p, _, heq⟩ := lemma1_of_le_half hs hm hpos hx_lo
      refine ⟨p, γ, β, hp1, h2p.trans ?_, heq⟩
      rw [show (5 : ℝ) / (2 * x) = (5 / 2 : ℝ) / x by ring]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
    · by_cases hx_hi : Real.sqrt 3 / 2 ≤ x
      · obtain ⟨γ, β, heq⟩ := lemma1_of_ge_sqrt_three_div_two hs hm hx_hi hlt1
        refine ⟨2, γ, β, by omega, ?_, heq⟩
        rw [le_div_iff₀ hpos]; norm_num; nlinarith
      · push Not at hx_lo hx_hi
        have hne : x ≠ (Real.sqrt 2)⁻¹ := fun heq ↦ by
          have hx2 : x ^ 2 = 1 / 2 := by
            rw [heq, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
          rw [hx2, sub_self, abs_zero] at haway; linarith
        set θ : ℝ := Real.arcsin x
        have hθ_gt : Real.pi / 6 < θ := by
          have hpi6 : Real.arcsin (1 / 2) = Real.pi / 6 := by
            rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos])
              (by linarith [Real.pi_pos])]
          exact hpi6 ▸ Real.arcsin_lt_arcsin (by linarith) hx_lo hlt1.le
        have hθ_lt : θ < Real.pi / 3 := by
          have hpi3' : Real.arcsin (Real.sqrt 3 / 2) = Real.pi / 3 := by
            rw [← Real.sin_pi_div_three, Real.arcsin_sin (by linarith [Real.pi_pos])
              (by linarith [Real.pi_pos])]
          exact hpi3' ▸ Real.arcsin_lt_arcsin (by linarith) hx_hi (by
            have : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
            linarith)
        have hθ_ne : θ ≠ Real.pi / 4 := fun heq ↦ hne <| by
          have hs := congrArg Real.sin heq
          rw [Real.sin_arcsin (by linarith) hlt1.le, Real.sin_pi_div_four] at hs
          rw [hs]; have h2 : Real.sqrt 2 ≠ 0 := by positivity
          field_simp; rw [Real.sq_sqrt (by norm_num)]
        set γ₀ : ℝ := min (2 * θ) (Real.pi - 2 * θ)
        set η : ℝ := Real.pi / 2 - γ₀
        have hη_pos : 0 < η := by
          simp only [η, γ₀]; rcases lt_or_gt_of_ne hθ_ne with h | h
          · rw [min_eq_left (by linarith)]; linarith
          · rw [min_eq_right (by linarith)]; linarith
        have hη_lt : η < Real.pi / 6 := by
          simp only [η, γ₀]; rcases lt_or_gt_of_ne hθ_ne with h | h
          · rw [min_eq_left (by linarith)]; linarith
          · rw [min_eq_right (by linarith)]; linarith
        have hγ_pos : 0 < γ₀ := by
          simp only [γ₀]; exact lt_min (by linarith) (by linarith)
        have hγ_le : γ₀ ≤ Real.pi / 2 := min_two_mul_le_pi_div_two θ
        have hφ₀_ge : Real.pi / 6 < Real.pi / 2 - θ := by linarith
        have hφ₀_le : Real.pi / 2 - θ < Real.pi / 3 := by linarith
        set φ₀ : ℝ := Real.pi / 2 - θ
        set r : ℕ := Nat.floor (φ₀ / (2 * η))
        have hr_le_div : (r : ℝ) ≤ φ₀ / (2 * η) :=
          Nat.floor_le (div_nonneg (by linarith [hφ₀_ge]) (by positivity))
        have hr_le : (r : ℝ) * (2 * η) ≤ φ₀ := (le_div_iff₀ (by positivity)).mp hr_le_div
        have hr_gt : φ₀ - 2 * η < (r : ℝ) * (2 * η) := by
          have h1 := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one (φ₀ / (2 * η)))
          linarith
        let φ : ℕ → ℝ := fun j ↦
          if j ≤ 2 * r then
            if j % 2 = 0 then φ₀ - ((j / 2 : ℕ) : ℝ) * (2 * η)
            else Real.pi / 2 + η - (φ₀ - ((j / 2 : ℕ) : ℝ) * (2 * η))
          else γ₀
        obtain ⟨γ, β, heq⟩ := groverPhaseProd_of_angle_chain hs hm hpos hlt1
          (k := 2 * r + 1) φ (by simp [φ, φ₀, θ, x]) (by simp [φ, γ₀, θ, x])
          (fun j _ ↦ by
            by_cases hjr : j ≤ 2 * r
            · simp only [φ, hjr, ↓reduceIte]
              have hdiv_le : ((j / 2 : ℕ) : ℝ) ≤ (r : ℝ) := by
                exact_mod_cast (by omega : j / 2 ≤ r)
              by_cases hev : j % 2 = 0
              · simp only [hev, ↓reduceIte]
                exact ⟨by nlinarith [hr_le, hη_pos], by nlinarith [hφ₀_le, hη_pos, Real.pi_pos]⟩
              · simp only [hev, ↓reduceIte]
                have hdiv_lt : ((j / 2 : ℕ) : ℝ) + 1 ≤ (r : ℝ) := by
                  exact_mod_cast (by omega : j / 2 + 1 ≤ r)
                exact ⟨by nlinarith [hφ₀_le, hη_pos, Real.pi_pos], by nlinarith [hr_le, hη_pos]⟩
            · simp only [φ, hjr, ↓reduceIte]; exact ⟨hγ_pos.le, hγ_le⟩)
          (fun j hj ↦ by
            change |φ j - γ₀| ≤ φ (j + 1) ∧ φ (j + 1) ≤ min (φ j + γ₀) (Real.pi - (φ j + γ₀))
            by_cases hjr : j < 2 * r
            · have hj1 : j ≤ 2 * r := hjr.le; have hj2 : j + 1 ≤ 2 * r := hjr
              simp only [φ, hj1, hj2, ↓reduceIte]
              have hdiv_lt : ((j / 2 : ℕ) : ℝ) + 1 ≤ (r : ℝ) := by
                exact_mod_cast (by omega : j / 2 + 1 ≤ r)
              set cur : ℝ := φ₀ - ((j / 2 : ℕ) : ℝ) * (2 * η)
              have hcur : 2 * η ≤ cur ∧ cur ≤ φ₀ := ⟨by nlinarith, by nlinarith [hη_pos]⟩
              have hsum_id : γ₀ + η = Real.pi / 2 := by dsimp only [η]; ring
              by_cases hev : j % 2 = 0
              · have hodd : ¬ (j + 1) % 2 = 0 := by omega
                simp only [hev, hodd, show (j + 1) / 2 = j / 2 by omega, ↓reduceIte]
                exact ⟨by rw [abs_le]; constructor <;>
                  linarith [hcur.1, hcur.2, hsum_id, hφ₀_le, Real.pi_pos],
                  le_min (by linarith [hcur.1, hsum_id]) (by linarith [hcur.2, hsum_id])⟩
              · have hev' : (j + 1) % 2 = 0 := by omega
                simp only [hev, hev', show (j + 1) / 2 = j / 2 + 1 by omega, ↓reduceIte]
                rw [show φ₀ - ((j / 2 + 1 : ℕ) : ℝ) * (2 * η) = cur - 2 * η by
                  simp only [cur]; push_cast; ring]
                exact ⟨by rw [show Real.pi / 2 + η - cur - γ₀ = 2 * η - cur by linarith [hsum_id],
                  abs_of_nonpos (by linarith [hcur.1])]; linarith [hcur.1],
                  le_min (by linarith [hcur.1, hsum_id]) (by linarith [hcur.2, hsum_id])⟩
            · have hjeq : j = 2 * r := by omega
              subst hjeq
              simp only [φ, le_rfl, ↓reduceIte, Nat.mul_mod_right,
                show ¬ (2 * r + 1 ≤ 2 * r) by omega, show 2 * r / 2 = r by omega]
              set cur : ℝ := φ₀ - (r : ℝ) * (2 * η)
              have hcur : 0 ≤ cur ∧ cur < 2 * η := ⟨by linarith, by linarith⟩
              have hsum_id : γ₀ + η = Real.pi / 2 := by dsimp only [η]; ring
              exact ⟨by rw [abs_le]; constructor <;> linarith [hcur.1, hcur.2, hsum_id, hη_lt],
                le_min (by linarith [hcur.1]) (by linarith [hcur.2, hsum_id])⟩)
        have hη_abs : η = |Real.pi / 2 - 2 * θ| := by
          rcases le_total (2 * θ) (Real.pi - 2 * θ) with h | h
          · rw [show η = Real.pi / 2 - min (2 * θ) (Real.pi - 2 * θ) from rfl,
              min_eq_left h, abs_of_nonneg (by linarith)]
          · rw [show η = Real.pi / 2 - min (2 * θ) (Real.pi - 2 * θ) from rfl, min_eq_right h,
              show Real.pi / 2 - (Real.pi - 2 * θ) = 2 * θ - Real.pi / 2 by ring,
              abs_of_nonpos (by linarith)]; ring
        have hcos2 : Real.cos (2 * θ) = -2 * (x ^ 2 - 1 / 2) := by
          rw [Real.cos_two_mul, Real.cos_sq', Real.sin_arcsin (by linarith) hlt1.le]; ring
        have hη_ge : 2 * δ ≤ η := by
          calc 2 * δ ≤ 2 * |x ^ 2 - 1 / 2| := by linarith
            _ = |Real.cos (2 * θ)| := by rw [hcos2, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
            _ = |Real.sin (Real.pi / 2 - 2 * θ)| := by rw [Real.sin_pi_div_two_sub]
            _ ≤ |Real.pi / 2 - 2 * θ| := Real.abs_sin_le_abs
            _ = η := hη_abs.symm
        have hr_bd : (r : ℝ) ≤ Real.pi / (12 * δ) := by
          calc (r : ℝ) ≤ φ₀ / (2 * η) := hr_le_div
            _ ≤ (Real.pi / 3) / (2 * (2 * δ)) :=
                div_le_div₀ (by positivity) hφ₀_le.le (by positivity) (by linarith)
            _ = Real.pi / (12 * δ) := by ring
        have h4r : 4 * (r : ℝ) + 5 ≤ Real.pi / (3 * δ) + 5 := by
          calc 4 * (r : ℝ) + 5 ≤ 4 * (Real.pi / (12 * δ)) + 5 := by linarith
            _ = Real.pi / (3 * δ) + 5 := by ring
        refine ⟨2 * r + 2, γ, β, by omega, ?_, heq⟩
        rw [show ((2 * (2 * r + 2) + 1 : ℕ) : ℝ) = 4 * (r : ℝ) + 5 by push_cast; ring,
          le_div_iff₀ hpos]
        exact (mul_le_mul h4r hlt1.le hpos.le (by linarith)).trans_eq (mul_one _)

/-- **General Repaired Lemma 1 (`|⟨m|s⟩| ∈ (0, 1] \ {1 / √2}`)**: exact deterministic search
holds for every non-singular overlap. -/
theorem lemma1_of_ne_inv_sqrt_two {V : Type*} [Fintype V] [DecidableEq V]
    {s m : EuclideanSpace ℂ V} (hs : ‖s‖ = 1) (hm : ‖m‖ = 1)
    (hpos : 0 < ‖⟪m, s⟫_ℂ‖) (hne : ‖⟪m, s⟫_ℂ‖ ≠ (Real.sqrt 2)⁻¹) :
    ∃ (p : ℕ) (γ : ℝ) (β : Fin p → ℝ),
      1 ≤ p ∧
      m = Complex.exp (-Complex.I * (γ : ℂ)) •
        Matrix.toEuclideanLin (groverPhaseProd s m β) s := by
  have hδ : 0 < |‖⟪m, s⟫_ℂ‖ ^ 2 - 1 / 2| := abs_pos.mpr fun h0 ↦ hne <| by
    have hsq : ‖⟪m, s⟫_ℂ‖ ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; linarith
    have hpos2 : 0 < ‖⟪m, s⟫_ℂ‖ + (Real.sqrt 2)⁻¹ := by positivity
    nlinarith
  obtain ⟨p, γ, β, hp1, _, heq⟩ :=
    lemma1_of_bounded_away_from_inv_sqrt_two hs hm hpos hδ le_rfl
  exact ⟨p, γ, β, hp1, heq⟩

/-- **Complete iff characterization of Lemma 1 (`main.tex:100-105`)**:
For any unit states `s, m` with `0 < ‖⟪m, s⟫_ℂ‖`, deterministic preparation by
`∏_{k=1}^p U₁(π) U₂(β_k)` succeeds if and only if `‖⟪m, s⟫_ℂ‖ ≠ 1 / √2`. -/
theorem lemma1_iff_ne_inv_sqrt_two {V : Type*} [Fintype V] [DecidableEq V]
    {s m : EuclideanSpace ℂ V} (hs : ‖s‖ = 1) (hm : ‖m‖ = 1)
    (hpos : 0 < ‖⟪m, s⟫_ℂ‖) :
    (∃ (p : ℕ) (γ : ℝ) (β : Fin p → ℝ),
      m = Complex.exp (-Complex.I * (γ : ℂ)) •
        Matrix.toEuclideanLin (groverPhaseProd s m β) s) ↔
    ‖⟪m, s⟫_ℂ‖ ≠ (Real.sqrt 2)⁻¹ := by
  constructor
  · rintro ⟨p, γ, β, heq⟩ hbad
    exact lemma1_impossible_of_inner_eq_inv_sqrt_two hs hm hbad p γ β heq
  · intro hne
    obtain ⟨p, γ, β, _, heq⟩ := lemma1_of_ne_inv_sqrt_two hs hm hpos hne
    exact ⟨p, γ, β, heq⟩

/-! ### 4. Dual Form (for Eqs. (5), (7), (10)) and Quarter-Turn `1 / √2` Bypass -/

/-- Dual alternating product `∏_{k=1}^p U₂(θ_k) R` where `U₂(θ) = phaseOp w₀ θ` and `R` acts
as `2|w₁⟩⟨w₁| - I` on `span{w₀, w₁}` (matching Eqs. (5), (7), and (10) of `main.tex`). -/
theorem dual_of_groverPhaseProd {V : Type*} [Fintype V] [DecidableEq V]
    {w₀ w₁ : EuclideanSpace ℂ V} (hw₀ : ‖w₀‖ = 1) (hw₁ : ‖w₁‖ = 1)
    {R : Matrix V V ℂ}
    (hR_w₁ : Matrix.toEuclideanLin R w₁ = w₁)
    (hR_w₀ : Matrix.toEuclideanLin R w₀ = (2 * ⟪w₁, w₀⟫_ℂ) • w₁ - w₀)
    {p : ℕ} {γ : ℝ} {β : Fin p → ℝ}
    (h : w₀ = Complex.exp (-Complex.I * (γ : ℂ)) •
      Matrix.toEuclideanLin (groverPhaseProd w₁ w₀ β) w₁) :
    w₁ = Complex.exp (-Complex.I * ((-γ + (p : ℝ) * Real.pi : ℝ) : ℂ)) •
      Matrix.toEuclideanLin
        (finProd fun k : Fin p ↦ phaseOp w₀ (-β k.rev) * R) w₀ := by
  have hR_eq_on_span : ∀ a b : ℂ,
      Matrix.toEuclideanLin R (a • w₀ + b • w₁) =
        -(Matrix.toEuclideanLin (phaseOp w₁ Real.pi) (a • w₀ + b • w₁)) := by
    intro a b
    have hw₁₁ : ⟪w₁, w₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hw₁]; norm_num
    rw [map_add, map_smul, map_smul, hR_w₀, hR_w₁, phaseOp_pi, map_sub, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin_one_apply,
      toEuclideanLin_rankOneOp, inner_add_right, inner_smul_right, inner_smul_right, hw₁₁,
      mul_one]
    ext i
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_neg,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hU_unit := groverPhaseProd_unitary hw₁ hw₀ β
  have hadj : w₁ = Complex.exp (-Complex.I * ((-γ : ℝ) : ℂ)) •
      Matrix.toEuclideanLin
        (finProd fun k : Fin p ↦ phaseOp w₀ (-β k.rev) * phaseOp w₁ Real.pi) w₀ := by
    rw [← groverPhaseProd_conjTranspose]
    nth_rw 2 [h]
    rw [map_smul, smul_smul, ← toEuclideanLin_mul_apply, hU_unit.2, toEuclideanLin_one_apply,
      ← Complex.exp_add]
    have h0 : -Complex.I * ((-γ : ℝ) : ℂ) + -Complex.I * (γ : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_smul]
  -- Each `phaseOp w₀ θ * R` differs from `phaseOp w₀ θ * phaseOp w₁ π` by `-1` on `span{w₀, w₁}`.
  have hspan_act : ∀ (q : ℕ) (θs : Fin q → ℝ) (a b : ℂ),
      ∃ a' b' : ℂ,
        Matrix.toEuclideanLin (finProd fun k ↦ phaseOp w₀ (θs k) * phaseOp w₁ Real.pi)
            (a • w₀ + b • w₁) = a' • w₀ + b' • w₁ ∧
        Matrix.toEuclideanLin (finProd fun k ↦ phaseOp w₀ (θs k) * R) (a • w₀ + b • w₁) =
          ((-1 : ℂ) ^ q) •
            Matrix.toEuclideanLin (finProd fun k ↦ phaseOp w₀ (θs k) * phaseOp w₁ Real.pi)
              (a • w₀ + b • w₁) := by
    intro q
    induction q with
    | zero =>
      intro θs a b
      exact ⟨a, b, by rw [finProd_zero, toEuclideanLin_one_apply],
        by simp [finProd_zero]⟩
    | succ q ih =>
      intro θs a b
      obtain ⟨a₁, b₁, hspan₁, hsign₁⟩ := ih (fun k ↦ θs k.succ) a b
      have hphase_span : ∀ c d : ℂ, ∃ c' d' : ℂ,
          Matrix.toEuclideanLin (phaseOp w₀ (θs 0)) (c • w₀ + d • w₁) = c' • w₀ + d' • w₁ := by
        intro c d
        rw [toEuclideanLin_phaseOp]
        refine ⟨c - (1 - Complex.exp (-Complex.I * (θs 0 : ℂ))) * ⟪w₀, c • w₀ + d • w₁⟫_ℂ, d, ?_⟩
        ext i
        simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hpi_span : ∃ c d : ℂ,
          Matrix.toEuclideanLin (phaseOp w₁ Real.pi) (a₁ • w₀ + b₁ • w₁) = c • w₀ + d • w₁ := by
        rw [toEuclideanLin_phaseOp]
        refine ⟨a₁, b₁ - (1 - Complex.exp (-Complex.I * (Real.pi : ℂ))) *
          ⟪w₁, a₁ • w₀ + b₁ • w₁⟫_ℂ, ?_⟩
        ext i
        simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      obtain ⟨c, d, hcd⟩ := hpi_span
      obtain ⟨c', d', hc'd'⟩ := hphase_span c d
      refine ⟨c', d', ?_, ?_⟩
      · rw [finProd_succ, toEuclideanLin_mul_apply, hspan₁, toEuclideanLin_mul_apply, hcd, hc'd']
      · rw [finProd_succ, finProd_succ, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
          hsign₁, map_smul, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hspan₁,
          hR_eq_on_span, smul_neg, map_neg, map_smul, pow_succ', mul_smul, neg_one_smul]
  obtain ⟨_, _, _, hsign⟩ := hspan_act p (fun k ↦ -β k.rev) 1 0
  simp only [one_smul, zero_smul, add_zero] at hsign
  have hneg1 : Complex.exp (-Complex.I * (((p : ℝ) * Real.pi : ℝ) : ℂ)) = (-1 : ℂ) ^ p := by
    have h1 : -Complex.I * (((p : ℝ) * Real.pi : ℝ) : ℂ) =
        (p : ℕ) * (-Complex.I * (Real.pi : ℂ)) := by push_cast; ring
    rw [h1, Complex.exp_nat_mul]
    congr 1
    rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hinv_sign : ((-1 : ℂ) ^ p) * ((-1 : ℂ) ^ p) = 1 := by
    rw [← mul_pow]; norm_num
  rw [hsign, smul_smul]
  have hsplit : Complex.exp (-Complex.I * ((-γ + (p : ℝ) * Real.pi : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((-γ : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (((p : ℝ) * Real.pi : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hsplit, hneg1, mul_assoc, hinv_sign, mul_one]
  exact hadj

/-- Dual form of repaired Lemma 1 for `0 < ‖⟪w₀, w₁⟫_ℂ‖ ≤ 1 / 2`. -/
theorem lemma1_dual_of_le_half {V : Type*} [Fintype V] [DecidableEq V]
    {w₀ w₁ : EuclideanSpace ℂ V} (hw₀ : ‖w₀‖ = 1) (hw₁ : ‖w₁‖ = 1)
    (hpos : 0 < ‖⟪w₀, w₁⟫_ℂ‖) (hle : ‖⟪w₀, w₁⟫_ℂ‖ ≤ 1 / 2)
    {R : Matrix V V ℂ}
    (hR_w₁ : Matrix.toEuclideanLin R w₁ = w₁)
    (hR_w₀ : Matrix.toEuclideanLin R w₀ = (2 * ⟪w₁, w₀⟫_ℂ) • w₁ - w₀) :
    ∃ (p : ℕ) (γ : ℝ) (θ : Fin p → ℝ),
      1 ≤ p ∧
      (p : ℝ) ≤ 1 / ‖⟪w₀, w₁⟫_ℂ‖ ∧
      ((2 * p + 1 : ℕ) : ℝ) ≤ 5 / (2 * ‖⟪w₀, w₁⟫_ℂ‖) ∧
      (‖⟪w₀, w₁⟫_ℂ‖ ≤ 1 / 5 → ((2 * p + 1 : ℕ) : ℝ) ≤ 2 / ‖⟪w₀, w₁⟫_ℂ‖) ∧
      w₁ = Complex.exp (-Complex.I * (γ : ℂ)) •
        Matrix.toEuclideanLin (finProd fun k : Fin p ↦ phaseOp w₀ (θ k) * R) w₀ := by
  obtain ⟨p, γ, β, hp1, hp_inv, h2p, h2p5, heq⟩ := lemma1_of_le_half hw₁ hw₀ hpos hle
  exact ⟨p, -γ + (p : ℝ) * Real.pi, fun k ↦ -β k.rev, hp1, hp_inv, h2p, h2p5,
    dual_of_groverPhaseProd hw₀ hw₁ hR_w₁ hR_w₀ heq⟩

/-- Dual form of repaired Lemma 1 for `√3 / 2 ≤ ‖⟪w₀, w₁⟫_ℂ‖ < 1` (`p = 2`). -/
theorem lemma1_dual_of_ge_sqrt_three_div_two {V : Type*} [Fintype V] [DecidableEq V]
    {w₀ w₁ : EuclideanSpace ℂ V} (hw₀ : ‖w₀‖ = 1) (hw₁ : ‖w₁‖ = 1)
    (hge : Real.sqrt 3 / 2 ≤ ‖⟪w₀, w₁⟫_ℂ‖) (hlt : ‖⟪w₀, w₁⟫_ℂ‖ < 1)
    {R : Matrix V V ℂ}
    (hR_w₁ : Matrix.toEuclideanLin R w₁ = w₁)
    (hR_w₀ : Matrix.toEuclideanLin R w₀ = (2 * ⟪w₁, w₀⟫_ℂ) • w₁ - w₀) :
    ∃ (γ : ℝ) (θ : Fin 2 → ℝ),
      w₁ = Complex.exp (-Complex.I * (γ : ℂ)) •
        Matrix.toEuclideanLin (finProd fun k : Fin 2 ↦ phaseOp w₀ (θ k) * R) w₀ := by
  obtain ⟨γ, β, heq⟩ := lemma1_of_ge_sqrt_three_div_two hw₁ hw₀ hge hlt
  exact ⟨-γ + (2 : ℝ) * Real.pi, fun k ↦ -β k.rev,
    dual_of_groverPhaseProd hw₀ hw₁ hR_w₁ hR_w₀ heq⟩

/-- Dual form of repaired Lemma 1 for every non-singular overlap `‖⟪w₀, w₁⟫_ℂ‖ ≠ 1 / √2`. -/
theorem lemma1_dual_of_ne_inv_sqrt_two {V : Type*} [Fintype V] [DecidableEq V]
    {w₀ w₁ : EuclideanSpace ℂ V} (hw₀ : ‖w₀‖ = 1) (hw₁ : ‖w₁‖ = 1)
    (hpos : 0 < ‖⟪w₀, w₁⟫_ℂ‖) (hne : ‖⟪w₀, w₁⟫_ℂ‖ ≠ (Real.sqrt 2)⁻¹)
    {R : Matrix V V ℂ}
    (hR_w₁ : Matrix.toEuclideanLin R w₁ = w₁)
    (hR_w₀ : Matrix.toEuclideanLin R w₀ = (2 * ⟪w₁, w₀⟫_ℂ) • w₁ - w₀) :
    ∃ (p : ℕ) (γ : ℝ) (θ : Fin p → ℝ),
      1 ≤ p ∧
      w₁ = Complex.exp (-Complex.I * (γ : ℂ)) •
        Matrix.toEuclideanLin (finProd fun k : Fin p ↦ phaseOp w₀ (θ k) * R) w₀ := by
  obtain ⟨p, γ, β, hp1, heq⟩ := lemma1_of_ne_inv_sqrt_two hw₁ hw₀ hpos hne
  exact ⟨p, -γ + (p : ℝ) * Real.pi, fun k ↦ -β k.rev, hp1,
    dual_of_groverPhaseProd hw₀ hw₁ hR_w₁ hR_w₀ heq⟩

/-- Dual form of repaired Lemma 1 away from `1 / √2`: whenever
`δ ≤ |‖⟪w₀, w₁⟫_ℂ‖² - 1 / 2|` (`δ > 0`), `2p + 1 ≤ (π / (3 δ) + 5) / ‖⟪w₀, w₁⟫_ℂ‖`. -/
theorem lemma1_dual_of_bounded_away_from_inv_sqrt_two {V : Type*} [Fintype V] [DecidableEq V]
    {w₀ w₁ : EuclideanSpace ℂ V} (hw₀ : ‖w₀‖ = 1) (hw₁ : ‖w₁‖ = 1)
    (hpos : 0 < ‖⟪w₀, w₁⟫_ℂ‖) {δ : ℝ} (hδ : 0 < δ)
    (haway : δ ≤ |‖⟪w₀, w₁⟫_ℂ‖ ^ 2 - 1 / 2|)
    {R : Matrix V V ℂ}
    (hR_w₁ : Matrix.toEuclideanLin R w₁ = w₁)
    (hR_w₀ : Matrix.toEuclideanLin R w₀ = (2 * ⟪w₁, w₀⟫_ℂ) • w₁ - w₀) :
    ∃ (p : ℕ) (γ : ℝ) (θ : Fin p → ℝ),
      1 ≤ p ∧
      ((2 * p + 1 : ℕ) : ℝ) ≤ (Real.pi / (3 * δ) + 5) / ‖⟪w₀, w₁⟫_ℂ‖ ∧
      w₁ = Complex.exp (-Complex.I * (γ : ℂ)) •
        Matrix.toEuclideanLin (finProd fun k : Fin p ↦ phaseOp w₀ (θ k) * R) w₀ := by
  obtain ⟨p, γ, β, hp1, hbd, heq⟩ :=
    lemma1_of_bounded_away_from_inv_sqrt_two hw₁ hw₀ hpos hδ haway
  exact ⟨p, -γ + (p : ℝ) * Real.pi, fun k ↦ -β k.rev, hp1, hbd,
    dual_of_groverPhaseProd hw₀ hw₁ hR_w₁ hR_w₀ heq⟩

/-- **Long's 1-step quarter-turn bypass at `|⟨w₀|w₁⟩| = 1 / √2`**: if `e₁, e₂` are orthonormal,
`w₀ = (1/√2)(e₁ + e₂)`, and `W` acts as `W e₁ = e₁` and `W e₂ = -i e₂`, then a single call
`phaseOp w₀ (-π/2) * W` prepares `e₁` up to global phase `e^{i π / 4}`. -/
theorem long_one_step_inv_sqrt_two {V : Type*} [Fintype V] [DecidableEq V]
    {e₁ e₂ w₀ : EuclideanSpace ℂ V}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℂ = 0)
    (hw₀ : w₀ = ((Real.sqrt 2)⁻¹ : ℂ) • e₁ + ((Real.sqrt 2)⁻¹ : ℂ) • e₂)
    {W : Matrix V V ℂ}
    (hWe₁ : Matrix.toEuclideanLin W e₁ = e₁)
    (hWe₂ : Matrix.toEuclideanLin W e₂ = (-Complex.I) • e₂) :
    e₁ = Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) •
      Matrix.toEuclideanLin (phaseOp w₀ (-(Real.pi / 2)) * W) w₀ := by
  have he₁₁ : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₁]; norm_num
  have he₂₂ : ⟪e₂, e₂⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₂]; norm_num
  have he₂₁ : ⟪e₂, e₁⟫_ℂ = 0 := by rw [← inner_conj_symm, horth]; simp
  set r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hr2 : r ^ 2 = (2 : ℂ)⁻¹ := by
    simp only [r, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hsq2 : r * r = (2 : ℂ)⁻¹ := by rw [← sq, hr2]
  have hexp_half : Complex.exp (-Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = Complex.I := by
    rw [show -Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I by
      push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have hexp_quarter : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = r * (1 - Complex.I) := by
    rw [show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hcos_r : Real.cos (-(Real.pi / 4)) = (Real.sqrt 2)⁻¹ := by
      rw [Real.cos_neg, Real.cos_pi_div_four]; field_simp; rw [Real.sq_sqrt (by norm_num)]
    have hsin_r : Real.sin (-(Real.pi / 4)) = -(Real.sqrt 2)⁻¹ := by
      rw [Real.sin_neg, Real.sin_pi_div_four]; field_simp; rw [Real.sq_sqrt (by norm_num)]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_r, hsin_r, Complex.ofReal_neg,
      Complex.ofReal_inv]
    change r + (-r) * Complex.I = r * (1 - Complex.I); ring
  have hw₀' : w₀ = r • e₁ + r • e₂ := hw₀
  have hWw₀ : Matrix.toEuclideanLin W w₀ = r • e₁ + (r * (-Complex.I)) • e₂ := by
    rw [hw₀', map_add, map_smul, map_smul, hWe₁, hWe₂, smul_smul]
  have hinner : ⟪w₀, Matrix.toEuclideanLin W w₀⟫_ℂ = (2 : ℂ)⁻¹ * (1 - Complex.I) := by
    rw [hWw₀, hw₀']
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      he₁₁, he₂₂, horth, he₂₁, mul_one, mul_zero, add_zero, zero_add]
    have hconj : starRingEnd ℂ r = r := by simp only [r, map_inv₀, Complex.conj_ofReal]
    rw [hconj]
    calc r * r + r * -Complex.I * r = (r * r) * (1 - Complex.I) := by ring
      _ = (2 : ℂ)⁻¹ * (1 - Complex.I) := by rw [hsq2]
  rw [toEuclideanLin_mul_apply, toEuclideanLin_phaseOp, hexp_half, hinner, hWw₀, hw₀', hexp_quarter]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ext i
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply, Pi.sub_apply,
    Pi.add_apply, smul_eq_mul]
  calc e₁.ofLp i = (r ^ 2 * 2) * e₁.ofLp i := by
        rw [hr2, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
    _ = r ^ 2 * ((1 - Complex.I) - (2 : ℂ)⁻¹ * (1 - 3 * Complex.I + 3 * Complex.I ^ 2 -
          Complex.I * Complex.I ^ 2)) * e₁.ofLp i + r ^ 2 * (1 - Complex.I) *
          (-Complex.I - (2 : ℂ)⁻¹ * (1 - 2 * Complex.I + Complex.I ^ 2)) * e₂.ofLp i := by
        rw [hI2]; ring
    _ = r * (1 - Complex.I) * (r * e₁.ofLp i + r * -Complex.I * e₂.ofLp i - (1 - Complex.I) *
          ((2 : ℂ)⁻¹ * (1 - Complex.I)) * (r * e₁.ofLp i + r * e₂.ofLp i)) := by ring
end Repairs
end Papers.arxiv_2307_16133
