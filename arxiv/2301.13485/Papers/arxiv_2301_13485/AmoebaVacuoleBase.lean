module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayan Banerjee, Rimika Jaiswal, Madhusudan
   Manjunath, Awadhesh Narayan, "A Tropical Geometric Approach To Exceptional Points",
   arXiv:2301.13485 (v3), https://arxiv.org/abs/2301.13485v3, DOI:
   https://doi.org/10.1073/pnas.2302572120. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13485.AmoebaRootCount

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Fig. 2a Balanced Three-Site Trimer Amoeba Vacuole (`φ = -π / 6`)

This module proves boundedness of the complementary component of the complex amoeba of the
balanced three-site trimer at `φ = -π / 6` containing the interior-lattice-point witness
`![0, -Real.log 2]` (for `κ = 1`), and provides the scaling helper used in `GainLossModels.lean`.
-/

public section

namespace Papers.arxiv_2301_13485

open scoped Polynomial Topology
open Complex
open Polynomial (X)

/-- Exact slope parameter `1 / √3 = -tan(-π / 6)` for the balanced trimer at `φ = -π / 6`. -/
noncomputable def sTrimer : ℝ := 1 / Real.sqrt 3

theorem sTrimer_def : sTrimer = 1 / Real.sqrt 3 := by rfl

/-- Explicit `κ = 1` bivariate characteristic polynomial of
`threeSiteAtBalanced 1 (-Real.pi / 6)`. -/
noncomputable def trimerF1 : MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.X 1) ^ 3 -
    MvPolynomial.C (((1 - sTrimer : ℝ) : ℂ)) * MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 2 -
    MvPolynomial.C (sTrimer : ℂ) * (MvPolynomial.X 0) ^ 2 * MvPolynomial.X 1 -
    MvPolynomial.C (Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ)) *
      MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C (((1 - sTrimer : ℝ) : ℂ)) * MvPolynomial.X 0

/-- Slice of `trimerF1` viewed as a univariate polynomial in `α` with fixed `λ = v`. -/
noncomputable def trimerPα (v : ℝ) : ℂ[X] :=
  Polynomial.C (-(sTrimer : ℂ) * (v : ℂ)) * X ^ 2 +
    Polynomial.C (((1 - sTrimer : ℝ) : ℂ) -
      Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (v : ℂ) -
      ((1 - sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2) * X +
    Polynomial.C ((v : ℂ) ^ 3)

/-- Slice of `trimerF1` viewed as a univariate polynomial in `λ` with fixed `α = u`. -/
noncomputable def trimerPLam (u : ℝ) : ℂ[X] :=
  X ^ 3 + Polynomial.C (-((1 - sTrimer : ℝ) : ℂ) * (u : ℂ)) * X ^ 2 +
    Polynomial.C (-(sTrimer : ℂ) * (u : ℂ) ^ 2 -
      Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (u : ℂ)) * X +
    Polynomial.C (((1 - sTrimer : ℝ) : ℂ) * (u : ℂ))

theorem trimerF1_def : trimerF1 =
    (MvPolynomial.X 1) ^ 3 -
      MvPolynomial.C (((1 - sTrimer : ℝ) : ℂ)) * MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 2 -
      MvPolynomial.C (sTrimer : ℂ) * (MvPolynomial.X 0) ^ 2 * MvPolynomial.X 1 -
      MvPolynomial.C (Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ)) *
        MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C (((1 - sTrimer : ℝ) : ℂ)) * MvPolynomial.X 0 := by rfl

theorem trimerPα_def (v : ℝ) : trimerPα v =
    Polynomial.C (-(sTrimer : ℂ) * (v : ℂ)) * X ^ 2 +
      Polynomial.C (((1 - sTrimer : ℝ) : ℂ) -
        Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (v : ℂ) -
        ((1 - sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2) * X +
      Polynomial.C ((v : ℂ) ^ 3) := by rfl

theorem trimerPLam_def (u : ℝ) : trimerPLam u =
    X ^ 3 + Polynomial.C (-((1 - sTrimer : ℝ) : ℂ) * (u : ℂ)) * X ^ 2 +
      Polynomial.C (-(sTrimer : ℂ) * (u : ℂ) ^ 2 -
        Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (u : ℂ)) * X +
      Polynomial.C (((1 - sTrimer : ℝ) : ℂ) * (u : ℂ)) := by rfl

private theorem trimerPα_eval (v : ℝ) (α : ℂ) :
    (trimerPα v).eval α = MvPolynomial.eval ![α, (v : ℂ)] trimerF1 := by
  simp only [trimerPα, trimerF1, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, map_add, map_sub, map_mul,
    map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private theorem trimerPLam_eval (u : ℝ) (lam : ℂ) :
    (trimerPLam u).eval lam = MvPolynomial.eval ![(u : ℂ), lam] trimerF1 := by
  simp only [trimerPLam, trimerF1, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, map_add, map_sub, map_mul,
    map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

theorem sqrt3_bounds : (1.73 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.74 := by
  refine ⟨?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem sqrt2_bounds : (1.41 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.42 := by
  refine ⟨?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem sTrimer_bounds : (0.57 : ℝ) < sTrimer ∧ sTrimer < 0.58 := by
  have ⟨h1, h2⟩ := sqrt3_bounds
  rw [sTrimer_def]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

theorem trimer_coeff11_bounds :
    (2.21 : ℝ) < Real.sqrt 2 * (1 + sTrimer) ∧ Real.sqrt 2 * (1 + sTrimer) < 2.25 := by
  have ⟨h2a, h2b⟩ := sqrt2_bounds
  have ⟨hsa, hsb⟩ := sTrimer_bounds
  refine ⟨?_, ?_⟩ <;> nlinarith

private theorem trimerF1_eval_ne_zero_of_notMem_amoeba {x : Fin 2 → ℝ}
    (hx : x ∉ Complex.amoeba trimerF1.polyZeroLocus) :
    (∀ z : ℂ, ‖z‖ = Real.exp (x 0) → (trimerPα (Real.exp (x 1))).eval z ≠ 0) ∧
    (∀ w : ℂ, ‖w‖ = Real.exp (x 1) → (trimerPLam (Real.exp (x 0))).eval w ≠ 0) := by
  refine ⟨fun z hz h0 ↦ ?_, fun w hw h0 ↦ ?_⟩
  · apply hx
    refine Complex.mem_amoeba_iff.mpr ⟨![z, (Real.exp (x 1) : ℂ)], ?_, ?_, ?_⟩
    · rw [MvPolynomial.mem_polyZeroLocus_iff, ← trimerPα_eval]; exact h0
    · intro i; fin_cases i
      · exact norm_pos_iff.mp (hz.symm ▸ Real.exp_pos _)
      · exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    · ext i; fin_cases i
      · simp [Complex.torusLog_apply, hz, Real.log_exp]
      · simp [Complex.torusLog_apply, Real.log_exp]
  · apply hx
    refine Complex.mem_amoeba_iff.mpr ⟨![(Real.exp (x 0) : ℂ), w], ?_, ?_, ?_⟩
    · rw [MvPolynomial.mem_polyZeroLocus_iff, ← trimerPLam_eval]; exact h0
    · intro i; fin_cases i
      · exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
      · exact norm_pos_iff.mp (hw.symm ▸ Real.exp_pos _)
    · ext i; fin_cases i
      · simp [Complex.torusLog_apply, Real.log_exp]
      · simp [Complex.torusLog_apply, hw, Real.log_exp]

theorem trimer_basepoint_spec :
    let x₀ : Fin 2 → ℝ := ![0, -Real.log 2]
    x₀ ∉ Complex.amoeba trimerF1.polyZeroLocus ∧
      countRootsInDisk (trimerPα (Real.exp (x₀ 1))) (Real.exp (x₀ 0)) = 1 ∧
      countRootsInDisk (trimerPLam (Real.exp (x₀ 0))) (Real.exp (x₀ 1)) = 1 := by
  intro x₀
  have hs := sTrimer_bounds
  have hc11 := trimer_coeff11_bounds
  have hx0 : Real.exp (x₀ 0) = 1 := by simp [x₀]
  have hx1 : Real.exp (x₀ 1) = 1 / 2 := by simp [x₀, Real.exp_neg, Real.exp_log]
  have hdom : ∀ α lam : ℂ, ‖α‖ = 1 → ‖lam‖ = 1 / 2 →
      ‖trimerF1.eval ![α, lam] -
        (-Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * α * lam)‖ <
      ‖-Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * α * lam‖ := by
    intro α lam hα hlam
    have hdiff : trimerF1.eval ![α, lam] -
        (-Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * α * lam) =
        lam ^ 3 - ((1 - sTrimer : ℝ) : ℂ) * α * lam ^ 2 - (sTrimer : ℂ) * α ^ 2 * lam +
          ((1 - sTrimer : ℝ) : ℂ) * α := by
      simp only [trimerF1, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_X,
        MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hdiff]
    have hnorm_rhs : ‖-Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * α * lam‖ =
        Real.sqrt 2 * (1 + sTrimer) * (1 / 2) := by
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (by linarith [hc11.1]), hα, hlam, mul_one]
    have hnorm_lhs : ‖lam ^ 3 - ((1 - sTrimer : ℝ) : ℂ) * α * lam ^ 2 -
        (sTrimer : ℂ) * α ^ 2 * lam + ((1 - sTrimer : ℝ) : ℂ) * α‖ ≤
        (1 / 2 : ℝ) ^ 3 + (1 - sTrimer) * 1 * (1 / 2) ^ 2 + sTrimer * 1 ^ 2 * (1 / 2) +
          (1 - sTrimer) * 1 := by
      have ht1 := norm_add_le (lam ^ 3 - ((1 - sTrimer : ℝ) : ℂ) * α * lam ^ 2 -
        (sTrimer : ℂ) * α ^ 2 * lam) (((1 - sTrimer : ℝ) : ℂ) * α)
      have ht2 := norm_sub_le (lam ^ 3 - ((1 - sTrimer : ℝ) : ℂ) * α * lam ^ 2)
        ((sTrimer : ℂ) * α ^ 2 * lam)
      have ht3 := norm_sub_le (lam ^ 3) (((1 - sTrimer : ℝ) : ℂ) * α * lam ^ 2)
      have hn1 : ‖lam ^ 3‖ = (1 / 2 : ℝ) ^ 3 := by rw [norm_pow, hlam]
      have hn2 : ‖((1 - sTrimer : ℝ) : ℂ) * α * lam ^ 2‖ = (1 - sTrimer) * 1 * (1 / 2) ^ 2 := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hs.2]), hα, hlam]
      have hn3 : ‖(sTrimer : ℂ) * α ^ 2 * lam‖ = sTrimer * 1 ^ 2 * (1 / 2) := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hs.1]), hα, hlam]
      have hn4 : ‖((1 - sTrimer : ℝ) : ℂ) * α‖ = (1 - sTrimer) * 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.2]), hα]
      linarith
    rw [hnorm_rhs]
    linarith [hc11.1, hs.1, hs.2]
  have hx₀_not : x₀ ∉ Complex.amoeba trimerF1.polyZeroLocus := by
    intro hmem
    rcases Complex.mem_amoeba_iff.mp hmem with ⟨z, hzmem, hztor, hzlog⟩
    have hz0 : ‖z 0‖ = 1 := by
      have h0 := congrFun hzlog 0
      rw [Complex.torusLog_apply] at h0
      rw [← Real.exp_log (norm_pos_iff.mpr (hztor 0)), h0, hx0]
    have hz1 : ‖z 1‖ = 1 / 2 := by
      have h1 := congrFun hzlog 1
      rw [Complex.torusLog_apply] at h1
      rw [← Real.exp_log (norm_pos_iff.mpr (hztor 1)), h1, ← hx1]
    have hlt := hdom (z 0) (z 1) hz0 hz1
    have hzeq : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
    rw [hzeq, (MvPolynomial.mem_polyZeroLocus_iff).mp hzmem, zero_sub, norm_neg] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hx₀_not, ?_, ?_⟩
  · rw [hx0, hx1]
    let P₀ : ℂ[X] := Polynomial.C (-Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) *
      ((1 / 2 : ℝ) : ℂ)) * X
    have hP₀ : countRootsInDisk P₀ 1 = 1 := by
      have hre_ne : ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by linarith [hc11.1])
      have hc0 : -Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hre_ne) (by norm_num)
      rw [countRootsInDisk_C_mul_X hc0]
      simp
    refine Eq.trans ?_ hP₀
    refine (countRootsInDisk_eq_of_norm_sub_lt (by norm_num) fun z hz ↦ ?_).symm
    have heq1 : (trimerPα (1 / 2) - P₀).eval z = trimerF1.eval ![z, ((1 / 2 : ℝ) : ℂ)] -
        (-Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * z * ((1 / 2 : ℝ) : ℂ)) := by
      rw [Polynomial.eval_sub, trimerPα_eval]
      simp [P₀]; ring
    have heq2 : P₀.eval z = -Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * z *
        ((1 / 2 : ℝ) : ℂ) := by simp [P₀]; ring
    rw [heq1, heq2]
    exact hdom z ((1 / 2 : ℝ) : ℂ) hz (by norm_num)
  · rw [hx0, hx1]
    let P₀ : ℂ[X] := Polynomial.C (-Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * 1) * X
    have hP₀ : countRootsInDisk P₀ (1 / 2) = 1 := by
      have hre_ne : ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by linarith [hc11.1])
      have hc0 : -Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * 1 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hre_ne) one_ne_zero
      rw [countRootsInDisk_C_mul_X hc0]
      simp
    refine Eq.trans ?_ hP₀
    refine (countRootsInDisk_eq_of_norm_sub_lt (by norm_num) fun w hw ↦ ?_).symm
    have heq1 : (trimerPLam 1 - P₀).eval w = trimerF1.eval ![(1 : ℂ), w] -
        (-Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (1 : ℂ) * w) := by
      rw [Polynomial.eval_sub, trimerPLam_eval]
      simp [P₀]
    have heq2 : P₀.eval w = -Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (1 : ℂ) * w := by
      simp [P₀]
    rw [heq1, heq2]
    exact hdom (1 : ℂ) w (by norm_num) hw

theorem cpow_half_re_pos {w : ℂ} (hw : 0 < w.re) : 0 < (w ^ ((2 : ℂ)⁻¹)).re := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw; exact lt_irrefl _ hw
  rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) ?_
  have harg : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have him : (Complex.log w * ((2 : ℂ)⁻¹)).im = w.arg / 2 := by
    rw [show ((2 : ℂ)⁻¹) = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add, Complex.log_im]
    ring
  rw [him]
  exact Real.cos_pos_of_mem_Ioo (by
    rcases abs_lt.mp harg with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩)

theorem exists_amoeba_of_continuous_root {u v : ℝ} (_hu : 0 < u) (hv : 0 < v)
    {α : ℝ → ℂ} (hcont : Continuous α)
    (hroot : ∀ θ : ℝ, trimerF1.eval ![α θ, (v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))] = 0)
    (hne : ∀ θ : ℝ, α θ ≠ 0) {θ₁ θ₂ : ℝ}
    (hlo : ‖α θ₁‖ ≤ u) (hhi : u ≤ ‖α θ₂‖) :
    ![Real.log u, Real.log v] ∈ Complex.amoeba trimerF1.polyZeroLocus := by
  obtain ⟨θ, _, hθ⟩ := intermediate_value_uIcc (a := θ₁) (b := θ₂)
    (continuous_norm.comp hcont).continuousOn ⟨inf_le_left.trans hlo, hhi.trans le_sup_right⟩
  have hθ' : ‖α θ‖ = u := hθ
  refine Complex.mem_amoeba_iff.mpr
    ⟨![α θ, (v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))], ?_, ?_, ?_⟩
  · rw [MvPolynomial.mem_polyZeroLocus_iff]; exact hroot θ
  · intro i; fin_cases i
    · exact hne θ
    · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hv.ne') (Complex.exp_ne_zero _)
  · ext i; fin_cases i
    · simp [Complex.torusLog_apply, hθ']
    · simp [Complex.torusLog_apply, Complex.norm_real, Real.norm_of_nonneg hv.le]

theorem countRootsInDisk_quad_of_factor {P : ℂ[X]} {a r₁ r₂ : ℂ} (ha : a ≠ 0)
    (hfac : P = Polynomial.C a * (X - Polynomial.C r₁) * (X - Polynomial.C r₂)) (R : ℝ) :
    countRootsInDisk P R = (if ‖r₁‖ < R then 1 else 0) + (if ‖r₂‖ < R then 1 else 0) := by
  rw [hfac]
  exact countRootsInDisk_C_mul_sub_sub ha r₁ r₂ R

theorem trimer_countRoots_const_on_vacuole {x : Fin 2 → ℝ}
    (hx : x ∈ connectedComponentIn (Complex.amoeba trimerF1.polyZeroLocus)ᶜ ![0, -Real.log 2]) :
    x ∉ Complex.amoeba trimerF1.polyZeroLocus ∧
      countRootsInDisk (trimerPα (Real.exp (x 1))) (Real.exp (x 0)) = 1 ∧
      countRootsInDisk (trimerPLam (Real.exp (x 0))) (Real.exp (x 1)) = 1 := by
  have hx_not : x ∉ Complex.amoeba trimerF1.polyZeroLocus :=
    connectedComponentIn_subset _ _ hx
  refine ⟨hx_not, ?_, ?_⟩
  · let C := connectedComponentIn (Complex.amoeba trimerF1.polyZeroLocus)ᶜ ![0, -Real.log 2]
    have hC_conn : IsConnected C :=
      isConnected_connectedComponentIn_iff.mpr trimer_basepoint_spec.1
    have h0_mem : ![0, -Real.log 2] ∈ C :=
      mem_connectedComponentIn trimer_basepoint_spec.1
    have hPne : ∀ y ∈ C, trimerPα (Real.exp (y 1)) ≠ 0 := fun y _ h0 ↦ by
      have hc2 := congrArg (fun p : ℂ[X] ↦ p.coeff 2) h0
      rw [trimerPα_def, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
        Polynomial.coeff_zero] at hc2
      simp at hc2
      linarith only [hc2, sTrimer_bounds.1]
    have hdeg : ∀ y ∈ C, (trimerPα (Real.exp (y 1))).natDegree ≤ 2 := fun y _ ↦ by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    have hcontP : ∀ k, ContinuousOn (fun y : Fin 2 → ℝ ↦
        (trimerPα (Real.exp (y 1))).coeff k) C := fun k ↦ by
      simp only [trimerPα, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      split_ifs <;> exact Continuous.continuousOn (by fun_prop)
    have hne : ∀ y ∈ C, ∀ z : ℂ, ‖z‖ = Real.exp (y 0) →
        (trimerPα (Real.exp (y 1))).eval z ≠ 0 := fun y hy ↦
      (trimerF1_eval_ne_zero_of_notMem_amoeba (connectedComponentIn_subset _ _ hy)).1
    have hres := countRootsInDisk_const_of_continuous hC_conn hPne hdeg hcontP
      (fun y _ ↦ Real.exp_pos (y 0)) (Continuous.continuousOn (by fun_prop)) hne x hx
      ![0, -Real.log 2] h0_mem
    rw [hres, trimer_basepoint_spec.2.1]
  · let C := connectedComponentIn (Complex.amoeba trimerF1.polyZeroLocus)ᶜ ![0, -Real.log 2]
    have hC_conn : IsConnected C :=
      isConnected_connectedComponentIn_iff.mpr trimer_basepoint_spec.1
    have h0_mem : ![0, -Real.log 2] ∈ C :=
      mem_connectedComponentIn trimer_basepoint_spec.1
    have hPne : ∀ y ∈ C, trimerPLam (Real.exp (y 0)) ≠ 0 := fun y _ h0 ↦ by
      have hc3 := congrArg (fun p : ℂ[X] ↦ p.coeff 3) h0
      rw [trimerPLam_def, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C, Polynomial.coeff_zero] at hc3
      norm_num at hc3
    have hdeg : ∀ y ∈ C, (trimerPLam (Real.exp (y 0))).natDegree ≤ 3 := fun y _ ↦ by
      rw [trimerPLam_def]
      refine (Polynomial.natDegree_add_le _ _).trans
        (max_le ?_ ((Polynomial.natDegree_C _).le.trans (by decide)))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    have hcontP : ∀ k, ContinuousOn (fun y : Fin 2 → ℝ ↦
        (trimerPLam (Real.exp (y 0))).coeff k) C := fun k ↦ by
      simp only [trimerPLam, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      split_ifs <;> exact Continuous.continuousOn (by fun_prop)
    have hne : ∀ y ∈ C, ∀ w : ℂ, ‖w‖ = Real.exp (y 1) →
        (trimerPLam (Real.exp (y 0))).eval w ≠ 0 := fun y hy ↦
      (trimerF1_eval_ne_zero_of_notMem_amoeba (connectedComponentIn_subset _ _ hy)).2
    have hres := countRootsInDisk_const_of_continuous hC_conn hPne hdeg hcontP
      (fun y _ ↦ Real.exp_pos (y 1)) (Continuous.continuousOn (by fun_prop)) hne x hx
      ![0, -Real.log 2] h0_mem
    rw [hres, trimer_basepoint_spec.2.2]

private theorem norm_bounds_of_approx {z ref : ℂ} {lo hi : ℝ}
    (happrox : ‖z - ref‖ ≤ 0.01) (hlo : lo ≤ ‖ref‖) (hhi : ‖ref‖ ≤ hi) :
    lo - 0.01 ≤ ‖z‖ ∧ ‖z‖ ≤ hi + 0.01 := by
  have h1 := norm_le_norm_add_norm_sub' z ref
  have h2 := norm_le_norm_add_norm_sub' ref z
  rw [norm_sub_rev ref z] at h2
  exact ⟨by linarith only [h2, hlo, happrox], by linarith only [h1, hhi, happrox]⟩

private theorem trimer_vacuole_no_large_v_mid {u v : ℝ} (hu : 0 < u) (hv : 400 ≤ v)
    (hu_mid : v + 1.3 < u ∧ u < Real.sqrt 3 * v - 2.3)
    (hn2 : countRootsInDisk (trimerPLam u) v = 1) : False := by
  have hs := sTrimer_bounds
  have hc11 := trimer_coeff11_bounds
  have h1s_pos : 0 < 1 - sTrimer := by linarith only [hs.2]
  have hs_pos : 0 < sTrimer := by linarith only [hs.1]
  let r₁ : ℂ := (u : ℂ) + Complex.I * (Real.sqrt 2 : ℂ)
  let r₂ : ℂ := -((sTrimer : ℂ) * (u : ℂ) + Complex.I * (Real.sqrt 2 : ℂ))
  let Ptilde : ℂ[X] := X * (X - Polynomial.C r₁) * (X - Polynomial.C r₂)
  have hr₁_lo : u ≤ ‖r₁‖ := by
    have hre : r₁.re = u := by simp [r₁]
    calc u = |r₁.re| := by rw [hre, abs_of_pos hu]
      _ ≤ ‖r₁‖ := Complex.abs_re_le_norm _
  have hs3 : sTrimer * Real.sqrt 3 = 1 := by
    rw [sTrimer_def]; exact one_div_mul_cancel (by linarith only [sqrt3_bounds.1])
  have hr₂_hi : ‖r₂‖ ≤ sTrimer * u + 0.01 := by
    have hnsq : ‖r₂‖ = Real.sqrt ((sTrimer * u) ^ 2 + 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have hre : r₂.re = -(sTrimer * u) := by simp [r₂]
      have him : r₂.im = -Real.sqrt 2 := by simp [r₂]
      rw [hre, him, ← sq, ← sq, neg_sq, neg_sq, Real.sq_sqrt (by norm_num)]
    rw [hnsq, Real.sqrt_le_iff]
    have hsu_pos : 228 ≤ sTrimer * u := by nlinarith only [hv, hs.1, hu_mid.1]
    exact ⟨by linarith only [hsu_pos], by nlinarith only [hsu_pos]⟩
  have hsu_lt : sTrimer * u < v - 1.31 := by
    have : sTrimer * u < sTrimer * (Real.sqrt 3 * v - 2.3) :=
      mul_lt_mul_of_pos_left hu_mid.2 hs_pos
    rw [mul_sub, ← mul_assoc, hs3, one_mul] at this
    nlinarith only [this, hs.1]
  have hr₂_lt : ‖r₂‖ < v - 1.3 := by linarith only [hr₂_hi, hsu_lt]
  have hPtilde_cnt : countRootsInDisk Ptilde v = 2 := by
    dsimp only [Ptilde]
    rw [countRootsInDisk_X_mul_sub_sub]
    have hv_pos : (0 : ℝ) < v := by linarith only [hv]
    have hr1_not : ¬ ‖r₁‖ < v := by linarith only [hr₁_lo, hu_mid.1]
    have hr2_yes : ‖r₂‖ < v := by linarith only [hr₂_lt]
    simp [hv_pos, hr1_not, hr2_yes]
  have hrouche : ∀ w : ℂ, ‖w‖ = v →
      ‖(trimerPLam u - Ptilde).eval w‖ < ‖Ptilde.eval w‖ := by
    intro w hw
    have hdiff_eq : (trimerPLam u - Ptilde).eval w =
        -2 * w + ((1 - sTrimer : ℝ) : ℂ) * (u : ℂ) := by
      rw [trimerPLam_def]
      simp only [Ptilde, r₁, r₂, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
      have hI2 : (Complex.I * (Real.sqrt 2 : ℂ)) ^ 2 = -2 := by
        rw [mul_pow, Complex.I_sq, hsq2]; ring
      calc w ^ 3 + -((1 - sTrimer : ℝ) : ℂ) * (u : ℂ) * w ^ 2 +
            (-(sTrimer : ℂ) * (u : ℂ) ^ 2 -
              Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (u : ℂ)) * w +
            ((1 - sTrimer : ℝ) : ℂ) * (u : ℂ) -
            w * (w - ((u : ℂ) + Complex.I * (Real.sqrt 2 : ℂ))) *
              (w - -((sTrimer : ℂ) * (u : ℂ) + Complex.I * (Real.sqrt 2 : ℂ)))
          = w * (Complex.I * (Real.sqrt 2 : ℂ)) ^ 2 + ((1 - sTrimer : ℝ) : ℂ) * (u : ℂ) := by
              push_cast; ring
        _ = -2 * w + ((1 - sTrimer : ℝ) : ℂ) * (u : ℂ) := by rw [hI2]; ring
    have hdiff_le : ‖(trimerPLam u - Ptilde).eval w‖ < 2.75 * v := by
      rw [hdiff_eq]
      have hle : ‖-2 * w + ((1 - sTrimer : ℝ) : ℂ) * (u : ℂ)‖ ≤
          2 * v + (1 - sTrimer) * u := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_neg, Complex.norm_ofNat, hw]
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1s_pos.le,
            Complex.norm_real, Real.norm_of_nonneg hu.le]
      have hu_bnd : u < 1.74 * v := by nlinarith only [hv, hu_mid.2, sqrt3_bounds.2]
      have h1s_bnd : (1 - sTrimer) * u ≤ 0.43 * (1.74 * v) := by
        have h1s_le : 1 - sTrimer ≤ 0.43 := by linarith only [hs.1]
        nlinarith only [h1s_pos, h1s_le, hu_bnd, hv]
      linarith only [hle, h1s_bnd, hv]
    have hPt_eq : ‖Ptilde.eval w‖ = v * ‖w - r₁‖ * ‖w - r₂‖ := by
      simp only [Ptilde, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, norm_mul, hw, mul_assoc]
    have hd1 : u - v ≤ ‖w - r₁‖ := by
      have htri := norm_le_norm_add_norm_sub' r₁ w
      rw [norm_sub_rev r₁ w, hw] at htri
      linarith only [htri, hr₁_lo]
    have hd2 : v - (sTrimer * u + 0.01) ≤ ‖w - r₂‖ := by
      have htri := norm_le_norm_add_norm_sub' w r₂
      rw [hw] at htri
      linarith only [htri, hr₂_hi]
    have hprod_gt : 2.75 < ‖w - r₁‖ * ‖w - r₂‖ := by
      by_cases hA : u ≤ v + 4
      · have hd1' : 1.3 < ‖w - r₁‖ := by linarith only [hd1, hu_mid.1]
        have hsu : sTrimer * u ≤ 0.58 * (v + 4) := by
          nlinarith only [hs_pos, hs.2, hA, hu, hv]
        have hd2' : 165 ≤ ‖w - r₂‖ := by linarith only [hd2, hsu, hv]
        nlinarith only [hd1', hd2']
      · push Not at hA
        by_cases hB : u < Real.sqrt 3 * v - 5
        · have hd1' : 4 < ‖w - r₁‖ := by linarith only [hd1, hA]
          have hsu_B : sTrimer * u < v - 2.85 := by
            have : sTrimer * u < sTrimer * (Real.sqrt 3 * v - 5) :=
              mul_lt_mul_of_pos_left hB hs_pos
            rw [mul_sub, ← mul_assoc, hs3, one_mul] at this
            nlinarith only [this, hs.1]
          have hd2' : 2.84 < ‖w - r₂‖ := by linarith only [hd2, hsu_B]
          nlinarith only [hd1', hd2']
        · push Not at hB
          have hd1' : 287 ≤ ‖w - r₁‖ := by nlinarith only [hd1, hB, sqrt3_bounds.1, hv]
          have hd2' : 1.3 < ‖w - r₂‖ := by linarith only [hd2, hsu_lt]
          nlinarith only [hd1', hd2']
    rw [hPt_eq]
    have hv_pos : (0 : ℝ) < v := by linarith only [hv]
    have hmul : 2.75 * v < v * (‖w - r₁‖ * ‖w - r₂‖) := by nlinarith only [hv_pos, hprod_gt]
    linarith only [hdiff_le, hmul, mul_assoc v ‖w - r₁‖ ‖w - r₂‖]
  have heq2 := countRootsInDisk_eq_of_norm_sub_lt (by linarith only [hv]) hrouche
  rw [hPtilde_cnt] at heq2
  omega

private noncomputable def bandA (v θ : ℝ) : ℂ :=
  -(sTrimer : ℂ) * (v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

private noncomputable def bandB (v θ : ℝ) : ℂ :=
  ((1 - sTrimer : ℝ) : ℂ) -
    Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) *
      ((v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
    ((1 - sTrimer : ℝ) : ℂ) * ((v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2

private noncomputable def bandC (v θ : ℝ) : ℂ :=
  ((v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 3

private noncomputable def bandW (v θ : ℝ) : ℂ :=
  (bandB v θ ^ 2 - 4 * bandA v θ * bandC v θ) * Complex.exp (-4 * Complex.I * (θ : ℂ))

private noncomputable def bandQ (v θ : ℝ) : ℂ :=
  ((1 + sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2 +
    Complex.I * ((Real.sqrt 2 * (1 - sTrimer) : ℝ) : ℂ) * (v : ℂ) *
      Complex.exp (-Complex.I * (θ : ℂ))

private noncomputable def bandSqrtW (v θ : ℝ) : ℂ :=
  (bandW v θ) ^ ((2 : ℂ)⁻¹)

private theorem bandSqrtW_spec {v : ℝ} (hv : 400 ≤ v) :
    (∀ θ : ℝ, ‖bandSqrtW v θ - bandQ v θ‖ ≤ 4) ∧ Continuous (bandSqrtW v) := by
  have hs := sTrimer_bounds
  have h1s_pos : 0 < 1 - sTrimer := by linarith only [hs.2]
  have hw_eq : ∀ θ : ℝ, bandW v θ = bandQ v θ ^ 2 + (bandW v θ - bandQ v θ ^ 2) := fun θ ↦ by ring
  have hw_diff_bound : ∀ θ : ℝ, ‖bandW v θ - bandQ v θ ^ 2‖ ≤ 6 * v ^ 2 := by
    intro θ
    let e : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
    have he_norm : ‖e‖ = 1 := by
      dsimp only [e]
      rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hBe : bandB v θ * Complex.exp (-2 * Complex.I * (θ : ℂ)) =
        -((1 - sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2 -
          Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (v : ℂ) * e +
          ((1 - sTrimer : ℝ) : ℂ) * e ^ 2 := by
      dsimp only [bandB, e]
      have h1 : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-2 * Complex.I * (θ : ℂ)) =
          Complex.exp (-Complex.I * (θ : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
      have h2 : Complex.exp (Complex.I * (θ : ℂ)) ^ 2 * Complex.exp (-2 * Complex.I * (θ : ℂ)) =
          1 := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add,
          show ((2 : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) + -2 * Complex.I * (θ : ℂ) = 0 by
            push_cast; ring,
          Complex.exp_zero]
      have h3 : Complex.exp (-Complex.I * (θ : ℂ)) ^ 2 =
          Complex.exp (-2 * Complex.I * (θ : ℂ)) := by
        rw [← Complex.exp_nat_mul]; push_cast; congr 1; ring
      calc (bandB v θ) * Complex.exp (-2 * Complex.I * (θ : ℂ))
          = ((1 - sTrimer : ℝ) : ℂ) * Complex.exp (-2 * Complex.I * (θ : ℂ)) -
              Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (v : ℂ) *
                (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-2 * Complex.I * (θ : ℂ))) -
              ((1 - sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2 *
                (Complex.exp (Complex.I * (θ : ℂ)) ^ 2 *
                  Complex.exp (-2 * Complex.I * (θ : ℂ))) := by
            dsimp only [bandB]; ring
        _ = _ := by rw [h1, h2, ← h3]; ring
    have h4AC : (-4 * bandA v θ * bandC v θ) * Complex.exp (-4 * Complex.I * (θ : ℂ)) =
        4 * (sTrimer : ℂ) * (v : ℂ) ^ 4 := by
      dsimp only [bandA, bandC]
      have h4 : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) ^ 3 *
          Complex.exp (-4 * Complex.I * (θ : ℂ)) = 1 := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add,
          show Complex.I * (θ : ℂ) + ((3 : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) +
            -4 * Complex.I * (θ : ℂ) = 0 by push_cast; ring,
          Complex.exp_zero]
      calc (-4 * (-(sTrimer : ℂ) * (v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            ((v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 3) *
              Complex.exp (-4 * Complex.I * (θ : ℂ))
          = 4 * (sTrimer : ℂ) * (v : ℂ) ^ 4 *
              (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) ^ 3 *
                Complex.exp (-4 * Complex.I * (θ : ℂ))) := by ring
        _ = 4 * (sTrimer : ℂ) * (v : ℂ) ^ 4 := by rw [h4, mul_one]
    have hsq_exp : bandB v θ ^ 2 * Complex.exp (-4 * Complex.I * (θ : ℂ)) =
        (bandB v θ * Complex.exp (-2 * Complex.I * (θ : ℂ))) ^ 2 := by
      rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; congr 2; ring
    have hw_exp : bandW v θ - bandQ v θ ^ 2 =
        (bandB v θ * Complex.exp (-2 * Complex.I * (θ : ℂ))) ^ 2 +
          4 * (sTrimer : ℂ) * (v : ℂ) ^ 4 - bandQ v θ ^ 2 := by
      dsimp only [bandW]; rw [sub_mul, add_sub_assoc, hsq_exp, ← h4AC]; ring
    have h_alg : (bandB v θ * Complex.exp (-2 * Complex.I * (θ : ℂ))) ^ 2 +
        4 * (sTrimer : ℂ) * (v : ℂ) ^ 4 - bandQ v θ ^ 2 =
        -2 * ((1 + sTrimer : ℝ) : ℂ) ^ 2 * (v : ℂ) ^ 2 * e ^ 2 -
          2 * Complex.I * ((Real.sqrt 2 * (1 - sTrimer ^ 2) : ℝ) : ℂ) * (v : ℂ) * e ^ 3 +
          ((1 - sTrimer : ℝ) : ℂ) ^ 2 * e ^ 4 := by
      rw [hBe]
      dsimp only [bandQ, e]
      have hs2 : ((1 - sTrimer : ℝ) : ℂ) ^ 2 + 4 * (sTrimer : ℂ) =
          ((1 + sTrimer : ℝ) : ℂ) ^ 2 := by push_cast; ring
      have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      calc (-((1 - sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2 -
            Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (v : ℂ) *
              Complex.exp (-Complex.I * (θ : ℂ)) +
            ((1 - sTrimer : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) ^ 2) ^ 2 +
          4 * (sTrimer : ℂ) * (v : ℂ) ^ 4 -
          (((1 + sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2 +
            Complex.I * ((Real.sqrt 2 * (1 - sTrimer) : ℝ) : ℂ) * (v : ℂ) *
              Complex.exp (-Complex.I * (θ : ℂ))) ^ 2
          = (((1 - sTrimer : ℝ) : ℂ) ^ 2 + 4 * (sTrimer : ℂ) -
              ((1 + sTrimer : ℝ) : ℂ) ^ 2) * (v : ℂ) ^ 4 +
            2 * Complex.I * (Real.sqrt 2 : ℂ) *
              (((1 - sTrimer : ℝ) : ℂ) * ((1 + sTrimer : ℝ) : ℂ) -
                ((1 + sTrimer : ℝ) : ℂ) * ((1 - sTrimer : ℝ) : ℂ)) * (v : ℂ) ^ 3 *
              Complex.exp (-Complex.I * (θ : ℂ)) +
            ((Complex.I ^ 2) * (Real.sqrt 2 : ℂ) ^ 2 *
              (((1 + sTrimer : ℝ) : ℂ) ^ 2 - ((1 - sTrimer : ℝ) : ℂ) ^ 2) -
              2 * ((1 - sTrimer : ℝ) : ℂ) ^ 2) * (v : ℂ) ^ 2 *
              Complex.exp (-Complex.I * (θ : ℂ)) ^ 2 -
            2 * Complex.I * ((Real.sqrt 2 * (1 - sTrimer ^ 2) : ℝ) : ℂ) * (v : ℂ) *
              Complex.exp (-Complex.I * (θ : ℂ)) ^ 3 +
            ((1 - sTrimer : ℝ) : ℂ) ^ 2 * Complex.exp (-Complex.I * (θ : ℂ)) ^ 4 := by
              push_cast; ring
        _ = _ := by rw [hs2, Complex.I_sq, hsq2]; push_cast; ring
    rw [hw_exp, h_alg]
    have hnorm_sum : ‖-2 * ((1 + sTrimer : ℝ) : ℂ) ^ 2 * (v : ℂ) ^ 2 * e ^ 2 -
        2 * Complex.I * ((Real.sqrt 2 * (1 - sTrimer ^ 2) : ℝ) : ℂ) * (v : ℂ) * e ^ 3 +
        ((1 - sTrimer : ℝ) : ℂ) ^ 2 * e ^ 4‖ ≤
        2 * (1 + sTrimer) ^ 2 * v ^ 2 + 2 * (Real.sqrt 2 * (1 - sTrimer ^ 2)) * v +
          (1 - sTrimer) ^ 2 := by
      have h1 : ‖-2 * ((1 + sTrimer : ℝ) : ℂ) ^ 2 * (v : ℂ) ^ 2 * e ^ 2‖ =
          2 * (1 + sTrimer) ^ 2 * v ^ 2 := by
        simp only [norm_mul, norm_neg, norm_pow, Complex.norm_ofNat, he_norm, one_pow, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (by linarith only [hs.1] : 0 ≤ 1 + sTrimer),
          Real.norm_of_nonneg (by positivity : 0 ≤ v)]
      have h2 : ‖2 * Complex.I * ((Real.sqrt 2 * (1 - sTrimer ^ 2) : ℝ) : ℂ) * (v : ℂ) *
          e ^ 3‖ = 2 * (Real.sqrt 2 * (1 - sTrimer ^ 2)) * v := by
        have hpos : 0 ≤ Real.sqrt 2 * (1 - sTrimer ^ 2) := by
          have : sTrimer ^ 2 < 1 := by nlinarith only [hs.1, hs.2]
          positivity
        simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_I, mul_one, he_norm,
          one_pow, Complex.norm_real, Real.norm_of_nonneg hpos,
          Real.norm_of_nonneg (by positivity : 0 ≤ v)]
      have h3 : ‖((1 - sTrimer : ℝ) : ℂ) ^ 2 * e ^ 4‖ = (1 - sTrimer) ^ 2 := by
        simp only [norm_mul, norm_pow, he_norm, one_pow, mul_one, Complex.norm_real,
          Real.norm_of_nonneg h1s_pos.le]
      calc _ ≤ ‖-2 * ((1 + sTrimer : ℝ) : ℂ) ^ 2 * (v : ℂ) ^ 2 * e ^ 2 -
              2 * Complex.I * ((Real.sqrt 2 * (1 - sTrimer ^ 2) : ℝ) : ℂ) * (v : ℂ) * e ^ 3‖ +
            ‖((1 - sTrimer : ℝ) : ℂ) ^ 2 * e ^ 4‖ := norm_add_le _ _
        _ ≤ ‖-2 * ((1 + sTrimer : ℝ) : ℂ) ^ 2 * (v : ℂ) ^ 2 * e ^ 2‖ +
            ‖2 * Complex.I * ((Real.sqrt 2 * (1 - sTrimer ^ 2) : ℝ) : ℂ) * (v : ℂ) * e ^ 3‖ +
            ‖((1 - sTrimer : ℝ) : ℂ) ^ 2 * e ^ 4‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ = _ := by rw [h1, h2, h3]
    refine hnorm_sum.trans ?_
    have h1 : (1 + sTrimer) ^ 2 ≤ (1.58 : ℝ) ^ 2 := by nlinarith only [hs.1, hs.2]
    have h2 : Real.sqrt 2 * (1 - sTrimer ^ 2) ≤ 1.42 * (1 - 0.57 ^ 2) := by
      have hs2_gt : 0.57 ^ 2 ≤ sTrimer ^ 2 := by nlinarith only [hs.1]
      have h1s2 : 0 ≤ 1 - sTrimer ^ 2 := by nlinarith only [hs.1, hs.2]
      calc Real.sqrt 2 * (1 - sTrimer ^ 2) ≤ 1.42 * (1 - sTrimer ^ 2) :=
            mul_le_mul_of_nonneg_right sqrt2_bounds.2.le h1s2
        _ ≤ 1.42 * (1 - 0.57 ^ 2) := by linarith only [hs2_gt]
    have h3 : (1 - sTrimer) ^ 2 ≤ 0.43 ^ 2 := by nlinarith only [hs.1, hs.2]
    have hstep1 : 2 * (1 + sTrimer) ^ 2 * v ^ 2 + 2 * (Real.sqrt 2 * (1 - sTrimer ^ 2)) * v +
        (1 - sTrimer) ^ 2 ≤
        2 * (1.58 : ℝ) ^ 2 * v ^ 2 + 2 * (1.42 * (1 - 0.57 ^ 2)) * v + 0.43 ^ 2 := by
      refine add_le_add (add_le_add ?_ ?_) h3
      · exact mul_le_mul_of_nonneg_right (by linarith only [h1]) (by positivity)
      · exact mul_le_mul_of_nonneg_right (by linarith only [h2]) (by positivity)
    exact hstep1.trans (by nlinarith only [hv])
  have hq_re : ∀ θ : ℝ, 1.56 * v ^ 2 ≤ (bandQ v θ).re := fun θ ↦ by
    dsimp only [bandQ]
    have h1 : (Complex.I * ((Real.sqrt 2 * (1 - sTrimer) : ℝ) : ℂ) * (v : ℂ) *
        Complex.exp (-Complex.I * (θ : ℂ))).re ≥ -(Real.sqrt 2 * (1 - sTrimer) * v) := by
      have hle := Complex.abs_re_le_norm (Complex.I * ((Real.sqrt 2 * (1 - sTrimer) : ℝ) : ℂ) *
        (v : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))
      have he : ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
        rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hnorm : ‖Complex.I * ((Real.sqrt 2 * (1 - sTrimer) : ℝ) : ℂ) * (v : ℂ) *
          Complex.exp (-Complex.I * (θ : ℂ))‖ = Real.sqrt 2 * (1 - sTrimer) * v := by
        have hpos : 0 ≤ Real.sqrt 2 * (1 - sTrimer) := by positivity
        simp only [norm_mul, Complex.norm_I, one_mul, he, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hpos, Real.norm_of_nonneg (by positivity : 0 ≤ v)]
      rw [hnorm] at hle
      linarith only [(abs_le.mp hle).1]
    have hre0 : (((1 + sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2).re = (1 + sTrimer) * v ^ 2 := by norm_cast
    rw [Complex.add_re, hre0]
    have h1s : 1.57 ≤ 1 + sTrimer := by linarith only [hs.1]
    have h21s : Real.sqrt 2 * (1 - sTrimer) ≤ 1.42 * 0.43 := by
      nlinarith only [sqrt2_bounds.2, sqrt2_bounds.1, hs.1, hs.2]
    have hq0 : 1.57 * v ^ 2 ≤ (1 + sTrimer) * v ^ 2 :=
      mul_le_mul_of_nonneg_right h1s (by positivity)
    have hq1 : Real.sqrt 2 * (1 - sTrimer) * v ≤ 1.42 * 0.43 * v :=
      mul_le_mul_of_nonneg_right h21s (by positivity)
    nlinarith only [h1, hq0, hq1, hv]
  have hw_re_pos : ∀ θ : ℝ, 0 < (bandW v θ).re := fun θ ↦ by
    have hq2_re : 2.4 * v ^ 4 ≤ (bandQ v θ ^ 2).re := by
      have h_im_le : |((Complex.I * ((Real.sqrt 2 * (1 - sTrimer) : ℝ) : ℂ) * (v : ℂ) *
          Complex.exp (-Complex.I * (θ : ℂ))).im)| ≤ Real.sqrt 2 * (1 - sTrimer) * v := by
        refine (Complex.abs_im_le_norm _).trans_eq ?_
        have he : ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
          rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        have hpos : 0 ≤ Real.sqrt 2 * (1 - sTrimer) := by positivity
        simp only [norm_mul, Complex.norm_I, one_mul, he, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hpos, Real.norm_of_nonneg (by positivity : 0 ≤ v)]
      have hre_q : (bandQ v θ).re ≥ 1.56 * v ^ 2 := hq_re θ
      have him_q : |(bandQ v θ).im| ≤ 1.42 * 0.43 * v := by
        dsimp only [bandQ]
        have him0 : (((1 + sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2).im = 0 := by norm_cast
        rw [Complex.add_im, him0, zero_add]
        exact h_im_le.trans (by
          have h21s : Real.sqrt 2 * (1 - sTrimer) ≤ 1.42 * 0.43 := by
            nlinarith only [sqrt2_bounds.1, sqrt2_bounds.2, hs.1, hs.2]
          exact mul_le_mul_of_nonneg_right h21s (by positivity))
      rw [sq, Complex.mul_re, ← sq, ← sq]
      have him_sq : (bandQ v θ).im ^ 2 ≤ (0.62 * v) ^ 2 := by
        rw [← sq_abs (bandQ v θ).im]; nlinarith only [him_q, abs_nonneg (bandQ v θ).im, hv]
      have hre_sq : (1.56 * v ^ 2) ^ 2 ≤ (bandQ v θ).re ^ 2 := by nlinarith only [hre_q, hv]
      have hv2 : 160000 ≤ v ^ 2 := by nlinarith only [hv]
      have h24 : 2.4 * v ^ 4 + (0.62 * v) ^ 2 ≤ (1.56 * v ^ 2) ^ 2 := by nlinarith only [hv2]
      linarith only [hre_sq, him_sq, h24]
    have hdiff_re := (abs_le.mp ((Complex.abs_re_le_norm (bandW v θ - bandQ v θ ^ 2)).trans
      (hw_diff_bound θ))).1
    rw [hw_eq θ, Complex.add_re]
    have hv2 : 160000 ≤ v ^ 2 := by nlinarith only [hv]
    have hv4 : 6 * v ^ 2 < 2.4 * v ^ 4 := by nlinarith only [hv2]
    linarith only [hq2_re, hdiff_re, hv4]
  refine ⟨fun θ ↦ ?_, ?_⟩
  · have hsq : bandSqrtW v θ ^ 2 = bandW v θ := Complex.cpow_nat_inv_pow _ (by decide)
    have hprod : (bandSqrtW v θ - bandQ v θ) * (bandSqrtW v θ + bandQ v θ) =
        bandW v θ - bandQ v θ ^ 2 := by rw [← hsq]; ring
    have hre_pos : 0 < (bandSqrtW v θ).re := cpow_half_re_pos (hw_re_pos θ)
    have hsum_re : 1.56 * v ^ 2 ≤ (bandSqrtW v θ + bandQ v θ).re := by
      rw [Complex.add_re]; linarith only [hre_pos, hq_re θ]
    have hsum_norm : 1.56 * v ^ 2 ≤ ‖bandSqrtW v θ + bandQ v θ‖ :=
      hsum_re.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
    have hsum_ne : bandSqrtW v θ + bandQ v θ ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hsum_norm; nlinarith only [hv, hsum_norm]
    have hdiv : ‖bandSqrtW v θ - bandQ v θ‖ =
        ‖bandW v θ - bandQ v θ ^ 2‖ / ‖bandSqrtW v θ + bandQ v θ‖ := by
      rw [← hprod, norm_mul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hsum_ne)]
    have hsum_pos : 0 < ‖bandSqrtW v θ + bandQ v θ‖ := by
      have hv_pos : 0 < 1.56 * v ^ 2 := by positivity
      linarith only [hv_pos, hsum_norm]
    rw [hdiv, div_le_iff₀ hsum_pos]
    exact (hw_diff_bound θ).trans (by nlinarith only [hv, hsum_norm])
  · rw [continuous_iff_continuousAt]
    intro θ
    change ContinuousAt (fun t ↦ bandW v t ^ ((2 : ℂ)⁻¹)) θ
    have hcontW : Continuous (fun t ↦ bandW v t) := by
      dsimp only [bandW, bandA, bandB, bandC]; fun_prop
    exact (_root_.continuousAt_cpow_const
      (Complex.mem_slitPlane_iff.mpr (Or.inl (hw_re_pos θ)))).comp hcontW.continuousAt

private theorem trimer_vacuole_band_roots {v : ℝ} (hv : 400 ≤ v) :
    ∃ (a0 : ℂ) (α₁ α₂ : ℝ → ℂ),
      a0 ≠ 0 ∧ Continuous α₁ ∧ Continuous α₂ ∧
      (∀ θ : ℝ, trimerF1.eval ![α₁ θ, (v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))] = 0) ∧
      (∀ θ : ℝ, trimerF1.eval ![α₂ θ, (v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))] = 0) ∧
      (∀ θ : ℝ, α₁ θ ≠ 0) ∧ (∀ θ : ℝ, α₂ θ ≠ 0) ∧
      ‖α₁ (Real.pi / 2)‖ ≤ v - 1.3 ∧ v + 1.3 ≤ ‖α₁ (-Real.pi / 2)‖ ∧
      ‖α₂ (-Real.pi / 2)‖ ≤ Real.sqrt 3 * v - 2.3 ∧ Real.sqrt 3 * v + 2.3 ≤ ‖α₂ (Real.pi / 2)‖ ∧
      trimerPα v = Polynomial.C a0 * (X - Polynomial.C (α₁ 0)) * (X - Polynomial.C (α₂ 0)) ∧
      (v - 0.1 ≤ ‖α₁ 0‖ ∧ ‖α₁ 0‖ ≤ v + 0.1) ∧
      (Real.sqrt 3 * v - 0.1 ≤ ‖α₂ 0‖ ∧ ‖α₂ 0‖ ≤ Real.sqrt 3 * v + 0.1) := by
  have hs := sTrimer_bounds
  have h1s_pos : 0 < 1 - sTrimer := by linarith only [hs.2]
  have hs_pos : 0 < sTrimer := by linarith only [hs.1]
  have ⟨hsqrtW_diff, hsqrtW_cont⟩ := bandSqrtW_spec hv
  have hA_ne : ∀ θ : ℝ, bandA v θ ≠ 0 := fun θ ↦ by
    simp [bandA, hs_pos.ne', show v ≠ 0 by linarith only [hv], Complex.exp_ne_zero]
  let α₁ : ℝ → ℂ := fun θ ↦
    (-bandB v θ - Complex.exp (2 * Complex.I * (θ : ℂ)) * bandSqrtW v θ) / (2 * bandA v θ)
  let α₂ : ℝ → ℂ := fun θ ↦
    (-bandB v θ + Complex.exp (2 * Complex.I * (θ : ℂ)) * bandSqrtW v θ) / (2 * bandA v θ)
  have hcontA : Continuous (fun t ↦ bandA v t) := by dsimp only [bandA]; fun_prop
  have hcontB : Continuous (fun t ↦ bandB v t) := by dsimp only [bandB]; fun_prop
  have hα₁_cont : Continuous α₁ := by
    dsimp only [α₁]; refine Continuous.div ?_ (continuous_const.mul hcontA) ?_
    · exact hcontB.neg.sub ((by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (2 * Complex.I * (θ : ℂ))).mul hsqrtW_cont)
    · intro θ; exact mul_ne_zero two_ne_zero (hA_ne θ)
  have hα₂_cont : Continuous α₂ := by
    dsimp only [α₂]; refine Continuous.div ?_ (continuous_const.mul hcontA) ?_
    · exact hcontB.neg.add ((by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (2 * Complex.I * (θ : ℂ))).mul hsqrtW_cont)
    · intro θ; exact mul_ne_zero two_ne_zero (hA_ne θ)
  have hF_quad : ∀ (θ : ℝ) (z : ℂ),
      trimerF1.eval ![z, (v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))] =
        bandA v θ * z ^ 2 + bandB v θ * z + bandC v θ := fun θ z ↦ by
    rw [trimerF1_def]
    simp only [bandA, bandB, bandC, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_X,
      MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hdisc_eq : ∀ θ : ℝ, (Complex.exp (2 * Complex.I * (θ : ℂ)) * bandSqrtW v θ) ^ 2 =
      bandB v θ ^ 2 - 4 * bandA v θ * bandC v θ := fun θ ↦ by
    have hsq : bandSqrtW v θ ^ 2 = bandW v θ := Complex.cpow_nat_inv_pow _ (by decide)
    rw [mul_pow, hsq, ← Complex.exp_nat_mul]
    dsimp only [bandW]
    have hexp : Complex.exp ((2 : ℕ) * (2 * Complex.I * (θ : ℂ))) *
        Complex.exp (-4 * Complex.I * (θ : ℂ)) = 1 := by
      rw [← Complex.exp_add, show ((2 : ℕ) : ℂ) * (2 * Complex.I * (θ : ℂ)) +
        -4 * Complex.I * (θ : ℂ) = 0 by push_cast; ring, Complex.exp_zero]
    calc Complex.exp ((2 : ℕ) * (2 * Complex.I * (θ : ℂ))) *
          ((bandB v θ ^ 2 - 4 * bandA v θ * bandC v θ) *
            Complex.exp (-4 * Complex.I * (θ : ℂ)))
        = (bandB v θ ^ 2 - 4 * bandA v θ * bandC v θ) *
            (Complex.exp ((2 : ℕ) * (2 * Complex.I * (θ : ℂ))) *
              Complex.exp (-4 * Complex.I * (θ : ℂ))) := by ring
      _ = bandB v θ ^ 2 - 4 * bandA v θ * bandC v θ := by rw [hexp, mul_one]
  have hα₁_root : ∀ θ : ℝ,
      trimerF1.eval ![α₁ θ, (v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))] = 0 := fun θ ↦ by
    rw [hF_quad]
    have h4A : 4 * bandA v θ * (bandA v θ * α₁ θ ^ 2 + bandB v θ * α₁ θ + bandC v θ) =
        (2 * bandA v θ * α₁ θ + bandB v θ) ^ 2 -
          (bandB v θ ^ 2 - 4 * bandA v θ * bandC v θ) := by ring
    have h2A : 2 * bandA v θ * α₁ θ + bandB v θ =
        -(Complex.exp (2 * Complex.I * (θ : ℂ)) * bandSqrtW v θ) := by
      dsimp only [α₁]; field_simp [hA_ne θ]; ring
    have hzero : 4 * bandA v θ * (bandA v θ * α₁ θ ^ 2 + bandB v θ * α₁ θ + bandC v θ) = 0 := by
      rw [h4A, h2A, neg_sq, hdisc_eq, sub_self]
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (hA_ne θ))
      (by rw [mul_zero]; exact hzero)
  have hα₂_root : ∀ θ : ℝ,
      trimerF1.eval ![α₂ θ, (v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))] = 0 := fun θ ↦ by
    rw [hF_quad]
    have h4A : 4 * bandA v θ * (bandA v θ * α₂ θ ^ 2 + bandB v θ * α₂ θ + bandC v θ) =
        (2 * bandA v θ * α₂ θ + bandB v θ) ^ 2 -
          (bandB v θ ^ 2 - 4 * bandA v θ * bandC v θ) := by ring
    have h2A : 2 * bandA v θ * α₂ θ + bandB v θ =
        Complex.exp (2 * Complex.I * (θ : ℂ)) * bandSqrtW v θ := by
      dsimp only [α₂]; field_simp [hA_ne θ]; ring
    have hzero : 4 * bandA v θ * (bandA v θ * α₂ θ ^ 2 + bandB v θ * α₂ θ + bandC v θ) = 0 := by
      rw [h4A, h2A, hdisc_eq, sub_self]
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (hA_ne θ))
      (by rw [mul_zero]; exact hzero)
  have hC_ne : ∀ θ : ℝ, bandC v θ ≠ 0 := fun θ ↦ by
    dsimp only [bandC]
    exact pow_ne_zero 3 (mul_ne_zero (by exact_mod_cast show v ≠ 0 by linarith only [hv])
      (Complex.exp_ne_zero _))
  have hα₁_ne : ∀ θ : ℝ, α₁ θ ≠ 0 := fun θ h0 ↦ by
    have hr := hα₁_root θ; rw [hF_quad, h0] at hr
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, zero_add] at hr
    exact hC_ne θ hr
  have hα₂_ne : ∀ θ : ℝ, α₂ θ ≠ 0 := fun θ h0 ↦ by
    have hr := hα₂_root θ; rw [hF_quad, h0] at hr
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, zero_add] at hr
    exact hC_ne θ hr
  have hα₁_approx : ∀ θ : ℝ, ‖α₁ θ - ((v : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) -
      Complex.I * (Real.sqrt 2 : ℂ))‖ ≤ 0.01 := fun θ ↦ by
    have hid : α₁ θ - ((v : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) -
        Complex.I * (Real.sqrt 2 : ℂ)) =
        (-Complex.exp (2 * Complex.I * (θ : ℂ)) * (bandSqrtW v θ - bandQ v θ) -
          ((1 - sTrimer : ℝ) : ℂ)) / (2 * bandA v θ) := by
      dsimp only [α₁]
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (hA_ne θ))
      rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (hA_ne θ))]
      rw [mul_sub, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (hA_ne θ))]
      have hexp : Complex.exp (2 * Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) =
          Complex.exp (Complex.I * (θ : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
      have hexp2 : Complex.exp (Complex.I * (θ : ℂ)) ^ 2 =
          Complex.exp (2 * Complex.I * (θ : ℂ)) := by
        rw [← Complex.exp_nat_mul]; push_cast; congr 1; ring
      have hq_exp : -Complex.exp (2 * Complex.I * (θ : ℂ)) * (bandSqrtW v θ - bandQ v θ) =
          -Complex.exp (2 * Complex.I * (θ : ℂ)) * bandSqrtW v θ +
            ((1 + sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2 * Complex.exp (2 * Complex.I * (θ : ℂ)) +
            Complex.I * ((Real.sqrt 2 * (1 - sTrimer) : ℝ) : ℂ) * (v : ℂ) *
              Complex.exp (Complex.I * (θ : ℂ)) := by
        dsimp only [bandQ]
        calc -Complex.exp (2 * Complex.I * (θ : ℂ)) * (bandSqrtW v θ -
              (((1 + sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2 +
                Complex.I * ((Real.sqrt 2 * (1 - sTrimer) : ℝ) : ℂ) * (v : ℂ) *
                  Complex.exp (-Complex.I * (θ : ℂ))))
            = -Complex.exp (2 * Complex.I * (θ : ℂ)) * bandSqrtW v θ +
                ((1 + sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2 * Complex.exp (2 * Complex.I * (θ : ℂ)) +
                Complex.I * ((Real.sqrt 2 * (1 - sTrimer) : ℝ) : ℂ) * (v : ℂ) *
                  (Complex.exp (2 * Complex.I * (θ : ℂ)) *
                    Complex.exp (-Complex.I * (θ : ℂ))) := by ring
          _ = _ := by rw [hexp]
      rw [hq_exp]
      dsimp only [bandA, bandB]
      rw [← hexp2]
      push_cast; ring
    rw [hid, norm_div]
    have hden : ‖2 * bandA v θ‖ = 2 * sTrimer * v := by
      dsimp only [bandA]
      have he1 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
      simp [he1, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
        Real.norm_of_nonneg (by positivity : 0 ≤ v)]
      ring
    have hnum : ‖-Complex.exp (2 * Complex.I * (θ : ℂ)) * (bandSqrtW v θ - bandQ v θ) -
        ((1 - sTrimer : ℝ) : ℂ)‖ ≤ 4 + (1 - sTrimer) := by
      have he2 : ‖Complex.exp (2 * Complex.I * (θ : ℂ))‖ = 1 := by
        rw [show 2 * Complex.I * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      calc _ ≤ ‖-Complex.exp (2 * Complex.I * (θ : ℂ)) * (bandSqrtW v θ - bandQ v θ)‖ +
              ‖((1 - sTrimer : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = ‖bandSqrtW v θ - bandQ v θ‖ + (1 - sTrimer) := by
            rw [norm_mul, norm_neg, he2, one_mul, Complex.norm_real,
              Real.norm_of_nonneg h1s_pos.le]
        _ ≤ 4 + (1 - sTrimer) := add_le_add (hsqrtW_diff θ) le_rfl
    rw [hden, div_le_iff₀ (by positivity)]
    exact hnum.trans (by nlinarith only [hs.1, hv])
  have hα₂_approx : ∀ θ : ℝ, ‖α₂ θ - (-(Real.sqrt 3 : ℂ) * (v : ℂ) *
      Complex.exp (Complex.I * (θ : ℂ)) - Complex.I * (Real.sqrt 6 : ℂ))‖ ≤ 0.01 := fun θ ↦ by
    have hs3 : (sTrimer : ℂ) * (Real.sqrt 3 : ℂ) = 1 := by
      have : sTrimer * Real.sqrt 3 = 1 := by
        rw [sTrimer_def, one_div_mul_cancel (by linarith only [sqrt3_bounds.1])]
      exact_mod_cast this
    have hs6 : (sTrimer : ℂ) * (Real.sqrt 6 : ℂ) = (Real.sqrt 2 : ℂ) := by
      have : sTrimer * Real.sqrt 6 = Real.sqrt 2 := by
        rw [sTrimer_def, show (6 : ℝ) = 3 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
        field_simp [(by linarith only [sqrt3_bounds.1] : Real.sqrt 3 ≠ 0)]
      exact_mod_cast this
    have hid : α₂ θ - (-(Real.sqrt 3 : ℂ) * (v : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) -
        Complex.I * (Real.sqrt 6 : ℂ)) =
        (Complex.exp (2 * Complex.I * (θ : ℂ)) * (bandSqrtW v θ - bandQ v θ) -
          ((1 - sTrimer : ℝ) : ℂ)) / (2 * bandA v θ) := by
      dsimp only [α₂]
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (hA_ne θ))
      rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (hA_ne θ))]
      rw [mul_sub, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (hA_ne θ))]
      have hexp : Complex.exp (2 * Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) =
          Complex.exp (Complex.I * (θ : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
      have hexp2 : Complex.exp (Complex.I * (θ : ℂ)) ^ 2 =
          Complex.exp (2 * Complex.I * (θ : ℂ)) := by
        rw [← Complex.exp_nat_mul]; push_cast; congr 1; ring
      have hq_exp : Complex.exp (2 * Complex.I * (θ : ℂ)) * (bandSqrtW v θ - bandQ v θ) =
          Complex.exp (2 * Complex.I * (θ : ℂ)) * bandSqrtW v θ -
            ((1 + sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2 * Complex.exp (2 * Complex.I * (θ : ℂ)) -
            Complex.I * ((Real.sqrt 2 * (1 - sTrimer) : ℝ) : ℂ) * (v : ℂ) *
              Complex.exp (Complex.I * (θ : ℂ)) := by
        dsimp only [bandQ]
        calc Complex.exp (2 * Complex.I * (θ : ℂ)) * (bandSqrtW v θ -
              (((1 + sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2 +
                Complex.I * ((Real.sqrt 2 * (1 - sTrimer) : ℝ) : ℂ) * (v : ℂ) *
                  Complex.exp (-Complex.I * (θ : ℂ))))
            = Complex.exp (2 * Complex.I * (θ : ℂ)) * bandSqrtW v θ -
                ((1 + sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2 * Complex.exp (2 * Complex.I * (θ : ℂ)) -
                Complex.I * ((Real.sqrt 2 * (1 - sTrimer) : ℝ) : ℂ) * (v : ℂ) *
                  (Complex.exp (2 * Complex.I * (θ : ℂ)) *
                    Complex.exp (-Complex.I * (θ : ℂ))) := by ring
          _ = _ := by rw [hexp]
      rw [hq_exp]
      dsimp only [bandA, bandB]
      rw [← hexp2]
      calc (-(((1 - sTrimer : ℝ) : ℂ) - Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) *
            ((v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
            ((1 - sTrimer : ℝ) : ℂ) * ((v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2) +
            Complex.exp (Complex.I * (θ : ℂ)) ^ 2 * bandSqrtW v θ) -
            2 * (-(sTrimer : ℂ) * (v : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
              (-(Real.sqrt 3 : ℂ) * (v : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) -
                Complex.I * (Real.sqrt 6 : ℂ))
          = Complex.exp (Complex.I * (θ : ℂ)) ^ 2 * bandSqrtW v θ +
              (((1 - sTrimer : ℝ) : ℂ) - 2 * ((sTrimer : ℂ) * (Real.sqrt 3 : ℂ))) *
                (v : ℂ) ^ 2 * Complex.exp (Complex.I * (θ : ℂ)) ^ 2 +
              Complex.I * (((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) -
                2 * ((sTrimer : ℂ) * (Real.sqrt 6 : ℂ))) * (v : ℂ) *
                Complex.exp (Complex.I * (θ : ℂ)) - ((1 - sTrimer : ℝ) : ℂ) := by ring
        _ = _ := by rw [hs3, hs6]; push_cast; ring
    rw [hid, norm_div]
    have hden : ‖2 * bandA v θ‖ = 2 * sTrimer * v := by
      dsimp only [bandA]
      have he1 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
      simp [he1, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
        Real.norm_of_nonneg (by positivity : 0 ≤ v)]
      ring
    have hnum : ‖Complex.exp (2 * Complex.I * (θ : ℂ)) * (bandSqrtW v θ - bandQ v θ) -
        ((1 - sTrimer : ℝ) : ℂ)‖ ≤ 4 + (1 - sTrimer) := by
      have he2 : ‖Complex.exp (2 * Complex.I * (θ : ℂ))‖ = 1 := by
        rw [show 2 * Complex.I * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      calc _ ≤ ‖Complex.exp (2 * Complex.I * (θ : ℂ)) * (bandSqrtW v θ - bandQ v θ)‖ +
              ‖((1 - sTrimer : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = ‖bandSqrtW v θ - bandQ v θ‖ + (1 - sTrimer) := by
            rw [norm_mul, he2, one_mul, Complex.norm_real, Real.norm_of_nonneg h1s_pos.le]
        _ ≤ 4 + (1 - sTrimer) := add_le_add (hsqrtW_diff θ) le_rfl
    rw [hden, div_le_iff₀ (by positivity)]
    exact hnum.trans (by nlinarith only [hs.1, hv])
  have h1_lo : ‖α₁ (Real.pi / 2)‖ ≤ v - 1.3 := by
    have h_ex : (v : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) -
        Complex.I * (Real.sqrt 2 : ℂ) = Complex.I * ((v - Real.sqrt 2 : ℝ) : ℂ) := by
      rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi : ℂ) / 2) * Complex.I by
        push_cast; ring, Complex.exp_pi_div_two_mul_I]
      push_cast; ring
    have hnorm0 : ‖(v : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) -
        Complex.I * (Real.sqrt 2 : ℂ)‖ = v - Real.sqrt 2 := by
      rw [h_ex, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith only [hv, sqrt2_bounds.2])]
    have hres := norm_bounds_of_approx (hα₁_approx (Real.pi / 2)) hnorm0.ge hnorm0.le
    exact le_trans hres.2 (by linarith only [sqrt2_bounds.1])
  have h1_hi : v + 1.3 ≤ ‖α₁ (-Real.pi / 2)‖ := by
    have h_ex : (v : ℂ) * Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ)) -
        Complex.I * (Real.sqrt 2 : ℂ) = -Complex.I * ((v + Real.sqrt 2 : ℝ) : ℂ) := by
      rw [show Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) = -(((Real.pi : ℂ) / 2) * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
      push_cast; ring
    have hnorm0 : ‖(v : ℂ) * Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ)) -
        Complex.I * (Real.sqrt 2 : ℂ)‖ = v + Real.sqrt 2 := by
      rw [h_ex, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith only [hv, sqrt2_bounds.1])]
    have hres := norm_bounds_of_approx (hα₁_approx (-Real.pi / 2)) hnorm0.ge hnorm0.le
    exact le_trans (by linarith only [sqrt2_bounds.1]) hres.1
  have hsq6 : (2.44 : ℝ) < Real.sqrt 6 ∧ Real.sqrt 6 < 2.45 :=
    ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num,
      by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
  have h2_lo : ‖α₂ (-Real.pi / 2)‖ ≤ Real.sqrt 3 * v - 2.3 := by
    have h_ex : -(Real.sqrt 3 : ℂ) * (v : ℂ) *
        Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ)) - Complex.I * (Real.sqrt 6 : ℂ) =
        Complex.I * ((Real.sqrt 3 * v - Real.sqrt 6 : ℝ) : ℂ) := by
      rw [show Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) = -(((Real.pi : ℂ) / 2) * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
      push_cast; ring
    have hnorm0 : ‖-(Real.sqrt 3 : ℂ) * (v : ℂ) *
        Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ)) - Complex.I * (Real.sqrt 6 : ℂ)‖ =
        Real.sqrt 3 * v - Real.sqrt 6 := by
      rw [h_ex, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by nlinarith only [hv, sqrt3_bounds.1, hsq6.2])]
    have hres := norm_bounds_of_approx (hα₂_approx (-Real.pi / 2)) hnorm0.ge hnorm0.le
    exact le_trans hres.2 (by linarith only [hsq6.1])
  have h2_hi : Real.sqrt 3 * v + 2.3 ≤ ‖α₂ (Real.pi / 2)‖ := by
    have h_ex : -(Real.sqrt 3 : ℂ) * (v : ℂ) *
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) - Complex.I * (Real.sqrt 6 : ℂ) =
        -Complex.I * ((Real.sqrt 3 * v + Real.sqrt 6 : ℝ) : ℂ) := by
      rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi : ℂ) / 2) * Complex.I by
        push_cast; ring, Complex.exp_pi_div_two_mul_I]
      push_cast; ring
    have hnorm0 : ‖-(Real.sqrt 3 : ℂ) * (v : ℂ) *
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) - Complex.I * (Real.sqrt 6 : ℂ)‖ =
        Real.sqrt 3 * v + Real.sqrt 6 := by
      rw [h_ex, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by nlinarith only [hv, sqrt3_bounds.1, hsq6.1])]
    have hres := norm_bounds_of_approx (hα₂_approx (Real.pi / 2)) hnorm0.ge hnorm0.le
    exact le_trans (by linarith only [hsq6.1]) hres.1
  have hP_fac : trimerPα v = Polynomial.C (bandA v 0) * (X - Polynomial.C (α₁ 0)) *
      (X - Polynomial.C (α₂ 0)) := by
    have hsum : α₁ 0 + α₂ 0 = -bandB v 0 / bandA v 0 := by
      dsimp only [α₁, α₂]; field_simp [hA_ne 0]; ring
    have hprod : α₁ 0 * α₂ 0 = bandC v 0 / bandA v 0 := by
      dsimp only [α₁, α₂]
      have hsq : (Complex.exp (2 * Complex.I * ((0 : ℝ) : ℂ)) * bandSqrtW v 0) ^ 2 =
          bandB v 0 ^ 2 - 4 * bandA v 0 * bandC v 0 := hdisc_eq 0
      field_simp [hA_ne 0]
      linear_combination -hsq
    have hB_eq : bandB v 0 = -(bandA v 0 * (α₁ 0 + α₂ 0)) := by
      rw [hsum]; field_simp [hA_ne 0]
    have hC_eq : bandC v 0 = bandA v 0 * (α₁ 0 * α₂ 0) := by
      rw [hprod]; field_simp [hA_ne 0]
    have hA0 : bandA v 0 = -(sTrimer : ℂ) * (v : ℂ) := by simp [bandA]
    have hB0 : bandB v 0 = ((1 - sTrimer : ℝ) : ℂ) -
        Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (v : ℂ) -
        ((1 - sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2 := by simp [bandB]
    have hC0 : bandC v 0 = (v : ℂ) ^ 3 := by simp [bandC]
    calc trimerPα v = Polynomial.C (bandA v 0) * X ^ 2 +
            Polynomial.C (bandB v 0) * X + Polynomial.C (bandC v 0) := by
            rw [trimerPα_def, hA0, hB0, hC0]
      _ = Polynomial.C (bandA v 0) * (X ^ 2 - Polynomial.C (α₁ 0 + α₂ 0) * X +
            Polynomial.C (α₁ 0 * α₂ 0)) := by
            rw [hB_eq, hC_eq]; simp only [map_neg, map_mul]; ring
      _ = Polynomial.C (bandA v 0) * (X - Polynomial.C (α₁ 0)) *
            (X - Polynomial.C (α₂ 0)) := by
            simp only [map_add, map_mul]; ring
  have hα₁0_range : v - 0.1 ≤ ‖α₁ 0‖ ∧ ‖α₁ 0‖ ≤ v + 0.1 := by
    have h0 := hα₁_approx 0
    have hex : (v : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) - Complex.I * (Real.sqrt 2 : ℂ) =
        (v : ℂ) - Complex.I * (Real.sqrt 2 : ℂ) := by simp
    rw [hex] at h0
    have hnorm_ref_lo : v ≤ ‖(v : ℂ) - Complex.I * (Real.sqrt 2 : ℂ)‖ := by
      have hre : ((v : ℂ) - Complex.I * (Real.sqrt 2 : ℂ)).re = v := by simp
      calc v = |((v : ℂ) - Complex.I * (Real.sqrt 2 : ℂ)).re| := by
            rw [hre, abs_of_pos (by linarith only [hv])]
        _ ≤ _ := Complex.abs_re_le_norm _
    have hnorm_ref_hi : ‖(v : ℂ) - Complex.I * (Real.sqrt 2 : ℂ)‖ ≤ v + 0.05 := by
      have hnsq : ‖(v : ℂ) - Complex.I * (Real.sqrt 2 : ℂ)‖ =
          Real.sqrt (v ^ 2 + 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]
        have hre : ((v : ℂ) - Complex.I * (Real.sqrt 2 : ℂ)).re = v := by simp
        have him : ((v : ℂ) - Complex.I * (Real.sqrt 2 : ℂ)).im = -Real.sqrt 2 := by simp
        rw [hre, him, ← sq, ← sq, neg_sq, Real.sq_sqrt (by norm_num)]
      rw [hnsq, Real.sqrt_le_iff]
      have hdiff : (v + 0.05) ^ 2 - (v ^ 2 + 2) = 0.1 * v - 1.9975 := by ring
      have hpos : 0 ≤ 0.1 * v - 1.9975 := by linarith only [hv]
      exact ⟨by linarith only [hv], by linarith only [hdiff, hpos]⟩
    have hres := norm_bounds_of_approx h0 hnorm_ref_lo hnorm_ref_hi
    exact ⟨le_trans (by linarith only) hres.1, le_trans hres.2 (by linarith only)⟩
  have hα₂0_range : Real.sqrt 3 * v - 0.1 ≤ ‖α₂ 0‖ ∧ ‖α₂ 0‖ ≤ Real.sqrt 3 * v + 0.1 := by
    have h0 := hα₂_approx 0
    have hex : -(Real.sqrt 3 : ℂ) * (v : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) -
        Complex.I * (Real.sqrt 6 : ℂ) =
        -(Real.sqrt 3 : ℂ) * (v : ℂ) - Complex.I * (Real.sqrt 6 : ℂ) := by simp
    rw [hex] at h0
    have hnorm_ref_lo : Real.sqrt 3 * v ≤
        ‖-(Real.sqrt 3 : ℂ) * (v : ℂ) - Complex.I * (Real.sqrt 6 : ℂ)‖ := by
      have hre : (-(Real.sqrt 3 : ℂ) * (v : ℂ) - Complex.I * (Real.sqrt 6 : ℂ)).re =
          -(Real.sqrt 3 * v) := by simp
      have hpos : 0 ≤ Real.sqrt 3 * v := by nlinarith only [hv, sqrt3_bounds.1]
      calc Real.sqrt 3 * v = |(-(Real.sqrt 3 : ℂ) * (v : ℂ) -
            Complex.I * (Real.sqrt 6 : ℂ)).re| := by rw [hre, abs_neg, abs_of_nonneg hpos]
        _ ≤ _ := Complex.abs_re_le_norm _
    have hnorm_ref_hi : ‖-(Real.sqrt 3 : ℂ) * (v : ℂ) - Complex.I * (Real.sqrt 6 : ℂ)‖ ≤
        Real.sqrt 3 * v + 0.05 := by
      have hnsq : ‖-(Real.sqrt 3 : ℂ) * (v : ℂ) - Complex.I * (Real.sqrt 6 : ℂ)‖ =
          Real.sqrt ((Real.sqrt 3 * v) ^ 2 + 6) := by
        rw [Complex.norm_def, Complex.normSq_apply]
        have hre : (-(Real.sqrt 3 : ℂ) * (v : ℂ) - Complex.I * (Real.sqrt 6 : ℂ)).re =
            -(Real.sqrt 3 * v) := by simp
        have him : (-(Real.sqrt 3 : ℂ) * (v : ℂ) - Complex.I * (Real.sqrt 6 : ℂ)).im =
            -Real.sqrt 6 := by simp
        rw [hre, him, ← sq, ← sq, neg_sq, neg_sq, Real.sq_sqrt (by norm_num)]
      rw [hnsq, Real.sqrt_le_iff]
      have hdiff : (Real.sqrt 3 * v + 0.05) ^ 2 - ((Real.sqrt 3 * v) ^ 2 + 6) =
          0.1 * Real.sqrt 3 * v - 5.9975 := by ring
      have hpos : 0 ≤ 0.1 * Real.sqrt 3 * v - 5.9975 := by nlinarith only [hv, sqrt3_bounds.1]
      exact ⟨by nlinarith only [hv, sqrt3_bounds.1], by linarith only [hdiff, hpos]⟩
    have hres := norm_bounds_of_approx h0 hnorm_ref_lo hnorm_ref_hi
    exact ⟨le_trans (by linarith only) hres.1, le_trans hres.2 (by linarith only)⟩
  exact ⟨bandA v 0, α₁, α₂, hA_ne 0, hα₁_cont, hα₂_cont, hα₁_root, hα₂_root,
    hα₁_ne, hα₂_ne, h1_lo, h1_hi, h2_lo, h2_hi, hP_fac, hα₁0_range, hα₂0_range⟩

theorem trimer_vacuole_no_large_v {u v : ℝ} (hu : 0 < u) (hv : 400 ≤ v)
    (hnot : ![Real.log u, Real.log v] ∉ Complex.amoeba trimerF1.polyZeroLocus)
    (hn1 : countRootsInDisk (trimerPα v) u = 1)
    (hn2 : countRootsInDisk (trimerPLam u) v = 1) : False := by
  have hs := sTrimer_bounds
  have hc11 := trimer_coeff11_bounds
  have h1s_pos : 0 < 1 - sTrimer := by linarith [hs.2]
  have hs_pos : 0 < sTrimer := by linarith [hs.1]
  by_cases hu_lo : u ≤ 0.6 * v
  · have hP₀ : countRootsInDisk (Polynomial.C ((v : ℂ) ^ 3)) u = 0 :=
      countRootsInDisk_C _ _
    have hlt : ∀ z : ℂ, ‖z‖ = u → ‖(trimerPα v - Polynomial.C ((v : ℂ) ^ 3)).eval z‖ <
        ‖(Polynomial.C ((v : ℂ) ^ 3)).eval z‖ := fun z hz ↦ by
      have heq : (trimerPα v - Polynomial.C ((v : ℂ) ^ 3)).eval z =
          -(sTrimer : ℂ) * (v : ℂ) * z ^ 2 +
            (((1 - sTrimer : ℝ) : ℂ) - Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) *
              (v : ℂ) - ((1 - sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2) * z := by
        simp [trimerPα]
      rw [heq, Polynomial.eval_C, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hsub_le : ‖-(sTrimer : ℂ) * (v : ℂ) * z ^ 2 +
          (((1 - sTrimer : ℝ) : ℂ) - Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) *
            (v : ℂ) - ((1 - sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2) * z‖ ≤
          sTrimer * v * u ^ 2 + ((1 - sTrimer) + Real.sqrt 2 * (1 + sTrimer) * v +
            (1 - sTrimer) * v ^ 2) * u := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
            Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow, hz]
        · rw [norm_mul, hz]
          refine mul_le_mul_of_nonneg_right ?_ hu.le
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
            · rw [Complex.norm_real, Real.norm_of_nonneg h1s_pos.le]
            · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_of_nonneg (by linarith [hc11.1]), Complex.norm_real,
                Real.norm_of_nonneg (by positivity)]
          · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h1s_pos.le,
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hu2 : u ^ 2 ≤ 0.36 * v ^ 2 := by nlinarith only [hu, hu_lo]
      have h1 : sTrimer * v * u ^ 2 ≤ 0.58 * 0.36 * v ^ 3 :=
        calc sTrimer * v * u ^ 2 ≤ 0.58 * v * (0.36 * v ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hs.2.le (by positivity)) hu2
                (by positivity) (by positivity)
          _ = 0.58 * 0.36 * v ^ 3 := by ring
      have h2 : ((1 - sTrimer) + Real.sqrt 2 * (1 + sTrimer) * v + (1 - sTrimer) * v ^ 2) * u ≤
          (0.43 + 2.25 * v + 0.43 * v ^ 2) * (0.6 * v) := by
        refine mul_le_mul ?_ hu_lo hu.le (by positivity)
        have h1s_le : 1 - sTrimer ≤ 0.43 := by linarith only [hs.1]
        have hvv : (1 - sTrimer) * v ^ 2 ≤ 0.43 * v ^ 2 :=
          mul_le_mul_of_nonneg_right h1s_le (by positivity)
        have hvv2 : Real.sqrt 2 * (1 + sTrimer) * v ≤ 2.25 * v :=
          mul_le_mul_of_nonneg_right hc11.2.le (by positivity)
        linarith only [h1s_le, hvv, hvv2]
      nlinarith only [hv, hsub_le, h1, h2]
    have heq0 := countRootsInDisk_eq_of_norm_sub_lt hu hlt
    rw [hP₀] at heq0; omega
  push Not at hu_lo
  by_cases hu_hi : 2.5 * v ≤ u
  · have hc2 : -(sTrimer : ℂ) * (v : ℂ) ≠ 0 := by
      simp [hs_pos.ne', show v ≠ 0 by linarith]
    have hP₀ : countRootsInDisk (Polynomial.C (-(sTrimer : ℂ) * (v : ℂ)) * X ^ 2) u = 2 := by
      rw [countRootsInDisk_C_mul_X_pow hc2]
      simp [hu]
    have hlt : ∀ z : ℂ, ‖z‖ = u →
        ‖(trimerPα v - Polynomial.C (-(sTrimer : ℂ) * (v : ℂ)) * X ^ 2).eval z‖ <
        ‖(Polynomial.C (-(sTrimer : ℂ) * (v : ℂ)) * X ^ 2).eval z‖ := fun z hz ↦ by
      have heq : (trimerPα v - Polynomial.C (-(sTrimer : ℂ) * (v : ℂ)) * X ^ 2).eval z =
          (((1 - sTrimer : ℝ) : ℂ) - Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) *
            (v : ℂ) - ((1 - sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2) * z + (v : ℂ) ^ 3 := by
        simp [trimerPα]; ring
      rw [heq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow, hz]
      have hsub_le : ‖(((1 - sTrimer : ℝ) : ℂ) -
          Complex.I * ((Real.sqrt 2 * (1 + sTrimer) : ℝ) : ℂ) * (v : ℂ) -
          ((1 - sTrimer : ℝ) : ℂ) * (v : ℂ) ^ 2) * z + (v : ℂ) ^ 3‖ ≤
          ((1 - sTrimer) + Real.sqrt 2 * (1 + sTrimer) * v + (1 - sTrimer) * v ^ 2) * u +
            v ^ 3 := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, hz]
          refine mul_le_mul_of_nonneg_right ?_ hu.le
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
            · rw [Complex.norm_real, Real.norm_of_nonneg h1s_pos.le]
            · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_of_nonneg (by linarith [hc11.1]), Complex.norm_real,
                Real.norm_of_nonneg (by positivity)]
          · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h1s_pos.le,
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        · rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h25 : v ≤ 0.4 * u := by linarith only [hu_hi]
      have h1 : (1 - sTrimer) * u ≤ 0.43 * u :=
        mul_le_mul_of_nonneg_right (by linarith only [hs.1]) hu.le
      have h2 : Real.sqrt 2 * (1 + sTrimer) * v * u ≤ 2.25 * v * u :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc11.2.le (by positivity)) hu.le
      have h3 : (1 - sTrimer) * v ^ 2 * u ≤ 0.172 * (u ^ 2 * v) := by
        calc (1 - sTrimer) * v ^ 2 * u = ((1 - sTrimer) * v) * (v * u) := by ring
          _ ≤ (0.43 * (0.4 * u)) * (v * u) :=
              mul_le_mul_of_nonneg_right (by nlinarith only [hs.1, h25, hv]) (by positivity)
          _ = 0.172 * (u ^ 2 * v) := by ring
      have h4 : v ^ 3 ≤ 0.16 * (u ^ 2 * v) := by
        calc v ^ 3 = v ^ 2 * v := by ring
          _ ≤ (0.4 * u) ^ 2 * v :=
              mul_le_mul_of_nonneg_right (by nlinarith only [hv, h25]) (by positivity)
          _ = 0.16 * (u ^ 2 * v) := by ring
      have h5 : 0.43 * u ≤ 0.002 * (u ^ 2 * v) := by nlinarith only [hu, hv, hu_hi]
      have h6 : 2.25 * v * u ≤ 0.01 * (u ^ 2 * v) := by nlinarith only [hu, hv, hu_hi]
      have hlead : 0.57 * (u ^ 2 * v) ≤ sTrimer * v * u ^ 2 := by
        calc 0.57 * (u ^ 2 * v) ≤ sTrimer * (u ^ 2 * v) :=
              mul_le_mul_of_nonneg_right hs.1.le (by positivity)
          _ = sTrimer * v * u ^ 2 := by ring
      have hdist : ((1 - sTrimer) + Real.sqrt 2 * (1 + sTrimer) * v +
          (1 - sTrimer) * v ^ 2) * u + v ^ 3 =
          (1 - sTrimer) * u + Real.sqrt 2 * (1 + sTrimer) * v * u +
            (1 - sTrimer) * v ^ 2 * u + v ^ 3 := by ring
      have huv_pos : 0 < u ^ 2 * v := by positivity
      linarith only [hsub_le, hdist, h1, h2, h3, h4, h5, h6, hlead, huv_pos]
    have heq2 := countRootsInDisk_eq_of_norm_sub_lt hu hlt
    rw [hP₀] at heq2; omega
  push Not at hu_hi
  obtain ⟨a0, α₁, α₂, ha0, hα₁_cont, hα₂_cont, hα₁_root, hα₂_root, hα₁_ne, hα₂_ne,
      h1_lo, h1_hi, h2_lo, h2_hi, hP_fac, hα₁0_range, hα₂0_range⟩ :=
    trimer_vacuole_band_roots hv
  by_cases hband1 : v - 1.3 ≤ u ∧ u ≤ v + 1.3
  · exact hnot (exists_amoeba_of_continuous_root hu (by linarith only [hv]) hα₁_cont hα₁_root
      hα₁_ne (le_trans h1_lo hband1.1) (le_trans hband1.2 h1_hi))
  by_cases hband2 : Real.sqrt 3 * v - 2.3 ≤ u ∧ u ≤ Real.sqrt 3 * v + 2.3
  · exact hnot (exists_amoeba_of_continuous_root hu (by linarith only [hv]) hα₂_cont hα₂_root
      hα₂_ne (le_trans h2_lo hband2.1) (le_trans hband2.2 h2_hi))
  by_cases h_lo : u < v - 1.3
  · have hcnt := countRootsInDisk_quad_of_factor ha0 hP_fac u
    have h1 : ¬ ‖α₁ 0‖ < u :=
      not_lt_of_ge ((by linarith only [h_lo] : u ≤ v - 0.1).trans hα₁0_range.1)
    have h2 : ¬ ‖α₂ 0‖ < u := not_lt_of_ge
      ((by nlinarith only [hv, h_lo, sqrt3_bounds.1] : u ≤ Real.sqrt 3 * v - 0.1).trans
        hα₂0_range.1)
    simp only [h1, ↓reduceIte, h2, add_zero] at hcnt
    omega
  by_cases h_hi : Real.sqrt 3 * v + 2.3 < u
  · have hcnt := countRootsInDisk_quad_of_factor ha0 hP_fac u
    have h1 : ‖α₁ 0‖ < u := lt_of_le_of_lt hα₁0_range.2
      (by nlinarith only [hv, h_hi, sqrt3_bounds.1])
    have h2 : ‖α₂ 0‖ < u := lt_of_le_of_lt hα₂0_range.2 (by linarith only [h_hi])
    simp only [h1, ↓reduceIte, h2] at hcnt
    omega
  have hu_mid : v + 1.3 < u ∧ u < Real.sqrt 3 * v - 2.3 := by
    constructor <;> by_contra hle <;> push Not at hle
    · exact hband1 ⟨by linarith only [h_lo], hle⟩
    · exact hband2 ⟨hle, by linarith only [h_hi]⟩
  exact trimer_vacuole_no_large_v_mid hu hv hu_mid hn2


end Papers.arxiv_2301_13485
