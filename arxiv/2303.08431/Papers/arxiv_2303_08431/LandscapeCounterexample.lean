module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinbin Han, Meisam Razaviyayn, Renyuan Xu,
   "Policy Gradient Converges to the Globally Optimal Policy for Nearly Linear-Quadratic
   Regulators", arXiv:2303.08431 (v1), https://arxiv.org/abs/2303.08431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08431.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Stability Region Inclusion and Landscape Radius Counterexample

Strengthens the LQR initialization stability constants to `≥ 1`, proves the neighborhood inclusion
`Lambda (linK A B C Q R) δ ⊆ Omega A B C c₁ ρ₁ c₂` (`arxiv.tex:511-532`), and constructs a
genuine-carrier counterexample refuting Theorem 4.7's `δ` formula (`arxiv.tex:497, 598`).

## Main declarations

* `Papers.arxiv_2303_08431.exists_linInit_stability_constants_ge_one`: `c₁Lin, c₂Lin ≥ 1`.
* `Papers.arxiv_2303_08431.lambda_subset_omega`: `Lambda ⊆ Omega` inclusion (`arxiv.tex:511-532`).
* `Papers.arxiv_2303_08431.linK_mem_omega`: immediate corollary `linK A B C Q R ∈ Omega`.
* `Papers.arxiv_2303_08431.thm_landscape_delta_counterexample`: refutes Theorem 4.7's `δ` scaling.

## Source correspondence

* `arxiv.tex`, Section 4.2 (`\label{thm: landscape}`, lines
  487--532 and 596--599), `arXiv:2303.08431v5`.

## Formalization Notes

* `\label{thm: landscape}` (`arxiv.tex:497, 598`) gives
  `δ ≍ (1 - ρ₁)^4 σ_x σ / ((c₁ + c₂) c₁^6 Γ^2 D₀)`, missing `Γ^3 D₀` in `μ / (12 C₁ C_E)`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_08431

/-! ### 1. Stability Constants `≥ 1` and `Lambda ⊆ Omega` Inclusion -/

/-- Strengthening of `exists_linInit_stability_constants` ensuring `1 ≤ c₁Lin` and
`1 ≤ c₂Lin`. -/
theorem exists_linInit_stability_constants_ge_one {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hctrl : Matrix.IsControllable A B) :
    ∃ c₁Lin ≥ 1, ∃ ρ₁Lin ∈ Set.Ioo (0 : ℝ) 1, ∃ c₂Lin ≥ 1,
      linK A B C Q R ∈ Omega A B C c₁Lin ρ₁Lin c₂Lin := by
  obtain ⟨c₁', _, ρ₁', hρ₁', c₂', _, hmem⟩ :=
    exists_linInit_stability_constants A B C hQ hR hctrl
  refine ⟨max c₁' 1, le_max_right _ _, ρ₁', hρ₁', max c₂' 1, le_max_right _ _, ?_⟩
  rw [mem_omega_iff] at hmem ⊢
  exact ⟨fun t ht ↦ (hmem.1 t ht).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ₁'.1.le _)),
    hmem.2.trans (le_max_left _ _)⟩

private lemma spectralNorm_sum_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) ℝ) :
    Matrix.spectralNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, Matrix.spectralNorm (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.spectralNorm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.spectralNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma pow_add_eq_variation_of_constants {n : ℕ} (A₀ Δ : Matrix (Fin n) (Fin n) ℝ)
    (t : ℕ) :
    (A₀ + Δ) ^ t =
      A₀ ^ t + ∑ k ∈ Finset.range t, A₀ ^ (t - 1 - k) * Δ * (A₀ + Δ) ^ k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', add_mul]; nth_rw 1 [ih]
    rw [mul_add, ← pow_succ', Finset.mul_sum, Finset.sum_range_succ, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, Matrix.one_mul, Finset.sum_congr rfl fun k hk ↦ by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_succ',
          show t - 1 - k + 1 = t - k by have := Finset.mem_range.mp hk; omega]]
    abel

private lemma real_pow_add_sum_sub_eq (ρ r : ℝ) (t : ℕ) :
    ρ ^ (t + 1) + ∑ k ∈ Finset.range (t + 1), (r - ρ) * (ρ ^ (t - k) * r ^ k) =
      r ^ (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, show
      ∑ k ∈ Finset.range (t + 1), (r - ρ) * (ρ ^ (t + 1 - k) * r ^ k) =
        ρ * ∑ k ∈ Finset.range (t + 1), (r - ρ) * (ρ ^ (t - k) * r ^ k) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := Finset.mem_range.mp hk
      rw [show t + 1 - k = (t - k) + 1 by omega, pow_succ']; ring]
    rw [pow_succ' ρ, pow_succ' r]; linear_combination ρ * ih

private lemma spectralNorm_add_perturb_pow_le {n : ℕ} (A₀ Δ : Matrix (Fin n) (Fin n) ℝ)
    {c₀ ρ₀ ℓf : ℝ} (hc₀ : 1 ≤ c₀) (hρ₀ : 0 ≤ ρ₀) (hℓf : 0 ≤ ℓf)
    (hA₀ : ∀ t : ℕ, Matrix.spectralNorm (A₀ ^ t) ≤ c₀ * ρ₀ ^ t)
    (hΔ : Matrix.spectralNorm Δ ≤ ℓf) (t : ℕ) :
    Matrix.spectralNorm ((A₀ + Δ) ^ t) ≤ c₀ * (ρ₀ + c₀ * ℓf) ^ t := by
  have hc₀_pos : 0 < c₀ := zero_lt_one.trans_le hc₀
  have hr_nn : 0 ≤ ρ₀ + c₀ * ℓf := by positivity
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | t
    · simp only [pow_zero, mul_one]
      refine (Matrix.spectralNorm_le_iff hc₀_pos.le).mpr fun x ↦ ?_
      rw [show (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x by ext i; simp]
      exact le_mul_of_one_le_left (norm_nonneg x) hc₀
    · rw [pow_add_eq_variation_of_constants, Nat.add_sub_cancel]
      refine (Matrix.spectralNorm_add_le _ _).trans ?_
      have hsum : Matrix.spectralNorm
            (∑ k ∈ Finset.range (t + 1), A₀ ^ (t - k) * Δ * (A₀ + Δ) ^ k) ≤
          c₀ * ∑ k ∈ Finset.range (t + 1),
            ((ρ₀ + c₀ * ℓf) - ρ₀) * (ρ₀ ^ (t - k) * (ρ₀ + c₀ * ℓf) ^ k) := by
        rw [Finset.mul_sum]
        refine (spectralNorm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        have h1 : Matrix.spectralNorm (A₀ ^ (t - k) * Δ * (A₀ + Δ) ^ k) ≤
            Matrix.spectralNorm (A₀ ^ (t - k)) * Matrix.spectralNorm Δ *
              Matrix.spectralNorm ((A₀ + Δ) ^ k) :=
          (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg _))
        exact h1.trans <| (mul_le_mul (mul_le_mul (hA₀ (t - k)) hΔ (Matrix.spectralNorm_nonneg _)
          (by positivity)) (ih k (Finset.mem_range.mp hk)) (Matrix.spectralNorm_nonneg _)
          (by positivity)).trans_eq (by ring)
      calc Matrix.spectralNorm (A₀ ^ (t + 1)) +
            Matrix.spectralNorm (∑ k ∈ Finset.range (t + 1), A₀ ^ (t - k) * Δ * (A₀ + Δ) ^ k)
          ≤ c₀ * (ρ₀ ^ (t + 1) + ∑ k ∈ Finset.range (t + 1),
              ((ρ₀ + c₀ * ℓf) - ρ₀) * (ρ₀ ^ (t - k) * (ρ₀ + c₀ * ℓf) ^ k)) := by
            rw [mul_add]; exact add_le_add (hA₀ (t + 1)) hsum
        _ = c₀ * (ρ₀ + c₀ * ℓf) ^ (t + 1) := by rw [real_pow_add_sum_sub_eq]

/-- Stability ball inclusion `Lambda (linK A B C Q R) δ ⊆ Omega A B C c₁ ρ₁ c₂`
(`arxiv.tex:511-532`). -/
theorem lambda_subset_omega {n p d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {c₁Lin ρ₁Lin c₂Lin c₁ ρ₁ c₂ δ : ℝ}
    (hlinK : linK A B C Q R ∈ Omega A B C c₁Lin ρ₁Lin c₂Lin)
    (hc₁Lin : 1 ≤ c₁Lin) (hρ₁Lin : ρ₁Lin ∈ Set.Ioo (0 : ℝ) 1)
    (hc₁ : 2 * c₁Lin ≤ c₁) (hc₂ : 2 * c₂Lin ≤ c₂)
    (hρ₁_ge : (ρ₁Lin + 1) / 2 ≤ ρ₁) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ min ((1 - ρ₁) / (2 * Gamma A B C Q R * c₁Lin)) (c₂Lin / Gamma A B C Q R)) :
    Lambda (linK A B C Q R) δ ⊆ Omega A B C c₁ ρ₁ c₂ := by
  intro K hK
  let Γ := Gamma A B C Q R
  have hΓ_pos : 0 < Γ := zero_lt_one.trans_le (one_le_gamma A B C Q R)
  have hB_le : Matrix.spectralNorm B ≤ Γ := spectralNorm_B_le_gamma A B C Q R
  have hk1_sn : Matrix.spectralNorm (k1 (linK A B C Q R) - k1 K) ≤ δ := by
    rw [Matrix.spectralNorm_sub_rev, ← k1_sub]
    exact (spectralNorm_k1_le _).trans
      ((Matrix.spectralNorm_le_frobenius_norm _).trans (mem_lambda_iff.mp hK))
  have hk2_sn : Matrix.spectralNorm (k2 (linK A B C Q R) - k2 K) ≤ δ := by
    rw [Matrix.spectralNorm_sub_rev, ← k2_sub]
    exact (spectralNorm_k2_le _).trans
      ((Matrix.spectralNorm_le_frobenius_norm _).trans (mem_lambda_iff.mp hK))
  have hc₁Lin_pos : 0 < c₁Lin := zero_lt_one.trans_le hc₁Lin
  have hℓf_nn : 0 ≤ Γ * δ := mul_nonneg hΓ_pos.le hδ0
  have h2cδ : 2 * c₁Lin * (Γ * δ) ≤ 1 - ρ₁ := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * Γ * c₁Lin)).mp (hδ.trans (min_le_left _ _))
    linarith
  have hr_nn : 0 ≤ ρ₁Lin + c₁Lin * (Γ * δ) := add_nonneg hρ₁Lin.1.le (by positivity)
  have hr_le : ρ₁Lin + c₁Lin * (Γ * δ) ≤ ρ₁ := by
    have : c₁Lin * (Γ * δ) ≤ 2 * c₁Lin * (Γ * δ) := by nlinarith
    linarith [hρ₁_ge]
  have hpert {k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) (hM : Matrix.spectralNorm M ≤ δ) :
      Matrix.spectralNorm (B * M) ≤ Γ * δ :=
    (Matrix.spectralNorm_mul_le _ _).trans
      (mul_le_mul hB_le hM (Matrix.spectralNorm_nonneg _) hΓ_pos.le)
  rw [mem_omega_iff]
  refine ⟨fun t _ ↦ ?_, ?_⟩
  · rw [show A - B * k1 K = (A - B * k1 (linK A B C Q R)) + B * (k1 (linK A B C Q R) - k1 K)
      by rw [Matrix.mul_sub]; abel]
    exact (spectralNorm_add_perturb_pow_le _ _ hc₁Lin hρ₁Lin.1.le hℓf_nn
      (spectralNorm_pow_le_of_mem_omega hc₁Lin hlinK) (hpert _ hk1_sn) t).trans
      (mul_le_mul (by linarith) (pow_le_pow_left₀ hr_nn hr_le t) (pow_nonneg hr_nn t)
        (by linarith))
  · rw [show C - B * k2 K = (C - B * k2 (linK A B C Q R)) + B * (k2 (linK A B C Q R) - k2 K)
      by rw [Matrix.mul_sub]; abel]
    have hΓδ : Γ * δ ≤ c₂Lin :=
      (mul_le_mul_of_nonneg_left (hδ.trans (min_le_right _ _)) hΓ_pos.le).trans_eq
        (mul_div_cancel₀ _ hΓ_pos.ne')
    linarith [Matrix.spectralNorm_add_le
      (C - B * k2 (linK A B C Q R)) (B * (k2 (linK A B C Q R) - k2 K)),
      (mem_omega_iff.mp hlinK).2, hpert _ hk2_sn]

/-- Immediate corollary: `linK A B C Q R ∈ Omega A B C c₁ ρ₁ c₂`. -/
theorem linK_mem_omega {n p d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {c₁Lin ρ₁Lin c₂Lin c₁ ρ₁ c₂ : ℝ}
    (hlinK : linK A B C Q R ∈ Omega A B C c₁Lin ρ₁Lin c₂Lin)
    (hc₁Lin : 1 ≤ c₁Lin) (hρ₁Lin : ρ₁Lin ∈ Set.Ioo (0 : ℝ) 1)
    (hc₁ : 2 * c₁Lin ≤ c₁) (hc₂ : 2 * c₂Lin ≤ c₂)
    (hρ₁_ge : (ρ₁Lin + 1) / 2 ≤ ρ₁) (hρ₁_lt : ρ₁ < 1) :
    linK A B C Q R ∈ Omega A B C c₁ ρ₁ c₂ := by
  have hΓ_pos : 0 < Gamma A B C Q R := zero_lt_one.trans_le (one_le_gamma A B C Q R)
  have hc₁Lin_pos : 0 < c₁Lin := zero_lt_one.trans_le hc₁Lin
  have hc₂Lin_nn : 0 ≤ c₂Lin := (Matrix.spectralNorm_nonneg _).trans (mem_omega_iff.mp hlinK).2
  have h1m : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁_lt
  exact lambda_subset_omega hlinK hc₁Lin hρ₁Lin hc₁ hc₂ hρ₁_ge le_rfl
    (le_min (by positivity) (by positivity)) (by rw [mem_lambda_iff, sub_self, norm_zero])

/-! ### 2. Counterexample Refuting Theorem 4.7's `δ` Formula -/

private def ceE0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

private lemma ceE0_norm : ‖ceE0‖ = 1 := by simp [ceE0]

private lemma ceE0_apply : ceE0 0 = 1 := by simp [ceE0]

private lemma ceCos_one_lt : Real.cos 1 < 1 := by
  have hsin_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  nlinarith [Real.sin_sq_add_cos_sq 1, sq_pos_of_pos hsin_pos]

private lemma ceSpectralNorm_one_le : Matrix.spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ 1 :=
  (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ by
    rw [show (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x = x by ext i; simp, one_mul]

private lemma ceInitAssump :
    InitAssump (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [initAssump_iff, Matrix.isControllable_iff_forall_exists_control_zero]
  exact fun x ↦ ⟨1, fun _ ↦ x,
    by simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero]⟩

private lemma ceDareP_eq_one :
    dareP (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 = 1 := by
  let Z : Matrix (Fin 1) (Fin 1) ℝ := 0
  let I : Matrix (Fin 1) (Fin 1) ℝ := 1
  have h1 : Matrix.IsStabilizingDARE Z I I I I := by
    rw [Matrix.isStabilizingDARE_iff]
    refine ⟨Matrix.PosSemidef.one, by rw [Matrix.riccatiStep_def]; simp [Z, I], ?_⟩
    rw [Matrix.lqrGain_def, show Z - I * ((Matrix.lqrControlHessian I I I)⁻¹ *
      (Iᵀ * I * Z)) = 0 by simp [Z]]
    exact Matrix.isSchurStable_zero
  have hctrl : Matrix.IsControllable Z I := initAssump_iff.mp ceInitAssump
  exact (existsUnique_isStabilizingDARE_of_posDef Z I Matrix.PosDef.one Matrix.PosDef.one
    hctrl).unique (dareP_isStabilizingDARE Z I Matrix.PosDef.one Matrix.PosDef.one hctrl).1 h1

private lemma ceLinK_eq_zero :
    linK (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 = 0 := by
  have h1 : linK1 (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 = 0 := by
    rw [linK1_def, Matrix.lqrGain_def, ceDareP_eq_one]; simp
  have h2 : linK2 (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 = 0 := by
    rw [linK2_def, ceDareP_eq_one]; simp
  rw [linK_def, h1, h2]; ext i s; cases s <;> simp

private lemma ceGamma_eq_one :
    Gamma (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 = 1 := by
  rw [gamma_def, ceLinK_eq_zero, Matrix.spectralNorm_zero, norm_zero]
  exact le_antisymm (max_le (max_le (max_le (max_le zero_le_one ceSpectralNorm_one_le)
    zero_le_one) zero_le_one) le_rfl) (le_max_right _ _)

private lemma ceCostAssump : CostAssump (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 := by
  rw [costAssump_iff]
  refine ⟨zero_lt_one, Matrix.PosDef.one, Matrix.PosDef.one, ceSpectralNorm_one_le,
    ceSpectralNorm_one_le, ?_⟩
  rw [show ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1ᵀ * 1 * 1) - (1 : ℝ) • 1 = 1 by simp [one_smul]]
  exact Matrix.PosSemidef.one

private lemma ceLinK_mem_omega :
    linK (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 ∈ Omega 0 1 0 1 (1 / 2) 1 := by
  rw [mem_omega_iff, ceLinK_eq_zero]
  rw [show k1 (0 : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ) = 0 by ext i j; simp,
    show k2 (0 : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ) = 0 by ext i j; simp]
  exact ⟨fun t ht ↦ by simp [zero_pow (by omega : t ≠ 0), Matrix.spectralNorm_zero],
    by simp [Matrix.spectralNorm_zero]⟩

private lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| :=
  (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg _)).mp (by simp [EuclideanSpace.norm_sq_eq])

private def cePhi (D₀ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  ((1 / 4 : ℝ) * D₀ * (1 - Real.cos (x 0 / D₀))) • ceE0

private def ceMu0 (D₀ : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (D₀ • ceE0) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-(D₀ • ceE0))

private lemma ceFeatureAssump {D₀ : ℝ} (hD₀ : 0 < D₀) :
    FeatureAssump (cePhi D₀) (1 / 4) ((1 / 4) / D₀) := by
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfderiv (x : EuclideanSpace ℝ (Fin 1)) :
      HasFDerivAt (cePhi D₀) (((1 / 4 * Real.sin (x 0 / D₀)) • proj₀).smulRight ceE0) x := by
    have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 / D₀) (D₀⁻¹ • proj₀) x := by
      rw [show (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 / D₀) = ⇑(D₀⁻¹ • proj₀) by
        ext y; simp [proj₀, div_eq_inv_mul]]
      exact (D₀⁻¹ • proj₀).hasFDerivAt
    have htrig : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin (x 0 / D₀)) (x 0 / D₀) := by
      simpa using (Real.hasDerivAt_cos (x 0 / D₀)).const_sub 1
    refine (((htrig.comp_hasFDerivAt x harg).const_mul ((1 / 4 : ℝ) * D₀)).smul_const ceE0
      ).congr_fderiv ?_
    ext v i; simp [proj₀, ceE0]; field_simp [hD₀.ne']
  rw [featureAssump_iff]
  refine ⟨by norm_num, div_pos (by norm_num) hD₀, fun x ↦ (hfderiv x).differentiableAt,
    by ext i; simp [cePhi], fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have hsub : cePhi D₀ x - cePhi D₀ y =
        ((1 / 4 : ℝ) * D₀ * (Real.cos (y 0 / D₀) - Real.cos (x 0 / D₀))) • ceE0 := by
      rw [cePhi, cePhi, ← sub_smul]; congr 1; ring
    have hcos := (Real.abs_cos_sub_cos_le (y 0 / D₀) (x 0 / D₀)).trans_eq
      (by rw [abs_sub_comm, ← sub_div, abs_div, abs_of_nonneg hD₀.le])
    rw [hsub, norm_smul, Real.norm_eq_abs, ceE0_norm, mul_one, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), abs_of_nonneg hD₀.le,
      norm_fin1_eq_abs, PiLp.sub_apply]
    calc (1 / 4 : ℝ) * D₀ * |Real.cos (y 0 / D₀) - Real.cos (x 0 / D₀)|
        ≤ (1 / 4 : ℝ) * D₀ * (|x 0 - y 0| / D₀) := by gcongr
      _ = (1 / 4 : ℝ) * |x 0 - y 0| := by field_simp [hD₀.ne']
  · rw [(hfderiv x).fderiv, (hfderiv y).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [show (((1 / 4 * Real.sin (x 0 / D₀)) • proj₀).smulRight ceE0 -
        ((1 / 4 * Real.sin (y 0 / D₀)) • proj₀).smulRight ceE0) v =
        ((1 / 4 : ℝ) * (Real.sin (x 0 / D₀) - Real.sin (y 0 / D₀)) * v 0) • ceE0 by
      ext i; simp [proj₀]; ring]
    have hsin := (Real.abs_sin_sub_sin_le (x 0 / D₀) (y 0 / D₀)).trans_eq
      (by rw [← sub_div, abs_div, abs_of_nonneg hD₀.le])
    rw [norm_smul, Real.norm_eq_abs, ceE0_norm, mul_one, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), norm_fin1_eq_abs (x - y),
      norm_fin1_eq_abs v, PiLp.sub_apply]
    calc (1 / 4 : ℝ) * |Real.sin (x 0 / D₀) - Real.sin (y 0 / D₀)| * |v 0|
        ≤ (1 / 4 : ℝ) * (|x 0 - y 0| / D₀) * |v 0| := by gcongr
      _ = (1 / 4 : ℝ) / D₀ * |x 0 - y 0| * |v 0| := by ring

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

private lemma continuous_vecMulVec {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      Matrix.vecMulVec p.1.ofLp p.2.ofLp) :=
  continuous_matrix fun i j ↦
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : κ ↦ ℝ) j).comp continuous_snd)

end

private lemma ceInitDistrAssump {D₀ : ℝ} (hD₀ : 0 < D₀) :
    InitDistrAssump (ceMu0 D₀) (cePhi D₀) D₀ (((1 / 4 : ℝ) * (1 - Real.cos 1) * D₀) ^ 2) := by
  let k_cos : ℝ := 1 - Real.cos 1
  let σ_x : ℝ := ((1 / 4 : ℝ) * k_cos * D₀) ^ 2
  have hk_cos_pos : 0 < k_cos := sub_pos.mpr ceCos_one_lt
  have hk_cos_le : k_cos ≤ 2 := by linarith [Real.neg_one_le_cos 1]
  have hprob : IsProbabilityMeasure (ceMu0 D₀) :=
    ⟨by rw [ceMu0, add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul,
      mul_one, ← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  have hae_bd : ∀ᵐ x ∂ceMu0 D₀, ‖x‖ ≤ D₀ := by
    have hn1 : ‖D₀ • ceE0‖ = D₀ := by
      rw [norm_smul, Real.norm_of_nonneg hD₀.le, ceE0_norm, mul_one]
    have hms : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | ¬‖x‖ ≤ D₀} :=
      (measurableSet_le continuous_norm.measurable measurable_const).compl
    rw [ae_iff, ceMu0, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hms,
      Measure.dirac_apply' _ hms, Set.indicator_of_notMem (by simp [hn1]),
      Set.indicator_of_notMem (by simp [norm_neg, hn1])]; simp
  let M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    fun x ↦ Matrix.vecMulVec (psi (cePhi D₀) x).ofLp (psi (cePhi D₀) x).ofLp
  have hM_sm : StronglyMeasurable M :=
    (continuous_vecMulVec.comp
      ((continuous_psi (ceFeatureAssump hD₀).continuous).prodMk
        (continuous_psi (ceFeatureAssump hD₀).continuous))).stronglyMeasurable
  have hM_eq : popPsiSecondMoment (ceMu0 D₀) (cePhi D₀) =
      (1 / 2 : ℝ) • (M (D₀ • ceE0) + M (-(D₀ • ceE0))) := by
    have hc_ne : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
    rw [popPsiSecondMoment_def, ceMu0, integral_add_measure
        ((integrable_dirac (by simp)).smul_measure hc_ne)
        ((integrable_dirac (by simp)).smul_measure hc_ne),
      integral_smul_measure, integral_smul_measure, integral_dirac' M (D₀ • ceE0) hM_sm,
      integral_dirac' M (-(D₀ • ceE0)) hM_sm, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_add]
    norm_num [one_div]
  have hpsd : (popPsiSecondMoment (ceMu0 D₀) (cePhi D₀) -
      σ_x • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).PosSemidef := by
    have hHerm : (popPsiSecondMoment (ceMu0 D₀) (cePhi D₀) - σ_x • 1).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; ext r s
      simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        hM_eq, M, Matrix.add_apply, Matrix.vecMulVec_apply, eq_comm]; ring
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun v ↦ ?_⟩
    have hdiv : D₀ / D₀ = 1 := div_self hD₀.ne'
    have hneg_div : (-D₀) / D₀ = -1 := by rw [neg_div, hdiv]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, reduceCtorEq, ite_false,
      ite_true, mul_one, mul_zero, sub_zero, hM_eq, M, Matrix.add_apply, Matrix.vecMulVec_apply,
      psi_inl, psi_inr, cePhi, PiLp.smul_apply, PiLp.neg_apply, ceE0_apply, hdiv, hneg_div,
      Real.cos_neg]
    have hσ_le : σ_x ≤ D₀ ^ 2 := by
      have h1 : (1 / 4 : ℝ) * k_cos * D₀ ≤ D₀ := by nlinarith
      have h2 : 0 ≤ (1 / 4 : ℝ) * k_cos * D₀ := by positivity
      dsimp [σ_x]; nlinarith
    suffices h : 0 ≤ (D₀ ^ 2 - σ_x) * v (Sum.inl 0) ^ 2 from
      h.trans_eq (by dsimp [σ_x, k_cos]; ring)
    exact mul_nonneg (sub_nonneg.mpr hσ_le) (sq_nonneg _)
  exact initDistrAssump_iff.mpr ⟨hprob, hD₀, sq_pos_of_pos (by positivity), hae_bd, hpsd⟩

/-- Genuine-carrier counterexample refuting Theorem 4.7's `δ` radius scaling
`δ ≍ (1 - ρ₁)^4 σ_x σ / ((c₁ + c₂) c₁^6 Γ^2 D₀)` (`arxiv.tex:497, 598`, missing `Γ^3 D₀`). -/
theorem thm_landscape_delta_counterexample :
    ∀ {c₀ c_ℓ c_ℓ' : ℝ}, 0 < c₀ → 0 < c_ℓ → 0 < c_ℓ' →
      ∃ (A B C Q R : Matrix (Fin 1) (Fin 1) ℝ)
        (φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (μ₀ : Measure (EuclideanSpace ℝ (Fin 1)))
        (ℓ ℓ' D₀ σ_x σ c₁Lin ρ₁Lin c₂Lin c₁ ρ₁ c₂ : ℝ),
        FeatureAssump φ ℓ ℓ' ∧
        CostAssump B Q R σ ∧
        InitDistrAssump μ₀ φ D₀ σ_x ∧
        InitAssump A B ∧
        1 ≤ c₁Lin ∧ ρ₁Lin ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 ≤ c₂Lin ∧
        linK A B C Q R ∈ Omega A B C c₁Lin ρ₁Lin c₂Lin ∧
        2 * c₁Lin ≤ c₁ ∧ (ρ₁Lin + 1) / 2 ≤ ρ₁ ∧ ρ₁ < 1 ∧ 2 * c₂Lin ≤ c₂ ∧
        1 ≤ c₁ ∧ 1 ≤ c₂ ∧
        ℓ ≤ c_ℓ * ((1 - ρ₁) ^ 7 * (σ_x * σ) ^ 2 /
          ((c₁ + c₂) * c₂ * c₁ ^ 7 * (1 + Gamma A B C Q R) ^ 8 * D₀ ^ 3)) ∧
        ℓ' ≤ c_ℓ' * ((1 - ρ₁) ^ 8 * (σ_x * σ) ^ 2 /
          ((c₁ + c₂) ^ 2 * c₂ ^ 2 * c₁ ^ 16 * (1 + Gamma A B C Q R) ^ 6 * D₀ ^ 4)) ∧
        (let δ_paper := c₀ * ((1 - ρ₁) ^ 4 * σ_x * σ /
           ((c₁ + c₂) * c₁ ^ 6 * Gamma A B C Q R ^ 2 * D₀))
         0 < δ_paper ∧ ¬ (Lambda (linK A B C Q R) δ_paper ⊆ Omega A B C c₁ ρ₁ c₂)) := by
  intro c₀ c_ℓ c_ℓ' hc₀ hc_ℓ hc_ℓ'
  let k_cos : ℝ := 1 - Real.cos 1
  have hk_cos_pos : 0 < k_cos := sub_pos.mpr ceCos_one_lt
  let a₁ : ℝ := c_ℓ * ((1 - (3 / 4 : ℝ)) ^ 7 * ((1 / 4 * k_cos) ^ 2 * 1) ^ 2 /
    ((2 + 2) * 2 * 2 ^ 7 * (1 + 1) ^ 8))
  let a₂ : ℝ := c_ℓ' * ((1 - (3 / 4 : ℝ)) ^ 8 * ((1 / 4 * k_cos) ^ 2 * 1) ^ 2 /
    ((2 + 2) ^ 2 * 2 ^ 2 * 2 ^ 16 * (1 + 1) ^ 6))
  let a₃ : ℝ := c₀ * ((1 - (3 / 4 : ℝ)) ^ 4 * (1 / 4 * k_cos) ^ 2 * 1 /
    ((2 + 2) * 2 ^ 6 * 1 ^ 2))
  let D₀ : ℝ := max 1 (max ((1 / 4 : ℝ) / a₁) (max ((1 / 4 : ℝ) / a₂) (2 / a₃)))
  have hD₀_pos : 0 < D₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hD₀_a₁ : (1 / 4 : ℝ) / a₁ ≤ D₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hD₀_a₂ : (1 / 4 : ℝ) / a₂ ≤ D₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hD₀_a₃ : 2 / a₃ ≤ D₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let σ_x : ℝ := (1 / 4 * k_cos * D₀) ^ 2
  refine ⟨0, 1, 0, 1, 1, cePhi D₀, ceMu0 D₀, 1 / 4, (1 / 4) / D₀, D₀, σ_x, 1,
    1, 1 / 2, 1, 2, 3 / 4, 2, ceFeatureAssump hD₀_pos, ceCostAssump,
    ceInitDistrAssump hD₀_pos, ceInitAssump, le_rfl, ⟨by norm_num, by norm_num⟩, le_rfl,
    ceLinK_mem_omega, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_⟩
  · rw [ceGamma_eq_one, show c_ℓ * ((1 - (3 / 4 : ℝ)) ^ 7 * (σ_x * 1) ^ 2 /
        ((2 + 2) * 2 * 2 ^ 7 * (1 + 1) ^ 8 * D₀ ^ 3)) = a₁ * D₀ by
      dsimp [a₁, σ_x]; field_simp [hD₀_pos.ne']]
    linarith [(div_le_iff₀ (by positivity : 0 < a₁)).mp hD₀_a₁]
  · rw [ceGamma_eq_one, show c_ℓ' * ((1 - (3 / 4 : ℝ)) ^ 8 * (σ_x * 1) ^ 2 /
        ((2 + 2) ^ 2 * 2 ^ 2 * 2 ^ 16 * (1 + 1) ^ 6 * D₀ ^ 4)) = a₂ by
      dsimp [a₂, σ_x]; field_simp [hD₀_pos.ne']]
    exact (div_le_iff₀ hD₀_pos).mpr <| by
      simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < a₂)).mp hD₀_a₂
  · rw [ceGamma_eq_one]
    have hδ_eq : c₀ * ((1 - (3 / 4 : ℝ)) ^ 4 * σ_x * 1 / ((2 + 2) * 2 ^ 6 * 1 ^ 2 * D₀)) =
        a₃ * D₀ := by dsimp [a₃, σ_x]; field_simp [hD₀_pos.ne']
    have hδ_ge2 : 2 ≤ a₃ * D₀ :=
      by linarith [(div_le_iff₀ (by positivity : 0 < a₃)).mp hD₀_a₃]
    refine ⟨by rw [hδ_eq]; positivity, fun hsub ↦ ?_⟩
    let K : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromCols ((-2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0
    have hK_lam : K ∈ Lambda (linK (0 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1)
        (c₀ * ((1 - (3 / 4 : ℝ)) ^ 4 * σ_x * 1 / ((2 + 2) * 2 ^ 6 * 1 ^ 2 * D₀))) := by
      rw [mem_lambda_iff, ceLinK_eq_zero, sub_zero, hδ_eq]
      have hsq : ‖K‖ ^ 2 = (2 : ℝ) ^ 2 := by
        rw [frobenius_norm_sq_eq_k1_add_k2]
        simp only [K, k1_fromCols, k2_fromCols, norm_zero, zero_pow two_ne_zero, add_zero]
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
        simp only [Fintype.sum_unique, Matrix.smul_apply, Matrix.one_apply, ite_true, smul_eq_mul,
          mul_one]; norm_num
      linarith [show ‖K‖ = 2 by nlinarith [norm_nonneg K]]
    have hmul : (((0 : Matrix (Fin 1) (Fin 1) ℝ) - 1 * k1 K) ^ 1).toEuclideanLin ceE0 =
        (2 : ℝ) • ceE0 := by ext i; simp [K, ceE0]
    have hsn_ge := Matrix.norm_toEuclideanLin_le_spectralNorm
      (((0 : Matrix (Fin 1) (Fin 1) ℝ) - 1 * k1 K) ^ 1) ceE0
    rw [hmul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ceE0_norm,
      mul_one] at hsn_ge
    linarith [(mem_omega_iff.mp (hsub hK_lam)).1 1 le_rfl]

end Papers.arxiv_2303_08431

end
end
