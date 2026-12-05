module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Generic proving of
   replica symmetry breaking", arXiv:2311.18106 (v1), https://arxiv.org/abs/2311.18106. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18106.FullyLiftedInterpolation
public import Papers.arxiv_2311_18106.PerceptronSpecialization

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Fully Lifted Interpolation Derivatives: Theorems 1 and 2 (Section 3)

Formalizes Theorems 1 and 2 from Section 3 of Mihailo Stojnic, *Generic proving of replica
symmetry breaking*,
`arXiv:2311.18106v1`, together with compiling genuine-carrier counterexamples witnessing two
typographical slips in the printed formulas, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_18106.hasDerivAt_flPsi_p`,
  `Papers.arxiv_2311_18106.hasDerivAt_flPsi_p_of_strict`,
  `Papers.arxiv_2311_18106.hasDerivAt_flPsi_q`,
  `Papers.arxiv_2311_18106.hasDerivAt_flPsi_q_of_strict`,
  `Papers.arxiv_2311_18106.hasDerivAt_flPsi_p_at_zero`,
  `Papers.arxiv_2311_18106.hasDerivAt_flPsi_q_at_zero`:
  Theorem 1 (`\label{thm:thm3}`, eq. `\label{eq:thm3eq42}`) partial derivatives of $\psi$ with
  respect to interior overlap parameters $\mathbf{p}_{k_1+1}$ and $\mathbf{q}_{k_1+1}$.
- `Papers.arxiv_2311_18106.hasDerivAt_flPsi_t`,
  `Papers.arxiv_2311_18106.hasDerivAt_flPsi_t_unitTop`,
  `Papers.arxiv_2311_18106.hasDerivAt_flPsi_t_at_zero`:
  Theorem 2 (`\label{thm:thm4}`, eqs. `\label{eq:thm3eq6}` and `\label{eq:rthlev2genanal43}`)
  interpolation-parameter derivative $d\psi / dt$ and its simplification at
  $\mathbf{p}_0 = \mathbf{q}_0 = 1$.
- `Papers.arxiv_2311_18106.thm1_printed_D0_counterexample`,
  `Papers.arxiv_2311_18106.thm2_printed_phi02_counterexample`:
  compiling genuine-carrier counterexamples witnessing the printed $D_0^{(i_1, i_2)}$ norm-index
  slip in eq. and the printed $+(s - 1)$ / $\gamma_{02}^{(r)}$ slip in
  $\phi_{02}^{(r)}$ of eq..

## Source correspondence

In `genprovrsb.tex` (`arXiv:2311.18106v1`), Section 3:
- Theorem 1, Eq.: `hasDerivAt_flPsi_p`,
  `hasDerivAt_flPsi_p_of_strict`, `hasDerivAt_flPsi_q`, `hasDerivAt_flPsi_q_of_strict`,
  `hasDerivAt_flPsi_p_at_zero`, `hasDerivAt_flPsi_q_at_zero`.
- Theorem 2, Eqs.,:
  `hasDerivAt_flPsi_t`, `hasDerivAt_flPsi_t_unitTop`, `hasDerivAt_flPsi_t_at_zero`.

## Formalization Notes

1. In Eq., lines 1642–1643, the second term of $D_0^{(i_1, i_2)}$ prints
   $\|\mathbf{x}^{(i_2)}\|_2$ instead of $\|\mathbf{x}^{(i_1)}\|_2$ (and the fourth term prints
   unbound $\mathbf{x}^{(i)}$ instead of $\mathbf{x}^{(i_1)}$); witnessed on a genuine
   variable-norm pair by `thm1_printed_D0_counterexample`.
2. In Eq., line 1693, $\phi_{02}^{(r)}$ is printed with sign
   $+(s - 1)(1 - \mathbf{p}_0)$ and Gibbs weight $\gamma_{02}^{(r)}$ (`flPhi02Paper`), whereas
   Theorem 2 holds with $-(s - 1)(1 - \mathbf{p}_0)$ and the within-row
   conditional pair weight $\tilde{\gamma}_{02}^{(r)}$ (`flPhi02`); witnessed on a genuine
   positive binary perceptron specialization (`skConfigFamily 1`, `posConstFamily 1`) by
   `thm2_printed_phi02_counterexample`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2311_18106

/-! ### 1. Prefactor Identities, Gibbs Linearity, and One-Channel Square-Root Helpers -/

private lemma sign_mul_abs_eq (s : ℝ) : Real.sign s * |s| = s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [Real.sign_of_neg hs, abs_of_neg hs]; ring
  · simp
  · rw [Real.sign_of_pos hs, abs_of_pos hs]; ring

private lemma flPsi_prefactor_pq (β s : ℝ) (n : ℕ) :
    (β * |s| * √(n : ℝ))⁻¹ * (s * β ^ 2 * (s / 2)) =
      Real.sign s * s * β / (2 * √(n : ℝ)) := by
  by_cases hβ : β = 0
  · subst hβ; simp
  by_cases hs : s = 0
  · subst hs; simp
  by_cases hn : √(n : ℝ) = 0
  · simp [hn]
  rw [show s * β ^ 2 * (s / 2) = (Real.sign s * |s|) * (s * β ^ 2 / 2) by
    rw [sign_mul_abs_eq]; ring]
  field_simp [hβ, abs_ne_zero.mpr hs, hn]

private lemma flPsi_prefactor_t (β s : ℝ) (n : ℕ) :
    (β * |s| * √(n : ℝ))⁻¹ * (s * β ^ 2 * (1 / 2)) =
      Real.sign s * β / (2 * √(n : ℝ)) := by
  by_cases hβ : β = 0
  · subst hβ; simp
  by_cases hs : s = 0
  · subst hs; simp
  by_cases hn : √(n : ℝ) = 0
  · simp [hn]
  rw [show s * β ^ 2 * (1 / 2) = (Real.sign s * |s|) * (β ^ 2 / 2) by
    rw [sign_mul_abs_eq]; ring]
  field_simp [hβ, abs_ne_zero.mpr hs, hn]

private lemma hasDerivAt_sqrt_linear {a b u₀ : ℝ} (hpos : 0 < a * u₀ + b) :
    HasDerivAt (fun u ↦ √(a * u + b)) (a / (2 * √(a * u₀ + b))) u₀ := by
  have hd : HasDerivAt (fun u ↦ a * u + b) a u₀ := by
    simpa [id_eq] using ((hasDerivAt_id' u₀).const_mul a).add_const b
  exact (hd.sqrt hpos.ne').congr_deriv (by ring)

private lemma sqrt_linear_channel_data {a b c u₀ : ℝ} (hc : 0 ≤ c)
    (h : c = 0 ∨ a = 0 ∨ 0 < a * u₀ + b) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧
      ∃ d : ℝ → ℝ,
        (∀ u ∈ Metric.ball u₀ η,
          HasDerivAt (fun v ↦ √c * √(a * v + b)) (d u) u ∧ |d u| ≤ C) ∧
        d u₀ * (√c * √(a * u₀ + b)) = c * a / 2 := by
  by_cases hcz : c = 0
  · subst hcz
    refine ⟨1, 0, zero_lt_one, le_rfl, fun _ ↦ 0, fun u _ ↦ ?_, by simp⟩
    simp only [Real.sqrt_zero, zero_mul, abs_zero, le_rfl, and_true]
    exact hasDerivAt_const u 0
  by_cases haz : a = 0
  · subst haz
    refine ⟨1, 0, zero_lt_one, le_rfl, fun _ ↦ 0, fun u _ ↦ ?_, by simp⟩
    simp only [zero_mul, abs_zero, le_rfl, and_true]
    exact hasDerivAt_const u _
  have hpos : 0 < a * u₀ + b := by
    rcases h with h1 | h2 | h3
    · exact absurd h1 hcz
    · exact absurd h2 haz
    · exact h3
  set ε : ℝ := (a * u₀ + b) / 2
  have hε : 0 < ε := half_pos hpos
  set η : ℝ := ε / (|a| + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  set C : ℝ := √c * |a| / (2 * √ε)
  have hC : 0 ≤ C := by positivity
  set d : ℝ → ℝ := fun u ↦ √c * (a / (2 * √(a * u + b)))
  have hpos_ball : ∀ u ∈ Metric.ball u₀ η, ε < a * u + b := by
    intro u hu
    rw [Metric.mem_ball, Real.dist_eq] at hu
    have hmul : |a * (u - u₀)| < ε := by
      rw [abs_mul]
      calc |a| * |u - u₀| ≤ (|a| + 1) * |u - u₀| :=
            mul_le_mul_of_nonneg_right (lt_add_one |a|).le (abs_nonneg _)
        _ < (|a| + 1) * η := mul_lt_mul_of_pos_left hu (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity : |a| + 1 ≠ 0)
    have hdiff : -ε < a * (u - u₀) := neg_lt_of_abs_lt hmul
    dsimp only [ε] at hdiff ⊢
    linarith
  refine ⟨η, C, hη, hC, d, fun u hu ↦ ⟨?_, ?_⟩, ?_⟩
  · exact (hasDerivAt_sqrt_linear (hε.trans (hpos_ball u hu))).const_mul (√c)
  · have hu_pos : ε < a * u + b := hpos_ball u hu
    have hsqrt_le : √ε ≤ √(a * u + b) := Real.sqrt_le_sqrt hu_pos.le
    have hden_pos : 0 < 2 * √(a * u + b) :=
      mul_pos two_pos (Real.sqrt_pos.mpr (hε.trans hu_pos))
    dsimp only [d, C]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg c), abs_div, abs_of_pos hden_pos, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos two_pos (Real.sqrt_pos.mpr hε))
      (mul_le_mul_of_nonneg_left hsqrt_le zero_le_two)
  · have hne : √(a * u₀ + b) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    calc d u₀ * (√c * √(a * u₀ + b))
        = (√c * √c) * (a / 2) * (√(a * u₀ + b) / √(a * u₀ + b)) := by dsimp only [d]; ring
      _ = c * a / 2 := by rw [Real.mul_self_sqrt hc, div_self hne]; ring

private lemma flPsi_eq_zero_of_beta_or_s_zero {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (h : β = 0 ∨ s = 0) : flPsi x y r p q m β s t = 0 := by
  rcases h with rfl | rfl <;> simp [flPsi_def]

private lemma prodExpAbs_zero_local {N : ℕ} (z : Fin N → ℝ) : prodExpAbs 0 z = 1 := by
  simp [prodExpAbs_eq_exp]

private lemma integrable_bdd_gauss_local {N : ℕ} {g : (Fin N → ℝ) → ℝ}
    (hg : Continuous g) {B : ℝ} (hB : ∀ z, |g z| ≤ B) :
    Integrable g (gaussVecCascade N) := by
  refine ((integrable_prodExpAbs 0).const_mul B).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, prodExpAbs_zero_local, mul_one]
  exact hB z

private lemma liftedReweight_add_local {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin (r + 1) → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    {G₁ G₂ : (Fin l × Fin l → ℝ) → ℝ}
    (hG₁ : Continuous G₁) {B₁ : ℝ} (hB₁ : ∀ D', |G₁ D'| ≤ B₁)
    (hG₂ : Continuous G₂) {B₂ : ℝ} (hB₂ : ∀ D', |G₂ D'| ≤ B₂) :
    liftedReweight N l β s V r m σ D (fun D' ↦ G₁ D' + G₂ D') =
      liftedReweight N l β s V r m σ D G₁ + liftedReweight N l β s V r m σ D G₂ := by
  rw [liftedReweight_def, liftedReweight_def, liftedReweight_def]
  have h1 := integrable_exp_liftedCascade_mul_bdd β s V hm σ D
    (continuous_z_shift V (σ 0) D hG₁) fun _ ↦ hB₁ _
  have h2 := integrable_exp_liftedCascade_mul_bdd β s V hm σ D
    (continuous_z_shift V (σ 0) D hG₂) fun _ ↦ hB₂ _
  simp_rw [mul_add]
  rw [integral_add h1 h2, add_div]

private lemma liftedExpectSameRow_add_local {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ) (Φ Ψ : Fin l → Fin l → Fin l → ℝ) :
    liftedExpectSameRow N l β s V r m σ D (fun i₁ i₂ p₂ ↦ Φ i₁ i₂ p₂ + Ψ i₁ i₂ p₂) =
      liftedExpectSameRow N l β s V r m σ D Φ + liftedExpectSameRow N l β s V r m σ D Ψ := by
  induction r generalizing D with
  | zero => simp_rw [liftedExpectSameRow_zero, mul_add, Finset.sum_add_distrib]
  | succ r ih =>
    simp_rw [liftedExpectSameRow_succ, ih (fun i ↦ hm i.succ)]
    exact liftedReweight_add_local β s V hm σ D
      ((continuous_liftedExpectSameRow β s V (fun i ↦ hm i.succ) Φ).comp
        (continuous_const.prodMk continuous_id))
      (fun _ ↦ abs_liftedExpectSameRow_le β s V (fun i ↦ hm i.succ) _ _ Φ)
      ((continuous_liftedExpectSameRow β s V (fun i ↦ hm i.succ) Ψ).comp
        (continuous_const.prodMk continuous_id))
      (fun _ ↦ abs_liftedExpectSameRow_le β s V (fun i ↦ hm i.succ) _ _ Ψ)

private lemma liftedExpect2_add_local {N l r c : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    (Φ₂ Ψ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    liftedExpect2 N l β s V r c m σ D (fun q₁ q₂ ↦ Φ₂ q₁ q₂ + Ψ₂ q₁ q₂) =
      liftedExpect2 N l β s V r c m σ D Φ₂ + liftedExpect2 N l β s V r c m σ D Ψ₂ := by
  induction r generalizing c D with
  | zero =>
    cases c with
    | zero => simp_rw [liftedExpect2_zero, liftedExpectPair_def, liftedExpect_add β s V hm]
    | succ c => simp_rw [liftedExpect2_zero_succ, mul_add, Finset.sum_add_distrib]
  | succ r ih =>
    cases c with
    | zero => simp_rw [liftedExpect2_zero, liftedExpectPair_def, liftedExpect_add β s V hm]
    | succ c =>
      simp_rw [liftedExpect2_succ_succ, ih (fun i ↦ hm i.succ)]
      exact liftedReweight_add_local β s V hm σ D
        ((continuous_liftedExpect2 β s V (fun i ↦ hm i.succ) Φ₂).comp
          (continuous_const.prodMk continuous_id))
        (fun _ ↦ abs_liftedExpect2_le β s V (fun i ↦ hm i.succ) _ _ Φ₂)
        ((continuous_liftedExpect2 β s V (fun i ↦ hm i.succ) Ψ₂).comp
          (continuous_const.prodMk continuous_id))
        (fun _ ↦ abs_liftedExpect2_le β s V (fun i ↦ hm i.succ) _ _ Ψ₂)

private lemma integrable_flExpectSR_local {mDim n l : ℕ} [NeZero l] (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) (Φ : Fin l → Fin l → Fin l → ℝ) :
    Integrable (fun z : Fin (flGaussDim mDim n) → ℝ ↦
      liftedExpectSameRow (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
        (flInnerSigma mDim n r p q t)
        (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx) Φ)
      (gaussVecCascade (flGaussDim mDim n)) :=
  integrable_bdd_gauss_local
    (by
      simpa [zero_add] using continuous_z_shift (flBasisTable x y)
        (flOuterWeight mDim n r p q t) 0 ((continuous_liftedExpectSameRow β s (flBasisTable x y)
          (flCascadeM_pos hm) Φ).comp (continuous_const.prodMk continuous_id)))
    fun _ ↦ abs_liftedExpectSameRow_le β s (flBasisTable x y) (flCascadeM_pos hm) _ _ Φ

private lemma integrable_flExpect2_local {mDim n l : ℕ} [NeZero l] (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r c : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    Integrable (fun z : Fin (flGaussDim mDim n) → ℝ ↦
      liftedExpect2 (flGaussDim mDim n) l β s (flBasisTable x y) r c (flCascadeM r m)
        (flInnerSigma mDim n r p q t)
        (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx) Φ₂)
      (gaussVecCascade (flGaussDim mDim n)) :=
  integrable_bdd_gauss_local
    (by
      simpa [zero_add] using continuous_z_shift (flBasisTable x y)
        (flOuterWeight mDim n r p q t) 0 ((continuous_liftedExpect2 (c := c) β s (flBasisTable x y)
          (flCascadeM_pos hm) Φ₂).comp (continuous_const.prodMk continuous_id)))
    fun _ ↦ abs_liftedExpect2_le β s (flBasisTable x y) (flCascadeM_pos hm) _ _ Φ₂

private lemma flGamma02Expect_zero {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) :
    flGamma02Expect x y r p q m β s t (fun _ _ _ ↦ 0) = 0 := by
  rw [flGamma02Expect_def]
  have hz : ∀ D, liftedExpectSameRow (flGaussDim mDim n) l β s (flBasisTable x y) r
      (flCascadeM r m) (flInnerSigma mDim n r p q t) D (fun _ _ _ ↦ 0) = 0 := fun D ↦ by
    simpa using liftedExpectSameRow_smul β s (flBasisTable x y) (flCascadeM r m)
      (flInnerSigma mDim n r p q t) D (fun _ _ _ ↦ 0) 0
  simp_rw [hz, integral_zero]

private lemma flGammaLevelExpect_zero {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 1)) :
    flGammaLevelExpect x y r p q m β s t lvl (fun _ _ ↦ 0) = 0 := by
  rw [flGammaLevelExpect_def]
  have hz : ∀ D, liftedExpect2 (flGaussDim mDim n) l β s (flBasisTable x y) r (r - lvl.val)
      (flCascadeM r m) (flInnerSigma mDim n r p q t) D (fun _ _ ↦ 0) = 0 := fun D ↦ by
    simpa using liftedExpect2_smul_right β s (flBasisTable x y) (flCascadeM r m)
      (flInnerSigma mDim n r p q t) D (fun _ _ ↦ 0) 0
  simp_rw [hz, integral_zero]

private lemma flGammaLevelExpect_smul {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 1)) (c : ℝ) (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    flGammaLevelExpect x y r p q m β s t lvl (fun q₁ q₂ ↦ c * Φ₂ q₁ q₂) =
      c * flGammaLevelExpect x y r p q m β s t lvl Φ₂ := by
  simp_rw [flGammaLevelExpect_def, liftedExpect2_smul_right, integral_const_mul]

private lemma flGammaLevelExpect_add {mDim n l : ℕ} [NeZero l] (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 1)) (hm : ∀ i : Fin r, 0 < m i.succ.castSucc)
    (Φ₂ Ψ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    flGammaLevelExpect x y r p q m β s t lvl (fun q₁ q₂ ↦ Φ₂ q₁ q₂ + Ψ₂ q₁ q₂) =
      flGammaLevelExpect x y r p q m β s t lvl Φ₂ +
        flGammaLevelExpect x y r p q m β s t lvl Ψ₂ := by
  simp_rw [flGammaLevelExpect_def, liftedExpect2_add_local β s (flBasisTable x y)
    (flCascadeM_pos hm)]
  exact integral_add (integrable_flExpect2_local x y r (r - lvl.val) p q m β s t hm Φ₂)
    (integrable_flExpect2_local x y r (r - lvl.val) p q m β s t hm Ψ₂)

private lemma flGamma02Expect_smul {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (c : ℝ) (Φ : Fin l → Fin l → Fin l → ℝ) :
    flGamma02Expect x y r p q m β s t (fun i₁ i₂ p₂ ↦ c * Φ i₁ i₂ p₂) =
      c * flGamma02Expect x y r p q m β s t Φ := by
  simp_rw [flGamma02Expect_def, liftedExpectSameRow_smul, integral_const_mul]

private lemma nonneg_of_antitone_last_zero_local {r : ℕ} {p : Fin (r + 2) → ℝ}
    (hp_last : p (Fin.last (r + 1)) = 0)
    (hp_mono : ∀ k : Fin (r + 1), p k.succ ≤ p k.castSucc) (i : Fin (r + 2)) : 0 ≤ p i := by
  suffices ∀ d (j : Fin (r + 2)), r + 1 - j.val = d → 0 ≤ p j from this (r + 1 - i.val) i rfl
  intro d; induction d with
  | zero => intro j _; rw [show j = Fin.last (r + 1) from Fin.ext (by simp; omega), hp_last]
  | succ d ih =>
    intro j hj; let k : Fin (r + 1) := ⟨j.val, by omega⟩
    rw [show j = k.castSucc from Fin.ext rfl]
    exact (ih k.succ (by simp [k]; omega)).trans (hp_mono k)

/-! ### 2. Theorem 1: Partial Derivatives in $\mathbf{p}_{k_1+1}$ and
$\mathbf{q}_{k_1+1}$ -/

/-- Exact partial derivative of `flPsi` with respect
to an interior overlap parameter $\mathbf{p}_{k_1 + 1}$ (`k₁ : Fin r`), under minimal local channel
positivity conditions at level `k₁`. -/
theorem hasDerivAt_flPsi_p {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm0 : m 0 = 1) (hm_last : m (Fin.last (r + 1)) = 0)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc)
    (ht : t ∈ Icc (0 : ℝ) 1) (k₁ : Fin r)
    (hstepA_lo : t = 0 ∨ q k₁.succ.castSucc = 0 ∨
      p k₁.succ.succ * q k₁.succ.succ < p k₁.succ.castSucc * q k₁.succ.castSucc)
    (hstepA_hi : t = 0 ∨ q k₁.succ.castSucc = 0 ∨
      p k₁.succ.castSucc * q k₁.succ.castSucc < p k₁.castSucc.castSucc * q k₁.castSucc.castSucc)
    (hstepB_lo : t = 1 ∨ p k₁.succ.succ < p k₁.succ.castSucc)
    (hstepB_hi : t = 1 ∨ p k₁.succ.castSucc < p k₁.castSucc.castSucc) :
    HasDerivAt (fun u ↦ flPsi x y r (Function.update p k₁.succ.castSucc u) q m β s t)
      ((Real.sign s * s * β / (2 * √(n : ℝ))) * flPhiP x y r p q m β s t k₁)
      (p k₁.succ.castSucc) := by
  let idx : Fin (r + 2) := k₁.succ.castSucc
  let p_u : ℝ → Fin (r + 2) → ℝ := fun u ↦ Function.update p idx u
  have hp0 : p_u (p idx) = p := Function.update_eq_self idx p
  have hne_ss : k₁.succ.succ ≠ idx := ne_of_apply_ne Fin.val (by simp [idx])
  have hne_cc : k₁.castSucc.castSucc ≠ idx := ne_of_apply_ne Fin.val (by simp [idx])
  have hcast_succ_eq : k₁.castSucc.succ = idx := Fin.ext (by simp [idx])
  have hidx_ne_cast : ∀ k : Fin (r + 1), k.castSucc ≠ idx ↔ k ≠ k₁.succ := by
    intro k; simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, idx, Fin.val_succ]
  have hidx_ne_succ : ∀ k : Fin (r + 1), k.succ ≠ idx ↔ k ≠ k₁.castSucc := by
    intro k; simp only [ne_eq, Fin.ext_iff, Fin.val_succ, idx, Fin.val_castSucc]; omega
  have hA1_hyp :
      t = 0 ∨ q idx = 0 ∨ 0 < q idx * p idx + -(p k₁.succ.succ * q k₁.succ.succ) := by
    rcases hstepA_lo with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · refine Or.inr (Or.inr ?_)
      change 0 < q k₁.succ.castSucc * p k₁.succ.castSucc + -(p k₁.succ.succ * q k₁.succ.succ)
      rw [mul_comm (q _)]
      linarith
  have hA2_hyp : t = 0 ∨ -q idx = 0 ∨
      0 < (-q idx) * p idx + p k₁.castSucc.castSucc * q k₁.castSucc.castSucc := by
    rcases hstepA_hi with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl (neg_eq_zero.mpr h2))
    · refine Or.inr (Or.inr ?_)
      change 0 < (-q k₁.succ.castSucc) * p k₁.succ.castSucc +
        p k₁.castSucc.castSucc * q k₁.castSucc.castSucc
      rw [neg_mul, mul_comm (q _)]
      linarith
  have hB1_hyp : 1 - t = 0 ∨ (1 : ℝ) = 0 ∨ 0 < 1 * p idx + -p k₁.succ.succ := by
    rcases hstepB_lo with h1 | h2
    · exact Or.inl (sub_eq_zero.mpr h1.symm)
    · refine Or.inr (Or.inr ?_)
      change 0 < 1 * p k₁.succ.castSucc + -p k₁.succ.succ
      linarith
  have hB2_hyp :
      1 - t = 0 ∨ (-1 : ℝ) = 0 ∨ 0 < (-1) * p idx + p k₁.castSucc.castSucc := by
    rcases hstepB_hi with h1 | h2
    · exact Or.inl (sub_eq_zero.mpr h1.symm)
    · refine Or.inr (Or.inr ?_)
      change 0 < (-1 : ℝ) * p k₁.succ.castSucc + p k₁.castSucc.castSucc
      linarith
  obtain ⟨η₁, C₁, hη₁, hC₁, dA1, hdA1, hwA1⟩ := sqrt_linear_channel_data ht.1 hA1_hyp
  obtain ⟨η₂, C₂, hη₂, hC₂, dA2, hdA2, hwA2⟩ := sqrt_linear_channel_data ht.1 hA2_hyp
  obtain ⟨η₃, C₃, hη₃, hC₃, dB1, hdB1, hwB1⟩ :=
    sqrt_linear_channel_data (sub_nonneg.mpr ht.2) hB1_hyp
  obtain ⟨η₄, C₄, hη₄, hC₄, dB2, hdB2, hwB2⟩ :=
    sqrt_linear_channel_data (sub_nonneg.mpr ht.2) hB2_hyp
  let η : ℝ := min (min η₁ η₂) (min η₃ η₄)
  have hη : 0 < η := lt_min (lt_min hη₁ hη₂) (lt_min hη₃ hη₄)
  let C_bnd : ℝ := max (max C₁ C₂) (max C₃ C₄)
  have hC0 : 0 ≤ C_bnd := le_max_of_le_left (le_max_of_le_left hC₁)
  let dA : ℝ → Fin (r + 1) → ℝ := fun u k ↦
    if k = k₁.succ then dA1 u else if k = k₁.castSucc then dA2 u else 0
  let dB : ℝ → Fin (r + 1) → ℝ := fun u k ↦
    if k = k₁.succ then dB1 u else if k = k₁.castSucc then dB2 u else 0
  let wA : Fin (r + 1) → ℝ := fun k ↦
    if k = k₁.succ then t * q idx / 2 else if k = k₁.castSucc then -(t * q idx / 2) else 0
  let wB : Fin (r + 1) → ℝ := fun k ↦
    if k = k₁.succ then (1 - t) / 2 else if k = k₁.castSucc then -((1 - t) / 2) else 0
  have hne_12 : k₁.castSucc ≠ k₁.succ := ne_of_apply_ne Fin.val (by simp)
  have hsub1 : Metric.ball (p idx) η ⊆ Metric.ball (p idx) η₁ :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hsub2 : Metric.ball (p idx) η ⊆ Metric.ball (p idx) η₂ :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  have hsub3 : Metric.ball (p idx) η ⊆ Metric.ball (p idx) η₃ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hsub4 : Metric.ball (p idx) η ⊆ Metric.ball (p idx) η₄ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hdA : ∀ k u, u ∈ Metric.ball (p idx) η →
      HasDerivAt (fun v ↦ √t * flStepA r (p_u v) q k) (dA u k) u := by
    intro k u hu
    dsimp only [dA]
    by_cases hk1 : k = k₁.succ
    · subst hk1; simp only [↓reduceIte]
      have heq : (fun v ↦ √t * flStepA r (p_u v) q k₁.succ) =
          fun v ↦ √t * √(q idx * v + -(p k₁.succ.succ * q k₁.succ.succ)) := by
        ext v; simp only [flStepA_def, p_u, Function.update_of_ne hne_ss]
        congr 2; dsimp only [idx]; rw [Function.update_self]; ring
      rw [heq]; exact (hdA1 u (hsub1 hu)).1
    · by_cases hk2 : k = k₁.castSucc
      · subst hk2; simp only [hne_12, ↓reduceIte]
        have heq : (fun v ↦ √t * flStepA r (p_u v) q k₁.castSucc) =
            fun v ↦ √t * √((-q idx) * v + p k₁.castSucc.castSucc * q k₁.castSucc.castSucc) := by
          ext v; simp only [flStepA_def, p_u, hcast_succ_eq, Function.update_self,
            Function.update_of_ne hne_cc]
          congr 2; dsimp [idx]; ring
        rw [heq]; exact (hdA2 u (hsub2 hu)).1
      · simp only [hk1, hk2, ↓reduceIte]
        have hne1 : k.castSucc ≠ idx := (hidx_ne_cast k).mpr hk1
        have hne2 : k.succ ≠ idx := (hidx_ne_succ k).mpr hk2
        have heq : (fun v ↦ √t * flStepA r (p_u v) q k) = fun _ ↦ √t * flStepA r p q k := by
          ext v; simp only [flStepA_def, p_u, Function.update_of_ne hne1,
            Function.update_of_ne hne2]
        rw [heq]; exact hasDerivAt_const u _
  have hdB : ∀ k u, u ∈ Metric.ball (p idx) η →
      HasDerivAt (fun v ↦ √(1 - t) * flStepB r (p_u v) k) (dB u k) u := by
    intro k u hu
    dsimp only [dB]
    by_cases hk1 : k = k₁.succ
    · subst hk1; simp only [↓reduceIte]
      have heq : (fun v ↦ √(1 - t) * flStepB r (p_u v) k₁.succ) =
          fun v ↦ √(1 - t) * √(1 * v + -p k₁.succ.succ) := by
        ext v; simp only [flStepB_def, p_u, Function.update_of_ne hne_ss]
        congr 2; dsimp only [idx]; rw [Function.update_self]; ring
      rw [heq]; exact (hdB1 u (hsub3 hu)).1
    · by_cases hk2 : k = k₁.castSucc
      · subst hk2; simp only [hne_12, ↓reduceIte]
        have heq : (fun v ↦ √(1 - t) * flStepB r (p_u v) k₁.castSucc) =
            fun v ↦ √(1 - t) * √((-1) * v + p k₁.castSucc.castSucc) := by
          ext v; simp only [flStepB_def, p_u, hcast_succ_eq, Function.update_self,
            Function.update_of_ne hne_cc]
          congr 2; ring
        rw [heq]; exact (hdB2 u (hsub4 hu)).1
      · simp only [hk1, hk2, ↓reduceIte]
        have hne1 : k.castSucc ≠ idx := (hidx_ne_cast k).mpr hk1
        have hne2 : k.succ ≠ idx := (hidx_ne_succ k).mpr hk2
        have heq : (fun v ↦ √(1 - t) * flStepB r (p_u v) k) =
            fun _ ↦ √(1 - t) * flStepB r p k := by
          ext v; simp only [flStepB_def, p_u, Function.update_of_ne hne1,
            Function.update_of_ne hne2]
        rw [heq]; exact hasDerivAt_const u _
  have hBnd : ∀ u ∈ Metric.ball (p idx) η, |(0 : ℝ)| ≤ C_bnd ∧
      ∀ k, |dA u k| ≤ C_bnd ∧ |dB u k| ≤ C_bnd ∧ |(0 : ℝ)| ≤ C_bnd := by
    intro u hu
    refine ⟨by simpa using hC0, fun k ↦ ⟨?_, ?_, by simpa using hC0⟩⟩
    · dsimp only [dA]
      split_ifs
      · exact (hdA1 u (hsub1 hu)).2.trans ((le_max_left C₁ C₂).trans (le_max_left _ _))
      · exact (hdA2 u (hsub2 hu)).2.trans ((le_max_right C₁ C₂).trans (le_max_left _ _))
      · simpa using hC0
    · dsimp only [dB]
      split_ifs
      · exact (hdB1 u (hsub3 hu)).2.trans ((le_max_left C₃ C₄).trans (le_max_right _ _))
      · exact (hdB2 u (hsub4 hu)).2.trans ((le_max_right C₃ C₄).trans (le_max_right _ _))
      · simpa using hC0
  have hwA : ∀ k, dA (p idx) k * (√t * flStepA r p q k) = wA k := by
    intro k; dsimp only [dA, wA]
    split_ifs with hk1 hk2
    · subst hk1
      rw [flStepA_def]; convert hwA1 using 3; dsimp [idx]; ring_nf
    · subst hk2
      rw [flStepA_def]; convert hwA2 using 3
      · dsimp [idx]; ring_nf
      · ring
    · simp
  have hwB : ∀ k, dB (p idx) k * (√(1 - t) * flStepB r p k) = wB k := by
    intro k; dsimp only [dB, wB]
    split_ifs with hk1 hk2
    · subst hk1
      rw [flStepB_def]; convert hwB1 using 3
      · dsimp [idx]; ring_nf
      · ring
    · subst hk2
      rw [flStepB_def]; convert hwB2 using 3
      · dsimp [idx]; ring_nf
      · ring
    · simp
  have hm_deriv := hasDerivAt_flPsi_master x y r p q m β s t hm0 hm_last hm hη hp0 rfl rfl
    (fun _ _ ↦ hasDerivAt_const _ _) hdA hdB (fun _ _ _ ↦ hasDerivAt_const _ _) hBnd
    (zero_mul _) hwA hwB (fun _ ↦ zero_mul _)
  refine hm_deriv.congr_deriv ?_
  have hsumA : ∑ k : Fin (r + 1), wA k = 0 := by
    have hpair : ∀ k : Fin (r + 1), wA k =
        (if k = k₁.succ then t * q idx / 2 else 0) +
        (if k = k₁.castSucc then -(t * q idx / 2) else 0) := by
      intro k; dsimp only [wA]; by_cases h1 : k = k₁.succ
      · subst h1; simp [hne_12.symm]
      · simp [h1]
    simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hsumB : ∑ k : Fin (r + 1), wB k = 0 := by
    have hpair : ∀ k : Fin (r + 1), wB k =
        (if k = k₁.succ then (1 - t) / 2 else 0) +
        (if k = k₁.castSucc then -((1 - t) / 2) else 0) := by
      intro k; dsimp only [wB]; by_cases h1 : k = k₁.succ
      · subst h1; simp [hne_12.symm]
      · simp [h1]
    simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have h01 : (0 : ℝ) + ∑ k : Fin (r + 1), (wA k + wB k + 0) = 0 := by
    simp_rw [add_zero, Finset.sum_add_distrib, hsumA, hsumB]; ring
  have h02 : flGamma02Expect x y r p q m β s t
      (flK02 x y (∑ k : Fin (r + 1), (wA k + 0)) (0 + ∑ k : Fin (r + 1), wB k)) = 0 := by
    simp only [add_zero, hsumA, hsumB]
    have hk0 : flK02 x y 0 0 = fun _ _ _ ↦ 0 := by ext _ _ _; simp [flK02_def]
    rw [hk0, flGamma02Expect_zero]
  have htailA (lvl : Fin (r + 1)) :
      (∑ k : Fin (r + 1), if lvl ≤ k then wA k else 0) =
        if lvl = k₁.succ then t * q idx / 2 else 0 := by
    have hsplit : ∀ k : Fin (r + 1), (if lvl ≤ k then wA k else 0) =
        (if k = k₁.succ then (if lvl ≤ k then t * q idx / 2 else 0) else 0) +
        (if k = k₁.castSucc then (if lvl ≤ k then -(t * q idx / 2) else 0) else 0) := by
      intro k; dsimp only [wA]
      by_cases hk1 : k = k₁.succ
      · subst hk1; simp [hne_12.symm]
      · by_cases hk2 : k = k₁.castSucc <;> simp [hk1, hk2, hne_12]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rcases lt_trichotomy lvl k₁.succ with hlt | rfl | hgt
    · have hle1 : lvl ≤ k₁.succ := hlt.le
      have hle2 : lvl ≤ k₁.castSucc := by
        rw [Fin.le_def, Fin.val_castSucc]; rw [Fin.lt_def, Fin.val_succ] at hlt; omega
      simp [hle1, hle2, hlt.ne]
    · have hnot : ¬ k₁.succ ≤ k₁.castSucc := by
        rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
      simp [hnot]
    · have h1 : ¬ lvl ≤ k₁.succ := not_le.mpr hgt
      have h2 : ¬ lvl ≤ k₁.castSucc := not_le.mpr (lt_trans Fin.castSucc_lt_succ hgt)
      simp [h1, h2, hgt.ne']
  have htailB (lvl : Fin (r + 1)) :
      (∑ k : Fin (r + 1), if lvl ≤ k then wB k else 0) =
        if lvl = k₁.succ then (1 - t) / 2 else 0 := by
    have hsplit : ∀ k : Fin (r + 1), (if lvl ≤ k then wB k else 0) =
        (if k = k₁.succ then (if lvl ≤ k then (1 - t) / 2 else 0) else 0) +
        (if k = k₁.castSucc then (if lvl ≤ k then -((1 - t) / 2) else 0) else 0) := by
      intro k; dsimp only [wB]
      by_cases hk1 : k = k₁.succ
      · subst hk1; simp [hne_12.symm]
      · by_cases hk2 : k = k₁.castSucc <;> simp [hk1, hk2, hne_12]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rcases lt_trichotomy lvl k₁.succ with hlt | rfl | hgt
    · have hle1 : lvl ≤ k₁.succ := hlt.le
      have hle2 : lvl ≤ k₁.castSucc := by
        rw [Fin.le_def, Fin.val_castSucc]; rw [Fin.lt_def, Fin.val_succ] at hlt; omega
      simp [hle1, hle2, hlt.ne]
    · have hnot : ¬ k₁.succ ≤ k₁.castSucc := by
        rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
      simp [hnot]
    · have h1 : ¬ lvl ≤ k₁.succ := not_le.mpr hgt
      have h2 : ¬ lvl ≤ k₁.castSucc := not_le.mpr (lt_trans Fin.castSucc_lt_succ hgt)
      simp [h1, h2, hgt.ne']
  have hzero_lvl : ∀ lvl : Fin (r + 1), lvl ≠ k₁.succ →
      (m lvl.castSucc - m lvl.succ) *
        flGammaLevelExpect x y r p q m β s t lvl (flK2 x y 0 0 0 0) = 0 := fun lvl _ ↦ by
    have hk2 : flK2 x y 0 0 0 0 = fun _ _ ↦ 0 := by ext _ _; simp [flK2_def]
    rw [hk2, flGammaLevelExpect_zero, mul_zero]
  have hlvl_sum : (∑ lvl : Fin (r + 1), (m lvl.castSucc - m lvl.succ) *
        flGammaLevelExpect x y r p q m β s t lvl
          (flK2 x y 0 (∑ k : Fin (r + 1), if lvl ≤ k then wA k else 0)
            (∑ k : Fin (r + 1), if lvl ≤ k then wB k else 0) 0)) =
      (m k₁.succ.castSucc - m k₁.succ.succ) *
        flGammaLevelExpect x y r p q m β s t k₁.succ
          (flK2 x y 0 (t * q idx / 2) ((1 - t) / 2) 0) := by
    simp_rw [htailA, htailB]
    rw [Finset.sum_eq_single k₁.succ]
    · simp
    · intro lvl _ hne; simp only [hne, ↓reduceIte]; exact hzero_lvl lvl hne
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hK2_phiP : -s * ((m k₁.succ.castSucc - m k₁.succ.succ) *
      flGammaLevelExpect x y r p q m β s t k₁.succ
        (flK2 x y 0 (t * q idx / 2) ((1 - t) / 2) 0)) =
      (s / 2) * flPhiP x y r p q m β s t k₁ := by
    have hK2_eq : flK2 x y 0 (t * q idx / 2) ((1 - t) / 2) 0 =
        fun q₁ q₂ ↦ (1 / 2 : ℝ) *
          ((1 - t) * (vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecDot (y q₂.2) (y q₁.2)) +
          t * q idx *
            (vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecNorm (y q₁.2) * vecNorm (y q₂.2))) := by
      ext q₁ q₂; simp only [flK2_def]; ring
    rw [hK2_eq, flGammaLevelExpect_smul, flGammaLevelExpect_add x y r p q m β s t k₁.succ hm,
      flGammaLevelExpect_smul, flGammaLevelExpect_smul, flPhiP_def]
    dsimp [idx]
    ring
  simp_rw [zero_add, add_zero, ite_self, Finset.sum_const_zero] at h01 h02 ⊢
  rw [h01, zero_mul, zero_add, h02, mul_zero, hlvl_sum]
  rw [show (0 - s * ((m k₁.succ.castSucc - m k₁.succ.succ) *
      flGammaLevelExpect x y r p q m β s t k₁.succ
        (flK2 x y 0 (t * q idx / 2) ((1 - t) / 2) 0))) =
      -s * ((m k₁.succ.castSucc - m k₁.succ.succ) *
        flGammaLevelExpect x y r p q m β s t k₁.succ
          (flK2 x y 0 (t * q idx / 2) ((1 - t) / 2) 0)) from by ring,
    hK2_phiP, ← mul_assoc (s * β ^ 2) (s / 2), ← mul_assoc, flPsi_prefactor_pq]

/-- Strict-hierarchy specialization of `hasDerivAt_flPsi_p` under $0 \le \mathbf{p}_{k_1+2} <
\mathbf{p}_{k_1+1} < \mathbf{p}_{k_1}$ and $0 \le \mathbf{q}_{k_1+2} \le \mathbf{q}_{k_1+1} \le
\mathbf{q}_{k_1}$. -/
theorem hasDerivAt_flPsi_p_of_strict {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm0 : m 0 = 1) (hm_last : m (Fin.last (r + 1)) = 0)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc)
    (ht : t ∈ Icc (0 : ℝ) 1) (k₁ : Fin r)
    (hp_nonneg : 0 ≤ p k₁.succ.succ)
    (hp_lt_lo : p k₁.succ.succ < p k₁.succ.castSucc)
    (hp_lt_hi : p k₁.succ.castSucc < p k₁.castSucc.castSucc)
    (hq_nonneg : 0 ≤ q k₁.succ.succ)
    (hq_le_lo : q k₁.succ.succ ≤ q k₁.succ.castSucc)
    (hq_le_hi : q k₁.succ.castSucc ≤ q k₁.castSucc.castSucc) :
    HasDerivAt (fun u ↦ flPsi x y r (Function.update p k₁.succ.castSucc u) q m β s t)
      ((Real.sign s * s * β / (2 * √(n : ℝ))) * flPhiP x y r p q m β s t k₁)
      (p k₁.succ.castSucc) := by
  have hq_mid : 0 ≤ q k₁.succ.castSucc := hq_nonneg.trans hq_le_lo
  have hA_lo : t = 0 ∨ q k₁.succ.castSucc = 0 ∨
      p k₁.succ.succ * q k₁.succ.succ < p k₁.succ.castSucc * q k₁.succ.castSucc := by
    by_cases hqz : q k₁.succ.castSucc = 0
    · exact Or.inr (Or.inl hqz)
    · have hq_pos : 0 < q k₁.succ.castSucc := lt_of_le_of_ne hq_mid (Ne.symm hqz)
      refine Or.inr (Or.inr ?_)
      calc p k₁.succ.succ * q k₁.succ.succ
          ≤ p k₁.succ.succ * q k₁.succ.castSucc := mul_le_mul_of_nonneg_left hq_le_lo hp_nonneg
        _ < p k₁.succ.castSucc * q k₁.succ.castSucc := mul_lt_mul_of_pos_right hp_lt_lo hq_pos
  have hA_hi : t = 0 ∨ q k₁.succ.castSucc = 0 ∨
      p k₁.succ.castSucc * q k₁.succ.castSucc <
        p k₁.castSucc.castSucc * q k₁.castSucc.castSucc := by
    by_cases hqz : q k₁.succ.castSucc = 0
    · exact Or.inr (Or.inl hqz)
    · have hq_pos : 0 < q k₁.succ.castSucc := lt_of_le_of_ne hq_mid (Ne.symm hqz)
      have hp_pos : 0 ≤ p k₁.castSucc.castSucc := (hp_nonneg.trans hp_lt_lo.le).trans hp_lt_hi.le
      refine Or.inr (Or.inr ?_)
      calc p k₁.succ.castSucc * q k₁.succ.castSucc
          < p k₁.castSucc.castSucc * q k₁.succ.castSucc := mul_lt_mul_of_pos_right hp_lt_hi hq_pos
        _ ≤ p k₁.castSucc.castSucc * q k₁.castSucc.castSucc :=
            mul_le_mul_of_nonneg_left hq_le_hi hp_pos
  exact hasDerivAt_flPsi_p x y r p q m β s t hm0 hm_last hm ht k₁ hA_lo hA_hi
    (Or.inr hp_lt_lo) (Or.inr hp_lt_hi)

/-- Unconditional vanishing of the $\mathbf{p}_{k_1 + 1}$-derivative of `flPsi` when
`β = 0 ∨ s = 0`. -/
theorem hasDerivAt_flPsi_p_at_zero {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (k₁ : Fin r) (h : β = 0 ∨ s = 0) :
    HasDerivAt (fun u ↦ flPsi x y r (Function.update p k₁.succ.castSucc u) q m β s t)
      0 (p k₁.succ.castSucc) := by
  have heq : (fun u ↦ flPsi x y r (Function.update p k₁.succ.castSucc u) q m β s t) =
      fun _ ↦ (0 : ℝ) := funext fun u ↦ flPsi_eq_zero_of_beta_or_s_zero x y r _ q m β s t h
  rw [heq]
  exact hasDerivAt_const _ 0

/-- Exact partial derivative of `flPsi` with respect
to an interior overlap parameter $\mathbf{q}_{k_1 + 1}$ (`k₁ : Fin r`), under minimal local channel
positivity conditions at level `k₁`. -/
theorem hasDerivAt_flPsi_q {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm0 : m 0 = 1) (hm_last : m (Fin.last (r + 1)) = 0)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc)
    (ht : t ∈ Icc (0 : ℝ) 1) (k₁ : Fin r)
    (hstepA_lo : t = 0 ∨ p k₁.succ.castSucc = 0 ∨
      p k₁.succ.succ * q k₁.succ.succ < p k₁.succ.castSucc * q k₁.succ.castSucc)
    (hstepA_hi : t = 0 ∨ p k₁.succ.castSucc = 0 ∨
      p k₁.succ.castSucc * q k₁.succ.castSucc < p k₁.castSucc.castSucc * q k₁.castSucc.castSucc)
    (hstepC_lo : t = 1 ∨ q k₁.succ.succ < q k₁.succ.castSucc)
    (hstepC_hi : t = 1 ∨ q k₁.succ.castSucc < q k₁.castSucc.castSucc) :
    HasDerivAt (fun u ↦ flPsi x y r p (Function.update q k₁.succ.castSucc u) m β s t)
      ((Real.sign s * s * β / (2 * √(n : ℝ))) * flPhiQ x y r p q m β s t k₁)
      (q k₁.succ.castSucc) := by
  let idx : Fin (r + 2) := k₁.succ.castSucc
  let q_u : ℝ → Fin (r + 2) → ℝ := fun u ↦ Function.update q idx u
  have hq0 : q_u (q idx) = q := Function.update_eq_self idx q
  have hne_ss : k₁.succ.succ ≠ idx := ne_of_apply_ne Fin.val (by simp [idx])
  have hne_cc : k₁.castSucc.castSucc ≠ idx := ne_of_apply_ne Fin.val (by simp [idx])
  have hcast_succ_eq : k₁.castSucc.succ = idx := Fin.ext (by simp [idx])
  have hidx_ne_cast : ∀ k : Fin (r + 1), k.castSucc ≠ idx ↔ k ≠ k₁.succ := by
    intro k; simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, idx, Fin.val_succ]
  have hidx_ne_succ : ∀ k : Fin (r + 1), k.succ ≠ idx ↔ k ≠ k₁.castSucc := by
    intro k; simp only [ne_eq, Fin.ext_iff, Fin.val_succ, idx, Fin.val_castSucc]; omega
  have hA1_hyp :
      t = 0 ∨ p idx = 0 ∨ 0 < p idx * q idx + -(p k₁.succ.succ * q k₁.succ.succ) := by
    rcases hstepA_lo with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · refine Or.inr (Or.inr ?_)
      change 0 < p k₁.succ.castSucc * q k₁.succ.castSucc + -(p k₁.succ.succ * q k₁.succ.succ)
      linarith
  have hA2_hyp : t = 0 ∨ -p idx = 0 ∨
      0 < (-p idx) * q idx + p k₁.castSucc.castSucc * q k₁.castSucc.castSucc := by
    rcases hstepA_hi with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl (neg_eq_zero.mpr h2))
    · refine Or.inr (Or.inr ?_)
      change 0 < (-p k₁.succ.castSucc) * q k₁.succ.castSucc +
        p k₁.castSucc.castSucc * q k₁.castSucc.castSucc
      linarith
  have hC1_hyp : 1 - t = 0 ∨ (1 : ℝ) = 0 ∨ 0 < 1 * q idx + -q k₁.succ.succ := by
    rcases hstepC_lo with h1 | h2
    · exact Or.inl (sub_eq_zero.mpr h1.symm)
    · refine Or.inr (Or.inr ?_)
      change 0 < 1 * q k₁.succ.castSucc + -q k₁.succ.succ
      linarith
  have hC2_hyp :
      1 - t = 0 ∨ (-1 : ℝ) = 0 ∨ 0 < (-1) * q idx + q k₁.castSucc.castSucc := by
    rcases hstepC_hi with h1 | h2
    · exact Or.inl (sub_eq_zero.mpr h1.symm)
    · refine Or.inr (Or.inr ?_)
      change 0 < (-1 : ℝ) * q k₁.succ.castSucc + q k₁.castSucc.castSucc
      linarith
  obtain ⟨η₁, C₁, hη₁, hC₁, dA1, hdA1, hwA1⟩ := sqrt_linear_channel_data ht.1 hA1_hyp
  obtain ⟨η₂, C₂, hη₂, hC₂, dA2, hdA2, hwA2⟩ := sqrt_linear_channel_data ht.1 hA2_hyp
  obtain ⟨η₃, C₃, hη₃, hC₃, dC1, hdC1, hwC1⟩ :=
    sqrt_linear_channel_data (sub_nonneg.mpr ht.2) hC1_hyp
  obtain ⟨η₄, C₄, hη₄, hC₄, dC2, hdC2, hwC2⟩ :=
    sqrt_linear_channel_data (sub_nonneg.mpr ht.2) hC2_hyp
  let η : ℝ := min (min η₁ η₂) (min η₃ η₄)
  have hη : 0 < η := lt_min (lt_min hη₁ hη₂) (lt_min hη₃ hη₄)
  let C_bnd : ℝ := max (max C₁ C₂) (max C₃ C₄)
  have hC0 : 0 ≤ C_bnd := le_max_of_le_left (le_max_of_le_left hC₁)
  let dA : ℝ → Fin (r + 1) → ℝ := fun u k ↦
    if k = k₁.succ then dA1 u else if k = k₁.castSucc then dA2 u else 0
  let dC : ℝ → Fin (r + 1) → ℝ := fun u k ↦
    if k = k₁.succ then dC1 u else if k = k₁.castSucc then dC2 u else 0
  let wA : Fin (r + 1) → ℝ := fun k ↦
    if k = k₁.succ then t * p idx / 2 else if k = k₁.castSucc then -(t * p idx / 2) else 0
  let wC : Fin (r + 1) → ℝ := fun k ↦
    if k = k₁.succ then (1 - t) / 2 else if k = k₁.castSucc then -((1 - t) / 2) else 0
  have hne_12 : k₁.castSucc ≠ k₁.succ := ne_of_apply_ne Fin.val (by simp)
  have hsub1 : Metric.ball (q idx) η ⊆ Metric.ball (q idx) η₁ :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hsub2 : Metric.ball (q idx) η ⊆ Metric.ball (q idx) η₂ :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  have hsub3 : Metric.ball (q idx) η ⊆ Metric.ball (q idx) η₃ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hsub4 : Metric.ball (q idx) η ⊆ Metric.ball (q idx) η₄ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hdA : ∀ k u, u ∈ Metric.ball (q idx) η →
      HasDerivAt (fun v ↦ √t * flStepA r p (q_u v) k) (dA u k) u := by
    intro k u hu
    dsimp only [dA]
    by_cases hk1 : k = k₁.succ
    · subst hk1; simp only [↓reduceIte]
      have heq : (fun v ↦ √t * flStepA r p (q_u v) k₁.succ) =
          fun v ↦ √t * √(p idx * v + -(p k₁.succ.succ * q k₁.succ.succ)) := by
        ext v; simp only [flStepA_def, q_u, Function.update_of_ne hne_ss]
        congr 2; dsimp only [idx]; rw [Function.update_self]; ring
      rw [heq]; exact (hdA1 u (hsub1 hu)).1
    · by_cases hk2 : k = k₁.castSucc
      · subst hk2; simp only [hne_12, ↓reduceIte]
        have heq : (fun v ↦ √t * flStepA r p (q_u v) k₁.castSucc) =
            fun v ↦ √t * √((-p idx) * v + p k₁.castSucc.castSucc * q k₁.castSucc.castSucc) := by
          ext v; simp only [flStepA_def, q_u, hcast_succ_eq, Function.update_self,
            Function.update_of_ne hne_cc]
          congr 2; dsimp [idx]; ring
        rw [heq]; exact (hdA2 u (hsub2 hu)).1
      · simp only [hk1, hk2, ↓reduceIte]
        have hne1 : k.castSucc ≠ idx := (hidx_ne_cast k).mpr hk1
        have hne2 : k.succ ≠ idx := (hidx_ne_succ k).mpr hk2
        have heq : (fun v ↦ √t * flStepA r p (q_u v) k) = fun _ ↦ √t * flStepA r p q k := by
          ext v; simp only [flStepA_def, q_u, Function.update_of_ne hne1,
            Function.update_of_ne hne2]
        rw [heq]; exact hasDerivAt_const u _
  have hdC : ∀ k u, u ∈ Metric.ball (q idx) η →
      HasDerivAt (fun v ↦ √(1 - t) * flStepC r (q_u v) k) (dC u k) u := by
    intro k u hu
    dsimp only [dC]
    by_cases hk1 : k = k₁.succ
    · subst hk1; simp only [↓reduceIte]
      have heq : (fun v ↦ √(1 - t) * flStepC r (q_u v) k₁.succ) =
          fun v ↦ √(1 - t) * √(1 * v + -q k₁.succ.succ) := by
        ext v; simp only [flStepC_def, q_u, Function.update_of_ne hne_ss]
        congr 2; dsimp only [idx]; rw [Function.update_self]; ring
      rw [heq]; exact (hdC1 u (hsub3 hu)).1
    · by_cases hk2 : k = k₁.castSucc
      · subst hk2; simp only [hne_12, ↓reduceIte]
        have heq : (fun v ↦ √(1 - t) * flStepC r (q_u v) k₁.castSucc) =
            fun v ↦ √(1 - t) * √((-1) * v + q k₁.castSucc.castSucc) := by
          ext v; simp only [flStepC_def, q_u, hcast_succ_eq, Function.update_self,
            Function.update_of_ne hne_cc]
          congr 2; ring
        rw [heq]; exact (hdC2 u (hsub4 hu)).1
      · simp only [hk1, hk2, ↓reduceIte]
        have hne1 : k.castSucc ≠ idx := (hidx_ne_cast k).mpr hk1
        have hne2 : k.succ ≠ idx := (hidx_ne_succ k).mpr hk2
        have heq : (fun v ↦ √(1 - t) * flStepC r (q_u v) k) =
            fun _ ↦ √(1 - t) * flStepC r q k := by
          ext v; simp only [flStepC_def, q_u, Function.update_of_ne hne1,
            Function.update_of_ne hne2]
        rw [heq]; exact hasDerivAt_const u _
  have hBnd : ∀ u ∈ Metric.ball (q idx) η, |(0 : ℝ)| ≤ C_bnd ∧
      ∀ k, |dA u k| ≤ C_bnd ∧ |(0 : ℝ)| ≤ C_bnd ∧ |dC u k| ≤ C_bnd := by
    intro u hu
    refine ⟨by simpa using hC0, fun k ↦ ⟨?_, by simpa using hC0, ?_⟩⟩
    · dsimp only [dA]
      split_ifs
      · exact (hdA1 u (hsub1 hu)).2.trans ((le_max_left C₁ C₂).trans (le_max_left _ _))
      · exact (hdA2 u (hsub2 hu)).2.trans ((le_max_right C₁ C₂).trans (le_max_left _ _))
      · simpa using hC0
    · dsimp only [dC]
      split_ifs
      · exact (hdC1 u (hsub3 hu)).2.trans ((le_max_left C₃ C₄).trans (le_max_right _ _))
      · exact (hdC2 u (hsub4 hu)).2.trans ((le_max_right C₃ C₄).trans (le_max_right _ _))
      · simpa using hC0
  have hwA : ∀ k, dA (q idx) k * (√t * flStepA r p q k) = wA k := by
    intro k; dsimp only [dA, wA]
    split_ifs with hk1 hk2
    · subst hk1
      rw [flStepA_def]; convert hwA1 using 3
    · subst hk2
      rw [flStepA_def]; convert hwA2 using 3
      · dsimp [idx]; ring_nf
      · ring
    · simp
  have hwC : ∀ k, dC (q idx) k * (√(1 - t) * flStepC r q k) = wC k := by
    intro k; dsimp only [dC, wC]
    split_ifs with hk1 hk2
    · subst hk1
      rw [flStepC_def]; convert hwC1 using 3
      · dsimp [idx]; ring_nf
      · ring
    · subst hk2
      rw [flStepC_def]; convert hwC2 using 3
      · dsimp [idx]; ring_nf
      · ring
    · simp
  have hm_deriv := hasDerivAt_flPsi_master x y r p q m β s t hm0 hm_last hm hη rfl hq0 rfl
    (fun _ _ ↦ hasDerivAt_const _ _) hdA (fun _ _ _ ↦ hasDerivAt_const _ _) hdC hBnd
    (zero_mul _) hwA (fun _ ↦ zero_mul _) hwC
  refine hm_deriv.congr_deriv ?_
  have hsumA : ∑ k : Fin (r + 1), wA k = 0 := by
    have hpair : ∀ k : Fin (r + 1), wA k =
        (if k = k₁.succ then t * p idx / 2 else 0) +
        (if k = k₁.castSucc then -(t * p idx / 2) else 0) := by
      intro k; dsimp only [wA]; by_cases h1 : k = k₁.succ
      · subst h1; simp [hne_12.symm]
      · simp [h1]
    simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hsumC : ∑ k : Fin (r + 1), wC k = 0 := by
    have hpair : ∀ k : Fin (r + 1), wC k =
        (if k = k₁.succ then (1 - t) / 2 else 0) +
        (if k = k₁.castSucc then -((1 - t) / 2) else 0) := by
      intro k; dsimp only [wC]; by_cases h1 : k = k₁.succ
      · subst h1; simp [hne_12.symm]
      · simp [h1]
    simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have h01 : (0 : ℝ) + ∑ k : Fin (r + 1), (wA k + 0 + wC k) = 0 := by
    simp_rw [add_zero, Finset.sum_add_distrib, hsumA, hsumC]; ring
  have h02 : flGamma02Expect x y r p q m β s t
      (flK02 x y (∑ k : Fin (r + 1), (wA k + wC k)) (0 + ∑ k : Fin (r + 1), (0 : ℝ))) = 0 := by
    have hAC : ∑ k : Fin (r + 1), (wA k + wC k) = 0 := by
      rw [Finset.sum_add_distrib, hsumA, hsumC, add_zero]
    simp only [hAC, Finset.sum_const_zero, add_zero]
    have hk0 : flK02 x y 0 0 = fun _ _ _ ↦ 0 := by ext _ _ _; simp [flK02_def]
    rw [hk0, flGamma02Expect_zero]
  have htailA (lvl : Fin (r + 1)) :
      (∑ k : Fin (r + 1), if lvl ≤ k then wA k else 0) =
        if lvl = k₁.succ then t * p idx / 2 else 0 := by
    have hsplit : ∀ k : Fin (r + 1), (if lvl ≤ k then wA k else 0) =
        (if k = k₁.succ then (if lvl ≤ k then t * p idx / 2 else 0) else 0) +
        (if k = k₁.castSucc then (if lvl ≤ k then -(t * p idx / 2) else 0) else 0) := by
      intro k; dsimp only [wA]
      by_cases hk1 : k = k₁.succ
      · subst hk1; simp [hne_12.symm]
      · by_cases hk2 : k = k₁.castSucc <;> simp [hk1, hk2, hne_12]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rcases lt_trichotomy lvl k₁.succ with hlt | rfl | hgt
    · have hle1 : lvl ≤ k₁.succ := hlt.le
      have hle2 : lvl ≤ k₁.castSucc := by
        rw [Fin.le_def, Fin.val_castSucc]; rw [Fin.lt_def, Fin.val_succ] at hlt; omega
      simp [hle1, hle2, hlt.ne]
    · have hnot : ¬ k₁.succ ≤ k₁.castSucc := by
        rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
      simp [hnot]
    · have h1 : ¬ lvl ≤ k₁.succ := not_le.mpr hgt
      have h2 : ¬ lvl ≤ k₁.castSucc := not_le.mpr (lt_trans Fin.castSucc_lt_succ hgt)
      simp [h1, h2, hgt.ne']
  have htailC (lvl : Fin (r + 1)) :
      (∑ k : Fin (r + 1), if lvl ≤ k then wC k else 0) =
        if lvl = k₁.succ then (1 - t) / 2 else 0 := by
    have hsplit : ∀ k : Fin (r + 1), (if lvl ≤ k then wC k else 0) =
        (if k = k₁.succ then (if lvl ≤ k then (1 - t) / 2 else 0) else 0) +
        (if k = k₁.castSucc then (if lvl ≤ k then -((1 - t) / 2) else 0) else 0) := by
      intro k; dsimp only [wC]
      by_cases hk1 : k = k₁.succ
      · subst hk1; simp [hne_12.symm]
      · by_cases hk2 : k = k₁.castSucc <;> simp [hk1, hk2, hne_12]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rcases lt_trichotomy lvl k₁.succ with hlt | rfl | hgt
    · have hle1 : lvl ≤ k₁.succ := hlt.le
      have hle2 : lvl ≤ k₁.castSucc := by
        rw [Fin.le_def, Fin.val_castSucc]; rw [Fin.lt_def, Fin.val_succ] at hlt; omega
      simp [hle1, hle2, hlt.ne]
    · have hnot : ¬ k₁.succ ≤ k₁.castSucc := by
        rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
      simp [hnot]
    · have h1 : ¬ lvl ≤ k₁.succ := not_le.mpr hgt
      have h2 : ¬ lvl ≤ k₁.castSucc := not_le.mpr (lt_trans Fin.castSucc_lt_succ hgt)
      simp [h1, h2, hgt.ne']
  have hzero_lvl : ∀ lvl : Fin (r + 1), lvl ≠ k₁.succ →
      (m lvl.castSucc - m lvl.succ) *
        flGammaLevelExpect x y r p q m β s t lvl (flK2 x y 0 0 0 0) = 0 := fun lvl _ ↦ by
    have hk2 : flK2 x y 0 0 0 0 = fun _ _ ↦ 0 := by ext _ _; simp [flK2_def]
    rw [hk2, flGammaLevelExpect_zero, mul_zero]
  have hlvl_sum : (∑ lvl : Fin (r + 1), (m lvl.castSucc - m lvl.succ) *
        flGammaLevelExpect x y r p q m β s t lvl
          (flK2 x y 0 (∑ k : Fin (r + 1), if lvl ≤ k then wA k else 0)
            (∑ _k : Fin (r + 1), (0 : ℝ))
            (∑ k : Fin (r + 1), if lvl ≤ k then wC k else 0))) =
      (m k₁.succ.castSucc - m k₁.succ.succ) *
        flGammaLevelExpect x y r p q m β s t k₁.succ
          (flK2 x y 0 (t * p idx / 2) 0 ((1 - t) / 2)) := by
    simp_rw [htailA, htailC, Finset.sum_const_zero]
    rw [Finset.sum_eq_single k₁.succ]
    · simp
    · intro lvl _ hne; simp only [hne, ↓reduceIte]; exact hzero_lvl lvl hne
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hK2_phiQ : -s * ((m k₁.succ.castSucc - m k₁.succ.succ) *
      flGammaLevelExpect x y r p q m β s t k₁.succ
        (flK2 x y 0 (t * p idx / 2) 0 ((1 - t) / 2))) =
      (s / 2) * flPhiQ x y r p q m β s t k₁ := by
    have hK2_eq : flK2 x y 0 (t * p idx / 2) 0 ((1 - t) / 2) =
        fun q₁ q₂ ↦ (1 / 2 : ℝ) *
          ((1 - t) * (vecNorm (y q₁.2) * vecNorm (y q₂.2) * vecDot (x q₁.1) (x q₂.1)) +
          t * p idx *
            (vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecNorm (y q₁.2) * vecNorm (y q₂.2))) := by
      ext q₁ q₂; simp only [flK2_def, vecDot_comm (x q₂.1) (x q₁.1)]; ring
    rw [hK2_eq, flGammaLevelExpect_smul, flGammaLevelExpect_add x y r p q m β s t k₁.succ hm,
      flGammaLevelExpect_smul, flGammaLevelExpect_smul, flPhiQ_def]
    dsimp [idx]
    ring
  simp_rw [zero_add, add_zero, ite_self, Finset.sum_const_zero] at h01 h02 ⊢
  have h01' : ∑ k : Fin (r + 1), (wA k + wC k) = 0 := h01
  have h02' : flGamma02Expect x y r p q m β s t (flK02 x y 0 0) = 0 := by
    have hk0 : flK02 x y 0 0 = fun _ _ _ ↦ 0 := by ext _ _ _; simp [flK02_def]
    rw [hk0, flGamma02Expect_zero]
  have hlvl_sum' : (∑ lvl : Fin (r + 1), (m lvl.castSucc - m lvl.succ) *
      flGammaLevelExpect x y r p q m β s t lvl
        (flK2 x y 0 (∑ k : Fin (r + 1), if lvl ≤ k then wA k else 0) 0
          (∑ k : Fin (r + 1), if lvl ≤ k then wC k else 0))) =
      (m k₁.succ.castSucc - m k₁.succ.succ) *
        flGammaLevelExpect x y r p q m β s t k₁.succ
          (flK2 x y 0 (t * p idx / 2) 0 ((1 - t) / 2)) := by
    simpa [Finset.sum_const_zero] using hlvl_sum
  rw [h01', zero_mul, zero_add, h02', mul_zero, hlvl_sum']
  rw [show (0 - s * ((m k₁.succ.castSucc - m k₁.succ.succ) *
      flGammaLevelExpect x y r p q m β s t k₁.succ
        (flK2 x y 0 (t * p idx / 2) 0 ((1 - t) / 2)))) =
      -s * ((m k₁.succ.castSucc - m k₁.succ.succ) *
        flGammaLevelExpect x y r p q m β s t k₁.succ
          (flK2 x y 0 (t * p idx / 2) 0 ((1 - t) / 2))) from by ring,
    hK2_phiQ, ← mul_assoc (s * β ^ 2) (s / 2), ← mul_assoc, flPsi_prefactor_pq]

/-- Strict-hierarchy specialization of `hasDerivAt_flPsi_q` under $0 \le \mathbf{q}_{k_1+2} <
\mathbf{q}_{k_1+1} < \mathbf{q}_{k_1}$ and $0 \le \mathbf{p}_{k_1+2} \le \mathbf{p}_{k_1+1} \le
\mathbf{p}_{k_1}$. -/
theorem hasDerivAt_flPsi_q_of_strict {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm0 : m 0 = 1) (hm_last : m (Fin.last (r + 1)) = 0)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc)
    (ht : t ∈ Icc (0 : ℝ) 1) (k₁ : Fin r)
    (hq_nonneg : 0 ≤ q k₁.succ.succ)
    (hq_lt_lo : q k₁.succ.succ < q k₁.succ.castSucc)
    (hq_lt_hi : q k₁.succ.castSucc < q k₁.castSucc.castSucc)
    (hp_nonneg : 0 ≤ p k₁.succ.succ)
    (hp_le_lo : p k₁.succ.succ ≤ p k₁.succ.castSucc)
    (hp_le_hi : p k₁.succ.castSucc ≤ p k₁.castSucc.castSucc) :
    HasDerivAt (fun u ↦ flPsi x y r p (Function.update q k₁.succ.castSucc u) m β s t)
      ((Real.sign s * s * β / (2 * √(n : ℝ))) * flPhiQ x y r p q m β s t k₁)
      (q k₁.succ.castSucc) := by
  have hp_mid : 0 ≤ p k₁.succ.castSucc := hp_nonneg.trans hp_le_lo
  have hA_lo : t = 0 ∨ p k₁.succ.castSucc = 0 ∨
      p k₁.succ.succ * q k₁.succ.succ < p k₁.succ.castSucc * q k₁.succ.castSucc := by
    by_cases hpz : p k₁.succ.castSucc = 0
    · exact Or.inr (Or.inl hpz)
    · have hp_pos : 0 < p k₁.succ.castSucc := lt_of_le_of_ne hp_mid (Ne.symm hpz)
      refine Or.inr (Or.inr ?_)
      calc p k₁.succ.succ * q k₁.succ.succ
          ≤ p k₁.succ.castSucc * q k₁.succ.succ := mul_le_mul_of_nonneg_right hp_le_lo hq_nonneg
        _ < p k₁.succ.castSucc * q k₁.succ.castSucc := mul_lt_mul_of_pos_left hq_lt_lo hp_pos
  have hA_hi : t = 0 ∨ p k₁.succ.castSucc = 0 ∨
      p k₁.succ.castSucc * q k₁.succ.castSucc <
        p k₁.castSucc.castSucc * q k₁.castSucc.castSucc := by
    by_cases hpz : p k₁.succ.castSucc = 0
    · exact Or.inr (Or.inl hpz)
    · have hp_pos : 0 < p k₁.succ.castSucc := lt_of_le_of_ne hp_mid (Ne.symm hpz)
      have hq_pos : 0 ≤ q k₁.castSucc.castSucc := (hq_nonneg.trans hq_lt_lo.le).trans hq_lt_hi.le
      refine Or.inr (Or.inr ?_)
      calc p k₁.succ.castSucc * q k₁.succ.castSucc
          < p k₁.succ.castSucc * q k₁.castSucc.castSucc := mul_lt_mul_of_pos_left hq_lt_hi hp_pos
        _ ≤ p k₁.castSucc.castSucc * q k₁.castSucc.castSucc :=
            mul_le_mul_of_nonneg_right hp_le_hi hq_pos
  exact hasDerivAt_flPsi_q x y r p q m β s t hm0 hm_last hm ht k₁ hA_lo hA_hi
    (Or.inr hq_lt_lo) (Or.inr hq_lt_hi)

/-- Unconditional vanishing of the $\mathbf{q}_{k_1 + 1}$-derivative of `flPsi` when
`β = 0 ∨ s = 0`. -/
theorem hasDerivAt_flPsi_q_at_zero {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (k₁ : Fin r) (h : β = 0 ∨ s = 0) :
    HasDerivAt (fun u ↦ flPsi x y r p (Function.update q k₁.succ.castSucc u) m β s t)
      0 (q k₁.succ.castSucc) := by
  have heq : (fun u ↦ flPsi x y r p (Function.update q k₁.succ.castSucc u) m β s t) =
      fun _ ↦ (0 : ℝ) := funext fun u ↦ flPsi_eq_zero_of_beta_or_s_zero x y r p _ m β s t h
  rw [heq]
  exact hasDerivAt_const _ 0

/-! ### 3. Theorem 2: Interpolation Derivative $d\psi / dt$ -/

private lemma sum_sub_telescope {r : ℕ} (f : Fin (r + 2) → ℝ) :
    (∑ k : Fin (r + 1), (f k.castSucc - f k.succ)) = f 0 - f (Fin.last (r + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i ↦ f i.castSucc)
    change (∑ k : Fin (r + 1), (f k.castSucc.castSucc - f k.succ.castSucc)) +
      (f (Fin.last (r + 1)).castSucc - f (Fin.last (r + 1)).succ) = _
    rw [hprev]
    have h0 : (0 : Fin (r + 2)).castSucc = (0 : Fin (r + 3)) := rfl
    have h2 : (Fin.last (r + 1)).succ = Fin.last (r + 2) := Fin.ext (by simp)
    rw [h0, h2]
    ring

private lemma sum_if_le_sub {r : ℕ} (f : Fin (r + 2) → ℝ) (hf : f (Fin.last (r + 1)) = 0)
    (lvl : Fin (r + 1)) :
    (∑ k : Fin (r + 1), if lvl ≤ k then f k.castSucc - f k.succ else 0) = f lvl.castSucc := by
  let G : Fin (r + 2) → ℝ := fun j ↦ if lvl.val ≤ j.val then f j else f lvl.castSucc
  have hterm : ∀ k : Fin (r + 1),
      (if lvl ≤ k then f k.castSucc - f k.succ else 0) = G k.castSucc - G k.succ := by
    intro k
    dsimp only [G]
    by_cases hle : lvl.val ≤ k.val
    · have hle' : lvl ≤ k := hle
      have h1 : lvl.val ≤ k.castSucc.val := hle
      have h2 : lvl.val ≤ k.succ.val := by simp only [Fin.val_succ]; omega
      simp only [hle', h1, h2, ↓reduceIte]
    · have hle' : ¬ lvl ≤ k := hle
      have h1 : ¬ lvl.val ≤ k.castSucc.val := hle
      simp only [hle', h1, ↓reduceIte]
      by_cases h2 : lvl.val ≤ k.succ.val
      · have heq : k.succ = lvl.castSucc := by
          ext; change k.val + 1 = lvl.val
          have hk_lt : k.val < lvl.val := Nat.lt_of_not_le hle
          have hk_ge : lvl.val ≤ k.val + 1 := by simpa only [Fin.val_succ] using h2
          omega
        simp only [heq, ite_self, sub_self]
      · simp only [h2, ↓reduceIte, sub_self]
  simp_rw [hterm, sum_sub_telescope]
  have hG0 : G 0 = f lvl.castSucc := by
    dsimp only [G]
    by_cases h0 : lvl.val ≤ (0 : Fin (r + 2)).val
    · have h0' : lvl.castSucc = 0 := by
        ext; change lvl.val = 0
        have h0'' : lvl.val ≤ 0 := by simpa only [Fin.val_zero] using h0
        omega
      simp only [h0, ↓reduceIte, h0']
    · simp only [h0, ↓reduceIte]
  have hGlast : G (Fin.last (r + 1)) = 0 := by
    dsimp only [G]
    have hle : lvl.val ≤ (Fin.last (r + 1)).val := Nat.le_of_lt lvl.isLt
    simp only [hle, ↓reduceIte, hf]
  rw [hG0, hGlast, sub_zero]

/-- Exact derivative $d\psi / dt$ at any interior
interpolation parameter $t_0 \in (0, 1)$, under the boundary and monotonicity conditions
$\mathbf{p}_{r+1} = \mathbf{q}_{r+1} = 0$, $\mathbf{p}_{k+1} \le \mathbf{p}_k$, and
$\mathbf{q}_{k+1} \le \mathbf{q}_k$, with repaired within-row pair term `flPhi02`. -/
theorem hasDerivAt_flPsi_t {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s : ℝ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hm0 : m 0 = 1) (hm_last : m (Fin.last (r + 1)) = 0)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc)
    (hp_last : p (Fin.last (r + 1)) = 0) (hq_last : q (Fin.last (r + 1)) = 0)
    (hp_mono : ∀ k : Fin (r + 1), p k.succ ≤ p k.castSucc)
    (hq_mono : ∀ k : Fin (r + 1), q k.succ ≤ q k.castSucc) :
    HasDerivAt (fun t ↦ flPsi x y r p q m β s t)
      ((Real.sign s * β / (2 * √(n : ℝ))) *
        ((∑ k₁ : Fin (r + 1), flPhiLevel x y r p q m β s t₀ k₁) +
          flPhi01 x y r p q m β s t₀ + flPhi02 x y r p q m β s t₀)) t₀ := by
  let η : ℝ := min t₀ (1 - t₀) / 2
  have hη : 0 < η := half_pos (lt_min ht₀.1 (sub_pos.mpr ht₀.2))
  have hball_bounds : ∀ u ∈ Metric.ball t₀ η, t₀ / 2 < u ∧ (1 - t₀) / 2 < 1 - u := by
    intro u hu
    rw [Metric.mem_ball, Real.dist_eq] at hu
    have h1 : t₀ - u ≤ |u - t₀| := (neg_sub u t₀) ▸ neg_le_abs (u - t₀)
    have h2 : u - t₀ ≤ |u - t₀| := le_abs_self (u - t₀)
    have hη1 : η ≤ t₀ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have hη2 : η ≤ (1 - t₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    exact ⟨by linarith, by linarith⟩
  let dG : ℝ → ℝ := fun u ↦ 1 / (2 * √u)
  let dA : ℝ → Fin (r + 1) → ℝ := fun u k ↦ (1 / (2 * √u)) * flStepA r p q k
  let dB : ℝ → Fin (r + 1) → ℝ := fun u k ↦ (-1 / (2 * √(1 - u))) * flStepB r p k
  let dC : ℝ → Fin (r + 1) → ℝ := fun u k ↦ (-1 / (2 * √(1 - u))) * flStepC r q k
  let M_step : ℝ := ∑ k : Fin (r + 1), (flStepA r p q k + flStepB r p k + flStepC r q k)
  let C_bnd : ℝ := (1 / (2 * √(t₀ / 2)) + 1 / (2 * √((1 - t₀) / 2))) * (1 + M_step)
  have hM_step_nonneg : 0 ≤ M_step := Finset.sum_nonneg fun k _ ↦ by
    simp only [flStepA_def, flStepB_def, flStepC_def]; positivity
  have hA_nn : ∀ k, 0 ≤ flStepA r p q k := fun k ↦ by rw [flStepA_def]; exact Real.sqrt_nonneg _
  have hB_nn : ∀ k, 0 ≤ flStepB r p k := fun k ↦ by rw [flStepB_def]; exact Real.sqrt_nonneg _
  have hC_nn : ∀ k, 0 ≤ flStepC r q k := fun k ↦ by rw [flStepC_def]; exact Real.sqrt_nonneg _
  have hstep_le : ∀ k : Fin (r + 1),
      flStepA r p q k ≤ 1 + M_step ∧ flStepB r p k ≤ 1 + M_step ∧ flStepC r q k ≤ 1 + M_step := by
    intro k
    have hA : 0 ≤ flStepA r p q k := hA_nn k
    have hB : 0 ≤ flStepB r p k := hB_nn k
    have hC : 0 ≤ flStepC r q k := hC_nn k
    have hsum_ge : flStepA r p q k + flStepB r p k + flStepC r q k ≤ M_step :=
      Finset.single_le_sum (f := fun j ↦ flStepA r p q j + flStepB r p j + flStepC r q j)
        (fun j _ ↦ by simp only [flStepA_def, flStepB_def, flStepC_def]; positivity)
        (Finset.mem_univ k)
    exact ⟨by linarith, by linarith, by linarith⟩
  have hdG : ∀ u ∈ Metric.ball t₀ η, HasDerivAt (fun v ↦ √v) (dG u) u := by
    intro u hu
    have hu_pos : 0 < u := (half_pos ht₀.1).trans (hball_bounds u hu).1
    exact Real.hasDerivAt_sqrt hu_pos.ne'
  have hdA : ∀ k u, u ∈ Metric.ball t₀ η →
      HasDerivAt (fun v ↦ √v * flStepA r p q k) (dA u k) u :=
    fun k u hu ↦ (hdG u hu).mul_const (flStepA r p q k)
  have hd1sub : ∀ u ∈ Metric.ball t₀ η,
      HasDerivAt (fun v ↦ √(1 - v)) (-1 / (2 * √(1 - u))) u := by
    intro u hu
    have h1u_pos : 0 < 1 - u := (half_pos (sub_pos.mpr ht₀.2)).trans (hball_bounds u hu).2
    have hd : HasDerivAt (fun v ↦ 1 - v) (-1) u := by
      simpa [id_eq] using (hasDerivAt_id' u).const_sub 1
    exact (hd.sqrt h1u_pos.ne').congr_deriv (by ring)
  have hdB : ∀ k u, u ∈ Metric.ball t₀ η →
      HasDerivAt (fun v ↦ √(1 - v) * flStepB r p k) (dB u k) u :=
    fun k u hu ↦ (hd1sub u hu).mul_const (flStepB r p k)
  have hdC : ∀ k u, u ∈ Metric.ball t₀ η →
      HasDerivAt (fun v ↦ √(1 - v) * flStepC r q k) (dC u k) u :=
    fun k u hu ↦ (hd1sub u hu).mul_const (flStepC r q k)
  have hBnd : ∀ u ∈ Metric.ball t₀ η, |dG u| ≤ C_bnd ∧
      ∀ k, |dA u k| ≤ C_bnd ∧ |dB u k| ≤ C_bnd ∧ |dC u k| ≤ C_bnd := by
    intro u hu
    rcases hball_bounds u hu with ⟨hu_lo, h1u_lo⟩
    have h1 : 1 / (2 * √u) ≤ 1 / (2 * √(t₀ / 2)) :=
      div_le_div_of_nonneg_left zero_le_one (mul_pos two_pos (Real.sqrt_pos.mpr (half_pos ht₀.1)))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu_lo.le) zero_le_two)
    have h2 : 1 / (2 * √(1 - u)) ≤ 1 / (2 * √((1 - t₀) / 2)) :=
      div_le_div_of_nonneg_left zero_le_one
        (mul_pos two_pos (Real.sqrt_pos.mpr (half_pos (sub_pos.mpr ht₀.2))))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1u_lo.le) zero_le_two)
    have hinv_u_nonneg : 0 ≤ 1 / (2 * √u) := by positivity
    have hinv_1u_nonneg : 0 ≤ 1 / (2 * √(1 - u)) := by positivity
    have hdG_le : |dG u| ≤ 1 / (2 * √(t₀ / 2)) := by
      dsimp only [dG]; rw [abs_of_nonneg hinv_u_nonneg]; exact h1
    have hsum_pos : 1 / (2 * √(t₀ / 2)) ≤ 1 / (2 * √(t₀ / 2)) + 1 / (2 * √((1 - t₀) / 2)) := by
      have : 0 ≤ 1 / (2 * √((1 - t₀) / 2)) := by positivity
      linarith
    have hsum_pos2 : 1 / (2 * √((1 - t₀) / 2)) ≤
        1 / (2 * √(t₀ / 2)) + 1 / (2 * √((1 - t₀) / 2)) := by
      have : 0 ≤ 1 / (2 * √(t₀ / 2)) := by positivity
      linarith
    refine ⟨hdG_le.trans (le_trans hsum_pos (le_mul_of_one_le_right (by positivity)
      (by linarith))), fun k ↦ ⟨?_, ?_, ?_⟩⟩
    · dsimp only [dA]; rw [abs_mul, abs_of_nonneg hinv_u_nonneg, abs_of_nonneg (hA_nn k)]
      exact (mul_le_mul h1 (hstep_le k).1 (hA_nn k) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hsum_pos (by positivity))
    · dsimp only [dB]; rw [abs_mul, show |-1 / (2 * √(1 - u))| = 1 / (2 * √(1 - u)) by
        rw [neg_div, abs_neg, abs_of_nonneg hinv_1u_nonneg], abs_of_nonneg (hB_nn k)]
      exact (mul_le_mul h2 (hstep_le k).2.1 (hB_nn k) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hsum_pos2 (by positivity))
    · dsimp only [dC]; rw [abs_mul, show |-1 / (2 * √(1 - u))| = 1 / (2 * √(1 - u)) by
        rw [neg_div, abs_neg, abs_of_nonneg hinv_1u_nonneg], abs_of_nonneg (hC_nn k)]
      exact (mul_le_mul h2 (hstep_le k).2.2 (hC_nn k) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hsum_pos2 (by positivity))
  let wA : Fin (r + 1) → ℝ := fun k ↦ (p k.castSucc * q k.castSucc - p k.succ * q k.succ) / 2
  let wB : Fin (r + 1) → ℝ := fun k ↦ -(p k.castSucc - p k.succ) / 2
  let wC : Fin (r + 1) → ℝ := fun k ↦ -(q k.castSucc - q k.succ) / 2
  have hwG : dG t₀ * √t₀ = (1 / 2 : ℝ) := by
    have hne : √t₀ ≠ 0 := (Real.sqrt_pos.mpr ht₀.1).ne'
    dsimp only [dG]; field_simp [hne]
  have hmul_pq : ∀ k : Fin (r + 1), p k.succ * q k.succ ≤ p k.castSucc * q k.castSucc := fun k ↦
    mul_le_mul (hp_mono k) (hq_mono k)
      (nonneg_of_antitone_last_zero_local hq_last hq_mono k.succ)
      (nonneg_of_antitone_last_zero_local hp_last hp_mono k.castSucc)
  have hwA : ∀ k, dA t₀ k * (√t₀ * flStepA r p q k) = wA k := fun k ↦ by
    have hne : √t₀ ≠ 0 := (Real.sqrt_pos.mpr ht₀.1).ne'
    dsimp only [dA, wA]
    calc (1 / (2 * √t₀) * flStepA r p q k) * (√t₀ * flStepA r p q k)
        = (√t₀ / √t₀) * (flStepA r p q k ^ 2 / 2) := by ring
      _ = (p k.castSucc * q k.castSucc - p k.succ * q k.succ) / 2 := by
          rw [div_self hne, one_mul, sq_flStepA (hmul_pq k)]
  have hwB : ∀ k, dB t₀ k * (√(1 - t₀) * flStepB r p k) = wB k := fun k ↦ by
    have hne : √(1 - t₀) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr ht₀.2)).ne'
    dsimp only [dB, wB]
    calc (-1 / (2 * √(1 - t₀)) * flStepB r p k) * (√(1 - t₀) * flStepB r p k)
        = (√(1 - t₀) / √(1 - t₀)) * (-(flStepB r p k ^ 2) / 2) := by ring
      _ = -(p k.castSucc - p k.succ) / 2 := by
          rw [div_self hne, one_mul, sq_flStepB (hp_mono k)]
  have hwC : ∀ k, dC t₀ k * (√(1 - t₀) * flStepC r q k) = wC k := fun k ↦ by
    have hne : √(1 - t₀) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr ht₀.2)).ne'
    dsimp only [dC, wC]
    calc (-1 / (2 * √(1 - t₀)) * flStepC r q k) * (√(1 - t₀) * flStepC r q k)
        = (√(1 - t₀) / √(1 - t₀)) * (-(flStepC r q k ^ 2) / 2) := by ring
      _ = -(q k.castSucc - q k.succ) / 2 := by
          rw [div_self hne, one_mul, sq_flStepC (hq_mono k)]
  have hm_deriv := hasDerivAt_flPsi_master x y r p q m β s t₀ hm0 hm_last hm hη rfl rfl rfl
    hdG hdA hdB hdC hBnd hwG hwA hwB hwC
  refine hm_deriv.congr_deriv ?_
  have hsumA : ∑ k : Fin (r + 1), wA k = p 0 * q 0 / 2 := by
    simp only [wA, ← Finset.sum_div, sum_sub_telescope (fun i ↦ p i * q i),
      hp_last, hq_last, mul_zero, sub_zero]
  have hsumB : ∑ k : Fin (r + 1), wB k = -p 0 / 2 := by
    simp only [wB, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div,
      sum_sub_telescope p, hp_last, sub_zero]
  have hsumC : ∑ k : Fin (r + 1), wC k = -q 0 / 2 := by
    simp only [wC, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div,
      sum_sub_telescope q, hq_last, sub_zero]
  have h01_coeff : ((1 / 2 : ℝ) + ∑ k : Fin (r + 1), (wA k + wB k + wC k)) =
      (1 / 2 : ℝ) * ((1 - p 0) * (1 - q 0)) := by
    simp_rw [Finset.sum_add_distrib, hsumA, hsumB, hsumC]; ring
  have hK02 : flK02 x y (∑ k : Fin (r + 1), (wA k + wC k)) (1 / 2 + ∑ k : Fin (r + 1), wB k) =
      fun i₁ i₂ p₂ ↦ (1 / 2 : ℝ) * (-(1 - p 0) * (vecNorm (x i₁) ^ 2 *
        (q 0 * vecNorm (y i₂) * vecNorm (y p₂) - vecDot (y p₂) (y i₂)))) := by
    rw [Finset.sum_add_distrib, hsumA, hsumC, hsumB]
    ext i₁ i₂ p₂; simp only [flK02_def]; ring
  have h02_term : (s - 1) * flGamma02Expect x y r p q m β s t₀
      (flK02 x y (∑ k : Fin (r + 1), (wA k + wC k)) (1 / 2 + ∑ k : Fin (r + 1), wB k)) =
      (1 / 2 : ℝ) * flPhi02 x y r p q m β s t₀ := by
    rw [hK02, flGamma02Expect_smul, flGamma02Expect_smul, flPhi02_def]
    ring
  have htail_eq (lvl : Fin (r + 1)) :
      flK2 x y (1 / 2)
          (∑ k : Fin (r + 1), if lvl ≤ k then wA k else 0)
          (∑ k : Fin (r + 1), if lvl ≤ k then wB k else 0)
          (∑ k : Fin (r + 1), if lvl ≤ k then wC k else 0) =
        fun q₁ q₂ ↦ (1 / 2 : ℝ) *
          ((p lvl.castSucc * vecNorm (x q₁.1) * vecNorm (x q₂.1) - vecDot (x q₂.1) (x q₁.1)) *
            (q lvl.castSucc * vecNorm (y q₁.2) * vecNorm (y q₂.2) -
              vecDot (y q₂.2) (y q₁.2))) := by
    have hA : (∑ k : Fin (r + 1), if lvl ≤ k then wA k else 0) =
        p lvl.castSucc * q lvl.castSucc / 2 := by
      have hite : ∀ k : Fin (r + 1), (if lvl ≤ k then wA k else 0) =
          (if lvl ≤ k then p k.castSucc * q k.castSucc - p k.succ * q k.succ else 0) / 2 := by
        intro k; dsimp only [wA]; split_ifs <;> ring
      simp_rw [hite, ← Finset.sum_div,
        sum_if_le_sub (fun i ↦ p i * q i) (by simp [hp_last, hq_last]) lvl]
    have hB : (∑ k : Fin (r + 1), if lvl ≤ k then wB k else 0) = -p lvl.castSucc / 2 := by
      have hite : ∀ k : Fin (r + 1), (if lvl ≤ k then wB k else 0) =
          -((if lvl ≤ k then p k.castSucc - p k.succ else 0) / 2) := by
        intro k; dsimp only [wB]; split_ifs <;> ring
      simp_rw [hite, Finset.sum_neg_distrib, ← Finset.sum_div, sum_if_le_sub p hp_last lvl]
      ring
    have hC : (∑ k : Fin (r + 1), if lvl ≤ k then wC k else 0) = -q lvl.castSucc / 2 := by
      have hite : ∀ k : Fin (r + 1), (if lvl ≤ k then wC k else 0) =
          -((if lvl ≤ k then q k.castSucc - q k.succ else 0) / 2) := by
        intro k; dsimp only [wC]; split_ifs <;> ring
      simp_rw [hite, Finset.sum_neg_distrib, ← Finset.sum_div, sum_if_le_sub q hq_last lvl]
      ring
    rw [hA, hB, hC]
    ext q₁ q₂; simp only [flK2_def]; ring
  have hlvl_term (lvl : Fin (r + 1)) :
      -s * ((m lvl.castSucc - m lvl.succ) * flGammaLevelExpect x y r p q m β s t₀ lvl
        (flK2 x y (1 / 2)
          (∑ k : Fin (r + 1), if lvl ≤ k then wA k else 0)
          (∑ k : Fin (r + 1), if lvl ≤ k then wB k else 0)
          (∑ k : Fin (r + 1), if lvl ≤ k then wC k else 0))) =
        (1 / 2 : ℝ) * flPhiLevel x y r p q m β s t₀ lvl := by
    rw [htail_eq lvl, flGammaLevelExpect_smul, flPhiLevel_def]; ring
  rw [h01_coeff, h02_term]
  have hsum_lvl : (-s * ∑ lvl : Fin (r + 1), (m lvl.castSucc - m lvl.succ) *
      flGammaLevelExpect x y r p q m β s t₀ lvl
        (flK2 x y (1 / 2)
          (∑ k : Fin (r + 1), if lvl ≤ k then wA k else 0)
          (∑ k : Fin (r + 1), if lvl ≤ k then wB k else 0)
          (∑ k : Fin (r + 1), if lvl ≤ k then wC k else 0))) =
      (1 / 2 : ℝ) * ∑ lvl : Fin (r + 1), flPhiLevel x y r p q m β s t₀ lvl := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun lvl _ ↦ hlvl_term lvl
  rw [show (1 / 2 * ((1 - p 0) * (1 - q 0)) * flGamma01Expect x y r p q m β s t₀
      (fun q_idx ↦ vecNorm (x q_idx.1) ^ 2 * vecNorm (y q_idx.2) ^ 2) +
      1 / 2 * flPhi02 x y r p q m β s t₀ -
      s * ∑ lvl : Fin (r + 1), (m lvl.castSucc - m lvl.succ) *
        flGammaLevelExpect x y r p q m β s t₀ lvl
          (flK2 x y (1 / 2)
            (∑ k : Fin (r + 1), if lvl ≤ k then wA k else 0)
            (∑ k : Fin (r + 1), if lvl ≤ k then wB k else 0)
            (∑ k : Fin (r + 1), if lvl ≤ k then wC k else 0))) =
      1 / 2 * flPhi01 x y r p q m β s t₀ + 1 / 2 * flPhi02 x y r p q m β s t₀ +
      (-s * ∑ lvl : Fin (r + 1), (m lvl.castSucc - m lvl.succ) *
        flGammaLevelExpect x y r p q m β s t₀ lvl
          (flK2 x y (1 / 2)
            (∑ k : Fin (r + 1), if lvl ≤ k then wA k else 0)
            (∑ k : Fin (r + 1), if lvl ≤ k then wB k else 0)
            (∑ k : Fin (r + 1), if lvl ≤ k then wC k else 0))) by
    rw [flPhi01_def]; ring, hsum_lvl]
  rw [show 1 / 2 * flPhi01 x y r p q m β s t₀ + 1 / 2 * flPhi02 x y r p q m β s t₀ +
      1 / 2 * ∑ lvl : Fin (r + 1), flPhiLevel x y r p q m β s t₀ lvl =
      (1 / 2 : ℝ) * ((∑ k₁ : Fin (r + 1), flPhiLevel x y r p q m β s t₀ k₁) +
        flPhi01 x y r p q m β s t₀ + flPhi02 x y r p q m β s t₀) by ring,
    ← mul_assoc (s * β ^ 2) (1 / 2), ← mul_assoc, flPsi_prefactor_t]

/-- Top-level specialization of Theorem 2 (`hasDerivAt_flPsi_t`):
when $\mathbf{p}_0 = \mathbf{q}_0 = 1$, both boundary terms $\phi_{01}^{(r)}$ and $\phi_{02}^{(r)}$
vanish identically. -/
theorem hasDerivAt_flPsi_t_unitTop {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s : ℝ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hm0 : m 0 = 1) (hm_last : m (Fin.last (r + 1)) = 0)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc)
    (hp0 : p 0 = 1) (hq0 : q 0 = 1)
    (hp_last : p (Fin.last (r + 1)) = 0) (hq_last : q (Fin.last (r + 1)) = 0)
    (hp_mono : ∀ k : Fin (r + 1), p k.succ ≤ p k.castSucc)
    (hq_mono : ∀ k : Fin (r + 1), q k.succ ≤ q k.castSucc) :
    HasDerivAt (fun t ↦ flPsi x y r p q m β s t)
      ((Real.sign s * β / (2 * √(n : ℝ))) *
        ∑ k₁ : Fin (r + 1), flPhiLevel x y r p q m β s t₀ k₁) t₀ := by
  have h := hasDerivAt_flPsi_t x y r p q m β s ht₀ hm0 hm_last hm hp_last hq_last hp_mono hq_mono
  simpa [flPhi01_def, flPhi02_def, hp0, hq0] using h

/-- Unconditional vanishing of the $t$-derivative of `flPsi` when `β = 0 ∨ s = 0`. -/
theorem hasDerivAt_flPsi_t_at_zero {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t₀ : ℝ)
    (h : β = 0 ∨ s = 0) :
    HasDerivAt (fun t ↦ flPsi x y r p q m β s t) 0 t₀ := by
  have heq : (fun t ↦ flPsi x y r p q m β s t) = fun _ ↦ (0 : ℝ) :=
    funext fun t ↦ flPsi_eq_zero_of_beta_or_s_zero x y r p q m β s t h
  rw [heq]
  exact hasDerivAt_const _ 0

/-! ### 4. Compiling Genuine-Carrier Errata Counterexamples -/

/-- Genuine variable-norm counterexample (`l = 2`, `n = 1`, `mDim = 1`) demonstrating that the
printed $D_0^{(i_1, i_2)}$ expression in eq., lines 1642–1643, which prints
$\|\mathbf{x}^{(i_2)}\|_2$ instead of $\|\mathbf{x}^{(i_1)}\|_2$ in the second term, differs from
the true base energy `flBaseEnergy` whose variance matches eq.. -/
theorem thm1_printed_D0_counterexample :
    let x : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 0, fun _ ↦ 1]
    let y : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 1, fun _ ↦ 1]
    let p : Fin 2 → ℝ := ![1, 0]
    let q : Fin 2 → ℝ := ![1, 0]
    let G : Matrix (Fin 1) (Fin 1) ℝ := 0
    let u4 : Fin 1 → ℝ := ![0]
    let u2 : Fin 1 → Fin 1 → ℝ := ![fun _ ↦ 1]
    let h : Fin 1 → Fin 1 → ℝ := ![fun _ ↦ 0]
    let printedD0 :=
      √0 * bilinearHamiltonian G (x 0) (y 1) +
        √(1 - 0) * vecNorm (x 1) *
          vecDot (y 1) (fun i ↦ ∑ k : Fin 1, flStepB 0 p k * u2 k i) +
        √0 * vecNorm (x 0) * vecNorm (y 1) * (∑ k : Fin 1, flStepA 0 p q k * u4 k) +
        √(1 - 0) * vecNorm (y 1) *
          vecDot (fun j ↦ ∑ k : Fin 1, flStepC 0 q k * h k j) (x 0)
    flBaseEnergy x y 0 p q 0 G u4 u2 h (0, 1) ≠ printedD0 := by
  dsimp only
  rw [flBaseEnergy_def]
  have hnorm0 : vecNorm (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := by simp [vecNorm_def, vecNormSq_def]
  have hnorm1 : vecNorm (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by simp [vecNorm_def, vecNormSq_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.sqrt_zero, zero_mul, sub_zero, Real.sqrt_one, one_mul, Fin.sum_univ_one,
    Fin.isValue, flStepB_def, flStepC_def, vecDot_def, hnorm0, hnorm1]
  norm_num

/-- Genuine positive binary perceptron specialization counterexample (`mDim = n = 1`, `l = 2`,
`r = 0`, `m = ![1, 0]`, `p = ![0, 0]`, `q = ![0, 0]`, `β = 1`, `s = 2`, `t₀ = 1/2`) demonstrating
that the printed $\phi_{02}^{(r)}$ formula `flPhi02Paper` in eq., line 1693,
has the wrong sign and Gibbs weight for Theorem 2: here `flPhi02 = 1`
whereas `flPhi02Paper ≤ 0`, so substituting `flPhi02Paper` into eq. yields a
strictly smaller value than the actual derivative `deriv (fun t ↦ flPsi ...) (1/2)`. -/
theorem thm2_printed_phi02_counterexample :
    let x := skConfigFamily 1
    let y := posConstFamily 1
    let m : Fin 2 → ℝ := ![1, 0]
    let p : Fin 2 → ℝ := ![0, 0]
    let q : Fin 2 → ℝ := ![0, 0]
    IsPositiveBinaryPerceptronSpecialization x y ∧
      flPhi02 x y 0 p q m 1 2 (1 / 2) = 1 ∧
      flPhi02Paper x y 0 p q m 1 2 (1 / 2) ≤ 0 ∧
      (Real.sign (2 : ℝ) * 1 / (2 * √((1 : ℕ) : ℝ))) *
          ((∑ k₁ : Fin 1, flPhiLevel x y 0 p q m 1 2 (1 / 2) k₁) +
            flPhi01 x y 0 p q m 1 2 (1 / 2) + flPhi02Paper x y 0 p q m 1 2 (1 / 2)) <
        deriv (fun t ↦ flPsi x y 0 p q m 1 2 t) (1 / 2) := by
  dsimp only
  set x := skConfigFamily 1
  set y := posConstFamily 1
  set m : Fin 2 → ℝ := ![1, 0]
  set p : Fin 2 → ℝ := ![0, 0]
  set q : Fin 2 → ℝ := ![0, 0]
  have hspec : IsPositiveBinaryPerceptronSpecialization x y :=
    isPositiveBinaryPerceptronSpecialization_sk_posConst Nat.one_pos
  have hx_norm : ∀ i : Fin 2, vecNorm (x i) = 1 := fun i ↦
    isUnitNormVec_iff.mp (hspec.1.isUnitNormFamily Nat.one_pos i)
  have hy_norm : ∀ i : Fin 2, vecNorm (y i) = 1 := fun i ↦
    isUnitNormVec_iff.mp (hspec.2.isUnitNormFamily i)
  have hy_dot : ∀ i p₂ : Fin 2, vecDot (y p₂) (y i) = 1 := fun i p₂ ↦ by
    simp [y, posConstFamily_apply, vecDot_def]
  have hphi02 : flPhi02 x y 0 p q m 1 2 (1 / 2) = 1 := by
    rw [flPhi02_def, flGamma02Expect_def]
    simp only [Matrix.cons_val_zero, p, q, hx_norm, hy_norm, hy_dot, one_pow,
      zero_sub, mul_one, sub_zero, liftedExpectSameRow_zero]
    simp_rw [← Finset.sum_mul, sum_gamma0SameRow_eq_one, one_mul, integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    norm_num
  have hphi02_paper : flPhi02Paper x y 0 p q m 1 2 (1 / 2) ≤ 0 := by
    rw [flPhi02Paper_def, flGamma02PaperExpect_def]
    simp only [Matrix.cons_val_zero, p, q, hx_norm, hy_norm, hy_dot, one_pow,
      zero_sub, mul_neg, mul_one, sub_zero, liftedExpectSameRowPaper_zero]
    refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) (integral_nonpos fun z ↦ ?_)
    refine Finset.sum_nonpos fun i₁ _ ↦ Finset.sum_nonpos fun i₂ _ ↦ Finset.sum_nonpos fun p₂ _ ↦ ?_
    have hnn := gamma0PairPaper_nonneg 1 2
      (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight 1 1 0 p q (1 / 2)) z q_idx)
      i₁ i₂ p₂
    linarith
  have hd := hasDerivAt_flPsi_t x y 0 p q m 1 2 (t₀ := (1 / 2 : ℝ))
    ⟨by norm_num, by norm_num⟩ rfl rfl (fun i ↦ Fin.elim0 i) rfl rfl
    (fun k ↦ by fin_cases k; simp [p]) (fun k ↦ by fin_cases k; simp [q])
  have hderiv : deriv (fun t ↦ flPsi x y 0 p q m 1 2 t) (1 / 2) =
      (Real.sign (2 : ℝ) * 1 / (2 * √((1 : ℕ) : ℝ))) *
        ((∑ k₁ : Fin 1, flPhiLevel x y 0 p q m 1 2 (1 / 2) k₁) +
          flPhi01 x y 0 p q m 1 2 (1 / 2) + flPhi02 x y 0 p q m 1 2 (1 / 2)) := hd.deriv
  refine ⟨hspec, hphi02, hphi02_paper, ?_⟩
  rw [hderiv]
  have hpos_pre : 0 < Real.sign (2 : ℝ) * 1 / (2 * √((1 : ℕ) : ℝ)) := by
    rw [Real.sign_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  exact mul_lt_mul_of_pos_left (by linarith) hpos_pre

end Papers.arxiv_2311_18106
