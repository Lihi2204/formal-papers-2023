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

public import Papers.arxiv_2311_18106.FullyLiftedMVarChain

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Stationarized Fully Lifted RDT: $\psi_1$ and Stationarity System (Section 3)

Formalizes Nested Gibbs Cauchy–Schwarz and single-channel overlap variance bounds, the
stationarized interpolating functional $\psi_1$, joint trajectory continuity on
`[0, 1]`, and the exact partial derivatives $\frac{\partial \psi_1}{\partial \mathbf{p}_{k_1}}$,
$\frac{\partial \psi_1}{\partial \mathbf{q}_{k_1}}$, $\frac{\partial \psi_1}{\partial
\mathbf{m}_{k_1}}$ in stationarity system from Section 3
of Mihailo Stojnic, *Generic proving of replica symmetry breaking*, `arXiv:2311.18106v1`, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_18106.abs_flGammaLevelExpect_mul_le_sqrt`,
  `Papers.arxiv_2311_18106.flOverlapVarX`, `Papers.arxiv_2311_18106.flOverlapVarY`,
  `Papers.arxiv_2311_18106.abs_flPhiLevel_le_sqrt_flOverlapVar`:
  Nested Gibbs Cauchy–Schwarz inequality and single-channel overlap variance bound on
  $\phi_k^{(r)}$.
- `Papers.arxiv_2311_18106.flPsi1`, `Papers.arxiv_2311_18106.flPsi1_eq_of_constNorm`,
  `Papers.arxiv_2311_18106.flPsi1_eq_of_unitNorm`,
  `Papers.arxiv_2311_18106.continuousOn_flPsi_traj`,
  `Papers.arxiv_2311_18106.continuousOn_flPsi1_traj_of_constNorm`:
  stationarized functional $\psi_1$ and continuity along `[0, 1]` trajectories.
- `Papers.arxiv_2311_18106.flPsi1DerivP`, `Papers.arxiv_2311_18106.flPsi1DerivQ`,
  `Papers.arxiv_2311_18106.flPsi1DerivM`, `Papers.arxiv_2311_18106.hasDerivAt_flPsi1_p`,
  `Papers.arxiv_2311_18106.hasDerivAt_flPsi1_q`, `Papers.arxiv_2311_18106.hasDerivAt_flPsi1_m`:
  exact partial derivatives in stationarity system.

## Source correspondence

In `genprovrsb.tex` (`arXiv:2311.18106v1`), Section 3:
- Eq.: `flPsi1`, `flPsi1_eq_of_constNorm`, `flPsi1_eq_of_unitNorm`.
- Eq.: `flPsi1DerivP`, `flPsi1DerivQ`, `flPsi1DerivM`, `hasDerivAt_flPsi1_p`,
  `hasDerivAt_flPsi1_q`, `hasDerivAt_flPsi1_m`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2311_18106

/-! ### 1. Nested Gibbs Positivity, Normalization, Cauchy–Schwarz, and Overlap Variances -/

private lemma liftedReweight_nonneg {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin (r + 1) → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    {G : (Fin l × Fin l → ℝ) → ℝ} (hG : ∀ D', 0 ≤ G D') :
    0 ≤ liftedReweight N l β s V r m σ D G := by
  rw [liftedReweight_def]
  exact div_nonneg
    (integral_nonneg fun z ↦ mul_nonneg (Real.exp_pos _).le (hG _))
    (integral_exp_liftedCascade_pos β s V hm σ D).le

private lemma liftedReweight_const_s {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin (r + 1) → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ) (a : ℝ) :
    liftedReweight N l β s V r m σ D (fun _ ↦ a) = a := by
  rw [liftedReweight_def, integral_mul_const,
    mul_div_cancel_left₀ _ (integral_exp_liftedCascade_pos β s V hm σ D).ne']

private lemma liftedReweight_add_s {N l r : ℕ} [NeZero l] (β s : ℝ)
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

private lemma liftedExpect2_const {N l r c : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ) (a : ℝ) :
    liftedExpect2 N l β s V r c m σ D (fun _ _ ↦ a) = a := by
  induction r generalizing c D with
  | zero =>
    cases c with
    | zero =>
      rw [liftedExpect2_zero, liftedExpectPair_def]
      simp_rw [liftedExpect_const β s V hm]
    | succ _ =>
      rw [liftedExpect2_zero_succ, ← Finset.sum_mul, sum_gamma0_eq_one, one_mul]
  | succ r ih =>
    cases c with
    | zero =>
      rw [liftedExpect2_zero, liftedExpectPair_def]
      simp_rw [liftedExpect_const β s V hm]
    | succ c =>
      simp_rw [liftedExpect2_succ_succ, ih (fun i ↦ hm i.succ),
        liftedReweight_const_s β s V hm]

private lemma liftedExpect2_nonneg {N l r c : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    {Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ} (hΦ₂ : ∀ q₁ q₂, 0 ≤ Φ₂ q₁ q₂) :
    0 ≤ liftedExpect2 N l β s V r c m σ D Φ₂ := by
  induction r generalizing c D with
  | zero =>
    cases c with
    | zero =>
      rw [liftedExpect2_zero, liftedExpectPair_def]
      exact liftedExpect_nonneg β s V hm σ D fun q₁ ↦
        liftedExpect_nonneg β s V hm σ D fun q₂ ↦ hΦ₂ q₁ q₂
    | succ _ =>
      rw [liftedExpect2_zero_succ]
      exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (gamma0_nonneg β s D q.1 q.2) (hΦ₂ q q)
  | succ r ih =>
    cases c with
    | zero =>
      rw [liftedExpect2_zero, liftedExpectPair_def]
      exact liftedExpect_nonneg β s V hm σ D fun q₁ ↦
        liftedExpect_nonneg β s V hm σ D fun q₂ ↦ hΦ₂ q₁ q₂
    | succ c =>
      rw [liftedExpect2_succ_succ]
      exact liftedReweight_nonneg β s V hm σ D fun D' ↦
        ih (fun i ↦ hm i.succ) (fun i ↦ σ i.succ) D'

private lemma liftedExpect2_add_s {N l r c : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    (Φ₂ Ψ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    liftedExpect2 N l β s V r c m σ D (fun q₁ q₂ ↦ Φ₂ q₁ q₂ + Ψ₂ q₁ q₂) =
      liftedExpect2 N l β s V r c m σ D Φ₂ + liftedExpect2 N l β s V r c m σ D Ψ₂ := by
  induction r generalizing c D with
  | zero =>
    cases c with
    | zero => simp_rw [liftedExpect2_zero, liftedExpectPair_def, liftedExpect_add β s V hm]
    | succ _ => simp_rw [liftedExpect2_zero_succ, mul_add, Finset.sum_add_distrib]
  | succ r ih =>
    cases c with
    | zero => simp_rw [liftedExpect2_zero, liftedExpectPair_def, liftedExpect_add β s V hm]
    | succ c =>
      simp_rw [liftedExpect2_succ_succ, ih (fun i ↦ hm i.succ)]
      exact liftedReweight_add_s β s V hm σ D
        ((continuous_liftedExpect2 β s V (fun i ↦ hm i.succ) Φ₂).comp
          (continuous_const.prodMk continuous_id))
        (fun _ ↦ abs_liftedExpect2_le β s V (fun i ↦ hm i.succ) _ _ Φ₂)
        ((continuous_liftedExpect2 β s V (fun i ↦ hm i.succ) Ψ₂).comp
          (continuous_const.prodMk continuous_id))
        (fun _ ↦ abs_liftedExpect2_le β s V (fun i ↦ hm i.succ) _ _ Ψ₂)

/-- Normalization of `flGamma01Expect` on constant observables. -/
theorem flGamma01Expect_const {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) (a : ℝ) :
    flGamma01Expect x y r p q m β s t (fun _ ↦ a) = a := by
  rw [flGamma01Expect_def]
  simp_rw [liftedExpect_const β s (flBasisTable x y) (flCascadeM_pos hm)]
  rw [integral_const, probReal_univ, one_smul]

/-- Positivity of `flGamma01Expect` on pointwise nonnegative observables. -/
theorem flGamma01Expect_nonneg {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc)
    {Φ : Fin l × Fin l → ℝ} (hΦ : ∀ q_idx, 0 ≤ Φ q_idx) :
    0 ≤ flGamma01Expect x y r p q m β s t Φ := by
  rw [flGamma01Expect_def]
  exact integral_nonneg fun _ ↦
    liftedExpect_nonneg β s (flBasisTable x y) (flCascadeM_pos hm) _ _ hΦ

/-- Normalization of `flGammaLevelExpect` on constant two-replica observables. -/
theorem flGammaLevelExpect_const {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 1)) (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) (a : ℝ) :
    flGammaLevelExpect x y r p q m β s t lvl (fun _ _ ↦ a) = a := by
  rw [flGammaLevelExpect_def]
  simp_rw [liftedExpect2_const β s (flBasisTable x y) (flCascadeM_pos hm)]
  rw [integral_const, probReal_univ, one_smul]

/-- Positivity of `flGammaLevelExpect` on pointwise nonnegative two-replica observables. -/
theorem flGammaLevelExpect_nonneg {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 1)) (hm : ∀ i : Fin r, 0 < m i.succ.castSucc)
    {Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ} (hΦ₂ : ∀ q₁ q₂, 0 ≤ Φ₂ q₁ q₂) :
    0 ≤ flGammaLevelExpect x y r p q m β s t lvl Φ₂ := by
  rw [flGammaLevelExpect_def]
  exact integral_nonneg fun _ ↦
    liftedExpect2_nonneg β s (flBasisTable x y) (flCascadeM_pos hm) _ _ hΦ₂

lemma flGammaLevelExpect_smul_s {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 1)) (c : ℝ) (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    flGammaLevelExpect x y r p q m β s t lvl (fun q₁ q₂ ↦ c * Φ₂ q₁ q₂) =
      c * flGammaLevelExpect x y r p q m β s t lvl Φ₂ := by
  simp_rw [flGammaLevelExpect_def, liftedExpect2_smul_right, integral_const_mul]

lemma flGammaLevelExpect_add_s {mDim n l : ℕ} [NeZero l] (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 1)) (hm : ∀ i : Fin r, 0 < m i.succ.castSucc)
    (Φ₂ Ψ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    flGammaLevelExpect x y r p q m β s t lvl (fun q₁ q₂ ↦ Φ₂ q₁ q₂ + Ψ₂ q₁ q₂) =
      flGammaLevelExpect x y r p q m β s t lvl Φ₂ +
        flGammaLevelExpect x y r p q m β s t lvl Ψ₂ := by
  have hmc := flCascadeM_pos hm
  have hint (Ξ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
      Integrable (fun z : Fin (flGaussDim mDim n) → ℝ ↦
        liftedExpect2 (flGaussDim mDim n) l β s (flBasisTable x y) r (r - lvl.val)
          (flCascadeM r m) (flInnerSigma mDim n r p q t)
          (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx) Ξ)
        (gaussVecCascade (flGaussDim mDim n)) := by
    refine ((integrable_prodExpAbs 0).const_mul ‖Ξ‖).mono'
      (by
        simpa [zero_add] using (continuous_z_shift (flBasisTable x y)
          (flOuterWeight mDim n r p q t) 0 ((continuous_liftedExpect2 (c := r - lvl.val) β s
            (flBasisTable x y) hmc Ξ).comp
            (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (ae_of_all _ fun _ ↦ ?_)
    rw [Real.norm_eq_abs, prodExpAbs_eq_exp, zero_mul, Real.exp_zero, mul_one]
    exact abs_liftedExpect2_le β s (flBasisTable x y) hmc _ _ Ξ
  simp_rw [flGammaLevelExpect_def, liftedExpect2_add_s β s (flBasisTable x y) hmc]
  exact integral_add (hint Φ₂) (hint Ψ₂)

/-- Nested Gibbs Cauchy–Schwarz inequality for `flGammaLevelExpect`. -/
theorem abs_flGammaLevelExpect_mul_le_sqrt {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 1)) (hm : ∀ i : Fin r, 0 < m i.succ.castSucc)
    (F G : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    |flGammaLevelExpect x y r p q m β s t lvl (fun q₁ q₂ ↦ F q₁ q₂ * G q₁ q₂)| ≤
      √(flGammaLevelExpect x y r p q m β s t lvl (fun q₁ q₂ ↦ F q₁ q₂ ^ 2)) *
        √(flGammaLevelExpect x y r p q m β s t lvl (fun q₁ q₂ ↦ G q₁ q₂ ^ 2)) := by
  set A := flGammaLevelExpect x y r p q m β s t lvl (fun q₁ q₂ ↦ F q₁ q₂ ^ 2)
  set B := flGammaLevelExpect x y r p q m β s t lvl (fun q₁ q₂ ↦ G q₁ q₂ ^ 2)
  set C := flGammaLevelExpect x y r p q m β s t lvl (fun q₁ q₂ ↦ F q₁ q₂ * G q₁ q₂)
  have hA0 : 0 ≤ A := flGammaLevelExpect_nonneg x y r p q m β s t lvl hm fun _ _ ↦ sq_nonneg _
  have hB0 : 0 ≤ B := flGammaLevelExpect_nonneg x y r p q m β s t lvl hm fun _ _ ↦ sq_nonneg _
  have hquad (u : ℝ) : 0 ≤ A + 2 * u * C + u ^ 2 * B := by
    have hnn : 0 ≤ flGammaLevelExpect x y r p q m β s t lvl
        (fun q₁ q₂ ↦ (F q₁ q₂ + u * G q₁ q₂) ^ 2) :=
      flGammaLevelExpect_nonneg x y r p q m β s t lvl hm fun _ _ ↦ sq_nonneg _
    have hexp : (fun q₁ q₂ ↦ (F q₁ q₂ + u * G q₁ q₂) ^ 2) =
        fun q₁ q₂ ↦ (F q₁ q₂ ^ 2 + (2 * u) * (F q₁ q₂ * G q₁ q₂)) + u ^ 2 * G q₁ q₂ ^ 2 := by
      ext q₁ q₂; ring
    rw [hexp, flGammaLevelExpect_add_s x y r p q m β s t lvl hm,
      flGammaLevelExpect_add_s x y r p q m β s t lvl hm,
      flGammaLevelExpect_smul_s, flGammaLevelExpect_smul_s] at hnn
    exact hnn
  by_cases hBz : B = 0
  · have hCz : C = 0 := by
      by_contra hCne
      have h := hquad (-(A + 1) / (2 * C))
      rw [hBz, mul_zero, add_zero] at h
      have hmul : 2 * (-(A + 1) / (2 * C)) * C = -(A + 1) := by field_simp [hCne]
      linarith
    rw [hCz, hBz, abs_zero, Real.sqrt_zero, mul_zero]
  · have hB_pos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBz)
    have h := hquad (-C / B)
    have hC2 : C ^ 2 ≤ A * B := by
      have hrew : A + 2 * (-C / B) * C + (-C / B) ^ 2 * B = A - C ^ 2 / B := by
        field_simp [hBz]; ring
      rw [hrew, sub_nonneg, div_le_iff₀ hB_pos] at h
      exact h
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hA0]
    exact Real.sqrt_le_sqrt hC2

/-- Single-channel $x$-overlap mean-square fluctuation around $\mathbf{p}_{\mathrm{lvl}}$ under
$\gamma_{\mathrm{lvl}+1}^{(r)}$. -/
noncomputable def flOverlapVarX {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 1)) : ℝ :=
  flGammaLevelExpect x y r p q m β s t lvl
    (fun q₁ q₂ ↦
      (p lvl.castSucc * vecNorm (x q₁.1) * vecNorm (x q₂.1) - vecDot (x q₂.1) (x q₁.1)) ^ 2)

lemma flOverlapVarX_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 1)) :
    flOverlapVarX x y r p q m β s t lvl =
      flGammaLevelExpect x y r p q m β s t lvl
        (fun q₁ q₂ ↦
          (p lvl.castSucc * vecNorm (x q₁.1) * vecNorm (x q₂.1) -
            vecDot (x q₂.1) (x q₁.1)) ^ 2) := by rfl

/-- Single-channel $y$-overlap mean-square fluctuation around $\mathbf{q}_{\mathrm{lvl}}$ under
$\gamma_{\mathrm{lvl}+1}^{(r)}$. -/
noncomputable def flOverlapVarY {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 1)) : ℝ :=
  flGammaLevelExpect x y r p q m β s t lvl
    (fun q₁ q₂ ↦
      (q lvl.castSucc * vecNorm (y q₁.2) * vecNorm (y q₂.2) - vecDot (y q₂.2) (y q₁.2)) ^ 2)

lemma flOverlapVarY_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 1)) :
    flOverlapVarY x y r p q m β s t lvl =
      flGammaLevelExpect x y r p q m β s t lvl
        (fun q₁ q₂ ↦
          (q lvl.castSucc * vecNorm (y q₁.2) * vecNorm (y q₂.2) -
            vecDot (y q₂.2) (y q₁.2)) ^ 2) := by rfl

/-- Nonnegativity of `flOverlapVarX`. -/
theorem flOverlapVarX_nonneg {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 1)) (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) :
    0 ≤ flOverlapVarX x y r p q m β s t lvl :=
  flGammaLevelExpect_nonneg x y r p q m β s t lvl hm fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `flOverlapVarY`. -/
theorem flOverlapVarY_nonneg {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 1)) (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) :
    0 ≤ flOverlapVarY x y r p q m β s t lvl :=
  flGammaLevelExpect_nonneg x y r p q m β s t lvl hm fun _ _ ↦ sq_nonneg _

/-- Cauchy–Schwarz bound on $|\phi_{\mathrm{lvl}+1}^{(r)}|$ (`flPhiLevel`) in terms of the
single-channel overlap variances `flOverlapVarX` and `flOverlapVarY`. -/
theorem abs_flPhiLevel_le_sqrt_flOverlapVar {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 1)) (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) :
    |flPhiLevel x y r p q m β s t lvl| ≤
      |s| * |m lvl.castSucc - m lvl.succ| *
        √(flOverlapVarX x y r p q m β s t lvl) *
        √(flOverlapVarY x y r p q m β s t lvl) := by
  rw [flPhiLevel_def, abs_mul, abs_mul, abs_neg, mul_assoc (|s| * _)]
  exact mul_le_mul_of_nonneg_left
    (abs_flGammaLevelExpect_mul_le_sqrt x y r p q m β s t lvl hm _ _)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Uniform bound on the top-level term $|\phi_1^{(r)}|$ (`lvl = 0`) for constant-norm families
when $\mathbf{p}_0 = \mathbf{q}_0 = 1$ and $\mathbf{m}_0 = 1$:
$|\phi_1^{(r)}| \le 4 |s| c_X^2 c_Y^2 |1 - \mathbf{m}_1|$. -/
theorem abs_flPhiLevel_zero_le_of_constNorm {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    {cX cY : ℝ} (hx : ∀ i, vecNorm (x i) = cX) (hy : ∀ i, vecNorm (y i) = cY)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hp0 : p 0 = 1) (hq0 : q 0 = 1) (hm0 : m 0 = 1)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) :
    |flPhiLevel x y r p q m β s t 0| ≤
      4 * |s| * cX ^ 2 * cY ^ 2 * |1 - m (0 : Fin (r + 1)).succ| := by
  have hcX0 : 0 ≤ cX := hx ⟨0, NeZero.pos l⟩ ▸ vecNorm_nonneg _
  have hcY0 : 0 ≤ cY := hy ⟨0, NeZero.pos l⟩ ▸ vecNorm_nonneg _
  have hmc := flCascadeM_pos hm
  set K₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ := fun q₁ q₂ ↦
    (p (0 : Fin (r + 1)).castSucc * vecNorm (x q₁.1) * vecNorm (x q₂.1) -
        vecDot (x q₂.1) (x q₁.1)) *
      (q (0 : Fin (r + 1)).castSucc * vecNorm (y q₁.2) * vecNorm (y q₂.2) -
        vecDot (y q₂.2) (y q₁.2))
  have hK₂_norm : ‖K₂‖ ≤ 4 * cX ^ 2 * cY ^ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun q₁ ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun q₂ ↦ ?_
    rw [Real.norm_eq_abs]; dsimp only [K₂]
    have hp0' : p (0 : Fin (r + 1)).castSucc = 1 := hp0
    have hq0' : q (0 : Fin (r + 1)).castSucc = 1 := hq0
    rw [hp0', hq0', one_mul, one_mul, hx, hx, hy, hy, abs_mul]
    have hdx : |cX * cX - vecDot (x q₂.1) (x q₁.1)| ≤ 2 * cX ^ 2 := by
      have hcs := abs_vecDot_le_vecNorm_mul_vecNorm (x q₂.1) (x q₁.1)
      rw [hx, hx] at hcs
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (mul_nonneg hcX0 hcX0)]; nlinarith)
    have hdy : |cY * cY - vecDot (y q₂.2) (y q₁.2)| ≤ 2 * cY ^ 2 := by
      have hcs := abs_vecDot_le_vecNorm_mul_vecNorm (y q₂.2) (y q₁.2)
      rw [hy, hy] at hcs
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (mul_nonneg hcY0 hcY0)]; nlinarith)
    exact (mul_le_mul hdx hdy (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hG_le : |flGammaLevelExpect x y r p q m β s t 0 K₂| ≤ 4 * cX ^ 2 * cY ^ 2 := by
    rw [flGammaLevelExpect_def, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h1 : (∫ z : Fin (flGaussDim mDim n) → ℝ,
        ‖liftedExpect2 (flGaussDim mDim n) l β s (flBasisTable x y) r (r - 0) (flCascadeM r m)
          (flInnerSigma mDim n r p q t)
          (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeight mDim n r p q t) z q_idx) K₂‖
        ∂gaussVecCascade (flGaussDim mDim n)) ≤
        ∫ _z : Fin (flGaussDim mDim n) → ℝ, (4 * cX ^ 2 * cY ^ 2)
          ∂gaussVecCascade (flGaussDim mDim n) := by
      refine integral_mono_ae ?_ (integrable_const _) (ae_of_all _ fun z ↦ ?_)
      · refine ((integrable_prodExpAbs 0).const_mul ‖K₂‖).mono'
          (by
            simpa [zero_add] using ((continuous_z_shift (flBasisTable x y)
              (flOuterWeight mDim n r p q t) 0
              ((continuous_liftedExpect2 (c := r - 0) β s (flBasisTable x y) hmc K₂).comp
                (continuous_const.prodMk continuous_id))).norm.aestronglyMeasurable))
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, prodExpAbs_eq_exp, zero_mul,
              Real.exp_zero, mul_one]
            exact abs_liftedExpect2_le β s (flBasisTable x y) hmc _ _ K₂)
      · dsimp only; rw [Real.norm_eq_abs]
        exact (abs_liftedExpect2_le β s (flBasisTable x y) hmc _ _ K₂).trans hK₂_norm
    exact h1.trans_eq (by rw [integral_const, probReal_univ, one_smul])
  rw [flPhiLevel_def, show m (0 : Fin (r + 1)).castSucc = 1 from hm0, abs_mul, abs_mul, abs_neg]
  exact (mul_le_mul_of_nonneg_left hG_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
    (by ring)

/-! ### 2. Stationarized Interpolating Functional `flPsi1` & Continuity -/

/-- Two-replica norm product $\|\mathbf{x}^{(i_1)}\|_2 \|\mathbf{x}^{(p_1)}\|_2
\|\mathbf{y}^{(i_2)}\|_2 \|\mathbf{y}^{(p_2)}\|_2$ in Eq.. -/
noncomputable def flNormProd {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (q₁ q₂ : Fin l × Fin l) : ℝ :=
  vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecNorm (y q₁.2) * vecNorm (y q₂.2)

lemma flNormProd_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (q₁ q₂ : Fin l × Fin l) :
    flNormProd x y q₁ q₂ =
      vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecNorm (y q₁.2) * vecNorm (y q₂.2) := by rfl

/-- Extended two-replica Gibbs expectation $\mathbb{E}_{G, \mathcal{U}_{r+1}}
\langle \Phi_2 \rangle_{\gamma_{\mathrm{lvl}+1}^{(r)}}$ for `lvl : Fin (r + 2)`, extending
`flGammaLevelExpect` at the diagonal boundary `lvl = Fin.last (r + 1)` via `flGamma01Expect`. -/
noncomputable def flGammaLevelExpectExt {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 2)) (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) : ℝ :=
  if hl : lvl.val ≤ r then
    flGammaLevelExpect x y r p q m β s t ⟨lvl.val, by omega⟩ Φ₂
  else
    flGamma01Expect x y r p q m β s t (fun q_idx ↦ Φ₂ q_idx q_idx)

lemma flGammaLevelExpectExt_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 2)) (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    flGammaLevelExpectExt x y r p q m β s t lvl Φ₂ =
      if hl : lvl.val ≤ r then
        flGammaLevelExpect x y r p q m β s t ⟨lvl.val, by omega⟩ Φ₂
      else
        flGamma01Expect x y r p q m β s t (fun q_idx ↦ Φ₂ q_idx q_idx) := by rfl

@[simp] lemma flGammaLevelExpectExt_castSucc {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 1)) (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    flGammaLevelExpectExt x y r p q m β s t lvl.castSucc Φ₂ =
      flGammaLevelExpect x y r p q m β s t lvl Φ₂ := by
  rw [flGammaLevelExpectExt_def]
  have hl : lvl.castSucc.val ≤ r := Nat.le_of_lt_succ lvl.isLt
  simp only [hl, ↓reduceDIte]
  congr 1

lemma flGammaLevelExpectExt_const {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (lvl : Fin (r + 2)) (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) (a : ℝ) :
    flGammaLevelExpectExt x y r p q m β s t lvl (fun _ _ ↦ a) = a := by
  rw [flGammaLevelExpectExt_def]
  split_ifs with hl
  · exact flGammaLevelExpect_const x y r p q m β s t ⟨lvl.val, by omega⟩ hm a
  · exact flGamma01Expect_const x y r p q m β s t hm a

/-- Stationarized fully lifted interpolating functional $\psi_1(\mathcal{X}, \mathcal{Y},
\mathbf{p}, \mathbf{q}, \mathbf{m}, \beta, s, t)$ (`\label{eq:saip1}`, lines 1706–1712). -/
noncomputable def flPsi1 {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) : ℝ :=
  -(Real.sign s * s * β / (2 * √(n : ℝ))) *
      (∑ k : Fin (r + 1),
        (p k.castSucc * q k.castSucc *
            flGammaLevelExpectExt x y r p q m β s t k.castSucc (flNormProd x y) -
          p k.succ * q k.succ *
            flGammaLevelExpectExt x y r p q m β s t k.succ (flNormProd x y)) *
          m k.succ) +
    flPsi x y r p q m β s t

lemma flPsi1_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) :
    flPsi1 x y r p q m β s t =
      -(Real.sign s * s * β / (2 * √(n : ℝ))) *
          (∑ k : Fin (r + 1),
            (p k.castSucc * q k.castSucc *
                flGammaLevelExpectExt x y r p q m β s t k.castSucc (flNormProd x y) -
              p k.succ * q k.succ *
                flGammaLevelExpectExt x y r p q m β s t k.succ (flNormProd x y)) *
              m k.succ) +
        flPsi x y r p q m β s t := by rfl

/-- On constant-norm families (`∀ i, vecNorm (x i) = cX`, `∀ i, vecNorm (y i) = cY`), the Gibbs
norm expectations in `flPsi1` evaluate identically to `cX ^ 2 * cY ^ 2`. -/
theorem flPsi1_eq_of_constNorm {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    {cX cY : ℝ} (hx : ∀ i, vecNorm (x i) = cX) (hy : ∀ i, vecNorm (y i) = cY)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) :
    flPsi1 x y r p q m β s t =
      -(Real.sign s * s * β / (2 * √(n : ℝ))) * cX ^ 2 * cY ^ 2 *
          (∑ k : Fin (r + 1),
            (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * m k.succ) +
        flPsi x y r p q m β s t := by
  have hnp : flNormProd x y = fun _ _ ↦ cX ^ 2 * cY ^ 2 := by
    ext q₁ q₂; simp only [flNormProd_def, hx, hy]; ring
  rw [flPsi1_def, hnp]
  simp_rw [flGammaLevelExpectExt_const x y r p q m β s t _ hm]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- On unit-norm families (`IsUnitNormFamily x`, `IsUnitNormFamily y`), `flPsi1` reduces at every
finite $n$ and every $t \in \mathbb{R}$ to the explicit form of Eq.. -/
theorem flPsi1_eq_of_unitNorm {mDim n l : ℕ} [NeZero l]
    {x : Fin l → Fin n → ℝ} (hx : IsUnitNormFamily x)
    {y : Fin l → Fin mDim → ℝ} (hy : IsUnitNormFamily y)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) :
    flPsi1 x y r p q m β s t =
      -(Real.sign s * s * β / (2 * √(n : ℝ))) *
          (∑ k : Fin (r + 1),
            (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * m k.succ) +
        flPsi x y r p q m β s t := by
  rw [flPsi1_eq_of_constNorm x y (fun i ↦ isUnitNormVec_iff.mp (hx i))
    (fun i ↦ isUnitNormVec_iff.mp (hy i)) r p q m β s t hm]
  ring

private lemma continuousAt_liftedCascade_joint {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ)
    {w₀ : (Fin r → ℝ) × (Fin r → Fin N → ℝ) × (Fin l × Fin l → ℝ)}
    (hm₀ : ∀ i : Fin r, 0 < w₀.1 i) :
    ContinuousAt (fun w : (Fin r → ℝ) × (Fin r → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
      liftedCascade N l β s V r w.1 w.2.1 w.2.2) w₀ := by
  induction r with
  | zero =>
    have hcont : Continuous (fun w : (Fin 0 → ℝ) × (Fin 0 → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
        liftedCascade N l β s V 0 w.1 w.2.1 w.2.2) := by
      simp_rw [liftedCascade_zero]
      exact (continuous_liftedLogZ β s).comp (continuous_snd.comp continuous_snd)
    exact hcont.continuousAt
  | succ r ih =>
    have hne : (Finset.univ : Finset (Fin (r + 1))).Nonempty := Finset.univ_nonempty
    set m_min : ℝ := Finset.univ.inf' hne w₀.1
    have hm_min_pos : 0 < m_min := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hm₀ i
    set δ : ℝ := min 1 (m_min / 2)
    have hδ : 0 < δ := lt_min zero_lt_one (half_pos hm_min_pos)
    set m_lo : ℝ := m_min / 2
    have hm_lo : 0 < m_lo := half_pos hm_min_pos
    set M_m : ℝ := Finset.univ.sup' hne w₀.1 + 1
    set Mσ : ℝ := ‖w₀.2.1‖ + 1
    set MD : ℝ := ‖w₀.2.2‖ + 1
    have hMσ : 0 ≤ Mσ := by positivity
    obtain ⟨K, hK0, hK⟩ := exists_bound_liftedCascade_m_zero (N := N) (l := l) (r := r)
      β s V hm_lo hMσ
    set Mm_nn : ℝ := max M_m 0
    set B : ℝ := K + |s * β| * MD
    set cM : ℝ := Mm_nn * (|s * β| * Mσ * ‖V‖)
    have hw_bounds : ∀ w ∈ Metric.ball w₀ δ,
        (∀ i : Fin (r + 1), m_lo ≤ w.1 i ∧ w.1 i ≤ M_m) ∧ ‖w.2.1‖ ≤ Mσ ∧ ‖w.2.2‖ ≤ MD := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff, Prod.norm_def, max_lt_iff] at hw
      simp only [Prod.fst_sub, Prod.snd_sub] at hw
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδ2 : δ ≤ m_min / 2 := min_le_right _ _
      refine ⟨fun i ↦ ?_, ?_, ?_⟩
      · have hi_d : |w.1 i - w₀.1 i| < δ := by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm (w.1 - w₀.1) i).trans_lt hw.1
        have hlo_i : m_min ≤ w₀.1 i := Finset.inf'_le _ (Finset.mem_univ i)
        have hhi_i : w₀.1 i ≤ Finset.univ.sup' hne w₀.1 := Finset.le_sup' _ (Finset.mem_univ i)
        exact ⟨by dsimp only [m_lo]; linarith [neg_lt_of_abs_lt hi_d, hδ2],
          by dsimp only [M_m]; linarith [lt_of_abs_lt hi_d, hδ1]⟩
      · exact (norm_le_norm_sub_add w.2.1 w₀.2.1).trans
          (by dsimp only [Mσ]; linarith [hw.2.1, hδ1])
      · exact (norm_le_norm_sub_add w.2.2 w₀.2.2).trans
          (by dsimp only [MD]; linarith [hw.2.2, hδ1])
    have hInt_cont : ContinuousAt
        (fun w : (Fin (r + 1) → ℝ) × (Fin (r + 1) → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
          ∫ z : Fin N → ℝ, Real.exp (w.1 0 * liftedCascade N l β s V r (fun i ↦ w.1 i.succ)
            (fun i ↦ w.2.1 i.succ) (fun q ↦ w.2.2 q + cascadeShift V (w.2.1 0) z q))
            ∂gaussVecCascade N) w₀ := by
      refine continuousAt_of_dominated
        (bound := fun z ↦ Real.exp (Mm_nn * B) * prodExpAbs cM z)
        ?_ ?_ ((integrable_prodExpAbs _).const_mul _) (ae_of_all _ fun z ↦ ?_)
      · filter_upwards [Metric.ball_mem_nhds w₀ hδ] with w hw
        have hmw : ∀ i : Fin r, 0 < w.1 i.succ :=
          fun i ↦ hm_lo.trans_le ((hw_bounds w hw).1 i.succ).1
        exact (Real.continuous_exp.comp (continuous_const.mul
          (continuous_z_shift V (w.2.1 0) w.2.2
            ((continuous_liftedCascade β s V hmw).comp
              (continuous_const.prodMk continuous_id))))).aestronglyMeasurable
      · filter_upwards [Metric.ball_mem_nhds w₀ hδ] with w hw
        obtain ⟨hm_w, hσ_w, hD_w⟩ := hw_bounds w hw
        refine ae_of_all _ fun z ↦ ?_
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), prodExpAbs_eq_exp, ← Real.exp_add]
        have hσ_sub : ‖fun i : Fin r ↦ w.2.1 i.succ‖ ≤ Mσ :=
          (pi_norm_le_iff_of_nonneg hMσ).mpr fun i ↦ (norm_le_pi_norm w.2.1 i.succ).trans hσ_w
        have hX := abs_shift_of_lip β s V
          (abs_liftedCascade_sub_le β s V (fun i ↦ hm_lo.trans_le (hm_w i.succ).1) _)
          (hK _ (fun i ↦ (hm_w i.succ).1) (fun i ↦ (hm_w i.succ).2) _ hσ_sub)
          ((norm_le_pi_norm w.2.1 0).trans hσ_w) hD_w z
        have hm0_pos : 0 ≤ w.1 0 := (hm_lo.trans_le (hm_w 0).1).le
        have hm0_hi : w.1 0 ≤ Mm_nn := (hm_w 0).2.trans (le_max_left _ _)
        have hB_nn : 0 ≤ B + |s * β| * Mσ * ‖V‖ * vecAbsSum z :=
          add_nonneg (add_nonneg hK0 (by positivity))
            (mul_nonneg (by positivity) (vecAbsSum_nonneg z))
        have h1 : w.1 0 * liftedCascade N l β s V r (fun i ↦ w.1 i.succ) (fun i ↦ w.2.1 i.succ)
            (fun q ↦ w.2.2 q + cascadeShift V (w.2.1 0) z q) ≤
            w.1 0 * (B + |s * β| * Mσ * ‖V‖ * vecAbsSum z) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans hX) hm0_pos
        have h2 : w.1 0 * (B + |s * β| * Mσ * ‖V‖ * vecAbsSum z) ≤
            Mm_nn * B + cM * vecAbsSum z :=
          (mul_le_mul_of_nonneg_right hm0_hi hB_nn).trans_eq (by dsimp only [cM]; ring)
        exact Real.exp_le_exp.mpr (h1.trans h2)
      · have hproj : Continuous
            (fun w : (Fin (r + 1) → ℝ) × (Fin (r + 1) → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
              ((fun i : Fin r ↦ w.1 i.succ),
                (fun i : Fin r ↦ w.2.1 i.succ),
                (fun q ↦ w.2.2 q + cascadeShift V (w.2.1 0) z q))) :=
          (continuous_pi fun i ↦ (continuous_apply i.succ).comp continuous_fst).prodMk
            ((continuous_pi fun i ↦ (continuous_apply i.succ).comp
                (continuous_fst.comp continuous_snd)).prodMk
              (continuous_pi fun q ↦
                ((continuous_apply q).comp (continuous_snd.comp continuous_snd)).add
                  (by
                    simp_rw [cascadeShift_def]
                    fun_prop)))
        have hsub : ContinuousAt
            (fun w : (Fin (r + 1) → ℝ) × (Fin (r + 1) → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
              liftedCascade N l β s V r (fun i ↦ w.1 i.succ) (fun i ↦ w.2.1 i.succ)
                (fun q ↦ w.2.2 q + cascadeShift V (w.2.1 0) z q)) w₀ :=
          ContinuousAt.comp (ih (fun i ↦ hm₀ i.succ)) hproj.continuousAt
        exact Real.continuous_exp.continuousAt.comp
          (((continuous_apply 0).comp continuous_fst).continuousAt.mul hsub)
    have hfn : (fun w : (Fin (r + 1) → ℝ) × (Fin (r + 1) → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
        liftedCascade N l β s V (r + 1) w.1 w.2.1 w.2.2) =
        fun w ↦ (w.1 0)⁻¹ * Real.log (∫ z : Fin N → ℝ,
          Real.exp (w.1 0 * liftedCascade N l β s V r (fun i ↦ w.1 i.succ)
            (fun i ↦ w.2.1 i.succ) (fun q ↦ w.2.2 q + cascadeShift V (w.2.1 0) z q))
          ∂gaussVecCascade N) := funext fun w ↦ liftedCascade_succ β s V w.1 w.2.1 w.2.2
    rw [hfn]
    exact (((continuous_apply 0).comp continuous_fst).continuousAt.inv₀ (hm₀ 0).ne').mul
      (hInt_cont.log (integral_exp_liftedCascade_pos β s V hm₀ w₀.2.1 w₀.2.2).ne')

/-- Continuity of `t ↦ flPsi x y r (p_t t) (q_t t) (m_t t) β s t` on `[0, 1]` along any continuous
trajectory `(p_t, q_t, m_t)` with strictly positive interior exponents on `[0, 1]`. -/
theorem continuousOn_flPsi_traj {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) {p_t q_t m_t : ℝ → Fin (r + 2) → ℝ} (β s : ℝ)
    (hp_cont : ContinuousOn p_t (Icc 0 1))
    (hq_cont : ContinuousOn q_t (Icc 0 1))
    (hm_cont : ContinuousOn m_t (Icc 0 1))
    (hm_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin r, 0 < m_t t i.succ.castSucc) :
    ContinuousOn (fun t ↦ flPsi x y r (p_t t) (q_t t) (m_t t) β s t) (Icc 0 1) := by
  set N := flGaussDim mDim n
  set V := flBasisTable x y
  have hmc_cont : ContinuousOn (fun t ↦ flCascadeM r (m_t t)) (Icc 0 1) :=
    continuousOn_pi.mpr fun i ↦ by
      simp_rw [flCascadeM_def]
      exact (continuous_apply _).comp_continuousOn hm_cont
  have hstepA_cont (k : Fin (r + 1)) :
      ContinuousOn (fun t ↦ flStepA r (p_t t) (q_t t) k) (Icc 0 1) := by
    simp_rw [flStepA_def]
    exact Real.continuous_sqrt.comp_continuousOn
      ((((continuous_apply k.castSucc).comp_continuousOn hp_cont).mul
          ((continuous_apply k.castSucc).comp_continuousOn hq_cont)).sub
        (((continuous_apply k.succ).comp_continuousOn hp_cont).mul
          ((continuous_apply k.succ).comp_continuousOn hq_cont)))
  have hstepB_cont (k : Fin (r + 1)) :
      ContinuousOn (fun t ↦ flStepB r (p_t t) k) (Icc 0 1) := by
    simp_rw [flStepB_def]
    exact Real.continuous_sqrt.comp_continuousOn
      (((continuous_apply k.castSucc).comp_continuousOn hp_cont).sub
        ((continuous_apply k.succ).comp_continuousOn hp_cont))
  have hstepC_cont (k : Fin (r + 1)) :
      ContinuousOn (fun t ↦ flStepC r (q_t t) k) (Icc 0 1) := by
    simp_rw [flStepC_def]
    exact Real.continuous_sqrt.comp_continuousOn
      (((continuous_apply k.castSucc).comp_continuousOn hq_cont).sub
        ((continuous_apply k.succ).comp_continuousOn hq_cont))
  have hσ_cont : ContinuousOn (fun t ↦ flInnerSigma mDim n r (p_t t) (q_t t) t) (Icc 0 1) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun α ↦ by
      simp only [flInnerSigma_def]
      rcases (flGaussEquiv mDim n).symm α with _ | (_ | (_ | _))
      · exact continuousOn_const
      · exact (Real.continuous_sqrt.continuousOn).mul (hstepA_cont _)
      · exact (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.mul
          (hstepB_cont _)
      · exact (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.mul
          (hstepC_cont _)
  have ha_cont : ContinuousOn (fun t ↦ flOuterWeight mDim n r (p_t t) (q_t t) t) (Icc 0 1) :=
    continuousOn_pi.mpr fun α ↦ by
      simp only [flOuterWeight_def]
      rcases (flGaussEquiv mDim n).symm α with _ | (_ | (_ | _))
      · exact Real.continuous_sqrt.continuousOn
      · exact (Real.continuous_sqrt.continuousOn).mul (hstepA_cont _)
      · exact (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.mul
          (hstepB_cont _)
      · exact (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.mul
          (hstepC_cont _)
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · rw [show (fun t ↦ flPsi x y 0 (p_t t) (q_t t) (m_t t) β s t) = fun t ↦
        (β * |s| * √(n : ℝ))⁻¹ * ∫ z : Fin N → ℝ,
          liftedLogZ β s (fun q_idx ↦ cascadeShift V (flOuterWeight mDim n 0 (p_t t) (q_t t) t)
            z q_idx) ∂gaussVecCascade N from funext fun t ↦ by
        dsimp only [N, V]; simp only [flPsi_def, liftedCascade_zero]]
    refine continuousOn_const.mul (fun t₀ ht₀ ↦ ?_)
    obtain ⟨Ma, ha_Max⟩ := isCompact_Icc.exists_bound_of_continuousOn ha_cont
    refine continuousWithinAt_of_dominated
      (bound := fun z ↦ |liftedLogZ (l := l) β s 0| + |s * β| * max Ma 0 * ‖V‖ * vecAbsSum z)
      (Eventually.of_forall fun t ↦
        ((continuous_liftedLogZ β s).comp (continuous_pi fun q_idx ↦
          (continuous_cascadeShift V q_idx).comp
            (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      ?_ ?_ (ae_of_all _ fun z ↦ ?_)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine ae_of_all _ fun z ↦ ?_
      rw [Real.norm_eq_abs]
      have h := abs_shift_of_lip β s V (abs_liftedLogZ_sub_le β s) le_rfl
        ((ha_Max t ht).trans (le_max_left Ma 0)) (D := 0) (R := 0)
        (norm_zero (E := Fin l × Fin l → ℝ)).le z
      simpa only [Pi.zero_apply, zero_add, add_zero, mul_zero] using h
    · refine (((integrable_prodExpAbs 0).const_mul |liftedLogZ (l := l) β s 0|).add
        ((integrable_vecAbsSum_mul_prodExpAbs 0).const_mul
          (|s * β| * max Ma 0 * ‖V‖))).congr (ae_of_all _ fun z ↦ ?_)
      dsimp only [Pi.add_apply]; rw [prodExpAbs_eq_exp, zero_mul, Real.exp_zero, mul_one, mul_one]
    · exact (continuous_liftedLogZ β s).continuousAt.comp_continuousWithinAt
        (continuousOn_pi.mpr (fun q_idx ↦
          (continuous_cascadeShift V q_idx).comp_continuousOn
            (ha_cont.prodMk continuousOn_const)) t₀ ht₀)
  · have hne_r : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩
    have hne_Icc : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
    have hmin_cont : ContinuousOn
        (fun t ↦ Finset.univ.inf' hne_r (flCascadeM r (m_t t))) (Icc 0 1) := by
      have h : ∀ S : Finset (Fin r), ∀ hS : S.Nonempty,
          ContinuousOn (fun t ↦ S.inf' hS (flCascadeM r (m_t t))) (Icc 0 1) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro hS; exact absurd hS Finset.not_nonempty_empty
        | @insert i S hi ih =>
          intro _
          rcases S.eq_empty_or_nonempty with rfl | hSne
          · simp_rw [Finset.insert_empty, Finset.inf'_singleton]
            exact (continuous_apply i).comp_continuousOn hmc_cont
          · simp_rw [Finset.inf'_insert hSne]
            exact ((continuous_apply i).comp_continuousOn hmc_cont).inf (ih hSne)
      exact h Finset.univ hne_r
    obtain ⟨t_min, ht_min, h_isMin⟩ := isCompact_Icc.exists_isMinOn hne_Icc hmin_cont
    set m_lo : ℝ := Finset.univ.inf' hne_r (flCascadeM r (m_t t_min))
    have hm_lo_pos : 0 < m_lo :=
      (Finset.lt_inf'_iff hne_r).mpr fun i _ ↦ flCascadeM_pos (hm_pos t_min ht_min) i
    have hm_lo_all : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin r, m_lo ≤ flCascadeM r (m_t t) i :=
      fun t ht i ↦ (h_isMin ht).trans (Finset.inf'_le _ (Finset.mem_univ i))
    obtain ⟨M_m, hM_m⟩ := isCompact_Icc.exists_bound_of_continuousOn hmc_cont
    obtain ⟨Mσ, hMσ⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ_cont
    obtain ⟨Ma, hMa⟩ := isCompact_Icc.exists_bound_of_continuousOn ha_cont
    obtain ⟨K, _, hK⟩ := exists_bound_liftedCascade_m_zero (N := N) (l := l) (r := r)
      β s V hm_lo_pos (le_max_right Mσ 0)
    rw [show (fun t ↦ flPsi x y r (p_t t) (q_t t) (m_t t) β s t) = fun t ↦
        (β * |s| * √(n : ℝ))⁻¹ * ∫ z : Fin N → ℝ,
          liftedCascade N l β s V r (flCascadeM r (m_t t))
            (flInnerSigma mDim n r (p_t t) (q_t t) t)
            (fun q_idx ↦ cascadeShift V (flOuterWeight mDim n r (p_t t) (q_t t) t) z q_idx)
          ∂gaussVecCascade N from funext fun t ↦ flPsi_def _ _ _ _ _ _ _ _ _]
    refine continuousOn_const.mul (fun t₀ ht₀ ↦ ?_)
    refine continuousWithinAt_of_dominated
      (bound := fun z ↦ K + |s * β| * max Ma 0 * ‖V‖ * vecAbsSum z)
      ?_ ?_ ?_ (ae_of_all _ fun z ↦ ?_)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hmc_t := flCascadeM_pos (hm_pos t ht)
      exact (by
        simpa [zero_add] using (continuous_z_shift V (flOuterWeight mDim n r (p_t t) (q_t t) t) 0
          ((continuous_liftedCascade β s V hmc_t).comp
            (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine ae_of_all _ fun z ↦ ?_
      rw [Real.norm_eq_abs]
      have hmc_t := flCascadeM_pos (hm_pos t ht)
      have hm_hi : ∀ i : Fin r, flCascadeM r (m_t t) i ≤ M_m := fun i ↦
        (le_abs_self _).trans ((Real.norm_eq_abs _) ▸
          (norm_le_pi_norm (flCascadeM r (m_t t)) i).trans (hM_m t ht))
      have h := abs_shift_of_lip β s V (abs_liftedCascade_sub_le β s V hmc_t _)
        (hK _ (hm_lo_all t ht) hm_hi _ ((hMσ t ht).trans (le_max_left Mσ 0)))
        ((hMa t ht).trans (le_max_left Ma 0)) (D := 0) (R := 0)
        (norm_zero (E := Fin l × Fin l → ℝ)).le z
      simpa only [Pi.zero_apply, zero_add, add_zero, mul_zero] using h
    · refine (((integrable_prodExpAbs 0).const_mul K).add
        ((integrable_vecAbsSum_mul_prodExpAbs 0).const_mul
          (|s * β| * max Ma 0 * ‖V‖))).congr (ae_of_all _ fun z ↦ ?_)
      dsimp only [Pi.add_apply]; rw [prodExpAbs_eq_exp, zero_mul, Real.exp_zero, mul_one, mul_one]
    · have hjoint : ContinuousWithinAt
          (fun t : ℝ ↦ (flCascadeM r (m_t t),
            flInnerSigma mDim n r (p_t t) (q_t t) t,
            fun q_idx ↦ cascadeShift V (flOuterWeight mDim n r (p_t t) (q_t t) t) z q_idx))
          (Icc 0 1) t₀ :=
        (hmc_cont t₀ ht₀).prodMk ((hσ_cont t₀ ht₀).prodMk
          (continuousOn_pi.mpr (fun q_idx ↦
            (continuous_cascadeShift V q_idx).comp_continuousOn
              (ha_cont.prodMk continuousOn_const)) t₀ ht₀))
      exact (continuousAt_liftedCascade_joint β s V
        (flCascadeM_pos (hm_pos t₀ ht₀))).comp_continuousWithinAt hjoint

/-- Continuity of `t ↦ flPsi1 x y r (p_t t) (q_t t) (m_t t) β s t` on `[0, 1]` for constant-norm
families along continuous `(p_t, q_t, m_t)` trajectories. -/
theorem continuousOn_flPsi1_traj_of_constNorm {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    {cX cY : ℝ} (hx : ∀ i, vecNorm (x i) = cX) (hy : ∀ i, vecNorm (y i) = cY)
    (r : ℕ) {p_t q_t m_t : ℝ → Fin (r + 2) → ℝ} (β s : ℝ)
    (hp_cont : ContinuousOn p_t (Icc 0 1))
    (hq_cont : ContinuousOn q_t (Icc 0 1))
    (hm_cont : ContinuousOn m_t (Icc 0 1))
    (hm_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin r, 0 < m_t t i.succ.castSucc) :
    ContinuousOn (fun t ↦ flPsi1 x y r (p_t t) (q_t t) (m_t t) β s t) (Icc 0 1) := by
  refine ContinuousOn.congr ?_ fun t ht ↦
    flPsi1_eq_of_constNorm x y hx hy r (p_t t) (q_t t) (m_t t) β s t (hm_pos t ht)
  refine (continuousOn_const.mul (continuousOn_finsetSum _ fun k _ ↦ ?_)).add
    (continuousOn_flPsi_traj x y r β s hp_cont hq_cont hm_cont hm_pos)
  exact ((((continuous_apply k.castSucc).comp_continuousOn hp_cont).mul
      ((continuous_apply k.castSucc).comp_continuousOn hq_cont)).sub
    (((continuous_apply k.succ).comp_continuousOn hp_cont).mul
      ((continuous_apply k.succ).comp_continuousOn hq_cont))).mul
    ((continuous_apply k.succ).comp_continuousOn hm_cont)

/-! ### 3. Stationarity System and Theorem 3 -/

/-- Partial-derivative functional $\frac{\partial \psi_1}{\partial \mathbf{p}_{k_1+1}}$ in
stationarity system (`\label{eq:saip4}`, lines 1715–1719) for `k₁ : Fin r`. -/
noncomputable def flPsi1DerivP {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (k₁ : Fin r) : ℝ :=
  (1 - t) * (m k₁.succ.castSucc - m k₁.succ.succ) * (Real.sign s * s * β / (2 * √(n : ℝ))) *
    flGammaLevelExpect x y r p q m β s t k₁.succ
      (fun q₁ q₂ ↦ vecNorm (x q₁.1) * vecNorm (x q₂.1) *
        (q k₁.succ.castSucc * vecNorm (y q₁.2) * vecNorm (y q₂.2) - vecDot (y q₂.2) (y q₁.2)))

lemma flPsi1DerivP_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (k₁ : Fin r) :
    flPsi1DerivP x y r p q m β s t k₁ =
      (1 - t) * (m k₁.succ.castSucc - m k₁.succ.succ) * (Real.sign s * s * β / (2 * √(n : ℝ))) *
        flGammaLevelExpect x y r p q m β s t k₁.succ
          (fun q₁ q₂ ↦ vecNorm (x q₁.1) * vecNorm (x q₂.1) *
            (q k₁.succ.castSucc * vecNorm (y q₁.2) * vecNorm (y q₂.2) -
              vecDot (y q₂.2) (y q₁.2))) := by rfl

/-- Partial-derivative functional $\frac{\partial \psi_1}{\partial \mathbf{q}_{k_1+1}}$ in
stationarity system (`\label{eq:saip4}`, lines 1720–1725) for `k₁ : Fin r`. -/
noncomputable def flPsi1DerivQ {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (k₁ : Fin r) : ℝ :=
  (1 - t) * (m k₁.succ.castSucc - m k₁.succ.succ) * (Real.sign s * s * β / (2 * √(n : ℝ))) *
    flGammaLevelExpect x y r p q m β s t k₁.succ
      (fun q₁ q₂ ↦ vecNorm (y q₁.2) * vecNorm (y q₂.2) *
        (p k₁.succ.castSucc * vecNorm (x q₁.1) * vecNorm (x q₂.1) - vecDot (x q₂.1) (x q₁.1)))

lemma flPsi1DerivQ_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (k₁ : Fin r) :
    flPsi1DerivQ x y r p q m β s t k₁ =
      (1 - t) * (m k₁.succ.castSucc - m k₁.succ.succ) * (Real.sign s * s * β / (2 * √(n : ℝ))) *
        flGammaLevelExpect x y r p q m β s t k₁.succ
          (fun q₁ q₂ ↦ vecNorm (y q₁.2) * vecNorm (y q₂.2) *
            (p k₁.succ.castSucc * vecNorm (x q₁.1) * vecNorm (x q₂.1) -
              vecDot (x q₂.1) (x q₁.1))) := by rfl

/-- Partial-derivative functional $\frac{\partial \psi_1}{\partial \mathbf{m}_{k_1+1}}$ in
stationarity system (`\label{eq:saip4}`, lines 1726–1727) for `k₁ : Fin r`. -/
noncomputable def flPsi1DerivM {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (k₁ : Fin r) : ℝ :=
  -(Real.sign s * s * β / (2 * √(n : ℝ))) *
      (p k₁.castSucc.castSucc * q k₁.castSucc.castSucc *
          flGammaLevelExpectExt x y r p q m β s t k₁.castSucc.castSucc (flNormProd x y) -
        p k₁.succ.castSucc * q k₁.succ.castSucc *
          flGammaLevelExpectExt x y r p q m β s t k₁.succ.castSucc (flNormProd x y)) +
    flPsiMDeriv x y r p q m β s t k₁

lemma flPsi1DerivM_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (k₁ : Fin r) :
    flPsi1DerivM x y r p q m β s t k₁ =
      -(Real.sign s * s * β / (2 * √(n : ℝ))) *
          (p k₁.castSucc.castSucc * q k₁.castSucc.castSucc *
              flGammaLevelExpectExt x y r p q m β s t k₁.castSucc.castSucc (flNormProd x y) -
            p k₁.succ.castSucc * q k₁.succ.castSucc *
              flGammaLevelExpectExt x y r p q m β s t k₁.succ.castSucc (flNormProd x y)) +
        flPsiMDeriv x y r p q m β s t k₁ := by rfl

private lemma hasDerivAt_update_apply_s {ι : Type*} [DecidableEq ι] (v : ι → ℝ) (i j : ι)
    (u₀ : ℝ) :
    HasDerivAt (fun u ↦ Function.update v i u j) (if j = i then 1 else 0) u₀ := by
  by_cases h : j = i
  · subst h; simp_rw [Function.update_self, ite_true]; exact hasDerivAt_id u₀
  · simp_rw [Function.update_of_ne h]; simp only [h, ↓reduceIte]; exact hasDerivAt_const u₀ (v j)

/-- Exact partial derivative of `flPsi1` with respect to $\mathbf{p}_{k_1+1}$
for constant-norm families. -/
theorem hasDerivAt_flPsi1_p_of_constNorm {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    {cX cY : ℝ} (hx : ∀ i, vecNorm (x i) = cX) (hy : ∀ i, vecNorm (y i) = cY)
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
    HasDerivAt (fun u ↦ flPsi1 x y r (Function.update p k₁.succ.castSucc u) q m β s t)
      (flPsi1DerivP x y r p q m β s t k₁) (p k₁.succ.castSucc) := by
  set idx := k₁.succ.castSucc
  have hfn : (fun u ↦ flPsi1 x y r (Function.update p idx u) q m β s t) =
      fun u ↦ -(Real.sign s * s * β / (2 * √(n : ℝ))) * cX ^ 2 * cY ^ 2 *
          (∑ k : Fin (r + 1),
            (Function.update p idx u k.castSucc * q k.castSucc -
              Function.update p idx u k.succ * q k.succ) * m k.succ) +
        flPsi x y r (Function.update p idx u) q m β s t :=
    funext fun u ↦ flPsi1_eq_of_constNorm x y hx hy r _ q m β s t hm
  rw [hfn]
  have hd_sum : HasDerivAt
      (fun u ↦ ∑ k : Fin (r + 1),
        (Function.update p idx u k.castSucc * q k.castSucc -
          Function.update p idx u k.succ * q k.succ) * m k.succ)
      (-q idx * (m k₁.succ.castSucc - m k₁.succ.succ)) (p idx) := by
    refine (HasDerivAt.fun_sum fun k _ ↦
      (((hasDerivAt_update_apply_s p idx k.castSucc (p idx)).mul_const (q k.castSucc)).sub
        ((hasDerivAt_update_apply_s p idx k.succ (p idx)).mul_const (q k.succ))).mul_const
          (m k.succ)).congr_deriv ?_
    have hc (k : Fin (r + 1)) : (k.castSucc = idx) ↔ (k = k₁.succ) := by
      simp [idx, Fin.ext_iff]
    have hs (k : Fin (r + 1)) : (k.succ = idx) ↔ (k = k₁.castSucc) := by
      simp [idx, Fin.ext_iff]
    simp_rw [hc, hs, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hidx1 : k₁.castSucc.succ = idx := Fin.ext (by simp [idx])
    rw [hidx1]; dsimp [idx]; ring
  have hd_psi := hasDerivAt_flPsi_p x y r p q m β s t hm0 hm_last hm ht k₁
    hstepA_lo hstepA_hi hstepB_lo hstepB_hi
  refine ((hd_sum.const_mul (-(Real.sign s * s * β / (2 * √(n : ℝ))) * cX ^ 2 * cY ^ 2)).add
    hd_psi).congr_deriv ?_
  have hnorm_exp : flGammaLevelExpect x y r p q m β s t k₁.succ
      (fun q₁ q₂ ↦ vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecNorm (y q₁.2) * vecNorm (y q₂.2)) =
      cX ^ 2 * cY ^ 2 := by
    have heq : (fun q₁ q₂ : Fin l × Fin l ↦
        vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecNorm (y q₁.2) * vecNorm (y q₂.2)) =
        fun _ _ ↦ cX ^ 2 * cY ^ 2 := by ext; simp only [hx, hy]; ring
    rw [heq, flGammaLevelExpect_const x y r p q m β s t k₁.succ hm]
  have hlin : flGammaLevelExpect x y r p q m β s t k₁.succ
      (fun q₁ q₂ ↦ vecNorm (x q₁.1) * vecNorm (x q₂.1) *
        (q idx * vecNorm (y q₁.2) * vecNorm (y q₂.2) - vecDot (y q₂.2) (y q₁.2))) =
      q idx * (cX ^ 2 * cY ^ 2) - flGammaLevelExpect x y r p q m β s t k₁.succ
        (fun q₁ q₂ ↦ vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecDot (y q₂.2) (y q₁.2)) := by
    have heq : (fun q₁ q₂ : Fin l × Fin l ↦ vecNorm (x q₁.1) * vecNorm (x q₂.1) *
        (q idx * vecNorm (y q₁.2) * vecNorm (y q₂.2) - vecDot (y q₂.2) (y q₁.2))) =
        fun q₁ q₂ ↦ q idx * (vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecNorm (y q₁.2) *
          vecNorm (y q₂.2)) +
          (-1) * (vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecDot (y q₂.2) (y q₁.2)) := by
      ext; ring
    rw [heq, flGammaLevelExpect_add_s x y r p q m β s t k₁.succ hm,
      flGammaLevelExpect_smul_s, flGammaLevelExpect_smul_s, hnorm_exp]; ring
  rw [flPsi1DerivP_def, flPhiP_def, hnorm_exp]; dsimp only [idx] at hlin ⊢; rw [hlin]; ring

/-- Unit-norm specialization of `hasDerivAt_flPsi1_p_of_constNorm`. -/
theorem hasDerivAt_flPsi1_p {mDim n l : ℕ} [NeZero l]
    {x : Fin l → Fin n → ℝ} (hx : IsUnitNormFamily x)
    {y : Fin l → Fin mDim → ℝ} (hy : IsUnitNormFamily y)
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
    HasDerivAt (fun u ↦ flPsi1 x y r (Function.update p k₁.succ.castSucc u) q m β s t)
      (flPsi1DerivP x y r p q m β s t k₁) (p k₁.succ.castSucc) :=
  hasDerivAt_flPsi1_p_of_constNorm x y (fun i ↦ isUnitNormVec_iff.mp (hx i))
    (fun i ↦ isUnitNormVec_iff.mp (hy i)) r p q m β s t hm0 hm_last hm ht k₁
    hstepA_lo hstepA_hi hstepB_lo hstepB_hi

/-- Exact partial derivative of `flPsi1` with respect to $\mathbf{q}_{k_1+1}$
for constant-norm families. -/
theorem hasDerivAt_flPsi1_q_of_constNorm {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    {cX cY : ℝ} (hx : ∀ i, vecNorm (x i) = cX) (hy : ∀ i, vecNorm (y i) = cY)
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
    HasDerivAt (fun u ↦ flPsi1 x y r p (Function.update q k₁.succ.castSucc u) m β s t)
      (flPsi1DerivQ x y r p q m β s t k₁) (q k₁.succ.castSucc) := by
  set idx := k₁.succ.castSucc
  have hfn : (fun u ↦ flPsi1 x y r p (Function.update q idx u) m β s t) =
      fun u ↦ -(Real.sign s * s * β / (2 * √(n : ℝ))) * cX ^ 2 * cY ^ 2 *
          (∑ k : Fin (r + 1),
            (p k.castSucc * Function.update q idx u k.castSucc -
              p k.succ * Function.update q idx u k.succ) * m k.succ) +
        flPsi x y r p (Function.update q idx u) m β s t :=
    funext fun u ↦ flPsi1_eq_of_constNorm x y hx hy r p _ m β s t hm
  rw [hfn]
  have hd_sum : HasDerivAt
      (fun u ↦ ∑ k : Fin (r + 1),
        (p k.castSucc * Function.update q idx u k.castSucc -
          p k.succ * Function.update q idx u k.succ) * m k.succ)
      (-p idx * (m k₁.succ.castSucc - m k₁.succ.succ)) (q idx) := by
    refine (HasDerivAt.fun_sum fun k _ ↦
      (((hasDerivAt_update_apply_s q idx k.castSucc (q idx)).const_mul (p k.castSucc)).sub
        ((hasDerivAt_update_apply_s q idx k.succ (q idx)).const_mul (p k.succ))).mul_const
          (m k.succ)).congr_deriv ?_
    have hc (k : Fin (r + 1)) : (k.castSucc = idx) ↔ (k = k₁.succ) := by
      simp [idx, Fin.ext_iff]
    have hs (k : Fin (r + 1)) : (k.succ = idx) ↔ (k = k₁.castSucc) := by
      simp [idx, Fin.ext_iff]
    simp_rw [hc, hs, sub_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hidx1 : k₁.castSucc.succ = idx := Fin.ext (by simp [idx])
    rw [hidx1]; dsimp [idx]; ring
  have hd_psi := hasDerivAt_flPsi_q x y r p q m β s t hm0 hm_last hm ht k₁
    hstepA_lo hstepA_hi hstepC_lo hstepC_hi
  refine ((hd_sum.const_mul (-(Real.sign s * s * β / (2 * √(n : ℝ))) * cX ^ 2 * cY ^ 2)).add
    hd_psi).congr_deriv ?_
  have hnorm_exp : flGammaLevelExpect x y r p q m β s t k₁.succ
      (fun q₁ q₂ ↦ vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecNorm (y q₁.2) * vecNorm (y q₂.2)) =
      cX ^ 2 * cY ^ 2 := by
    have heq : (fun q₁ q₂ : Fin l × Fin l ↦
        vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecNorm (y q₁.2) * vecNorm (y q₂.2)) =
        fun _ _ ↦ cX ^ 2 * cY ^ 2 := by ext; simp only [hx, hy]; ring
    rw [heq, flGammaLevelExpect_const x y r p q m β s t k₁.succ hm]
  have hlin : flGammaLevelExpect x y r p q m β s t k₁.succ
      (fun q₁ q₂ ↦ vecNorm (y q₁.2) * vecNorm (y q₂.2) *
        (p idx * vecNorm (x q₁.1) * vecNorm (x q₂.1) - vecDot (x q₂.1) (x q₁.1))) =
      p idx * (cX ^ 2 * cY ^ 2) - flGammaLevelExpect x y r p q m β s t k₁.succ
        (fun q₁ q₂ ↦ vecNorm (y q₁.2) * vecNorm (y q₂.2) * vecDot (x q₁.1) (x q₂.1)) := by
    have heq : (fun q₁ q₂ : Fin l × Fin l ↦ vecNorm (y q₁.2) * vecNorm (y q₂.2) *
        (p idx * vecNorm (x q₁.1) * vecNorm (x q₂.1) - vecDot (x q₂.1) (x q₁.1))) =
        fun q₁ q₂ ↦ p idx * (vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecNorm (y q₁.2) *
          vecNorm (y q₂.2)) +
          (-1) * (vecNorm (y q₁.2) * vecNorm (y q₂.2) * vecDot (x q₁.1) (x q₂.1)) := by
      ext q₁ q₂; rw [vecDot_comm (x q₂.1) (x q₁.1)]; ring
    rw [heq, flGammaLevelExpect_add_s x y r p q m β s t k₁.succ hm,
      flGammaLevelExpect_smul_s, flGammaLevelExpect_smul_s, hnorm_exp]; ring
  rw [flPsi1DerivQ_def, flPhiQ_def, hnorm_exp]; dsimp only [idx] at hlin ⊢; rw [hlin]; ring

/-- Unit-norm specialization of `hasDerivAt_flPsi1_q_of_constNorm`. -/
theorem hasDerivAt_flPsi1_q {mDim n l : ℕ} [NeZero l]
    {x : Fin l → Fin n → ℝ} (hx : IsUnitNormFamily x)
    {y : Fin l → Fin mDim → ℝ} (hy : IsUnitNormFamily y)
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
    HasDerivAt (fun u ↦ flPsi1 x y r p (Function.update q k₁.succ.castSucc u) m β s t)
      (flPsi1DerivQ x y r p q m β s t k₁) (q k₁.succ.castSucc) :=
  hasDerivAt_flPsi1_q_of_constNorm x y (fun i ↦ isUnitNormVec_iff.mp (hx i))
    (fun i ↦ isUnitNormVec_iff.mp (hy i)) r p q m β s t hm0 hm_last hm ht k₁
    hstepA_lo hstepA_hi hstepC_lo hstepC_hi

/-- Exact partial derivative of `flPsi1` with respect to $\mathbf{m}_{k_1+1}$
for constant-norm families. -/
theorem hasDerivAt_flPsi1_m_of_constNorm {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    {cX cY : ℝ} (hx : ∀ i, vecNorm (x i) = cX) (hy : ∀ i, vecNorm (y i) = cY)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) (k₁ : Fin r) :
    HasDerivAt (fun u ↦ flPsi1 x y r p q (Function.update m k₁.succ.castSucc u) β s t)
      (flPsi1DerivM x y r p q m β s t k₁) (m k₁.succ.castSucc) := by
  set idx := k₁.succ.castSucc
  have hev : (fun u ↦ flPsi1 x y r p q (Function.update m idx u) β s t) =ᶠ[𝓝 (m idx)]
      fun u ↦ -(Real.sign s * s * β / (2 * √(n : ℝ))) * cX ^ 2 * cY ^ 2 *
          (∑ k : Fin (r + 1),
            (p k.castSucc * q k.castSucc - p k.succ * q k.succ) *
              Function.update m idx u k.succ) +
        flPsi x y r p q (Function.update m idx u) β s t := by
    filter_upwards [Ioi_mem_nhds (hm k₁)] with u hu
    refine flPsi1_eq_of_constNorm x y hx hy r p q _ β s t fun i ↦ ?_
    by_cases hi : i.succ.castSucc = idx
    · rw [hi, Function.update_self]; exact hu
    · rw [Function.update_of_ne hi]; exact hm i
  have hd_sum : HasDerivAt
      (fun u ↦ ∑ k : Fin (r + 1),
        (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * Function.update m idx u k.succ)
      (p k₁.castSucc.castSucc * q k₁.castSucc.castSucc - p idx * q idx) (m idx) := by
    refine (HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_update_apply_s m idx k.succ (m idx)).const_mul
        (p k.castSucc * q k.castSucc - p k.succ * q k.succ)).congr_deriv ?_
    have hs (k : Fin (r + 1)) : (k.succ = idx) ↔ (k = k₁.castSucc) := by
      simp [idx, Fin.ext_iff]
    simp_rw [hs, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hidx1 : k₁.castSucc.succ = idx := Fin.ext (by simp [idx])
    rw [hidx1]
  have hnp : flNormProd x y = fun _ _ ↦ cX ^ 2 * cY ^ 2 := by
    ext; simp only [flNormProd_def, hx, hy]; ring
  refine (((hd_sum.const_mul (-(Real.sign s * s * β / (2 * √(n : ℝ))) * cX ^ 2 * cY ^ 2)).add
    (hasDerivAt_flPsi_m_coord x y r p q m β s t hm k₁)).congr_deriv ?_).congr_of_eventuallyEq hev
  rw [flPsi1DerivM_def, hnp,
    flGammaLevelExpectExt_const x y r p q m β s t k₁.castSucc.castSucc hm,
    flGammaLevelExpectExt_const x y r p q m β s t k₁.succ.castSucc hm]
  dsimp only [idx]; ring

/-- Unit-norm specialization of `hasDerivAt_flPsi1_m_of_constNorm`. -/
theorem hasDerivAt_flPsi1_m {mDim n l : ℕ} [NeZero l]
    {x : Fin l → Fin n → ℝ} (hx : IsUnitNormFamily x)
    {y : Fin l → Fin mDim → ℝ} (hy : IsUnitNormFamily y)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) (k₁ : Fin r) :
    HasDerivAt (fun u ↦ flPsi1 x y r p q (Function.update m k₁.succ.castSucc u) β s t)
      (flPsi1DerivM x y r p q m β s t k₁) (m k₁.succ.castSucc) :=
  hasDerivAt_flPsi1_m_of_constNorm x y (fun i ↦ isUnitNormVec_iff.mp (hx i))
    (fun i ↦ isUnitNormVec_iff.mp (hy i)) r p q m β s t hm k₁

end Papers.arxiv_2311_18106
