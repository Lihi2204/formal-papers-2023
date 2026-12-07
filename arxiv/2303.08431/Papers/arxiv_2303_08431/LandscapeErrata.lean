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

public import Papers.arxiv_2303_08431.LandscapePerturbation1D

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Vacuity of `arxiv.tex:598` and Counterexample to Theorem 4.7(b)

Proves two landscape errata for `arXiv:2303.08431v5`:
1. `thm_landscape_598_vacuous`: `arxiv.tex:598` is vacuous for `1 ≤ d`, `1 ≤ p`, and `ℓ ≤ 1`,
   since `InitDistrAssump` forces `σ_x ≤ ℓ^2 D₀^2` and `CostAssump` forces `σ ≤ (1 + Γ)^2`.
2. `thm_landscape_part_b_counterexample`: a 1D counterexample satisfying all standing and
   corrected Theorem 4.7 hypotheses (`arxiv.tex:493-494`) for arbitrary `c_ℓ, c_ℓ' > 0` where
   `δ ≤ 2 / 5` yet some `K_better ∈ Omega` beats every `K ∈ Lambda linK (δ / 3)`.

## Main declarations

* `Papers.arxiv_2303_08431.thm_landscape_598_vacuous`
* `Papers.arxiv_2303_08431.thm_landscape_part_b_counterexample`

## Source correspondence

* `arxiv.tex`, Theorem 4.7 (`\label{thm: landscape}`, lines
  489--502 and 596--599), `arXiv:2303.08431v5`.

## Formalization Notes

* `arxiv.tex:598` requires `ℓ ≤ ((1 - ρ)^4 σ_x σ) / (30 c_2 c^8 (1 + Γ)^6 D_0^2)`, impossible
  when `1 ≤ d`, `1 ≤ p`, and `ℓ ≤ 1`; Theorem 4.7(b) (`arxiv.tex:498`) fails for small `c_ℓ, c_ℓ'`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_08431

/-! ### 1. Vacuity of `arxiv.tex:598` -/

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

private def errataQuadFormCLM {ι : Type*} [Fintype ι] (z : ι → ℝ) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ star z ⬝ᵥ (X *ᵥ z)
      map_add' := fun X Y ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r X ↦ by rw [Matrix.smul_mulVec, dotProduct_smul]; rfl }

private lemma errata_continuous_vecMulVec {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      Matrix.vecMulVec p.1.ofLp p.2.ofLp) :=
  continuous_matrix fun i j ↦
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : κ ↦ ℝ) j).comp continuous_snd)

private lemma sigma_x_le_lip_sq_mul_D0_sq {n d : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))} {ℓ ℓ' D₀ σ_x : ℝ}
    (hd : 1 ≤ d) (hFeat : FeatureAssump φ ℓ ℓ') (hInit : InitDistrAssump μ₀ φ D₀ σ_x) :
    σ_x ≤ ℓ ^ 2 * D₀ ^ 2 := by
  obtain ⟨_, _, _, hae, hpsd⟩ := initDistrAssump_iff.mp hInit
  have hℓ_nn : 0 ≤ ℓ := hFeat.pos_lip.le
  let v : Fin n ⊕ Fin d → ℝ := Pi.single (Sum.inr ⟨0, hd⟩) (1 : ℝ)
  let M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ :=
    fun x ↦ Matrix.vecMulVec (psi φ x).ofLp (psi φ x).ofLp
  have hφ : ∀ x, ‖x‖ ≤ D₀ → ‖φ x‖ ^ 2 ≤ ℓ ^ 2 * D₀ ^ 2 := fun x hx ↦ by
    have := pow_le_pow_left₀ (norm_nonneg _) (hFeat.norm_le x) 2
    have := pow_le_pow_left₀ (norm_nonneg _) hx 2; nlinarith [sq_nonneg ℓ]
  have hM_int : Integrable M μ₀ := Integrable.of_bound
    ((errata_continuous_vecMulVec.comp ((continuous_psi hFeat.continuous).prodMk
      (continuous_psi hFeat.continuous))).stronglyMeasurable.aestronglyMeasurable)
    ((1 + ℓ ^ 2) * D₀ ^ 2) <| hae.mono fun x hx ↦ by
      rw [frobenius_norm_vecMulVec, ← sq, norm_psi_sq]
      linarith [hφ x hx, pow_le_pow_left₀ (norm_nonneg _) hx 2]
  have hquad_le : ∀ᵐ x ∂μ₀, star v ⬝ᵥ (M x *ᵥ v) ≤ ℓ ^ 2 * D₀ ^ 2 := hae.mono fun x hx ↦ by
    have hj : φ x ⟨0, hd⟩ ^ 2 ≤ ‖φ x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact (Finset.single_le_sum (f := fun j : Fin d ↦ ‖φ x j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ⟨0, hd⟩)).trans_eq' (by simp [sq_abs])
    have hpt : star v ⬝ᵥ (M x *ᵥ v) = φ x ⟨0, hd⟩ ^ 2 := by
      simp only [M, v, star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply,
        Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, psi_inr, sq]
    exact hpt ▸ hj.trans (hφ x hx)
  have hquad_nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
  have hquad_one :
      star v ⬝ᵥ ((σ_x • (1 : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ)) *ᵥ v) = σ_x := by
    simp [v, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply, Pi.single_apply]
  have hint_mono : ∫ x, star v ⬝ᵥ (M x *ᵥ v) ∂μ₀ ≤ ℓ ^ 2 * D₀ ^ 2 :=
    (integral_mono_ae ((errataQuadFormCLM v).integrable_comp hM_int) (integrable_const _)
      hquad_le).trans_eq (by simp)
  have hquad_eq : star v ⬝ᵥ (popPsiSecondMoment μ₀ φ *ᵥ v) =
      ∫ x, star v ⬝ᵥ (M x *ᵥ v) ∂μ₀ := by
    rw [popPsiSecondMoment_def]; exact ((errataQuadFormCLM v).integral_comp_comm hM_int).symm
  rw [Matrix.sub_mulVec, dotProduct_sub, hquad_eq, hquad_one] at hquad_nn; linarith

end

private lemma sigma_le_one_add_gamma_sq {n p d : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {B : Matrix (Fin n) (Fin p) ℝ}
    (C : Matrix (Fin n) (Fin d) ℝ) {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ} {σ : ℝ} (hp : 1 ≤ p) (hCost : CostAssump B Q R σ) :
    σ ≤ (1 + Gamma A B C Q R) ^ 2 := by
  obtain ⟨_, _, _, hQ_sn, hR_sn, hpsd⟩ := costAssump_iff.mp hCost
  let w : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, hp⟩ 1
  have hw : ‖w‖ = 1 := by simp [w]
  have hquad_nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 w.ofLp
  have hquad_RBQB : star w.ofLp ⬝ᵥ ((R + Bᵀ * Q * B) *ᵥ w.ofLp) =
      ⟪w, R.toEuclideanLin w⟫_ℝ +
        ⟪B.toEuclideanLin w, Q.toEuclideanLin (B.toEuclideanLin w)⟫_ℝ := by
    rw [Matrix.add_mulVec, dotProduct_add, star_trivial, ← inner_toEuclideanLin_eq_dotProduct,
      ← inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_conj]
  have hquad_one : star w.ofLp ⬝ᵥ ((σ • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ w.ofLp) = σ := by
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, star_trivial, smul_eq_mul]
    rw [show w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial],
      hw, one_pow, mul_one]
  have hR_bd : ⟪w, R.toEuclideanLin w⟫_ℝ ≤ 1 := (le_abs_self _).trans <|
    (abs_inner_toEuclideanLin_le R w w).trans <| by rw [hw, mul_one, mul_one]; exact hR_sn
  have hBw : ‖B.toEuclideanLin w‖ ≤ Gamma A B C Q R :=
    (Matrix.norm_toEuclideanLin_le_spectralNorm B w).trans <| by
      rw [hw, mul_one]; exact spectralNorm_B_le_gamma A B C Q R
  have hQ_bd : ⟪B.toEuclideanLin w, Q.toEuclideanLin (B.toEuclideanLin w)⟫_ℝ ≤
      Gamma A B C Q R ^ 2 := (le_abs_self _).trans <|
    (abs_inner_toEuclideanLin_le Q _ _).trans <| by
      nlinarith [mul_le_mul (mul_le_mul hQ_sn hBw (norm_nonneg _) zero_le_one) hBw (norm_nonneg _)
        (mul_nonneg zero_le_one (zero_le_one.trans (one_le_gamma A B C Q R)))]
  rw [Matrix.sub_mulVec, dotProduct_sub, hquad_RBQB, hquad_one] at hquad_nn
  nlinarith [one_le_gamma A B C Q R]

/-- Vacuity of `arxiv.tex:598`: whenever `1 ≤ d` and `1 ≤ p`, Assumptions 4.1, 4.3, and 4.4
with `ℓ ≤ 1`, `c₁, c₂ ≥ 1`, and `ρ₁ ∈ (0, 1)` force `σ_x ≤ ℓ^2 D₀^2` and `σ ≤ (1 + Γ)^2`,
making the stated upper bound on `ℓ` strictly violated. -/
theorem thm_landscape_598_vacuous {n p d : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))} {ℓ ℓ' D₀ σ_x σ c₁ ρ₁ c₂ : ℝ}
    (hd : 1 ≤ d) (hp : 1 ≤ p) (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hInit : InitDistrAssump μ₀ φ D₀ σ_x) (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hℓ1 : ℓ ≤ 1) :
    ((1 - (ρ₁ + 1) / 2) ^ 4 * σ_x * σ) /
      (30 * c₂ * (2 * c₁) ^ 8 * (1 + Gamma A B C Q R) ^ 6 * D₀ ^ 2) < ℓ := by
  have hℓ_pos := hFeat.pos_lip; have hD₀_pos := (initDistrAssump_iff.mp hInit).2.1
  have hσ_pos := (costAssump_iff.mp hCost).1; have hΓ := one_le_gamma A B C Q R
  have hσx_le : σ_x ≤ ℓ * D₀ ^ 2 := (sigma_x_le_lip_sq_mul_D0_sq hd hFeat hInit).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg D₀))
  have hσ_le := sigma_le_one_add_gamma_sq A C hp hCost
  have hρ4_lt : (1 - (ρ₁ + 1) / 2) ^ 4 < 1 :=
    pow_lt_one₀ (by linarith [hρ₁.2]) (by linarith [hρ₁.1]) (by norm_num)
  have hc1_pow : (1 : ℝ) ≤ (2 * c₁) ^ 8 := one_le_pow₀ (by linarith)
  have hpow6 : (1 + Gamma A B C Q R) ^ 2 ≤ (1 + Gamma A B C Q R) ^ 6 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [div_lt_iff₀ (by positivity)]
  have hσxσ := mul_le_mul hσx_le hσ_le hσ_pos.le (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hσxσ (by positivity : 0 ≤ (1 - (ρ₁ + 1) / 2) ^ 4)
  have h2 := mul_lt_mul_of_pos_right hρ4_lt
    (by positivity : 0 < ℓ * D₀ ^ 2 * (1 + Gamma A B C Q R) ^ 2)
  have hcoeff : (1 : ℝ) ≤ 30 * c₂ * (2 * c₁) ^ 8 := by nlinarith
  exact ((by linarith : (1 - (ρ₁ + 1) / 2) ^ 4 * σ_x * σ <
    ℓ * (1 * (1 + Gamma A B C Q R) ^ 2 * D₀ ^ 2))).trans_le (by gcongr)

/-! ### 2. Exact Asymptotic Comparison `K₂` vs `linK` and Final Counterexample -/

private lemma sTraj_three_fifths_abs_le {k₂ : ℝ} (hc_cl : |20 - k₂ / 2| ≤ 17) (t : ℕ) :
    |sTraj (3 / 5) (20 - k₂ / 2) leAlpha t| ≤ 45 * ((3 / 5 : ℝ) ^ t - (25 / 64 : ℝ) ^ t) := by
  simpa [show ((5 / 8 : ℝ) ^ 2) = 25 / 64 by norm_num] using sTraj_abs_le_geom (ρs := 3 / 5)
    (ρz := 5 / 8) (M := 45) (by norm_num) hc_cl (scTraj_abs_le_five_eighths hc_cl (by norm_num))
    (scTraj_abs_le_five_eighths hc_cl (by norm_num)) (by norm_num) t

private lemma abs_sTraj_three_fifths_le_45 {k₂ : ℝ} (hc_cl : |20 - k₂ / 2| ≤ 17) (t : ℕ) :
    |sTraj (3 / 5) (20 - k₂ / 2) leAlpha t| ≤ 45 :=
  have h1 : (3 / 5 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  (sTraj_three_fifths_abs_le hc_cl t).trans (by
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 25 / 64) t])

private lemma resTerm_three_fifths_tail_le {k₂ : ℝ} (hc_cl : |20 - k₂ / 2| ≤ 17)
    (hk₂ : |k₂ - 8| ≤ 6) : |∑' k : ℕ, resTerm (3 / 10) k₂ leAlpha (k + 6)| ≤ 2 / 5 := by
  have hbd : ∀ t : ℕ, |resTerm (3 / 10) k₂ leAlpha t| ≤ 1712 * (15 / 64 : ℝ) ^ t := fun t ↦ by
    let c := 20 - k₂ / 2; let u := uTraj (3 / 5) c leAlpha t; let s := sTraj (3 / 5) c leAlpha t
    have hzP := scTraj_abs_le_five_eighths (c_cl := c) hc_cl (by norm_num : |(1 : ℝ)| ≤ 1) t
    have hzN := scTraj_abs_le_five_eighths (c_cl := c) hc_cl (by norm_num : |(-1 : ℝ)| ≤ 1) t
    have hsc := scTraj_pos_neg_eq_usTraj (3 / 5) c leAlpha t
    have hu := abs_uTraj_le_of_sc hzP hzN
    have hs : |s| ≤ 45 * (3 / 5 : ℝ) ^ t := (sTraj_three_fifths_abs_le hc_cl t).trans
      (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 25 / 64) t])
    have h25 : ((5 / 8 : ℝ) ^ t) ^ 2 = (25 / 64 : ℝ) ^ t :=
      (pow_right_comm _ t 2).trans (by norm_num)
    have hprod : (25 / 64 : ℝ) ^ t * (3 / 5 : ℝ) ^ t = (15 / 64 : ℝ) ^ t := by
      rw [← mul_pow]; norm_num
    have hus : |u * Real.sin u| ≤ (25 / 64 : ℝ) ^ t := (abs_mul _ _).trans_le <|
      (mul_le_mul hu (Real.abs_sin_le_abs.trans hu) (abs_nonneg _)
        (by positivity)).trans_eq (by rw [← sq, h25])
    have hw : |1 - Real.cos u * Real.cos (leAlpha * s)| ≤ (25 / 64 : ℝ) ^ t / 2 :=
      (abs_one_sub_cos_mul_cos_le hzP hzN).trans_eq (by rw [h25])
    have hphi_sq : ∀ z : ℝ, |z| ≤ (5 / 8 : ℝ) ^ t → phi0 z ^ 2 ≤ (15 / 64 : ℝ) ^ t / 4 :=
      fun z hz ↦
        have hz2 : phi0 z ≤ (25 / 64 : ℝ) ^ t / 2 := (phi0_le_sq_div_two z).trans
          (by rw [← sq_abs]; linarith [pow_le_pow_left₀ (abs_nonneg _) hz 2, h25])
        have h625 : ((25 / 64 : ℝ) ^ t) ^ 2 ≤ (15 / 64 : ℝ) ^ t :=
          (pow_right_comm _ t 2).trans_le (pow_le_pow_left₀ (by norm_num) (by norm_num) t)
        by nlinarith [pow_le_pow_left₀ (phi0_nonneg z) hz2 2]
    have hF22 : scF₂₂ (3 / 10) k₂ ≤ 365 := by
      rw [scF₂₂_three_tenths, ← sq_abs (k₂ - 8)]
      linarith [(pow_le_pow_left₀ (abs_nonneg _) hk₂ 2).trans (by norm_num : (6 : ℝ) ^ 2 ≤ 36)]
    have hF22_nn : 0 ≤ scF₂₂ (3 / 10) k₂ := by rw [scF₂₂_three_tenths]; positivity
    rw [resTerm_def, show (3 / 4 - (3 / 10 : ℝ) / 2) = 3 / 5 by norm_num, scF₁₂_three_tenths]
    have ht1 : |u * Real.sin u * (Real.sin (leAlpha * s) / leAlpha)| ≤ 45 * (15 / 64 : ℝ) ^ t :=
      (abs_mul _ _).trans_le <| (mul_le_mul hus ((abs_sin_div_le leAlpha_pos s).trans hs)
        (abs_nonneg _) (by positivity)).trans_eq (by rw [mul_left_comm, hprod])
    have ht2 : |s * (1 - Real.cos u * Real.cos (leAlpha * s))| ≤ 45 / 2 * (15 / 64 : ℝ) ^ t :=
      (abs_mul _ _).trans_le <| (mul_le_mul hs hw (abs_nonneg _) (by positivity)).trans_eq
        (by rw [← hprod]; ring)
    have hp1 : |2 * 12 * (u * Real.sin u * (Real.sin (leAlpha * s) / leAlpha) +
        s * (1 - Real.cos u * Real.cos (leAlpha * s)))| ≤ 1620 * (15 / 64 : ℝ) ^ t := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      linarith [(abs_add_le _ _).trans (add_le_add ht1 ht2)]
    have hp2 : |scF₂₂ (3 / 10) k₂ / 2 *
        (phi0 (u + leAlpha * s) ^ 2 + phi0 (-u + leAlpha * s) ^ 2)| ≤ 92 * (15 / 64 : ℝ) ^ t := by
      rw [abs_of_nonneg (mul_nonneg (div_nonneg hF22_nn zero_le_two)
        (add_nonneg (sq_nonneg _) (sq_nonneg _)))]
      have h1 := hphi_sq (u + leAlpha * s) (hsc.1 ▸ hzP)
      have h2 := hphi_sq (-u + leAlpha * s) (hsc.2 ▸ hzN)
      nlinarith [show (0 : ℝ) ≤ (15 / 64 : ℝ) ^ t by positivity]
    exact (abs_add_le _ _).trans (by linarith)
  refine (abs_tsum_le_of_bound
    ((summable_resTerm (k₁ := 3 / 10) (by norm_num) hc_cl).comp_injective
      (add_left_injective 6)) ?_ (fun k ↦ hbd (k + 6))).trans ?_
  · simp_rw [pow_add, mul_comm ((15 / 64 : ℝ) ^ _) ((15 / 64 : ℝ) ^ 6), ← mul_assoc]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  · simp_rw [pow_add, show ∀ k : ℕ, 1712 * ((15 / 64 : ℝ) ^ k * (15 / 64 : ℝ) ^ 6) =
      (1712 * (15 / 64 : ℝ) ^ 6) * (15 / 64 : ℝ) ^ k by intro k; ring, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num : (15 / 64 : ℝ) < 1)]; norm_num

private def leW : ℕ → ℝ
  | 0 => 0
  | t + 1 => (3 / 5 : ℝ) * leW t + phi0 ((3 / 5 : ℝ) ^ t)

private lemma leW_bounds (t : ℕ) : 0 ≤ leW t ∧ leW t ≤ 2 := by
  induction t with
  | zero => simp [leW]
  | succ t ih =>
    have hsq : ((3 / 5 : ℝ) ^ t) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    exact ⟨add_nonneg (mul_nonneg (by norm_num) ih.1) (phi0_nonneg _),
      by rw [leW]; linarith [phi0_le_sq_div_two ((3 / 5 : ℝ) ^ t)]⟩

private lemma uTraj_three_fifths_approx {k₂ : ℝ} (hc_cl : |20 - k₂ / 2| ≤ 17) (t : ℕ) :
    |uTraj (3 / 5) (20 - k₂ / 2) leAlpha t - (3 / 5 : ℝ) ^ t| ≤ 2000 * leAlpha ^ 2 := by
  induction t with
  | zero => rw [uTraj_zero, pow_zero, sub_self, abs_zero]; positivity
  | succ t ih =>
    let u := uTraj (3 / 5) (20 - k₂ / 2) leAlpha t
    let s := sTraj (3 / 5) (20 - k₂ / 2) leAlpha t
    rw [uTraj_succ, pow_succ', show (3 / 5 : ℝ) * u +
        (20 - k₂ / 2) * leAlpha * Real.sin u * Real.sin (leAlpha * s) -
          (3 / 5 : ℝ) * (3 / 5 : ℝ) ^ t =
        (3 / 5 : ℝ) * (u - (3 / 5 : ℝ) ^ t) +
          (20 - k₂ / 2) * leAlpha * Real.sin u * Real.sin (leAlpha * s) by ring]
    have h1 : |(3 / 5 : ℝ) * (u - (3 / 5 : ℝ) ^ t)| ≤ 3 / 5 * (2000 * leAlpha ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]; exact mul_le_mul_of_nonneg_left ih (by norm_num)
    have hsin2 : |Real.sin (leAlpha * s)| ≤ 45 * leAlpha := Real.abs_sin_le_abs.trans <| by
      rw [abs_mul, abs_of_pos leAlpha_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_sTraj_three_fifths_le_45 hc_cl t) leAlpha_pos.le
    have h2a : |(20 - k₂ / 2) * leAlpha * Real.sin u| ≤ 17 * leAlpha := by
      rw [abs_mul, abs_mul, abs_of_pos leAlpha_pos]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hc_cl leAlpha_pos.le) (Real.abs_sin_le_one u)
        (abs_nonneg _) (mul_nonneg (by norm_num) leAlpha_pos.le)).trans_eq (mul_one _)
    have h2 : |(20 - k₂ / 2) * leAlpha * Real.sin u * Real.sin (leAlpha * s)| ≤
        765 * leAlpha ^ 2 := by
      rw [abs_mul]; exact (mul_le_mul h2a hsin2 (abs_nonneg _)
        (mul_nonneg (by norm_num) leAlpha_pos.le)).trans_eq (by ring)
    exact (abs_add_le _ _).trans (by linarith [sq_nonneg leAlpha])

private lemma cos_prod_three_fifths_sub_phi0_le {k₂ : ℝ} (hc_cl : |20 - k₂ / 2| ≤ 17) (t : ℕ) :
    |(1 - Real.cos (uTraj (3 / 5) (20 - k₂ / 2) leAlpha t) *
        Real.cos (leAlpha * sTraj (3 / 5) (20 - k₂ / 2) leAlpha t)) - phi0 ((3 / 5 : ℝ) ^ t)| ≤
      3020 * leAlpha ^ 2 := by
  let u := uTraj (3 / 5) (20 - k₂ / 2) leAlpha t
  let s := sTraj (3 / 5) (20 - k₂ / 2) leAlpha t
  let r := (3 / 5 : ℝ) ^ t; have hs := abs_sTraj_three_fifths_le_45 hc_cl t
  rw [phi0_def, show (1 - Real.cos u * Real.cos (leAlpha * s)) - (1 - Real.cos r) =
    (Real.cos r - Real.cos u) * Real.cos (leAlpha * s) +
      Real.cos r * (1 - Real.cos (leAlpha * s)) by ring]
  have h1 : |(Real.cos r - Real.cos u) * Real.cos (leAlpha * s)| ≤ 2000 * leAlpha ^ 2 := by
    rw [abs_mul]; exact (mul_le_mul ((Real.abs_cos_sub_cos_le r u).trans (by
      rw [abs_sub_comm]; exact uTraj_three_fifths_approx hc_cl t)) (Real.abs_cos_le_one _)
      (abs_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg leAlpha))).trans_eq (mul_one _)
  have hp : |1 - Real.cos (leAlpha * s)| ≤ 1020 * leAlpha ^ 2 := by
    rw [← phi0_def]
    refine (abs_phi0_le_sq_div_two (leAlpha * s)).trans ?_; rw [mul_pow, ← sq_abs s]
    nlinarith [(pow_le_pow_left₀ (abs_nonneg _) hs 2).trans (by norm_num : (45 : ℝ) ^ 2 ≤ 2025),
      sq_nonneg leAlpha]
  have h2 : |Real.cos r * (1 - Real.cos (leAlpha * s))| ≤ 1020 * leAlpha ^ 2 := by
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_cos_le_one r) hp (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact (abs_add_le _ _).trans (by linarith)

private lemma sTraj_three_fifths_approx {k₂ : ℝ} (hc_cl : |20 - k₂ / 2| ≤ 17) (t : ℕ) :
    |sTraj (3 / 5) (20 - k₂ / 2) leAlpha t - (20 - k₂ / 2) * leW t| ≤ 130000 * leAlpha ^ 2 := by
  induction t with
  | zero => rw [sTraj_zero, leW, mul_zero, sub_zero, abs_zero]; positivity
  | succ t ih =>
    let s := sTraj (3 / 5) (20 - k₂ / 2) leAlpha t
    let w := 1 - Real.cos (uTraj (3 / 5) (20 - k₂ / 2) leAlpha t) * Real.cos (leAlpha * s)
    rw [sTraj_succ, leW, show (3 / 5 : ℝ) * s + (20 - k₂ / 2) * w -
        (20 - k₂ / 2) * ((3 / 5 : ℝ) * leW t + phi0 ((3 / 5 : ℝ) ^ t)) =
      (3 / 5 : ℝ) * (s - (20 - k₂ / 2) * leW t) +
        (20 - k₂ / 2) * (w - phi0 ((3 / 5 : ℝ) ^ t)) by ring]
    have h1 : |(3 / 5 : ℝ) * (s - (20 - k₂ / 2) * leW t)| ≤ 3 / 5 * (130000 * leAlpha ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]; exact mul_le_mul_of_nonneg_left ih (by norm_num)
    have h2 : |(20 - k₂ / 2) * (w - phi0 ((3 / 5 : ℝ) ^ t))| ≤ 17 * (3020 * leAlpha ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul hc_cl (cos_prod_three_fifths_sub_phi0_le hc_cl t)
        (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (by linarith [sq_nonneg leAlpha])

private lemma abs_sin_sub_le_cube (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_le]
    exact ⟨by linarith [Real.sin_ge_sub_cube hx], by linarith [Real.sin_le hx, pow_nonneg hx 3]⟩
  · have hx' : 0 ≤ -x := by linarith
    have h := Real.sin_ge_sub_cube hx'; have h2 := Real.sin_le hx'
    rw [Real.sin_neg] at h h2; rw [abs_of_neg hx, abs_le]
    exact ⟨by linarith [pow_nonneg hx' 3], by linarith [pow_nonneg hx' 3]⟩

private def resLim (k₂ : ℝ) (t : ℕ) : ℝ :=
  24 * (20 - k₂ / 2) * (leW t * ((3 / 5 : ℝ) ^ t * Real.sin ((3 / 5 : ℝ) ^ t) +
    phi0 ((3 / 5 : ℝ) ^ t))) + scF₂₂ (3 / 10) k₂ * phi0 ((3 / 5 : ℝ) ^ t) ^ 2

private lemma resTerm_sub_resLim_le {k₂ : ℝ} (hc_cl : |20 - k₂ / 2| ≤ 17) (hk₂ : |k₂ - 8| ≤ 6)
    (t : ℕ) : |resTerm (3 / 10) k₂ leAlpha t - resLim k₂ t| ≤ 1 / 50 := by
  let c := 20 - k₂ / 2; let u := uTraj (3 / 5) c leAlpha t; let s := sTraj (3 / 5) c leAlpha t
  let r := (3 / 5 : ℝ) ^ t; let cw := c * leW t
  have hsc := scTraj_pos_neg_eq_usTraj (3 / 5) c leAlpha t
  have hzP := scTraj_abs_le_five_eighths (c_cl := c) hc_cl (by norm_num : |(1 : ℝ)| ≤ 1) t
  have hzN := scTraj_abs_le_five_eighths (c_cl := c) hc_cl (by norm_num : |(-1 : ℝ)| ≤ 1) t
  have h58 : (5 / 8 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hs_bd : |s| ≤ 45 := abs_sTraj_three_fifths_le_45 hc_cl t
  have hu_ap := uTraj_three_fifths_approx hc_cl t; have hs_ap := sTraj_three_fifths_approx hc_cl t
  have hW_bd := leW_bounds t; have hu1 : |u| ≤ 1 := (abs_uTraj_le_of_sc hzP hzN).trans h58
  have hcW : |cw| ≤ 34 := (abs_mul _ _).trans_le <| by
    rw [abs_of_nonneg hW_bd.1]
    exact (mul_le_mul hc_cl hW_bd.2 hW_bd.1 (by norm_num)).trans_eq (by norm_num)
  have hsin_diff : |Real.sin (leAlpha * s) / leAlpha - cw| ≤ 150000 * leAlpha ^ 2 := by
    rw [show Real.sin (leAlpha * s) / leAlpha - cw =
      (Real.sin (leAlpha * s) - leAlpha * s) / leAlpha + (s - cw) by
      field_simp [leAlpha_pos.ne']; ring]
    have h1 : |(Real.sin (leAlpha * s) - leAlpha * s) / leAlpha| ≤ 16000 * leAlpha ^ 2 := by
      rw [abs_div, abs_of_pos leAlpha_pos, div_le_iff₀ leAlpha_pos]
      refine (abs_sin_sub_le_cube (leAlpha * s)).trans ?_
      rw [abs_mul, abs_of_pos leAlpha_pos, mul_pow]
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) hs_bd 3, pow_nonneg leAlpha_pos.le 3]
    exact (abs_add_le _ _).trans (by linarith [sq_nonneg leAlpha])
  have husin_diff : |u * Real.sin u - r * Real.sin r| ≤ 4000 * leAlpha ^ 2 :=
    (abs_mul_sub_mul_bd hu_ap hu1 ((Real.abs_sin_sub_sin_le u r).trans hu_ap)
      (Real.abs_sin_le_one r)).trans (by linarith [sq_nonneg leAlpha])
  have hp1 : |u * Real.sin u * (Real.sin (leAlpha * s) / leAlpha) - cw * (r * Real.sin r)| ≤
      300000 * leAlpha ^ 2 := by
    rw [show cw * (r * Real.sin r) = (r * Real.sin r) * cw by ring]
    have hus1 : |u * Real.sin u| ≤ 1 := by
      rw [abs_mul]; nlinarith [Real.abs_sin_le_one u, abs_nonneg u, abs_nonneg (Real.sin u)]
    exact (abs_mul_sub_mul_bd husin_diff hus1 hsin_diff hcW).trans
      (by linarith [sq_nonneg leAlpha])
  have hp2 : |s * (1 - Real.cos u * Real.cos (leAlpha * s)) - cw * phi0 r| ≤
      210000 * leAlpha ^ 2 :=
    (abs_mul_sub_mul_bd hs_ap hs_bd (cos_prod_three_fifths_sub_phi0_le hc_cl t)
      (show |phi0 r| ≤ 1 / 2 from (abs_phi0_le_sq_div_two r).trans (by nlinarith))).trans
      (by linarith [sq_nonneg leAlpha])
  have hp3 : |(phi0 (u + leAlpha * s) ^ 2 + phi0 (-u + leAlpha * s) ^ 2) / 2 - phi0 r ^ 2| ≤
      46 * leAlpha := by
    have h2000 : 2000 * leAlpha ^ 2 ≤ leAlpha := by rw [leAlpha_eq]; norm_num
    have hls : |leAlpha * s| ≤ 45 * leAlpha := by
      rw [abs_mul, abs_of_pos leAlpha_pos]; nlinarith [leAlpha_pos.le]
    have hr_abs : |r| ≤ 1 := by rwa [abs_of_nonneg hr0]
    have hb : ∀ z : ℝ, |z| ≤ 1 → |z - r| ≤ 46 * leAlpha →
        |phi0 z ^ 2 - phi0 r ^ 2| ≤ 46 * leAlpha :=
      fun z hz hdz ↦ (abs_phi0_sq_sub_le le_rfl hz hr_abs).trans (by linarith)
    have hb1 := hb (u + leAlpha * s) (hsc.1 ▸ hzP.trans h58) (by
      rw [show (u + leAlpha * s) - r = (u - r) + leAlpha * s by ring]
      exact (abs_add_le _ _).trans (by linarith))
    have hb2 := hb (u - leAlpha * s) (by
      rw [show u - leAlpha * s = -(-u + leAlpha * s) by ring, abs_neg, ← hsc.2]
      exact hzN.trans h58) (by
      rw [show (u - leAlpha * s) - r = (u - r) - leAlpha * s by ring]
      exact (abs_sub _ _).trans (by linarith))
    have hpn : phi0 (-u + leAlpha * s) = phi0 (u - leAlpha * s) := by
      rw [phi0_def, phi0_def, show -u + leAlpha * s = -(u - leAlpha * s) by ring, Real.cos_neg]
    rw [hpn, show (phi0 (u + leAlpha * s) ^ 2 + phi0 (u - leAlpha * s) ^ 2) / 2 - phi0 r ^ 2 =
        ((phi0 (u + leAlpha * s) ^ 2 - phi0 r ^ 2) +
          (phi0 (u - leAlpha * s) ^ 2 - phi0 r ^ 2)) / 2 by ring,
      abs_div, abs_two, div_le_iff₀ zero_lt_two]
    linarith [(abs_add_le _ _).trans (add_le_add hb1 hb2)]
  have hF22 : |scF₂₂ (3 / 10) k₂| ≤ 365 := by
    rw [scF₂₂_three_tenths, abs_of_nonneg (by positivity), ← sq_abs (k₂ - 8)]
    linarith [(pow_le_pow_left₀ (abs_nonneg _) hk₂ 2).trans (by norm_num : (6 : ℝ) ^ 2 ≤ 36)]
  dsimp only [resLim]
  rw [resTerm_def, show (3 / 4 - (3 / 10 : ℝ) / 2) = 3 / 5 by norm_num, scF₁₂_three_tenths,
    show 2 * 12 * (u * Real.sin u * (Real.sin (leAlpha * s) / leAlpha) +
          s * (1 - Real.cos u * Real.cos (leAlpha * s))) +
        scF₂₂ (3 / 10) k₂ / 2 * (phi0 (u + leAlpha * s) ^ 2 + phi0 (-u + leAlpha * s) ^ 2) -
        (24 * c * (leW t * (r * Real.sin r + phi0 r)) + scF₂₂ (3 / 10) k₂ * phi0 r ^ 2) =
      24 * ((u * Real.sin u * (Real.sin (leAlpha * s) / leAlpha) - cw * (r * Real.sin r)) +
          (s * (1 - Real.cos u * Real.cos (leAlpha * s)) - cw * phi0 r)) +
        scF₂₂ (3 / 10) k₂ *
          ((phi0 (u + leAlpha * s) ^ 2 + phi0 (-u + leAlpha * s) ^ 2) / 2 - phi0 r ^ 2) by
      dsimp [cw, c]; ring]
  have hnum : 24 * (300000 * leAlpha ^ 2 + 210000 * leAlpha ^ 2) + 365 * (46 * leAlpha) ≤ 1 / 50 :=
    by rw [leAlpha_eq]; norm_num
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
  linarith [(abs_add_le _ _).trans (add_le_add hp1 hp2),
    mul_le_mul hF22 hp3 (abs_nonneg _) (by positivity)]

private def leL (t : ℕ) : ℝ :=
  leW t * ((3 / 5 : ℝ) ^ t * Real.sin ((3 / 5 : ℝ) ^ t) + phi0 ((3 / 5 : ℝ) ^ t))
private def lePhi0Lb (x : ℝ) : ℝ := x ^ 2 / 2 - x ^ 4 / 24
private def leWLb : ℕ → ℝ | 0 => 0 | t + 1 => (3 / 5 : ℝ) * leWLb t + lePhi0Lb ((3 / 5 : ℝ) ^ t)
private def leWUb : ℕ → ℝ | 0 => 0 | t + 1 => (3 / 5 : ℝ) * leWUb t + ((3 / 5 : ℝ) ^ t) ^ 2 / 2

private lemma sum_range_six (f : ℕ → ℝ) :
    ∑ t ∈ Finset.range 6, f t = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

private lemma sum_leL_bounds :
    (7 / 20 : ℝ) ≤ ∑ t ∈ Finset.range 6, leL t ∧ ∑ t ∈ Finset.range 6, leL t ≤ 2 / 5 := by
  have hW_bd : ∀ t : ℕ, 0 ≤ leWLb t ∧ leWLb t ≤ leW t ∧ leW t ≤ leWUb t := fun t ↦ by
    induction t with
    | zero => simp [leWLb, leW, leWUb]
    | succ t ih =>
      have hr0 : 0 ≤ (3 / 5 : ℝ) ^ t := by positivity
      have hr1 : (3 / 5 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hplb := phi0_ge_sq_div_two_sub_fourth hr0 (by linarith)
      have hpub := phi0_le_sq_div_two ((3 / 5 : ℝ) ^ t)
      rw [leWLb, leW, leWUb]; dsimp [lePhi0Lb] at hplb ⊢
      exact ⟨by nlinarith [mul_le_mul hr1 hr1 hr0 zero_le_one], by linarith, by linarith⟩
  let gLb : ℕ → ℝ := fun t ↦ let r := (3 / 5 : ℝ) ^ t; r * (r - r ^ 3 / 6) + lePhi0Lb r
  let gUb : ℕ → ℝ := fun t ↦ let r := (3 / 5 : ℝ) ^ t; r * r + r ^ 2 / 2
  have hL_bd : ∀ t : ℕ, leWLb t * gLb t ≤ leL t ∧ leL t ≤ leWUb t * gUb t := fun t ↦ by
    have hr0 : 0 ≤ (3 / 5 : ℝ) ^ t := by positivity
    have hr1 : (3 / 5 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsq : ((3 / 5 : ℝ) ^ t) ^ 2 ≤ 1 := by nlinarith
    have hsub : 0 ≤ (3 / 5 : ℝ) ^ t - ((3 / 5 : ℝ) ^ t) ^ 3 / 6 := by
      nlinarith [sq_nonneg ((3 / 5 : ℝ) ^ t)]
    have hglb_nn : 0 ≤ gLb t := by
      dsimp [gLb, lePhi0Lb]; nlinarith [sq_nonneg ((3 / 5 : ℝ) ^ t), mul_nonneg hr0 hsub]
    have hg_le : gLb t ≤ (3 / 5 : ℝ) ^ t * Real.sin ((3 / 5 : ℝ) ^ t) + phi0 ((3 / 5 : ℝ) ^ t) ∧
        (3 / 5 : ℝ) ^ t * Real.sin ((3 / 5 : ℝ) ^ t) + phi0 ((3 / 5 : ℝ) ^ t) ≤ gUb t :=
      ⟨add_le_add (mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube hr0) hr0)
          (phi0_ge_sq_div_two_sub_fourth hr0 (by linarith)),
        add_le_add (mul_le_mul_of_nonneg_left (Real.sin_le hr0) hr0) (phi0_le_sq_div_two _)⟩
    have hWb := hW_bd t
    exact ⟨mul_le_mul hWb.2.1 hg_le.1 hglb_nn (hWb.1.trans hWb.2.1),
      mul_le_mul hWb.2.2 hg_le.2 (hglb_nn.trans hg_le.1) ((hWb.1.trans hWb.2.1).trans hWb.2.2)⟩
  refine ⟨le_trans (by rw [sum_range_six]; norm_num [leWLb, lePhi0Lb, gLb])
      (Finset.sum_le_sum fun t _ ↦ (hL_bd t).1),
    (Finset.sum_le_sum fun t _ ↦ (hL_bd t).2).trans
      (by rw [sum_range_six]; norm_num [leWUb, gUb])⟩

private lemma sum_phi0_sq_le : ∑ t ∈ Finset.range 6, phi0 ((3 / 5 : ℝ) ^ t) ^ 2 ≤ 288 / 1000 := by
  refine (Finset.sum_le_sum fun t _ ↦
    pow_le_pow_left₀ (phi0_nonneg _) (phi0_le_sq_div_two ((3 / 5 : ℝ) ^ t)) 2).trans ?_
  rw [sum_range_six]; norm_num

private lemma tsum_resTerm_three_fifths_sub_linK_bound {k₂ : ℝ} (hc_cl : |20 - k₂ / 2| ≤ 17)
    (hk₂ : |k₂ - 8| ≤ 6) :
    |(∑' t : ℕ, resTerm (3 / 10) k₂ leAlpha t - ∑' t : ℕ, resTerm (3 / 10) 8 leAlpha t) -
      ((-12 * (k₂ - 8)) * ∑ t ∈ Finset.range 6, leL t +
        (5 / 4 : ℝ) * (k₂ - 8) ^ 2 * ∑ t ∈ Finset.range 6, phi0 ((3 / 5 : ℝ) ^ t) ^ 2)| ≤
      26 / 25 := by
  rw [← (summable_resTerm (k₁ := 3 / 10) (by norm_num) hc_cl).sum_add_tsum_nat_add 6,
    ← (summable_resTerm (k₁ := 3 / 10) (by norm_num)
      (by norm_num : |20 - (8 : ℝ) / 2| ≤ 17)).sum_add_tsum_nat_add 6]
  have hlim_eq : ∑ t ∈ Finset.range 6, resLim k₂ t - ∑ t ∈ Finset.range 6, resLim 8 t =
      (-12 * (k₂ - 8)) * ∑ t ∈ Finset.range 6, leL t +
        (5 / 4 : ℝ) * (k₂ - 8) ^ 2 * ∑ t ∈ Finset.range 6, phi0 ((3 / 5 : ℝ) ^ t) ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp [resLim, leL]; rw [scF₂₂_three_tenths, scF₂₂_three_tenths]; ring
  have hd : ∀ m, |20 - m / 2| ≤ 17 → |m - 8| ≤ 6 →
      |∑ t ∈ Finset.range 6, resTerm (3 / 10) m leAlpha t - ∑ t ∈ Finset.range 6, resLim m t| ≤
        6 * (1 / 50 : ℝ) :=
    fun m hm1 hm2 ↦ by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun t _ ↦ resTerm_sub_resLim_le hm1 hm2 t).trans_eq (by simp)
  have hd1 := hd k₂ hc_cl hk₂; have hd0 := hd 8 (by norm_num) (by norm_num)
  have ht1 := resTerm_three_fifths_tail_le hc_cl hk₂
  have ht0 := resTerm_three_fifths_tail_le (k₂ := 8) (by norm_num) (by norm_num)
  rw [← hlim_eq]
  set s1 := ∑ t ∈ Finset.range 6, resTerm (3 / 10) k₂ leAlpha t
  set s0 := ∑ t ∈ Finset.range 6, resTerm (3 / 10) 8 leAlpha t
  set r1 := ∑' k : ℕ, resTerm (3 / 10) k₂ leAlpha (k + 6)
  set r0 := ∑' k : ℕ, resTerm (3 / 10) 8 leAlpha (k + 6)
  set l1 := ∑ t ∈ Finset.range 6, resLim k₂ t; set l0 := ∑ t ∈ Finset.range 6, resLim 8 t
  rw [show (s1 + r1) - (s0 + r0) - (l1 - l0) = ((s1 - l1) - (s0 - l0)) + (r1 - r0) by ring]
  exact (abs_add_le _ _).trans
    (by linarith only [abs_sub (s1 - l1) (s0 - l0), abs_sub r1 r0, hd1, hd0, ht1, ht0])

private lemma costFun_three_tenths_sub_linK {D₀ k₂ : ℝ} (hD₀ : 0 < D₀)
    (hc_cl : |20 - k₂ / 2| ≤ 17) :
    costFun (leMu0 D₀) leA leB leC leQ leR (lePhi D₀)
        (Matrix.fromCols ((3 / 10 : ℝ) • 1) (k₂ • 1)) -
      costFun (leMu0 D₀) leA leB leC leQ leR (lePhi D₀) (linK leA leB leC leQ leR) =
      leAlpha ^ 2 * D₀ ^ 2 *
        (∑' t : ℕ, resTerm (3 / 10) k₂ leAlpha t - ∑' t : ℕ, resTerm (3 / 10) 8 leAlpha t) := by
  let K₂ : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromCols ((3 / 10 : ℝ) • 1) (k₂ • 1)
  have hK₂_1 : K₂ 0 (Sum.inl 0) = 3 / 10 := by simp [K₂]
  have hK₂_2 : K₂ 0 (Sum.inr 0) = k₂ := by simp [K₂]
  have hlin_1 : linK leA leB leC leQ leR 0 (Sum.inl 0) = 3 / 10 := by rw [leLinK_eq]; simp
  have hlin_2 : linK leA leB leC leQ leR 0 (Sum.inr 0) = 8 := by rw [leLinK_eq]; simp
  have hc2 := costFun_leMu0_eq hD₀ K₂ (by rw [hK₂_1]; norm_num) (by rw [hK₂_2]; exact hc_cl)
  have hclin := costFun_leMu0_eq hD₀ (linK leA leB leC leQ leR)
    (by rw [hlin_1]; norm_num) (by rw [hlin_2]; norm_num)
  rw [hK₂_1, hK₂_2, scP₁_three_tenths] at hc2
  rw [hlin_1, hlin_2, scP₁_three_tenths] at hclin; rw [hc2, hclin]; ring

/-- Refutation of Theorem 4.7(b) (`arxiv.tex:498`): for any positive prefactors `c_ℓ, c_ℓ'`,
there exist a 1D system, feature map, and initial distribution satisfying all standing and
Theorem 4.7(b) hypotheses (`arxiv.tex:493-494`) for which every `δ > 0` with
`Lambda (linK A B C Q R) δ ⊆ Omega A B C c₁ ρ₁ c₂` forces `δ ≤ 2 / 5` yet there is
`K_better ∈ Omega A B C c₁ ρ₁ c₂` strictly outperforming every
`K ∈ Lambda (linK A B C Q R) (δ / 3)`. -/
theorem thm_landscape_part_b_counterexample :
    ∀ {c_ℓ c_ℓ' : ℝ}, 0 < c_ℓ → 0 < c_ℓ' →
      ∃ (A B C Q R : Matrix (Fin 1) (Fin 1) ℝ)
        (φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (μ₀ : Measure (EuclideanSpace ℝ (Fin 1)))
        (ℓ ℓ' D₀ σ_x σ c₁Lin ρ₁Lin c₂Lin c₁ ρ₁ c₂ : ℝ),
        FeatureAssump φ ℓ ℓ' ∧ CostAssump B Q R σ ∧ InitDistrAssump μ₀ φ D₀ σ_x ∧
        InitAssump A B ∧ 1 ≤ c₁Lin ∧ ρ₁Lin ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 ≤ c₂Lin ∧
        linK A B C Q R ∈ Omega A B C c₁Lin ρ₁Lin c₂Lin ∧
        2 * c₁Lin ≤ c₁ ∧ (ρ₁Lin + 1) / 2 ≤ ρ₁ ∧ ρ₁ < 1 ∧ 2 * c₂Lin ≤ c₂ ∧
        1 ≤ c₁ ∧ 1 ≤ c₂ ∧
        ℓ ≤ c_ℓ * ((1 - ρ₁) ^ 7 * (σ_x * σ) ^ 2 /
          ((c₁ + c₂) * c₂ * c₁ ^ 7 * (1 + Gamma A B C Q R) ^ 8 * D₀ ^ 3)) ∧
        ℓ' ≤ c_ℓ' * ((1 - ρ₁) ^ 8 * (σ_x * σ) ^ 2 /
          ((c₁ + c₂) ^ 2 * c₂ ^ 2 * c₁ ^ 16 * (1 + Gamma A B C Q R) ^ 6 * D₀ ^ 4)) ∧
        (∀ δ : ℝ, 0 < δ → Lambda (linK A B C Q R) δ ⊆ Omega A B C c₁ ρ₁ c₂ →
          ∃ K_better ∈ Omega A B C c₁ ρ₁ c₂,
            ∀ K ∈ Lambda (linK A B C Q R) (δ / 3),
              costFun μ₀ A B C Q R φ K_better < costFun μ₀ A B C Q R φ K) := by
  intro c_ℓ c_ℓ' hc_ℓ hc_ℓ'
  let kCos : ℝ := 1 - Real.cos 1
  have hpow4 : 0 < (leAlpha * kCos) ^ 4 :=
    pow_pos (mul_pos leAlpha_pos (sub_pos.mpr ceCos_one_lt)) 4
  let p₁ : ℝ :=
    c_ℓ * ((1 - (4 / 5 : ℝ)) ^ 7 * (leAlpha * kCos) ^ 4 / ((2 + 32) * 32 * 2 ^ 7 * (1 + 20) ^ 8))
  let p₂ : ℝ := c_ℓ' * ((1 - (4 / 5 : ℝ)) ^ 8 * (leAlpha * kCos) ^ 4 /
    ((2 + 32) ^ 2 * 32 ^ 2 * 2 ^ 16 * (1 + 20) ^ 6))
  have hp1 : 0 < p₁ := mul_pos hc_ℓ (div_pos (mul_pos (by norm_num) hpow4) (by norm_num))
  have hp2 : 0 < p₂ := mul_pos hc_ℓ' (div_pos (mul_pos (by norm_num) hpow4) (by norm_num))
  let D₀ : ℝ := max 1 (max (leAlpha / p₁) (leAlpha / p₂))
  have hD₀_pos : 0 < D₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨leA, leB, leC, leQ, leR, lePhi D₀, leMu0 D₀, leAlpha, leAlpha / D₀, D₀,
    (leAlpha * kCos * D₀) ^ 2, 1, 1, 3 / 5, 16, 2, 4 / 5, 32,
    leFeatureAssump hD₀_pos, leCostAssump, leInitDistrAssump hD₀_pos, leInitAssump,
    le_rfl, ⟨by norm_num, by norm_num⟩, by norm_num, leLinK_mem_omega, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, fun δ hδ hsub ↦ ?_⟩
  · have hm1 : leAlpha ≤ p₁ * D₀ := ((div_le_iff₀ hp1).mp
      ((le_max_left (leAlpha / p₁) (leAlpha / p₂)).trans (le_max_right 1 _))).trans_eq
      (mul_comm _ _)
    rw [leGamma_eq]; refine hm1.trans_eq ?_; dsimp [p₁]; field_simp [hD₀_pos.ne']
  · have hm2 : leAlpha ≤ p₂ * D₀ := ((div_le_iff₀ hp2).mp
      ((le_max_right (leAlpha / p₁) (leAlpha / p₂)).trans (le_max_right 1 _))).trans_eq
      (mul_comm _ _)
    rw [leGamma_eq]; refine ((div_le_iff₀ hD₀_pos).mpr hm2).trans_eq ?_
    dsimp [p₂]; field_simp [hD₀_pos.ne']
  · have hδ_le := le_delta_le_two_fifths hδ hsub
    refine ⟨leKBetter, leKBetter_mem_omega, fun K hK ↦ ?_⟩
    have hK_sq :
        (K 0 (Sum.inl 0) - 3 / 10) ^ 2 + (K 0 (Sum.inr 0) - 8) ^ 2 ≤ (2 / 15 : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _)
        ((mem_lambda_iff.mp hK).trans (by linarith : δ / 3 ≤ 2 / 15)) 2
      rw [frobenius_norm_sq_eq_k1_add_k2, k1_sub, k2_sub, k1_linK, k2_linK, leLinK1_eq,
        leLinK2_eq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul] at hsq
      simpa [Fintype.sum_unique, k1_apply, k2_apply, Fin.default_eq_zero, ← sq] using hsq
    have hbd : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ (2 / 15 : ℝ) ^ 2 → |a| ≤ 2 / 15 := fun a b h ↦
      (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rw [sq_abs]; linarith [sq_nonneg b])
    have hk₁ := hbd _ _ hK_sq
    have hk₂ := hbd (K 0 (Sum.inr 0) - 8) (K 0 (Sum.inl 0) - 3 / 10) (by linarith only [hK_sq])
    have hL := sum_leL_bounds; have hP := sum_phi0_sq_le
    have hbetter_res : ∑' t : ℕ, resTerm (3 / 10) 14 leAlpha t -
        ∑' t : ℕ, resTerm (3 / 10) 8 leAlpha t ≤ -4 := by
      linarith [(abs_le.mp
        (tsum_resTerm_three_fifths_sub_linK_bound (k₂ := 14) (by norm_num) (by norm_num))).2]
    have hc_cl2 := abs_c_cl_le_seventeen (hk₂.trans (by norm_num))
    have hK0_res : -2 ≤ ∑' t : ℕ, resTerm (3 / 10) (K 0 (Sum.inr 0)) leAlpha t -
        ∑' t : ℕ, resTerm (3 / 10) 8 leAlpha t := by
      have hb := (abs_le.mp (tsum_resTerm_three_fifths_sub_linK_bound (k₂ := K 0 (Sum.inr 0))
        hc_cl2 (hk₂.trans (by norm_num)))).1
      have hS_nn : 0 ≤ ∑ t ∈ Finset.range 6, leL t := by linarith
      have habs : |(-12 * (K 0 (Sum.inr 0) - 8)) * ∑ t ∈ Finset.range 6, leL t| ≤
          12 * (2 / 15 : ℝ) * (2 / 5) := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_of_nonneg hS_nn]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hk₂ (by norm_num)) hL.2 hS_nn (by norm_num)
      have h2 : 0 ≤ (5 / 4 : ℝ) * (K 0 (Sum.inr 0) - 8) ^ 2 *
          ∑ t ∈ Finset.range 6, phi0 ((3 / 5 : ℝ) ^ t) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ sq_nonneg _)
      linarith [(abs_le.mp habs).1]
    have hk2_eq : k2 K = (K 0 (Sum.inr 0)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [k2_apply]
    have hKK₀ := costFun_sub_K_K0_ge hD₀_pos hk₁ hk₂
    have hpos : 0 < leAlpha ^ 2 * D₀ ^ 2 :=
      mul_pos (sq_pos_of_pos leAlpha_pos) (sq_pos_of_pos hD₀_pos)
    have hdiff_better : costFun (leMu0 D₀) leA leB leC leQ leR (lePhi D₀) leKBetter -
        costFun (leMu0 D₀) leA leB leC leQ leR (lePhi D₀) (linK leA leB leC leQ leR) ≤
        -4 * leAlpha ^ 2 * D₀ ^ 2 := by
      rw [leKBetter_def, costFun_three_tenths_sub_linK hD₀_pos (by norm_num)]
      exact (mul_le_mul_of_nonneg_left hbetter_res hpos.le).trans_eq (by ring)
    have hdiff_K₀ : -2 * leAlpha ^ 2 * D₀ ^ 2 ≤
        costFun (leMu0 D₀) leA leB leC leQ leR (lePhi D₀)
          (Matrix.fromCols ((3 / 10 : ℝ) • 1) (k2 K)) -
          costFun (leMu0 D₀) leA leB leC leQ leR (lePhi D₀) (linK leA leB leC leQ leR) := by
      rw [hk2_eq, costFun_three_tenths_sub_linK hD₀_pos hc_cl2]
      exact (mul_le_mul_of_nonneg_left hK0_res hpos.le).trans_eq' (by ring)
    linarith only [hKK₀, hdiff_better, hdiff_K₀, hpos]

end Papers.arxiv_2303_08431

end
end
