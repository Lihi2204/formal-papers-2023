module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Karim Lounici, Grégoire Pacreau, "Robust covariance estimation with missing values and cell-wise
contamination", arXiv:2306.00752 (v3), https://arxiv.org/abs/2306.00752. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_00752.MissingValuesUpperBound

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Heterogeneous Missingness Weak-Variance Quadratic-Form Bounds (Appendix F.2)

Formalization of Lemma 4 (`main.tex:883-928`, the second lemma of Appendix F.2
`\label{proof:heterogeneous}`) in `arXiv:2306.00752v3`, establishing the directional fourth-moment
weak-variance bounds for `diag(Y Yᵀ)` and `off(Y Yᵀ)` under heterogeneous MAR missingness, together
with the Gaussian scaling counterexample (`not_integral_inner_diagPart_outerProd_sq_le_linear_norm`)
refuting the missing exponent on `‖Σ‖` in `main.tex:887`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.00752».integral_inner_diagPart_outerProd_sq_le`
* `Papers.«arxiv-2306.00752».not_integral_inner_diagPart_outerProd_sq_le_linear_norm`
* `Papers.«arxiv-2306.00752».integral_inner_offDiag_outerProd_sq_le`

## Source correspondence

* Appendix F.2 (`\label{proof:heterogeneous}`), Lemma 4 (`main.tex:883-928`):
  `integral_inner_diagPart_outerProd_sq_le`,
  `not_integral_inner_diagPart_outerProd_sq_le_linear_norm`,
  `integral_inner_offDiag_outerProd_sq_le`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2306_00752

/-! ### Section 1: Private Moment, Bernoulli, and Gaussian Helpers -/

section PrivateHelpers
variable {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}

private lemma proj_meas_m (j : Fin p) :
    Measurable (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin p) → ℝ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable

private lemma memLp_coord_m {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin p)}
    (hX : MemLp X 2 μ) (j : Fin p) : MemLp (fun ω ↦ X ω j) 2 μ := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hX

private lemma memLp_inner_sq_two_m {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} {K : ℝ} (hX : IsSubgaussianCovVec X μ K)
    (v : EuclideanSpace ℝ (Fin p)) : MemLp (fun ω ↦ ⟪X ω, v⟫_ℝ ^ 2) 2 μ := by
  have hm : AEStronglyMeasurable (fun ω ↦ ⟪X ω, v⟫_ℝ) μ := by
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ v).continuous.comp_aestronglyMeasurable hX.2.1.aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm ((continuous_pow 2).comp_aestronglyMeasurable hm)).mpr <|
    (((hX.2.2.2 v).1.memLp two_pos hm 4).integrable_norm_pow (by norm_num)).congr
      (.of_forall fun _ ↦ by
        dsimp only; rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
          show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs])

private lemma memLp_coord_sq_two_m {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} {K : ℝ} (hX : IsSubgaussianCovVec X μ K) (j : Fin p) :
    MemLp (fun ω ↦ (X ω j) ^ 2) 2 μ :=
  (memLp_inner_sq_two_m hX (EuclideanSpace.single j (1 : ℝ))).ae_eq
    (.of_forall fun _ ↦ by simp [EuclideanSpace.inner_single_right])

private lemma integrable_coord_sq_mul_sq_m {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} {K : ℝ} (hX : IsSubgaussianCovVec X μ K) (j k : Fin p) :
    Integrable (fun ω ↦ (X ω j) ^ 2 * (X ω k) ^ 2) μ :=
  (memLp_coord_sq_two_m hX j).integrable_mul (memLp_coord_sq_two_m hX k)

private lemma integrable_coord_four_prod_m {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} {K : ℝ} (hX : IsSubgaussianCovVec X μ K)
    (a b c e : Fin p) : Integrable (fun ω ↦ X ω a * X ω b * X ω c * X ω e) μ := by
  have h2 (r s : Fin p) : MemLp (fun ω ↦ X ω r * X ω s) 2 μ :=
    (memLp_two_iff_integrable_sq_norm ((memLp_coord_m hX.2.1 r).aestronglyMeasurable.mul
      (memLp_coord_m hX.2.1 s).aestronglyMeasurable)).mpr
      ((integrable_coord_sq_mul_sq_m hX r s).congr (.of_forall fun ω ↦ by
        change (X ω r) ^ 2 * (X ω s) ^ 2 = ‖X ω r * X ω s‖ ^ 2
        rw [Real.norm_eq_abs, sq_abs, mul_pow]))
  exact ((h2 a b).integrable_mul (h2 c e)).congr (.of_forall fun ω ↦ by
    change (X ω a * X ω b) * (X ω c * X ω e) = _; ring)

private lemma integral_mul_le_sqrt_mul_sqrt_m {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, f ω * g ω ∂μ ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ) := by
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    Real.HolderConjugate.two_two (ae_of_all _ fun _ ↦ abs_nonneg _)
    (ae_of_all _ fun _ ↦ abs_nonneg _) (by rw [ENNReal.ofReal_ofNat]; exact hf.abs)
    (by rw [ENNReal.ofReal_ofNat]; exact hg.abs)
  exact (integral_mono (hf.integrable_mul hg) (hf.abs.integrable_mul hg.abs) fun ω ↦ by
    change f ω * g ω ≤ |f ω| * |g ω|; rw [← abs_mul]; exact le_abs_self _).trans
      (hcs.trans_eq (by simp only [Real.rpow_two, sq_abs, Real.sqrt_eq_rpow, one_div]))

private lemma integral_coord_sq_mul_sq_le_norm_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} {K : ℝ} (hX : IsSubgaussianCovVec X μ K) (j k : Fin p) :
    ∫ ω, (X ω j) ^ 2 * (X ω k) ^ 2 ∂μ ≤ 2 * K ^ 4 * ‖TauCeti.covMatrix (μ.map X)‖ ^ 2 := by
  have hnn (r : Fin p) : 0 ≤ TauCeti.covMatrix (μ.map X) r r := by
    rw [covMatrix_map_apply_eq_integral_mul hX.2.1 hX.2.2.1 r r]
    exact integral_nonneg fun _ ↦ mul_self_nonneg _
  have hle (r : Fin p) : TauCeti.covMatrix (μ.map X) r r ≤ ‖TauCeti.covMatrix (μ.map X)‖ := by
    simpa only [Real.norm_of_nonneg (hnn r)] using
      Matrix.norm_apply_le_l2_opNorm (TauCeti.covMatrix (μ.map X)) r r
  have hprod : TauCeti.covMatrix (μ.map X) j j * TauCeti.covMatrix (μ.map X) k k ≤
      ‖TauCeti.covMatrix (μ.map X)‖ ^ 2 := by
    rw [sq]; exact mul_le_mul (hle j) (hle k) (hnn k) (norm_nonneg _)
  linarith [hX.integral_coord_sq_mul_sq_le j k,
    mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2 * K ^ 4 by positivity)]

private lemma delta_bounds_m {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : Ω → EuclideanSpace ℝ (Fin p)} {δ : Fin p → ℝ}
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1)
    (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ j) (j : Fin p) : 0 ≤ δ j ∧ δ j ≤ 1 := by
  refine ⟨hd_mean j ▸ integral_nonneg_of_ae ((hd_bool j).mono fun _ h ↦ by
      change (0 : ℝ) ≤ _; rcases h with h | h <;> linarith), ?_⟩
  rw [← hd_mean j]; by_cases hint : Integrable (fun ω ↦ d ω j) μ
  · simpa only [integral_const, probReal_univ, one_smul] using integral_mono_ae hint
      (integrable_const (1 : ℝ)) ((hd_bool j).mono fun _ h ↦ by
        change _ ≤ (1 : ℝ); rcases h with h | h <;> linarith)
  · rw [integral_undef hint]; exact zero_le_one

private lemma integrable_bounded_mul_m {μ : Measure Ω} {b f : Ω → ℝ} {C : ℝ}
    (hb_m : AEStronglyMeasurable b μ) (hb_le : ∀ᵐ ω ∂μ, |b ω| ≤ C) (hf : Integrable f μ) :
    Integrable (fun ω ↦ b ω * f ω) μ :=
  (hf.norm.const_mul (max C 0)).mono' (hb_m.mul hf.aestronglyMeasurable) <|
    hb_le.mono fun _ hω ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hω.trans (le_max_left _ _)) (abs_nonneg _)

private lemma unit_vec_sum_sq_m {u : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) :
    ∑ j : Fin p, (u j) ^ 2 = 1 := by
  have h1 := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow] at h1
  rw [h1]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma sum_sum_const_mul_unit_sq {u : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) (c : ℝ) :
    ∑ j : Fin p, ∑ k : Fin p, c * ((u j) ^ 2 * (u k) ^ 2) = c := by
  have hu_sq := unit_vec_sum_sq_m hu
  calc ∑ j : Fin p, ∑ k : Fin p, c * ((u j) ^ 2 * (u k) ^ 2)
      = ∑ j : Fin p, (c * (u j) ^ 2) * (∑ k : Fin p, (u k) ^ 2) := Finset.sum_congr rfl fun j _ ↦
          by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = c := by simp only [hu_sq, mul_one, ← Finset.mul_sum]

private lemma integrable_bernoulli_coord {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : Ω → EuclideanSpace ℝ (Fin p)} (hd_meas : Measurable d)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1) (j : Fin p) :
    Integrable (fun ω ↦ d ω j) μ :=
  Integrable.of_bound ((proj_meas_m j).comp hd_meas).aestronglyMeasurable 1
    ((hd_bool j).mono fun _ h ↦ by rcases h with h | h <;> norm_num [h])

private lemma integral_centered_bernoulli_zero {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : Ω → EuclideanSpace ℝ (Fin p)} {δ : Fin p → ℝ} (hd_meas : Measurable d)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1)
    (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ j) (j : Fin p) : ∫ ω, (d ω j - δ j) ∂μ = 0 := by
  rw [integral_sub (integrable_bernoulli_coord hd_meas hd_bool j) (integrable_const _),
    integral_const, probReal_univ, one_smul, hd_mean j, sub_self]

private lemma integral_centered_bernoulli_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : Ω → EuclideanSpace ℝ (Fin p)} {δ : Fin p → ℝ} (hd_meas : Measurable d)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1)
    (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ j) (j : Fin p) :
    ∫ ω, (d ω j - δ j) ^ 2 ∂μ = δ j * (1 - δ j) := by
  have hsq : (fun ω ↦ (d ω j - δ j) ^ 2) =ᵐ[μ] fun ω ↦ (1 - 2 * δ j) * d ω j + (δ j) ^ 2 :=
    (hd_bool j).mono fun _ h ↦ by rcases h with h | h <;> dsimp only <;> rw [h] <;> ring
  rw [integral_congr_ae hsq,
    integral_add ((integrable_bernoulli_coord hd_meas hd_bool j).const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul, hd_mean j]; ring

private lemma integral_centered_bernoulli_pair {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : Ω → EuclideanSpace ℝ (Fin p)} {δ : Fin p → ℝ} (hd_meas : Measurable d)
    (hd_iIndep : iIndepFun (fun j ω ↦ d ω j) μ)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1)
    (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ j) (j k : Fin p) :
    ∫ ω, (d ω j - δ j) * (d ω k - δ k) ∂μ = if j = k then δ j * (1 - δ j) else 0 := by
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, ← sq]
    exact integral_centered_bernoulli_sq hd_meas hd_bool hd_mean j
  · simp only [hjk, ↓reduceIte]
    have hdm (r : Fin p) : Measurable (fun ω ↦ d ω r - δ r) :=
      ((proj_meas_m r).comp hd_meas).sub measurable_const
    have hind : IndepFun (fun ω ↦ d ω j - δ j) (fun ω ↦ d ω k - δ k) μ :=
      (hd_iIndep.indepFun hjk).comp (measurable_id.sub measurable_const)
        (measurable_id.sub measurable_const)
    rw [hind.integral_fun_mul_eq_mul_integral (hdm j).aestronglyMeasurable
      (hdm k).aestronglyMeasurable, integral_centered_bernoulli_zero hd_meas hd_bool hd_mean j,
      zero_mul]

private lemma integral_centered_bernoulli_quad {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : Ω → EuclideanSpace ℝ (Fin p)} {δ : Fin p → ℝ} (hd_meas : Measurable d)
    (hd_iIndep : iIndepFun (fun j ω ↦ d ω j) μ)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1)
    (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ j) {j k l m : Fin p} (hjk : j ≠ k) (hlm : l ≠ m) :
    ∫ ω, (d ω j - δ j) * (d ω k - δ k) * (d ω l - δ l) * (d ω m - δ m) ∂μ =
      if (l = j ∧ m = k) ∨ (l = k ∧ m = j) then
        δ j * (1 - δ j) * (δ k * (1 - δ k)) else 0 := by
  have hξ_m (r : Fin p) : Measurable (fun ω ↦ d ω r - δ r) :=
    ((proj_meas_m r).comp hd_meas).sub measurable_const
  have hξ_indep : iIndepFun (fun r ω ↦ d ω r - δ r) μ :=
    hd_iIndep.comp (fun r x ↦ x - δ r) fun _ ↦ measurable_id.sub measurable_const
  have hvanish (a b c e : Fin p) (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) :
      ∫ ω, (d ω a - δ a) * ((d ω b - δ b) * (d ω c - δ c) * (d ω e - δ e)) ∂μ = 0 := by
    let T : Finset (Fin p) := {b, c, e}
    have hind : IndepFun (fun ω ↦ d ω a - δ a)
        (fun ω ↦ (d ω b - δ b) * (d ω c - δ c) * (d ω e - δ e)) μ :=
      (hξ_indep.indepFun_finset {a} T (by simp [T, hab, hac, hae]) hξ_m).comp
        (measurable_pi_apply (⟨a, by simp⟩ : ({a} : Finset (Fin p))))
        (by fun_prop : Measurable fun f : T → ℝ ↦
          f ⟨b, by simp [T]⟩ * f ⟨c, by simp [T]⟩ * f ⟨e, by simp [T]⟩)
    rw [hind.integral_fun_mul_eq_mul_integral (hξ_m a).aestronglyMeasurable
      (((hξ_m b).mul (hξ_m c)).mul (hξ_m e)).aestronglyMeasurable,
      integral_centered_bernoulli_zero hd_meas hd_bool hd_mean a, zero_mul]
  by_cases hmatch : (l = j ∧ m = k) ∨ (l = k ∧ m = j)
  · simp only [hmatch, ↓reduceIte]
    have hind : IndepFun (fun ω ↦ (d ω j - δ j) ^ 2) (fun ω ↦ (d ω k - δ k) ^ 2) μ :=
      (hξ_indep.indepFun hjk).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    rw [show (fun ω ↦ (d ω j - δ j) * (d ω k - δ k) * (d ω l - δ l) * (d ω m - δ m)) =
          fun ω ↦ (d ω j - δ j) ^ 2 * (d ω k - δ k) ^ 2 from funext fun _ ↦ by
            rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring,
      hind.integral_fun_mul_eq_mul_integral ((hξ_m j).pow_const 2).aestronglyMeasurable
        ((hξ_m k).pow_const 2).aestronglyMeasurable,
      integral_centered_bernoulli_sq hd_meas hd_bool hd_mean j,
      integral_centered_bernoulli_sq hd_meas hd_bool hd_mean k]
  · simp only [hmatch, ↓reduceIte]
    have hsplit_k (h : k ≠ l ∧ k ≠ m) :
        ∫ ω, (d ω j - δ j) * (d ω k - δ k) * (d ω l - δ l) * (d ω m - δ m) ∂μ = 0 := by
      rw [show (fun ω ↦ (d ω j - δ j) * (d ω k - δ k) * (d ω l - δ l) * (d ω m - δ m)) =
        fun ω ↦ (d ω k - δ k) * ((d ω j - δ j) * (d ω l - δ l) * (d ω m - δ m)) from
          funext fun _ ↦ by ring]
      exact hvanish k j l m hjk.symm h.1 h.2
    by_cases hjl : j = l
    · subst hjl; exact hsplit_k ⟨hjk.symm, fun h ↦ hmatch (Or.inl ⟨rfl, h.symm⟩)⟩
    · by_cases hjm : j = m
      · subst hjm; exact hsplit_k ⟨fun h ↦ hmatch (Or.inr ⟨h.symm, rfl⟩), hjk.symm⟩
      · rw [show (fun ω ↦ (d ω j - δ j) * (d ω k - δ k) * (d ω l - δ l) * (d ω m - δ m)) =
          fun ω ↦ (d ω j - δ j) * ((d ω k - δ k) * (d ω l - δ l) * (d ω m - δ m)) from
            funext fun _ ↦ by ring]
        exact hvanish j k l m hjk hjl hjm

private lemma iIndepFun_fin_one {β : Fin 1 → Type*} [∀ i, MeasurableSpace (β i)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (f : ∀ i : Fin 1, Ω → β i) : iIndepFun f μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s _ _
  by_cases h0 : (0 : Fin 1) ∈ s
  · rw [show s = {0} by ext i; rw [Fin.eq_zero i]; simp [h0]]; simp
  · rw [show s = ∅ by ext i; rw [Fin.eq_zero i]; simp [h0]]; simp

private lemma l2_opNorm_diagonal_fin1 (c : ℝ) : ‖Matrix.diagonal (fun _ : Fin 1 ↦ c)‖ = |c| := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg c)).mpr fun j ↦ by
    rw [Fin.eq_zero j, Real.norm_eq_abs]) ?_
  have h0 := norm_le_pi_norm (fun _ : Fin 1 ↦ c) 0; rwa [Real.norm_eq_abs] at h0

private lemma gaussianReal_isSubgaussianCovVec_fin1 (v : ℝ≥0) (hv : 0 < v) :
    IsSubgaussianCovVec (fun x : ℝ ↦ WithLp.toLp 2 ![x] : ℝ → EuclideanSpace ℝ (Fin 1))
      (gaussianReal 0 v) 3 := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv
  let X : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 ![x]
  have hX_memLp : MemLp X 2 (gaussianReal 0 v) := by
    have hX_cont : Continuous X := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun j ↦ by fin_cases j; exact continuous_id)
    rw [memLp_two_iff_integrable_sq_norm hX_cont.aestronglyMeasurable,
      show (fun x : ℝ ↦ ‖X x‖ ^ 2) = fun x : ℝ ↦ x ^ 2 from funext fun x ↦ by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [X, Real.norm_eq_abs, sq_abs]]
    simpa only [id_eq] using (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  have hX_mean : ∫ x, X x ∂(gaussianReal 0 v) = 0 := by
    ext j; rw [Fin.eq_zero j]
    simpa only [Function.comp_def, EuclideanSpace.coe_proj, PiLp.zero_apply, X,
      Matrix.cons_val_zero, integral_id_gaussianReal] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm
        (hX_memLp.integrable one_le_two)).symm
  have hid_orlicz : eOrliczPsiNorm 2 (fun x : ℝ ↦ x) (gaussianReal 0 v) ≤
      ENNReal.ofReal (3 * Real.sqrt (v : ℝ)) := by
    set c : ℝ := 3 * Real.sqrt (v : ℝ); have hc_pos : 0 < c := by positivity
    set cNN : ℝ≥0 := ⟨c, hc_pos.le⟩
    have hc_sq : c ^ 2 = 9 * (v : ℝ) := by
      dsimp only [c]; rw [mul_pow, Real.sq_sqrt hv_pos.le]; ring
    have hlint : ∫⁻ x, ENNReal.ofReal (psiOrlicz 2 (|x| / c)) ∂(gaussianReal 0 v) ≤ 1 := by
      rw [gaussianReal_of_var_ne_zero 0 hv.ne', lintegral_withDensity_eq_lintegral_mul _
        (measurable_gaussianPDF 0 v) (by simp_rw [psiOrlicz_def]; fun_prop)]
      have hint_g : Integrable (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-(7 / (18 * (v : ℝ))) * x ^ 2)) :=
        (integrable_exp_neg_mul_sq (by positivity)).const_mul _
      have hfun_eq : (fun x : ℝ ↦ gaussianPDFReal 0 v x * Real.exp (x ^ 2 / (9 * (v : ℝ)))) =
          fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
            Real.exp (-(7 / (18 * (v : ℝ))) * x ^ 2) := funext fun x ↦ by
        simp only [gaussianPDFReal_def, sub_zero]
        rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp [hv_pos.ne']; ring
      simp only [Pi.mul_apply, show ∀ x : ℝ, gaussianPDF 0 v x * ENNReal.ofReal
          (psiOrlicz 2 (|x| / c)) = ENNReal.ofReal (gaussianPDFReal 0 v x *
            Real.exp (x ^ 2 / (9 * (v : ℝ))) - gaussianPDFReal 0 v x) from fun x ↦ by
          rw [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 v x),
            psiOrlicz_def, Real.rpow_two, div_pow, sq_abs, hc_sq, mul_sub, mul_one]]
      rw [← ofReal_integral_eq_lintegral_ofReal
            ((hfun_eq ▸ hint_g).sub (integrable_gaussianPDFReal 0 v)) (.of_forall fun x ↦ by
              change (0 : ℝ) ≤ _
              nlinarith [Real.one_le_exp (show 0 ≤ x ^ 2 / (9 * (v : ℝ)) by positivity),
                gaussianPDFReal_nonneg 0 v x]),
        integral_sub (hfun_eq ▸ hint_g) (integrable_gaussianPDFReal 0 v), hfun_eq,
        integral_const_mul, integral_gaussian, integral_gaussianPDFReal_eq_one 0 hv.ne',
        ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hval : (2 * Real.pi * (v : ℝ))⁻¹ * (Real.pi / (7 / (18 * (v : ℝ)))) = 9 / 7 := by
        field_simp [hv_pos.ne', Real.pi_pos.ne']; ring
      linarith [hval ▸ (show Real.sqrt (9 / 7) ≤ 2 by rw [Real.sqrt_le_left zero_le_two]; norm_num)]
    rw [eOrliczPsiNorm_def,
      show ENNReal.ofReal c = (cNN : ℝ≥0∞) from ENNReal.ofReal_eq_coe_nnreal hc_pos.le]
    exact iInf₂_le_of_le cNN (NNReal.coe_pos.2 hc_pos) (iInf_le _ hlint)
  refine ⟨by norm_num, hX_memLp, hX_mean, fun u ↦ ?_⟩
  simp_rw [show ∀ x : ℝ, ⟪(WithLp.toLp 2 ![x] : EuclideanSpace ℝ (Fin 1)), u⟫_ℝ = u 0 * x from
    fun x ↦ by rw [PiLp.inner_apply, Fin.sum_univ_one]; simp]
  refine ⟨by rw [memOrliczPsi_iff, eOrliczPsiNorm_const_mul two_pos]
             exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
               (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hid_orlicz), ?_⟩
  rw [psiOrliczNorm_const_mul two_pos,
    show (fun x : ℝ ↦ (u 0 * x) ^ 2) = fun x : ℝ ↦ (u 0) ^ 2 * x ^ 2 from funext fun _ ↦ by ring,
    integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero,
    add_zero, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hpsi_le : psiOrliczNorm 2 (fun x : ℝ ↦ x) (gaussianReal 0 v) ≤ 3 * Real.sqrt (v : ℝ) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hid_orlicz
  exact (mul_le_mul_of_nonneg_left hpsi_le (abs_nonneg (u 0))).trans_eq (by ring)

end PrivateHelpers


/-! ### Section 2: Appendix F.2 Second Lemma and Linear-in-`‖Σ‖` Counterexample -/

section AppendixF2SecondLemma
variable {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}

/-- **Appendix F.2, Second Lemma (diagonal quadratic-form bound, repaired exponent)**:
for `IsSubgaussianCovVec X μ K`, independent Bernoulli mask `d` with independent coordinates and
means `δ j ≤ δ_max` (`0 ≤ δ_max ≤ 1`), and unit vector `u`,
`∫ ω, (⟪u, (diagPart (outerProd (Y ω) (Y ω))).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ ≤
  2 * K ^ 4 * δ_max * ‖Σ‖ ^ 2`, repairing the missing square at `main.tex:887`. -/
theorem integral_inner_diagPart_outerProd_sq_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X d : Ω → EuclideanSpace ℝ (Fin p)} {K δ_max : ℝ} {δ : Fin p → ℝ}
    (hX : IsSubgaussianCovVec X μ K) (hd_meas : Measurable d) (hd_indepX : IndepFun d X μ)
    (hd_iIndep : iIndepFun (fun j ω ↦ d ω j) μ)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1) (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ j)
    (hδ_le : ∀ j, δ j ≤ δ_max) (hδ_nn : 0 ≤ δ_max) (hδ_le1 : δ_max ≤ 1)
    {u : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) :
    let Y := fun ω ↦ mcarObs (d ω) (X ω)
    let S := TauCeti.covMatrix (μ.map X)
    ∫ ω, (⟪u, (diagPart (outerProd (Y ω) (Y ω))).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ ≤
      2 * K ^ 4 * δ_max * ‖S‖ ^ 2 := by
  intro Y S
  have hdm (j : Fin p) : Measurable (fun ω ↦ d ω j) := (proj_meas_m j).comp hd_meas
  have hd_abs (j : Fin p) : ∀ᵐ ω ∂μ, |d ω j| ≤ 1 :=
    (hd_bool j).mono fun _ h ↦ by rcases h with h | h <;> norm_num [h]
  let g (j k : Fin p) (ω : Ω) : ℝ := (u j) ^ 2 * (u k) ^ 2 * ((X ω j) ^ 2 * (X ω k) ^ 2)
  have hexp : (fun ω ↦ (⟪u, (diagPart (outerProd (Y ω) (Y ω))).toEuclideanLin u⟫_ℝ) ^ 2) =ᵐ[μ]
      fun ω ↦ ∑ j : Fin p, ∑ k : Fin p, (if j = k then d ω j else d ω j * d ω k) * g j k ω := by
    filter_upwards [ae_all_iff.mpr hd_bool] with ω hω
    have hinner : ⟪u, (diagPart (outerProd (Y ω) (Y ω))).toEuclideanLin u⟫_ℝ =
        ∑ j : Fin p, d ω j * (u j) ^ 2 * (X ω j) ^ 2 := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [diagPart_apply_ne _ hm.symm]) (by simp)]
      simp only [diagPart_apply_diag, outerProd_apply, Y, mcarObs_apply]
      rcases hω j with hj | hj <;> simp [hj]; ring
    rw [hinner, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte, g]; rcases hω j with hj | hj <;> simp [hj]; ring
      · simp only [hjk, ↓reduceIte, g]; ring
  have hterm_int (j k : Fin p) : Integrable (fun ω ↦
      (if j = k then d ω j else d ω j * d ω k) * g j k ω) μ := by
    have hXi := (integrable_coord_sq_mul_sq_m hX j k).const_mul ((u j) ^ 2 * (u k) ^ 2)
    by_cases hjk : j = k
    · subst hjk; simpa only [↓reduceIte] using
        integrable_bounded_mul_m (C := 1) (hdm j).aestronglyMeasurable (hd_abs j) hXi
    · simp only [hjk, ↓reduceIte]
      exact integrable_bounded_mul_m (C := 1) ((hdm j).mul (hdm k)).aestronglyMeasurable
        (by filter_upwards [hd_abs j, hd_abs k] with _ hj hk
            rw [abs_mul]; exact (mul_le_mul hj hk (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
        hXi
  rw [integral_congr_ae hexp, integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ hterm_int j k]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (sum_sum_const_mul_unit_sq hu _)
  rw [integral_finsetSum Finset.univ fun k _ ↦ hterm_int j k]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hXm : Measurable (fun x : EuclideanSpace ℝ (Fin p) ↦
      (u j) ^ 2 * (u k) ^ 2 * ((x j) ^ 2 * (x k) ^ 2)) :=
    measurable_const.mul (((proj_meas_m j).pow_const 2).mul ((proj_meas_m k).pow_const 2))
  have hXa : AEStronglyMeasurable (g j k) μ :=
    (hXm.comp_aemeasurable hX.2.1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hX_nn : 0 ≤ ∫ ω, (X ω j) ^ 2 * (X ω k) ^ 2 ∂μ := integral_nonneg fun _ ↦ by positivity
  have hX_b := integral_coord_sq_mul_sq_le_norm_sq hX j k
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
    have hind : IndepFun (fun ω ↦ d ω j) (g j j) μ := hd_indepX.comp (proj_meas_m j) hXm
    rw [hind.integral_fun_mul_eq_mul_integral (hdm j).aestronglyMeasurable hXa,
      hd_mean j, show ∫ ω, g j j ω ∂μ = (u j) ^ 2 * (u j) ^ 2 *
        ∫ ω, (X ω j) ^ 2 * (X ω j) ^ 2 ∂μ from integral_const_mul _ _]
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul (hδ_le j) hX_b hX_nn hδ_nn)
      (show 0 ≤ (u j) ^ 2 * (u j) ^ 2 by positivity)]
  · simp only [hjk, ↓reduceIte]
    have hind : IndepFun (fun ω ↦ d ω j * d ω k) (g j k) μ :=
      hd_indepX.comp ((proj_meas_m j).mul (proj_meas_m k)) hXm
    rw [hind.integral_fun_mul_eq_mul_integral ((hdm j).mul (hdm k)).aestronglyMeasurable hXa,
      (hd_iIndep.indepFun hjk).integral_fun_mul_eq_mul_integral
        (hdm j).aestronglyMeasurable (hdm k).aestronglyMeasurable, hd_mean j, hd_mean k,
      show ∫ ω, g j k ω ∂μ = (u j) ^ 2 * (u k) ^ 2 *
        ∫ ω, (X ω j) ^ 2 * (X ω k) ^ 2 ∂μ from integral_const_mul _ _]
    have hδk := delta_bounds_m hd_bool hd_mean k
    have hdd : δ j * δ k ≤ δ_max := by
      have : δ j * δ k ≤ δ_max ^ 2 := by rw [sq]; exact mul_le_mul (hδ_le j) (hδ_le k) hδk.1 hδ_nn
      nlinarith
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul hdd hX_b hX_nn hδ_nn)
      (show 0 ≤ (u j) ^ 2 * (u k) ^ 2 by positivity)]

/-- **Erratum counterexample for Appendix F.2 (`main.tex:887`)**: for `K = 3` and every `C > 0`,
`p = 1`, `X ~ N(0, σ²)` (`σ² = max 1 (C + 1)`), `d ≡ 1`, `u = 1` gives `‖Σ‖ = σ²` and
`E[(uᵀ diag(Y Yᵀ) u)²] = 3 σ⁴ > C * δ_max * ‖Σ‖`, refuting the linear-in-`‖Σ‖` bound. -/
theorem not_integral_inner_diagPart_outerProd_sq_le_linear_norm :
    ∃ K : ℝ, 0 < K ∧ ∀ C : ℝ, 0 < C →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X d : Ω → EuclideanSpace ℝ (Fin 1)) (δ : Fin 1 → ℝ) (δ_max : ℝ)
        (u : EuclideanSpace ℝ (Fin 1)),
        IsSubgaussianCovVec X μ K ∧
        Measurable d ∧ IndepFun d X μ ∧ iIndepFun (fun j ω ↦ d ω j) μ ∧
        (∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1) ∧ (∀ j, ∫ ω, d ω j ∂μ = δ j) ∧
        (∀ j, δ j ≤ δ_max) ∧ 0 ≤ δ_max ∧ δ_max ≤ 1 ∧ ‖u‖ = 1 ∧
        ¬ (∫ ω, (⟪u, (diagPart (outerProd (mcarObs (d ω) (X ω))
              (mcarObs (d ω) (X ω)))).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ ≤
            C * δ_max * ‖TauCeti.covMatrix (μ.map X)‖) := by
  refine ⟨3, by norm_num, fun C hC ↦ ?_⟩
  set v : ℝ≥0 := ⟨max 1 (C + 1), by positivity⟩
  have hv_pos : 0 < v := NNReal.coe_pos.mp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let μ : Measure ℝ := gaussianReal 0 v
  let X : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 ![x]
  let d : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hX : IsSubgaussianCovVec X μ 3 := gaussianReal_isSubgaussianCovVec_fin1 v hv_pos
  have hS_norm : ‖TauCeti.covMatrix (μ.map X)‖ = (v : ℝ) := by
    rw [show TauCeti.covMatrix (μ.map X) = Matrix.diagonal (fun _ : Fin 1 ↦ (v : ℝ)) by
        ext j k; rw [covMatrix_map_apply_eq_integral_mul hX.2.1 hX.2.2.1 j k, Fin.eq_zero j,
          Fin.eq_zero k]
        simp only [μ, X, Matrix.cons_val_zero, ← sq, Matrix.diagonal_apply_eq,
          TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero],
      l2_opNorm_diagonal_fin1, abs_of_nonneg v.coe_nonneg]
  have hquad_eq : ∫ x, (⟪u, (diagPart (outerProd (mcarObs (d x) (X x))
        (mcarObs (d x) (X x)))).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ = 3 * (v : ℝ) ^ 2 := by
    rw [show (fun x : ℝ ↦ (⟪u, (diagPart (outerProd (mcarObs (d x) (X x))
          (mcarObs (d x) (X x)))).toEuclideanLin u⟫_ℝ) ^ 2) = fun x : ℝ ↦ (x - 0) ^ 4 from
        funext fun x ↦ by
          rw [PiLp.inner_apply, Fin.sum_univ_one]
          simp only [u, d, X, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
            Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, diagPart_apply_diag,
            outerProd_apply, mcarObs_apply, Matrix.cons_val_zero, one_mul, mul_one, sub_zero]; ring]
    exact TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
  refine ⟨ℝ, inferInstance, μ, inferInstance, X, d, fun _ ↦ 1, 1, u, hX, measurable_const,
    indepFun_const_left _ X, iIndepFun_fin_one _,
    fun j ↦ .of_forall fun _ ↦ by rw [Fin.eq_zero j]; exact Or.inr rfl,
    fun j ↦ by rw [Fin.eq_zero j]; simp [d, integral_const, probReal_univ],
    fun _ ↦ le_rfl, zero_le_one, le_rfl,
    by nlinarith [show ‖u‖ ^ 2 = 1 by simpa [u, Fin.sum_univ_one] using EuclideanSpace.norm_sq_eq u,
      norm_nonneg u], ?_⟩
  have hv_ge : C + 1 ≤ (v : ℝ) := le_max_right _ _
  have hv_ge1 : (1 : ℝ) ≤ (v : ℝ) := le_max_left _ _
  rw [hquad_eq, hS_norm]; nlinarith

/-- **Appendix F.2, Second Lemma (off-diagonal quadratic-form bound)**: under the same hypotheses
as `integral_inner_diagPart_outerProd_sq_le` (`0 ≤ δ_max ≤ 1`, `‖u‖ = 1`),
`∫ ω, (⟪u, (offDiag (outerProd (Y ω) (Y ω))).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ ≤
  132 * K ^ 4 * δ_max ^ 2 * ‖Σ‖ ^ 2`, proved by elementary centered splitting `d_j = δ_j + ξ_j`. -/
theorem integral_inner_offDiag_outerProd_sq_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X d : Ω → EuclideanSpace ℝ (Fin p)} {K δ_max : ℝ} {δ : Fin p → ℝ}
    (hX : IsSubgaussianCovVec X μ K) (hd_meas : Measurable d) (hd_indepX : IndepFun d X μ)
    (hd_iIndep : iIndepFun (fun j ω ↦ d ω j) μ)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1) (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ j)
    (hδ_le : ∀ j, δ j ≤ δ_max) (hδ_nn : 0 ≤ δ_max) (hδ_le1 : δ_max ≤ 1)
    {u : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) :
    let Y := fun ω ↦ mcarObs (d ω) (X ω)
    let S := TauCeti.covMatrix (μ.map X)
    ∫ ω, (⟪u, (offDiag (outerProd (Y ω) (Y ω))).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ ≤
      132 * K ^ 4 * δ_max ^ 2 * ‖S‖ ^ 2 := by
  intro Y S
  let ξ : Ω → Fin p → ℝ := fun ω j ↦ d ω j - δ j
  let a : Ω → Fin p → ℝ := fun ω j ↦ u j * X ω j
  let A : Ω → ℝ := fun ω ↦ ∑ j, ∑ k, if j = k then 0 else ξ ω j * ξ ω k * (a ω j * a ω k)
  let B : Ω → ℝ := fun ω ↦ ∑ j, ∑ k, if j = k then 0 else ξ ω j * δ k * (a ω j * a ω k)
  let C : Ω → ℝ := fun ω ↦ ∑ j, ∑ k, if j = k then 0 else δ j * δ k * (a ω j * a ω k)
  have hξ_m (j : Fin p) : Measurable (fun ω ↦ ξ ω j) :=
    ((proj_meas_m j).comp hd_meas).sub measurable_const
  have hξ_abs (j : Fin p) : ∀ᵐ ω ∂μ, |ξ ω j| ≤ 1 := by
    have hδj := delta_bounds_m hd_bool hd_mean j
    exact (hd_bool j).mono fun _ h ↦ by
      dsimp only [ξ]; rcases h with h | h <;> rw [h, abs_le] <;> constructor <;> linarith
  have hu_sq : ∑ j : Fin p, (u j) ^ 2 = 1 := unit_vec_sum_sq_m hu
  have hsplit (ω : Ω) :
      ⟪u, (offDiag (outerProd (Y ω) (Y ω))).toEuclideanLin u⟫_ℝ = A ω + 2 * B ω + C ω := by
    have hinner : ⟪u, (offDiag (outerProd (Y ω) (Y ω))).toEuclideanLin u⟫_ℝ =
        ∑ j, ∑ k, if j = k then 0 else d ω j * d ω k * (a ω j * a ω k) := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by
        by_cases hjk : j = k; · subst hjk; simp [offDiag_apply_diag]
        · simp only [hjk, ↓reduceIte, offDiag_apply_ne _ hjk, outerProd_apply, Y, mcarObs_apply, a]
          ring
    have hB_symm : B ω = ∑ j, ∑ k, if j = k then 0 else δ j * ξ ω k * (a ω j * a ω k) := by
      dsimp only [B]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        by_cases hjk : j = k; · subst hjk; simp
        · simp only [hjk, Ne.symm hjk, ↓reduceIte]; ring
    rw [hinner, show A ω + 2 * B ω + C ω = A ω + B ω + B ω + C ω by ring]
    nth_rw 2 [hB_symm]; dsimp only [A, B, C, ξ]; simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      by_cases hjk : j = k; · subst hjk; simp
      · simp only [hjk, ↓reduceIte]; ring
  have hmem_a2 (j : Fin p) : MemLp (fun ω ↦ (a ω j) ^ 2) 2 μ :=
    ((memLp_coord_sq_two_m hX j).const_mul ((u j) ^ 2)).ae_eq
      (.of_forall fun _ ↦ by dsimp only [a]; ring)
  have hsum_a2_memLp : MemLp (fun ω ↦ ∑ j, (a ω j) ^ 2) 2 μ :=
    memLp_finsetSum Finset.univ fun j _ ↦ hmem_a2 j
  have hsum_a2_sq : ∫ ω, (∑ j, (a ω j) ^ 2) ^ 2 ∂μ ≤ 2 * K ^ 4 * ‖S‖ ^ 2 := by
    rw [show (fun ω ↦ (∑ j, (a ω j) ^ 2) ^ 2) = fun ω ↦
          ∑ j, ∑ k, (u j) ^ 2 * (u k) ^ 2 * ((X ω j) ^ 2 * (X ω k) ^ 2) from funext fun ω ↦ by
            rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [a]; ring,
      integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
        (integrable_coord_sq_mul_sq_m hX j k).const_mul _]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (sum_sum_const_mul_unit_sq hu _)
    rw [integral_finsetSum Finset.univ fun k _ ↦ (integrable_coord_sq_mul_sq_m hX j k).const_mul _]
    exact Finset.sum_le_sum fun k _ ↦ by
      rw [integral_const_mul]
      linarith [mul_le_mul_of_nonneg_left (integral_coord_sq_mul_sq_le_norm_sq hX j k)
        (show 0 ≤ (u j) ^ 2 * (u k) ^ 2 by positivity)]
  let δu : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun j ↦ δ j * u j
  have hδu_norm : ‖δu‖ ≤ δ_max := by
    refine le_of_sq_le_sq ?_ hδ_nn; rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j, ‖δu j‖ ^ 2 = ∑ j, (δ j) ^ 2 * (u j) ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
            simp only [δu, Real.norm_eq_abs, sq_abs, mul_pow]
      _ ≤ ∑ j, δ_max ^ 2 * (u j) ^ 2 := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (delta_bounds_m hd_bool hd_mean j).1 (hδ_le j) 2) (sq_nonneg _)
      _ = δ_max ^ 2 := by rw [← Finset.mul_sum, hu_sq, mul_one]
  have hinner_δu (ω : Ω) : ⟪X ω, δu⟫_ℝ = ∑ j, δ j * a ω j := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, δu, a]; ring
  have hinner4 : ∫ ω, ⟪X ω, δu⟫_ℝ ^ 4 ∂μ ≤ 2 * K ^ 4 * δ_max ^ 4 * ‖S‖ ^ 2 := by
    have hinner2 : ∫ ω, ⟪X ω, δu⟫_ℝ ^ 2 ∂μ ≤ δ_max ^ 2 * ‖S‖ := by
      rw [integral_inner_sq_eq_quadForm_covMatrix hX.2.1 hX.2.2.1 δu]
      have h1 := real_inner_le_norm δu (S.toEuclideanLin δu)
      have h2 := mul_le_mul_of_nonneg_left (S.l2_opNorm_mulVec δu) (norm_nonneg δu)
      have h3 : ‖δu‖ ^ 2 ≤ δ_max ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hδu_norm 2
      have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg S)
      have h5 : ‖δu‖ * (‖S‖ * ‖δu‖) = ‖δu‖ ^ 2 * ‖S‖ := by ring
      exact h1.trans (h2.trans (h5.trans_le h4))
    exact ((hX.integral_inner_pow_four_le δu).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (integral_nonneg fun _ ↦ sq_nonneg _) hinner2 2) (by positivity))).trans_eq
      (by ring)
  -- Bound on E[A^2]
  let tA (j k l m : Fin p) (ω : Ω) : ℝ :=
    if j = k ∨ l = m then 0 else ξ ω j * ξ ω k * ξ ω l * ξ ω m * (a ω j * a ω k * a ω l * a ω m)
  have hA_term_int (j k l m : Fin p) : Integrable (tA j k l m) μ := by
    dsimp only [tA]; by_cases h : j = k ∨ l = m
    · simp only [h, ↓reduceIte]; exact integrable_const 0
    · simp only [h, ↓reduceIte]
      refine integrable_bounded_mul_m (C := 1)
        ((((hξ_m j).mul (hξ_m k)).mul (hξ_m l)).mul (hξ_m m)).aestronglyMeasurable ?_
        (((integrable_coord_four_prod_m hX j k l m).const_mul (u j * u k * u l * u m)).congr
          (.of_forall fun _ ↦ by dsimp only [a]; ring))
      filter_upwards [hξ_abs j, hξ_abs k, hξ_abs l, hξ_abs m] with _ hj hk hl hm
      simp only [abs_mul]
      have h1 := (mul_le_mul hj hk (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have h2 := (mul_le_mul h1 hl (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_mul h2 hm (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hA_sq_eq (ω : Ω) : (A ω) ^ 2 = ∑ j, ∑ k, ∑ l, ∑ m, tA j k l m ω := by
    dsimp only [A, tA]; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hjk : j = k; · simp [hjk]
    · by_cases hlm : l = m; · simp [hjk, hlm]
      · simp only [hjk, hlm, or_self, ↓reduceIte]; ring
  have hA_int : Integrable (fun ω ↦ (A ω) ^ 2) μ := by
    simp_rw [hA_sq_eq]; exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun m _ ↦ hA_term_int j k l m
  have hA_bound : ∫ ω, (A ω) ^ 2 ∂μ ≤ 4 * K ^ 4 * δ_max ^ 2 * ‖S‖ ^ 2 := by
    simp_rw [hA_sq_eq]; rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun m _ ↦ hA_term_int j k l m]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (sum_sum_const_mul_unit_sq hu _)
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
      integrable_finsetSum _ fun m _ ↦ hA_term_int j k l m]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun m _ ↦ hA_term_int j k l m]
    by_cases hjk : j = k
    · simp only [tA, hjk, true_or, ↓reduceIte, Finset.sum_const_zero, integral_zero]; positivity
    · have hterm (l m : Fin p) : ∫ ω, tA j k l m ω ∂μ = if (l = j ∧ m = k) ∨ (l = k ∧ m = j) then
          δ j * (1 - δ j) * (δ k * (1 - δ k)) *
            ((u j) ^ 2 * (u k) ^ 2 * ∫ ω, (X ω j) ^ 2 * (X ω k) ^ 2 ∂μ) else 0 := by
        dsimp only [tA]; by_cases hlm : l = m
        · have hnot : ¬ ((l = j ∧ m = k) ∨ (l = k ∧ m = j)) := by
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact hjk hlm; exact hjk hlm.symm]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]; simp [hlm]
        · simp only [hjk, hlm, or_self, ↓reduceIte]
          have hdm4 : Measurable (fun x : EuclideanSpace ℝ (Fin p) ↦
              (x j - δ j) * (x k - δ k) * (x l - δ l) * (x m - δ m)) :=
            ((((proj_meas_m j).sub measurable_const).mul ((proj_meas_m k).sub measurable_const)).mul
              ((proj_meas_m l).sub measurable_const)).mul ((proj_meas_m m).sub measurable_const)
          have hXm4 : Measurable (fun x : EuclideanSpace ℝ (Fin p) ↦
              (u j * x j) * (u k * x k) * (u l * x l) * (u m * x m)) :=
            (((measurable_const.mul (proj_meas_m j)).mul (measurable_const.mul (proj_meas_m k))).mul
              (measurable_const.mul (proj_meas_m l))).mul (measurable_const.mul (proj_meas_m m))
          have hind : IndepFun (fun ω ↦ ξ ω j * ξ ω k * ξ ω l * ξ ω m)
              (fun ω ↦ a ω j * a ω k * a ω l * a ω m) μ := hd_indepX.comp hdm4 hXm4
          rw [hind.integral_fun_mul_eq_mul_integral
              ((((hξ_m j).mul (hξ_m k)).mul (hξ_m l)).mul (hξ_m m)).aestronglyMeasurable
              (hXm4.comp_aemeasurable
                hX.2.1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable,
            show ∫ ω, ξ ω j * ξ ω k * ξ ω l * ξ ω m ∂μ = _ from
              integral_centered_bernoulli_quad hd_meas hd_iIndep hd_bool hd_mean hjk hlm]
          split_ifs with hmatch
          · rw [show (fun ω ↦ a ω j * a ω k * a ω l * a ω m) = fun ω ↦
              ((u j) ^ 2 * (u k) ^ 2) * ((X ω j) ^ 2 * (X ω k) ^ 2) from funext fun _ ↦ by
                dsimp only [a]; rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring,
              integral_const_mul]
          · rw [zero_mul]
      have h1 (l : Fin p) : ∫ ω, (∑ m, tA j k l m ω) ∂μ = if l = j ∨ l = k then
          δ j * (1 - δ j) * (δ k * (1 - δ k)) *
            ((u j) ^ 2 * (u k) ^ 2 * ∫ ω, (X ω j) ^ 2 * (X ω k) ^ 2 ∂μ) else 0 := by
        rw [integral_finsetSum _ fun m _ ↦ hA_term_int j k l m]; simp_rw [hterm]
        by_cases hlj : l = j
        · subst hlj; rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [hm, hjk]) (by simp)]; simp
        · by_cases hlk : l = k
          · subst hlk
            rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [hm, Ne.symm hjk]) (by simp)]; simp
          · simp [hlj, hlk]
      simp_rw [h1]; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, show (Finset.univ.filter fun l : Fin p ↦ l = j ∨ l = k) = {j, k} by
          ext l; simp, Finset.card_pair hjk, Nat.cast_ofNat]
      have hδj := delta_bounds_m hd_bool hd_mean j; have hδk := delta_bounds_m hd_bool hd_mean k
      have hvp : δ j * (1 - δ j) * (δ k * (1 - δ k)) ≤ δ_max ^ 2 := by
        rw [sq]
        exact mul_le_mul (by nlinarith [hδ_le j]) (by nlinarith [hδ_le k]) (by nlinarith) hδ_nn
      have hmul := mul_le_mul hvp (integral_coord_sq_mul_sq_le_norm_sq hX j k)
        (integral_nonneg fun _ ↦ by positivity) (sq_nonneg δ_max)
      linarith [mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 * ((u j) ^ 2 * (u k) ^ 2) by positivity)]
  -- Bound on E[B^2]
  let sB : Fin p → Ω → ℝ := fun j ω ↦ ⟪X ω, δu⟫_ℝ - δ j * a ω j
  have hsB_m (r : Fin p) : Measurable (fun x : EuclideanSpace ℝ (Fin p) ↦
      u r * x r * (⟪x, δu⟫_ℝ - δ r * (u r * x r))) :=
    (measurable_const.mul (proj_meas_m r)).mul
      ((continuous_id.inner continuous_const).measurable.sub
      (measurable_const.mul (measurable_const.mul (proj_meas_m r))))
  have hsB_aesm (r : Fin p) : AEStronglyMeasurable (fun ω ↦ a ω r * sB r ω) μ :=
    ((hsB_m r).comp_aemeasurable hX.2.1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hB_dom1 (j : Fin p) : Integrable (fun ω ↦ 2 * ((a ω j) ^ 2 * ⟪X ω, δu⟫_ℝ ^ 2)) μ :=
    ((hmem_a2 j).integrable_mul (memLp_inner_sq_two_m hX δu)).const_mul 2
  have hB_dom2 (j : Fin p) : Integrable (fun ω ↦ 2 * (δ j) ^ 2 * (a ω j) ^ 4) μ :=
    (((memLp_coord_sq_two_m hX j).integrable_sq).const_mul (2 * (δ j) ^ 2 * (u j) ^ 4)).congr
      (.of_forall fun _ ↦ by dsimp only [a]; ring)
  have hmem_asB (j : Fin p) : MemLp (fun ω ↦ a ω j * sB j ω) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (hsB_aesm j)).mpr <| ((hB_dom1 j).add (hB_dom2 j)).mono'
      ((continuous_pow 2).comp_aestronglyMeasurable (hsB_aesm j).norm) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
        simp only [Pi.add_apply, sB]
        nlinarith [sq_nonneg (a ω j), sq_nonneg (⟪X ω, δu⟫_ℝ + δ j * a ω j)])
  have hB_pair_int (j l : Fin p) : Integrable
      (fun ω ↦ (ξ ω j * ξ ω l) * ((a ω j * sB j ω) * (a ω l * sB l ω))) μ :=
    integrable_bounded_mul_m (C := 1) ((hξ_m j).mul (hξ_m l)).aestronglyMeasurable
      (by filter_upwards [hξ_abs j, hξ_abs l] with _ hj hl
          rw [abs_mul]; exact (mul_le_mul hj hl (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      ((hmem_asB j).integrable_mul (hmem_asB l))
  have hB_sq_eq (ω : Ω) :
      (B ω) ^ 2 = ∑ j, ∑ l, (ξ ω j * ξ ω l) * ((a ω j * sB j ω) * (a ω l * sB l ω)) := by
    have hB_eq : B ω = ∑ j, ξ ω j * (a ω j * sB j ω) := by
      dsimp only [B, sB]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hs : ⟪X ω, δu⟫_ℝ - δ j * a ω j = ∑ k, if j = k then 0 else δ k * a ω k := by
        rw [hinner_δu ω, sub_eq_iff_eq_add,
          show δ j * a ω j = ∑ k, if j = k then δ k * a ω k else 0 by simp,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by by_cases hjk : j = k <;> simp [hjk]
      rw [hs, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
        by_cases hjk : j = k; · simp [hjk]
        · simp only [hjk, ↓reduceIte]; ring
    rw [hB_eq, sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hB_int : Integrable (fun ω ↦ (B ω) ^ 2) μ := by
    simp_rw [hB_sq_eq]; exact integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun l _ ↦ hB_pair_int j l
  have hB_bound : ∫ ω, (B ω) ^ 2 ∂μ ≤ 8 * K ^ 4 * δ_max ^ 2 * ‖S‖ ^ 2 := by
    simp_rw [hB_sq_eq]; rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦
      hB_pair_int j l]
    have hdiag_B (j : Fin p) :
        ∫ ω, (∑ l, (ξ ω j * ξ ω l) * ((a ω j * sB j ω) * (a ω l * sB l ω))) ∂μ =
        δ j * (1 - δ j) * ∫ ω, (a ω j) ^ 2 * (sB j ω) ^ 2 ∂μ := by
      rw [integral_finsetSum _ fun l _ ↦ hB_pair_int j l]
      have hterm (l : Fin p) : ∫ ω, (ξ ω j * ξ ω l) * ((a ω j * sB j ω) * (a ω l * sB l ω)) ∂μ =
          if j = l then δ j * (1 - δ j) * ∫ ω, (a ω j) ^ 2 * (sB j ω) ^ 2 ∂μ else 0 := by
        have hind : IndepFun (fun ω ↦ ξ ω j * ξ ω l)
            (fun ω ↦ (a ω j * sB j ω) * (a ω l * sB l ω)) μ :=
          hd_indepX.comp (((proj_meas_m j).sub measurable_const).mul
            ((proj_meas_m l).sub measurable_const)) ((hsB_m j).mul (hsB_m l))
        rw [hind.integral_fun_mul_eq_mul_integral
            ((hξ_m j).mul (hξ_m l)).aestronglyMeasurable ((hsB_aesm j).mul (hsB_aesm l)),
          show ∫ ω, ξ ω j * ξ ω l ∂μ = _ from
            integral_centered_bernoulli_pair hd_meas hd_iIndep hd_bool hd_mean j l]
        by_cases hjl : j = l
        · subst hjl; simp only [↓reduceIte]; congr 1
          exact integral_congr_ae (.of_forall fun _ ↦ by ring)
        · simp [hjl]
      simp_rw [hterm]; simp
    simp_rw [hdiag_B]
    have hstep1 : ∑ j, δ j * (1 - δ j) * ∫ ω, (a ω j) ^ 2 * (sB j ω) ^ 2 ∂μ ≤
        2 * δ_max * (∑ j, ∫ ω, (a ω j) ^ 2 * ⟪X ω, δu⟫_ℝ ^ 2 ∂μ) +
          2 * δ_max ^ 3 * (∑ j, ∫ ω, (a ω j) ^ 4 ∂μ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hδj := delta_bounds_m hd_bool hd_mean j
      have hint_le : ∫ ω, (a ω j) ^ 2 * (sB j ω) ^ 2 ∂μ ≤
          2 * ∫ ω, (a ω j) ^ 2 * ⟪X ω, δu⟫_ℝ ^ 2 ∂μ + 2 * (δ j) ^ 2 * ∫ ω, (a ω j) ^ 4 ∂μ := by
        have h1 := integral_mono_of_nonneg (f := fun ω ↦ (a ω j) ^ 2 * (sB j ω) ^ 2)
          (.of_forall fun _ ↦ by positivity)
          (show Integrable (fun ω ↦ 2 * ((a ω j) ^ 2 * ⟪X ω, δu⟫_ℝ ^ 2) +
            2 * (δ j) ^ 2 * (a ω j) ^ 4) μ from (hB_dom1 j).add (hB_dom2 j))
          (.of_forall fun ω ↦ by
            change (a ω j) ^ 2 * (sB j ω) ^ 2 ≤ _
            dsimp only [sB]; nlinarith [sq_nonneg (a ω j), sq_nonneg (⟪X ω, δu⟫_ℝ + δ j * a ω j)])
        rwa [integral_add (hB_dom1 j) (hB_dom2 j), integral_const_mul, integral_const_mul] at h1
      have h1 := mul_le_mul (by nlinarith [hδ_le j] : δ j * (1 - δ j) ≤ δ_max) hint_le
        (integral_nonneg fun _ ↦ by positivity) hδ_nn
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hδj.1 (hδ_le j) 2)
        (integral_nonneg (μ := μ) (f := fun ω ↦ (a ω j) ^ 4) fun _ ↦ by positivity))
        (show 0 ≤ 2 * δ_max by positivity)
      linarith
    have hsum1 : ∑ j, ∫ ω, (a ω j) ^ 2 * ⟪X ω, δu⟫_ℝ ^ 2 ∂μ ≤ 2 * K ^ 4 * δ_max ^ 2 * ‖S‖ ^ 2 := by
      rw [← integral_finsetSum Finset.univ fun j _ ↦
          (show Integrable (fun ω ↦ (a ω j) ^ 2 * ⟪X ω, δu⟫_ℝ ^ 2) μ from
            (hmem_a2 j).integrable_mul (memLp_inner_sq_two_m hX δu)),
        show (fun ω ↦ ∑ j, (a ω j) ^ 2 * ⟪X ω, δu⟫_ℝ ^ 2) =
          fun ω ↦ (∑ j, (a ω j) ^ 2) * ⟪X ω, δu⟫_ℝ ^ 2 from funext fun _ ↦ by rw [Finset.sum_mul]]
      have hs1 : Real.sqrt (∫ ω, (∑ j, (a ω j) ^ 2) ^ 2 ∂μ) ≤ Real.sqrt 2 * K ^ 2 * ‖S‖ :=
        (Real.sqrt_le_sqrt hsum_a2_sq).trans_eq (by
          rw [show 2 * K ^ 4 * ‖S‖ ^ 2 = 2 * (K ^ 2 * ‖S‖) ^ 2 by ring,
            Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity)]; ring)
      have hs2 : Real.sqrt (∫ ω, (⟪X ω, δu⟫_ℝ ^ 2) ^ 2 ∂μ) ≤
          Real.sqrt 2 * K ^ 2 * δ_max ^ 2 * ‖S‖ := by
        rw [show (fun ω ↦ (⟪X ω, δu⟫_ℝ ^ 2) ^ 2) = fun ω ↦ ⟪X ω, δu⟫_ℝ ^ 4 from
          funext fun _ ↦ by ring]
        exact (Real.sqrt_le_sqrt hinner4).trans_eq (by
          rw [show 2 * K ^ 4 * δ_max ^ 4 * ‖S‖ ^ 2 = 2 * (K ^ 2 * δ_max ^ 2 * ‖S‖) ^ 2 by ring,
            Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity)]; ring)
      refine (integral_mul_le_sqrt_mul_sqrt_m hsum_a2_memLp (memLp_inner_sq_two_m hX δu)).trans
        ((mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_)
      linear_combination (K ^ 4 * δ_max ^ 2 * ‖S‖ ^ 2) * Real.mul_self_sqrt zero_le_two
    have hsum2 : ∑ j, ∫ ω, (a ω j) ^ 4 ∂μ ≤ 2 * K ^ 4 * ‖S‖ ^ 2 := by
      refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hu_sq, one_mul])
      rw [show (fun ω ↦ (a ω j) ^ 4) = fun ω ↦ (u j) ^ 4 * (X ω j) ^ 4 from funext fun _ ↦ by
          dsimp only [a]; ring, integral_const_mul]
      have hu_le : (u j) ^ 2 ≤ 1 := by
        linarith [Finset.single_le_sum (f := fun k : Fin p ↦ (u k) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)]
      have h4 : ∫ ω, (X ω j) ^ 4 ∂μ ≤ 2 * K ^ 4 * ‖S‖ ^ 2 := by
        simpa only [show ∀ ω, (X ω j) ^ 2 * (X ω j) ^ 2 = (X ω j) ^ 4 from fun _ ↦ by ring] using
          integral_coord_sq_mul_sq_le_norm_sq hX j j
      exact mul_le_mul (by nlinarith [sq_nonneg (u j)]) h4 (integral_nonneg fun _ ↦ by positivity)
        (sq_nonneg _)
    have hδ3 : δ_max ^ 3 ≤ δ_max ^ 2 := by nlinarith
    have hpart1 := mul_le_mul_of_nonneg_left hsum1 (show 0 ≤ 2 * δ_max by positivity)
    have hpart2 := mul_le_mul_of_nonneg_left hsum2 (show 0 ≤ 2 * δ_max ^ 3 by positivity)
    nlinarith [show 0 ≤ 4 * K ^ 4 * ‖S‖ ^ 2 by positivity]
  -- Bound on E[C^2]
  have hC_eq (ω : Ω) : C ω = ⟪X ω, δu⟫_ℝ ^ 2 - ∑ j, (δ j) ^ 2 * (a ω j) ^ 2 := by
    rw [hinner_δu ω, sq, Finset.sum_mul, eq_sub_iff_add_eq]; dsimp only [C]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, show (δ j) ^ 2 * (a ω j) ^ 2 =
      ∑ k, if j = k then δ j * δ k * (a ω j * a ω k) else 0 by simp [sq], ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hjk : j = k <;> simp [hjk] <;> ring
  have hC_dom1 : Integrable (fun ω ↦ 2 * ⟪X ω, δu⟫_ℝ ^ 4) μ :=
    ((memLp_inner_sq_two_m hX δu).integrable_sq.const_mul 2).congr (.of_forall fun _ ↦ by ring)
  have hC_dom2 : Integrable (fun ω ↦ 2 * δ_max ^ 4 * (∑ j, (a ω j) ^ 2) ^ 2) μ :=
    hsum_a2_memLp.integrable_sq.const_mul _
  have hC_pt (ω : Ω) : (C ω) ^ 2 ≤
      2 * ⟪X ω, δu⟫_ℝ ^ 4 + 2 * δ_max ^ 4 * (∑ j, (a ω j) ^ 2) ^ 2 := by
    have hsum_le : ∑ j, (δ j) ^ 2 * (a ω j) ^ 2 ≤ δ_max ^ 2 * ∑ j, (a ω j) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (delta_bounds_m hd_bool hd_mean j).1 (hδ_le j) 2) (sq_nonneg _)
    have hsum_sq : (∑ j, (δ j) ^ 2 * (a ω j) ^ 2) ^ 2 ≤ δ_max ^ 4 * (∑ j, (a ω j) ^ 2) ^ 2 :=
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_le 2).trans_eq (by ring)
    rw [hC_eq ω]
    nlinarith [sq_nonneg (⟪X ω, δu⟫_ℝ ^ 2 + ∑ j, (δ j) ^ 2 * (a ω j) ^ 2),
      show (⟪X ω, δu⟫_ℝ ^ 2) ^ 2 = ⟪X ω, δu⟫_ℝ ^ 4 by ring]
  have hC_bound : ∫ ω, (C ω) ^ 2 ∂μ ≤ 8 * K ^ 4 * δ_max ^ 2 * ‖S‖ ^ 2 := by
    have hmono := integral_mono_of_nonneg (f := fun ω ↦ (C ω) ^ 2) (.of_forall fun _ ↦ sq_nonneg _)
      (show Integrable (fun ω ↦ 2 * ⟪X ω, δu⟫_ℝ ^ 4 +
        2 * δ_max ^ 4 * (∑ j, (a ω j) ^ 2) ^ 2) μ from hC_dom1.add hC_dom2) (.of_forall hC_pt)
    rw [integral_add hC_dom1 hC_dom2, integral_const_mul, integral_const_mul] at hmono
    have hδ4 : δ_max ^ 4 ≤ δ_max ^ 2 := by
      have h2 : δ_max ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg δ_max]
    have h1 := mul_le_mul_of_nonneg_left hinner4 zero_le_two
    have h2 := mul_le_mul_of_nonneg_left hsum_a2_sq (show 0 ≤ 2 * δ_max ^ 4 by positivity)
    nlinarith [show 0 ≤ 8 * K ^ 4 * ‖S‖ ^ 2 by positivity]
  have hC_int : Integrable (fun ω ↦ (C ω) ^ 2) μ := by
    have hC_aesm : AEStronglyMeasurable C μ :=
      ((memLp_inner_sq_two_m hX δu).aestronglyMeasurable.sub (Finset.aestronglyMeasurable_fun_sum _
        fun j _ ↦ (hmem_a2 j).aestronglyMeasurable.const_mul _)).congr (.of_forall fun ω ↦
          (hC_eq ω).symm)
    exact (hC_dom1.add hC_dom2).mono' ((continuous_pow 2).comp_aestronglyMeasurable hC_aesm)
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hC_pt ω)
  have hBC : Integrable (fun ω ↦ 12 * (B ω) ^ 2 + 3 * (C ω) ^ 2) μ :=
    (hB_int.const_mul 12).add (hC_int.const_mul 3)
  have hcomb := integral_mono_of_nonneg
    (f := fun ω ↦ (⟪u, (offDiag (outerProd (Y ω) (Y ω))).toEuclideanLin u⟫_ℝ) ^ 2)
    (.of_forall fun _ ↦ sq_nonneg _)
    (show Integrable (fun ω ↦ 3 * (A ω) ^ 2 + (12 * (B ω) ^ 2 + 3 * (C ω) ^ 2)) μ from
      (hA_int.const_mul 3).add hBC)
    (.of_forall fun ω ↦ by
      change (⟪u, (offDiag (outerProd (Y ω) (Y ω))).toEuclideanLin u⟫_ℝ) ^ 2 ≤ _; rw [hsplit ω]
      nlinarith [sq_nonneg (A ω - 2 * B ω), sq_nonneg (A ω - C ω), sq_nonneg (2 * B ω - C ω)])
  rw [integral_add (hA_int.const_mul 3) hBC,
    integral_add (hB_int.const_mul 12) (hC_int.const_mul 3),
    integral_const_mul, integral_const_mul, integral_const_mul] at hcomb; linarith

end AppendixF2SecondLemma

end Papers.arxiv_2306_00752
