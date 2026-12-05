module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Sébastien Brouillon, Andrea Martin,
   John Lygeros, Florian Dörfler, Giancarlo Ferrari Trecate, "Distributionally robust
   infinite-horizon control: from a pool of samples to the design of dependable controllers",
   arXiv:2312.07324, https://arxiv.org/abs/2312.07324. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07324.Defs
public import PaperLib.Optimization.DistributionallyRobust.WassersteinTailRisk
public import PaperLib.Optimization.Minimax.SionMinimax

/-!
# Piecewise-Linear Wasserstein DRO and CVaR Safety LMIs (`arXiv:2312.07324`)

This module formalizes Proposition 1 (`prop:cvar_original_deterministic_constraint_bounded_support`)
and Lemma 6 (`lem:drinc_constraints`) of Brouillon et al. (`arXiv:2312.07324`) inside
`namespace Papers.arxiv_2312_07324`:

* **Proposition 1 (`prop1_piecewiseLinearRisk_eq_sInf`,
  `prop1_piecewiseLinearRisk_le_iff_exists_lmi`)**: exact Schur-complement LMI reformulation of
  worst-case expected piecewise-linear risk over `wassersteinBall`, valid for all `lam ≥ 0`
  (including `lam = 0`), plus counterexamples (`exists_counterexample_prop1_literal_lambda_zero`,
  `exists_counterexample_prop1_missing_sample_mem`) to the literal source statement eq. (15).
* **Lemma 6 (`lemma6_jointCVaRSafe_iff_sharedLMI`, `lemma6_sharedLMI_implies_individualCVaRSafe`,
  `lemma6_individualCVaRSafe_iff_perRowLMI`)**: Sion minimax equivalence between worst-case joint
  CVaR safety and the shared-`(ρ, τ)` LMI system of eq. (22) (even for unbounded `Ξ`), together
  with the explicit separation witness (`exists_counterexample_lemma6_individual_vs_joint`) between
  row-wise CVaR feasibility (eq. (13)) and joint CVaR / shared-LMI feasibility (eq. (22)).
-/

open scoped Matrix ENNReal
open MeasureTheory ProbabilityTheory Optimization

public section

namespace Papers.arxiv_2312_07324

section Helpers

private lemma wassersteinBall_eq_quadTransportBall {nH d N : ℕ}
    (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 ≤ ε) :
    transportAmbiguityBall
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2 ^ (2 : ℝ))
        (polyhedralSupport H h) (empiricalNoiseMeasure ξHat) ε =
      wassersteinBall H h ξHat ε := by
  have hball := transportAmbiguityBall_edist_rpow_eq_wassersteinAmbiguityBall
    (Ξ := EuclideanSpace ℝ (Fin d)) (p := 2) (by norm_num) (by simp)
    (polyhedralSupport H h) (empiricalNoiseMeasure ξHat) hε
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num,
    show ε ^ (2⁻¹ : ℝ) = Real.sqrt ε by rw [Real.sqrt_eq_rpow, one_div]] at hball
  exact hball

private lemma norm_sub_sq_eq_dotProduct {d : ℕ} (ξ η : EuclideanSpace ℝ (Fin d)) :
    ‖ξ - η‖ ^ 2 = (ξ.ofLp - η.ofLp) ⬝ᵥ (ξ.ofLp - η.ofLp) := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp [star_trivial]

private lemma transpose_mulVec_dotProduct {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) : (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma abs_max_sub_max_le {a₁ a₂ b₁ b₂ c : ℝ} (ha : |a₁ - a₂| ≤ c) (hb : |b₁ - b₂| ≤ c) :
    |max a₁ b₁ - max a₂ b₂| ≤ c := by
  rcases abs_le.mp ha with ⟨_, _⟩; rcases abs_le.mp hb with ⟨_, _⟩
  have h1 : max a₂ b₂ ≤ max a₁ b₁ + c :=
    max_le (by linarith [le_max_left a₁ b₁]) (by linarith [le_max_right a₁ b₁])
  have h2 : max a₁ b₁ ≤ max a₂ b₂ + c :=
    max_le (by linarith [le_max_left a₂ b₂]) (by linarith [le_max_right a₂ b₂])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma continuous_of_lipschitz_dist {E : Type*} [PseudoMetricSpace E] {f : E → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x y, |f x - f y| ≤ C * dist x y) : Continuous f := by
  rw [Metric.continuous_iff]
  refine fun x δ hδ ↦ ⟨δ / (C + 1), div_pos hδ (by positivity), fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  calc |f y - f x| ≤ C * dist y x := h y x
    _ ≤ C * (δ / (C + 1)) := mul_le_mul_of_nonneg_left hy.le hC
    _ < (C + 1) * (δ / (C + 1)) := by nlinarith [div_pos hδ (by positivity : 0 < C + 1)]
    _ = δ := mul_div_cancel₀ δ (by positivity)

private lemma piecewiseLinear_cont_growth {d J : ℕ} (hJ : 0 < J)
    (a : Fin J → Fin d → ℝ) (b : Fin J → ℝ) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun ξ ↦ Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ (fun j ↦ a j ⬝ᵥ ξ.ofLp + b j)
    Continuous f ∧
      ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ ξ, |f ξ| ≤ C₁ + C₂ * ‖ξ‖ ^ 2 := by
  intro f
  let K : ℝ := ∑ j : Fin J, ∑ k : Fin d, |a j k|
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hpt : ∀ ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d), f ξ₁ - f ξ₂ ≤ K * ‖ξ₁ - ξ₂‖ := fun ξ₁ ξ₂ ↦ by
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    have h1 : a j ⬝ᵥ ξ₁.ofLp - a j ⬝ᵥ ξ₂.ofLp = a j ⬝ᵥ (ξ₁ - ξ₂).ofLp := by
      rw [← dotProduct_sub]; rfl
    have h2 : |a j ⬝ᵥ (ξ₁ - ξ₂).ofLp| ≤ (∑ k : Fin d, |a j k|) * ‖ξ₁ - ξ₂‖ := calc
      |∑ k : Fin d, a j k * (ξ₁ - ξ₂).ofLp k| ≤ ∑ k, |a j k * (ξ₁ - ξ₂).ofLp k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, |a j k| * ‖ξ₁ - ξ₂‖ := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ξ₁ - ξ₂) k) (abs_nonneg _)
      _ = (∑ k, |a j k|) * ‖ξ₁ - ξ₂‖ := by rw [← Finset.sum_mul]
    have h3 : (∑ k, |a j k|) ≤ K := Finset.single_le_sum
      (f := fun j' ↦ ∑ k, |a j' k|) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ j)
    have hdiff := (le_abs_self _).trans
      (h1 ▸ h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)))
    linarith [Finset.le_sup' (fun j ↦ a j ⬝ᵥ ξ₂.ofLp + b j) (Finset.mem_univ j)]
  have hLip : ∀ ξ₁ ξ₂, |f ξ₁ - f ξ₂| ≤ K * ‖ξ₁ - ξ₂‖ := fun ξ₁ ξ₂ ↦
    abs_le.mpr ⟨by have := hpt ξ₂ ξ₁; rw [norm_sub_rev] at this; linarith, hpt ξ₁ ξ₂⟩
  refine ⟨continuous_of_lipschitz_dist hK fun x y ↦ (dist_eq_norm x y).symm ▸ hLip x y,
    |f 0| + K, K, by positivity, hK, fun ξ ↦ ?_⟩
  have h0 := hLip ξ 0; rw [sub_zero] at h0
  have htri : |f ξ| ≤ |f 0| + K * ‖ξ‖ := by
    have h1 := abs_add_le (f ξ - f 0) (f 0)
    rw [sub_add_cancel] at h1
    linarith
  have hnorm : ‖ξ‖ ≤ 1 + ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg (‖ξ‖ - 1 / 2)]
  linarith [mul_le_mul_of_nonneg_left hnorm hK]

private lemma isFullDimPolytope_box {a₀ b₀ a₁ b₁ : ℝ} (ha : a₀ < b₀) (hb : a₁ < b₁) :
    let H : Matrix (Fin 4) (Fin 2) ℝ := ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
    let h : Fin 4 → ℝ := ![b₀, -a₀, b₁, -a₁]
    IsFullDimPolytope H h := by
  intro H h
  let ξ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(a₀ + b₀) / 2, (a₁ + b₁) / 2]
  refine ⟨⟨ξ₀, mem_interior.mpr ⟨{ξ | ∀ k : Fin 4, (H *ᵥ ξ.ofLp) k < h k}, fun ξ hξ k ↦ (hξ k).le,
    ?_, fun k ↦ by fin_cases k <;> simp [H, h, ξ₀, Matrix.mulVec, dotProduct] <;> linarith⟩⟩, ?_⟩
  · simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k ↦ isOpen_lt (((continuous_apply k).comp
      (Matrix.mulVecLin H).continuous_of_finiteDimensional).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
    refine ⟨|a₀| + |b₀| + |a₁| + |b₁| + 1, fun ξ hξ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0 : ξ.ofLp 0 ≤ b₀ := by simpa [H, h, Matrix.mulVec, dotProduct] using hξ 0
    have h1 : -ξ.ofLp 0 ≤ -a₀ := by simpa [H, h, Matrix.mulVec, dotProduct] using hξ 1
    have h2 : ξ.ofLp 1 ≤ b₁ := by simpa [H, h, Matrix.mulVec, dotProduct] using hξ 2
    have h3 : -ξ.ofLp 1 ≤ -a₁ := by simpa [H, h, Matrix.mulVec, dotProduct] using hξ 3
    have habs0 : |ξ.ofLp 0| ≤ |a₀| + |b₀| := abs_le.mpr
      ⟨by linarith [neg_le_abs a₀, abs_nonneg b₀], by linarith [le_abs_self b₀, abs_nonneg a₀]⟩
    have habs1 : |ξ.ofLp 1| ≤ |a₁| + |b₁| := abs_le.mpr
      ⟨by linarith [neg_le_abs a₁, abs_nonneg b₁], by linarith [le_abs_self b₁, abs_nonneg a₁]⟩
    have hsq : ‖ξ‖ ^ 2 ≤ (|a₀| + |b₀| + |a₁| + |b₁| + 1) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_two]
      have hsq0 : ξ.ofLp 0 * ξ.ofLp 0 ≤ (|a₀| + |b₀|) ^ 2 := by nlinarith [abs_le.mp habs0]
      have hsq1 : ξ.ofLp 1 * ξ.ofLp 1 ≤ (|a₁| + |b₁|) ^ 2 := by nlinarith [abs_le.mp habs1]
      nlinarith [abs_nonneg a₀, abs_nonneg b₀, abs_nonneg a₁, abs_nonneg b₁]
    exact le_of_sq_le_sq hsq (by positivity)

end Helpers

section Proposition1

/-- Worst-case expected piecewise-linear loss over `wassersteinBall H h ξHat ε` (eq. (14)). -/
@[expose]
noncomputable def piecewiseLinearRisk {nH d N J : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ)
    (h : Fin nH → ℝ) (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (hJ : 0 < J)
    (a : Fin J → Fin d → ℝ) (b : Fin J → ℝ) : ℝ :=
  sSup ((fun Q : Measure (EuclideanSpace ℝ (Fin d)) ↦
    ∫ ξ, Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
      (fun j : Fin J ↦ a j ⬝ᵥ ξ.ofLp + b j) ∂Q) '' wassersteinBall H h ξHat ε)

theorem piecewiseLinearRisk_def {nH d N J : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ)
    (h : Fin nH → ℝ) (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (hJ : 0 < J)
    (a : Fin J → Fin d → ℝ) (b : Fin J → ℝ) :
    piecewiseLinearRisk H h ξHat ε hJ a b =
      sSup ((fun Q : Measure (EuclideanSpace ℝ (Fin d)) ↦
        ∫ ξ, Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
          (fun j : Fin J ↦ a j ⬝ᵥ ξ.ofLp + b j) ∂Q) '' wassersteinBall H h ξHat ε) :=
  rfl

/-- Schur-complement LMI feasibility for Proposition 1 (`eq:prop_dro_general_risk_dual`), valid for
all `lam ≥ 0` including `lam = 0`. -/
@[expose]
def PiecewiseLinearLMIFeasible {nH d N J : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin J → Fin d → ℝ) (b : Fin J → ℝ)
    (lam : ℝ) (s : Fin N → ℝ) (κ : Fin N → Fin J → Fin nH → ℝ) : Prop :=
  0 ≤ lam ∧ (∀ i j k, 0 ≤ κ i j k) ∧
    ∀ i j, (quadLMI (s i - b j - a j ⬝ᵥ (ξHat i).ofLp - (h - H *ᵥ (ξHat i).ofLp) ⬝ᵥ κ i j)
      (a j - Hᵀ *ᵥ κ i j) ((4 * lam) • (1 : Matrix (Fin d) (Fin d) ℝ))).PosSemidef

theorem piecewiseLinearLMIFeasible_def {nH d N J : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ)
    (h : Fin nH → ℝ) (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin J → Fin d → ℝ)
    (b : Fin J → ℝ) (lam : ℝ) (s : Fin N → ℝ) (κ : Fin N → Fin J → Fin nH → ℝ) :
    PiecewiseLinearLMIFeasible H h ξHat a b lam s κ =
      (0 ≤ lam ∧ (∀ i j k, 0 ≤ κ i j k) ∧
        ∀ i j, (quadLMI (s i - b j - a j ⬝ᵥ (ξHat i).ofLp - (h - H *ᵥ (ξHat i).ofLp) ⬝ᵥ κ i j)
          (a j - Hᵀ *ᵥ κ i j) ((4 * lam) • (1 : Matrix (Fin d) (Fin d) ℝ))).PosSemidef) :=
  rfl

@[simp, grind =]
theorem piecewiseLinearLMIFeasible_iff {nH d N J : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} {a : Fin J → Fin d → ℝ}
    {b : Fin J → ℝ} {lam : ℝ} {s : Fin N → ℝ} {κ : Fin N → Fin J → Fin nH → ℝ} :
    PiecewiseLinearLMIFeasible H h ξHat a b lam s κ ↔
      0 ≤ lam ∧ (∀ i j k, 0 ≤ κ i j k) ∧
        ∀ i j, (quadLMI (s i - b j - a j ⬝ᵥ (ξHat i).ofLp - (h - H *ᵥ (ξHat i).ofLp) ⬝ᵥ κ i j)
          (a j - Hᵀ *ᵥ κ i j) ((4 * lam) • (1 : Matrix (Fin d) (Fin d) ℝ))).PosSemidef :=
  Iff.rfl

private lemma inner_affine_le_of_quadLMI {nH d : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} (ξ₀ : EuclideanSpace ℝ (Fin d)) (a : Fin d → ℝ) (b lam s : ℝ)
    (hlam : 0 ≤ lam) (κ : Fin nH → ℝ) (hκ : ∀ k, 0 ≤ κ k)
    (hlmi : (quadLMI (s - b - a ⬝ᵥ ξ₀.ofLp - (h - H *ᵥ ξ₀.ofLp) ⬝ᵥ κ)
      (a - Hᵀ *ᵥ κ) ((4 * lam) • (1 : Matrix (Fin d) (Fin d) ℝ))).PosSemidef) :
    ∀ ξ ∈ polyhedralSupport H h, a ⬝ᵥ ξ.ofLp + b - lam * ‖ξ - ξ₀‖ ^ 2 ≤ s := by
  intro ξ hξ
  rw [posSemidef_quadLMI_four_smul_one_iff _ _ hlam] at hlmi
  have hslack : 0 ≤ (h - H *ᵥ ξ.ofLp) ⬝ᵥ κ :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (sub_nonneg.mpr (hξ k)) (hκ k)
  have hcomp_eq : (a - Hᵀ *ᵥ κ) ⬝ᵥ (ξ.ofLp - ξ₀.ofLp) =
      a ⬝ᵥ ξ.ofLp - a ⬝ᵥ ξ₀.ofLp - (h - H *ᵥ ξ₀.ofLp) ⬝ᵥ κ + (h - H *ᵥ ξ.ofLp) ⬝ᵥ κ := by
    simp only [sub_dotProduct, dotProduct_sub, transpose_mulVec_dotProduct, dotProduct_comm _ κ]
    ring
  rw [norm_sub_sq_eq_dotProduct]
  set p := ξ.ofLp - ξ₀.ofLp; set v := a - Hᵀ *ᵥ κ
  split_ifs at hlmi with hlam0
  · subst hlam0; have : v ⬝ᵥ p = 0 := by simp [v, hlmi.1]
    linarith [hlmi.2]
  · have hquad_nn : 0 ≤ lam * ((p - (1 / (2 * lam)) • v) ⬝ᵥ (p - (1 / (2 * lam)) • v)) :=
      mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    have hid : v ⬝ᵥ p - lam * (p ⬝ᵥ p) = (v ⬝ᵥ v) / (4 * lam) -
        lam * ((p - (1 / (2 * lam)) • v) ⬝ᵥ (p - (1 / (2 * lam)) • v)) := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm p v]; field_simp; ring
    linarith

private lemma exists_quadLMI_of_forall_affine_le {nH d : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} {ξ₀ : EuclideanSpace ℝ (Fin d)} (hξ₀ : ξ₀ ∈ polyhedralSupport H h)
    (a : Fin d → ℝ) (b lam s : ℝ) (hlam : 0 ≤ lam)
    (hle : ∀ ξ ∈ polyhedralSupport H h, a ⬝ᵥ ξ.ofLp + b - lam * ‖ξ - ξ₀‖ ^ 2 ≤ s) :
    ∃ κ : Fin nH → ℝ, (∀ k, 0 ≤ κ k) ∧
      (quadLMI (s - b - a ⬝ᵥ ξ₀.ofLp - (h - H *ᵥ ξ₀.ofLp) ⬝ᵥ κ)
        (a - Hᵀ *ᵥ κ) ((4 * lam) • (1 : Matrix (Fin d) (Fin d) ℝ))).PosSemidef := by
  simp_rw [posSemidef_quadLMI_four_smul_one_iff _ _ hlam]
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp only [↓reduceIte]
    obtain ⟨κ, hκ, hHT, hκh⟩ := (Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff
      ⟨ξ₀.ofLp, hξ₀⟩ a (s - b)).mp fun x hx ↦ by
        have := hle (WithLp.toLp 2 x) hx; simp only [zero_mul, sub_zero] at this; linarith
    refine ⟨κ, hκ, sub_eq_zero.mpr hHT.symm, ?_⟩
    have hcancel : a ⬝ᵥ ξ₀.ofLp + (h - H *ᵥ ξ₀.ofLp) ⬝ᵥ κ = κ ⬝ᵥ h := by
      rw [← hHT, transpose_mulVec_dotProduct, sub_dotProduct, dotProduct_comm h κ,
        dotProduct_comm (H *ᵥ ξ₀.ofLp) κ]; ring
    linarith
  · simp only [hlam_pos.ne', ↓reduceIte]
    let Hqp : Matrix (Fin d) (Fin d) ℝ := (2 * lam) • (1 : Matrix (Fin d) (Fin d) ℝ)
    have hHqp : Hqp.PosDef := Matrix.PosDef.one.smul (by positivity)
    let b_qp : Fin nH → ℝ := h - H *ᵥ ξ₀.ofLp
    obtain ⟨p, κ, hkkt, _⟩ := Optimization.exists_isQPKKT_of_posDef
      hHqp (-a) H b_qp ⟨0, fun k ↦ by simpa [b_qp] using hξ₀ k⟩
    have hpt := hle (WithLp.toLp 2 (ξ₀.ofLp + p)) fun k ↦ by
      have hk := hkkt.1 k; rw [Matrix.mulVec_add, Pi.add_apply]; dsimp [b_qp] at hk; linarith
    have hdiff_sq : ‖WithLp.toLp 2 (ξ₀.ofLp + p) - ξ₀‖ ^ 2 = p ⬝ᵥ p := by
      rw [norm_sub_sq_eq_dotProduct, show (WithLp.toLp 2 (ξ₀.ofLp + p)).ofLp - ξ₀.ofLp = p by
        ext k; simp]
    have hstat : a - Hᵀ *ᵥ κ = (2 * lam) • p := by
      ext k; have hsk := congrFun hkkt.2.2.2 k
      simp only [Hqp, Pi.add_apply, Pi.neg_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsk
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
    have hgrad := Optimization.dotProduct_grad_eq_of_isQPKKT hkkt
    simp only [Hqp, neg_dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul] at hgrad
    have hnorm_v : ((a - Hᵀ *ᵥ κ) ⬝ᵥ (a - Hᵀ *ᵥ κ)) / (4 * lam) = lam * (p ⬝ᵥ p) := by
      rw [hstat, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hne : lam ≠ 0 := hlam_pos.ne'; field_simp; ring
    rw [hdiff_sq, show a ⬝ᵥ (WithLp.toLp 2 (ξ₀.ofLp + p)).ofLp = a ⬝ᵥ ξ₀.ofLp + a ⬝ᵥ p by
      rw [← dotProduct_add]] at hpt
    refine ⟨κ, hkkt.2.1, ?_⟩
    rw [hnorm_v]; dsimp [b_qp] at hgrad; rw [dotProduct_comm κ] at hgrad; linarith

/-- **Proposition 1 (`prop:cvar_original_deterministic_constraint_bounded_support`, value equality
and attainment)**: under `0 < N`, `0 < J`, `0 < ε`, and `∀ i, ξHat i ∈ polyhedralSupport H h`,
the worst-case piecewise-linear risk equals the infimum of the LMI reformulation and the infimum
is attained. -/
theorem prop1_piecewiseLinearRisk_eq_sInf {nH d N J : ℕ} (hN : 0 < N) (hJ : 0 < J)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε : ℝ} (hε : 0 < ε) (a : Fin J → Fin d → ℝ) (b : Fin J → ℝ) :
    let S : Set ℝ :=
      {v | ∃ lam s κ, PiecewiseLinearLMIFeasible H h ξHat a b lam s κ ∧
        v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i}
    piecewiseLinearRisk H h ξHat ε hJ a b = sInf S ∧
      IsLeast S (piecewiseLinearRisk H h ξHat ε hJ a b) := by
  intro S
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ξ ↦ Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ (fun j : Fin J ↦ a j ⬝ᵥ ξ.ofLp + b j)
  obtain ⟨hf_cont, C₁, C₂, _, _, hgrowth⟩ := piecewiseLinear_cont_growth hJ a b
  let w : Fin N → ℝ := fun _ ↦ (1 : ℝ) / N
  have hw : IsWeightVec w := isWeightVec_uniform hN
  have hball_eq := wassersteinBall_eq_quadTransportBall H h ξHat hε.le
  obtain ⟨lamStar, hlamStar_mem, _, hlamStar_eq⟩ :=
    Optimization.exists_isLeast_quadWassersteinDualObj_of_pos hξ hw hε hf_cont.measurable
      (fun ξ _ ↦ hgrowth ξ)
  have hrisk_eq : piecewiseLinearRisk H h ξHat ε hJ a b =
      Optimization.quadWassersteinDualObj (polyhedralSupport H h) ξHat w ε f lamStar := by
    rw [piecewiseLinearRisk_def]
    change sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) '' wassersteinBall H h ξHat ε) = _
    rw [← hball_eq, empiricalNoiseMeasure_def]; exact hlamStar_eq.symm
  have hmem_S : piecewiseLinearRisk H h ξHat ε hJ a b ∈ S := by
    rcases (Optimization.mem_quadWassersteinDualFeasible_iff_of_pos
      (fun _ ↦ one_div_pos.mpr (Nat.cast_pos.mpr hN))).mp hlamStar_mem with ⟨hlam0, hbdd⟩
    let s : Fin N → ℝ :=
      fun i ↦ sSup ((fun ξ ↦ f ξ - lamStar * ‖ξ - ξHat i‖ ^ 2) '' polyhedralSupport H h)
    have hκ_ex : ∀ i : Fin N, ∀ j : Fin J, ∃ κij : Fin nH → ℝ, (∀ k, 0 ≤ κij k) ∧
        (quadLMI (s i - b j - a j ⬝ᵥ (ξHat i).ofLp - (h - H *ᵥ (ξHat i).ofLp) ⬝ᵥ κij)
          (a j - Hᵀ *ᵥ κij) ((4 * lamStar) • (1 : Matrix (Fin d) (Fin d) ℝ))).PosSemidef :=
      fun i j ↦ exists_quadLMI_of_forall_affine_le (hξ i) (a j) (b j) lamStar (s i) hlam0
        fun ξ hξm ↦ by
          have h1 : a j ⬝ᵥ ξ.ofLp + b j ≤ f ξ :=
            Finset.le_sup' (fun j ↦ a j ⬝ᵥ ξ.ofLp + b j) (Finset.mem_univ j)
          have h2 : f ξ - lamStar * ‖ξ - ξHat i‖ ^ 2 ≤ s i := le_csSup (hbdd i) ⟨ξ, hξm, rfl⟩
          linarith
    refine ⟨lamStar, s, fun i j ↦ (hκ_ex i j).choose,
      ⟨hlam0, fun i j ↦ (hκ_ex i j).choose_spec.1, fun i j ↦ (hκ_ex i j).choose_spec.2⟩, ?_⟩
    rw [hrisk_eq, Optimization.quadWassersteinDualObj_apply]; simp only [w, ← Finset.mul_sum]; rfl
  have hlb : ∀ v ∈ S, piecewiseLinearRisk H h ξHat ε hJ a b ≤ v := by
    rintro v ⟨lam, s, κ, ⟨hlam0, hκ0, hlmi⟩, rfl⟩
    have hpt : ∀ i ξ, ξ ∈ polyhedralSupport H h → f ξ - lam * ‖ξ - ξHat i‖ ^ 2 ≤ s i :=
      fun i ξ hξm ↦ sub_le_iff_le_add.mpr (Finset.sup'_le _ _ fun j _ ↦ by
        linarith [inner_affine_le_of_quadLMI (ξHat i) (a j) (b j) lam (s i) hlam0 (κ i j)
          (hκ0 i j) (hlmi i j) ξ hξm])
    have hlam_mem :
        lam ∈ Optimization.quadWassersteinDualFeasible (polyhedralSupport H h) ξHat w f :=
      (Optimization.mem_quadWassersteinDualFeasible_iff_of_pos
        (fun _ ↦ one_div_pos.mpr (Nat.cast_pos.mpr hN))).mpr
          ⟨hlam0, fun i ↦ ⟨s i, by rintro _ ⟨ξ, hξm, rfl⟩; exact hpt i ξ hξm⟩⟩
    have hdual_le : Optimization.quadWassersteinDualObj (polyhedralSupport H h) ξHat w ε f lam ≤
        lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i := by
      rw [Optimization.quadWassersteinDualObj_apply, Finset.mul_sum]
      have hsup_le : ∀ i, sSup ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖ ^ 2) '' polyhedralSupport H h) ≤
          s i := fun i ↦ csSup_le ⟨_, ⟨ξHat i, hξ i, rfl⟩⟩
            (by rintro _ ⟨ξ, hξm, rfl⟩; exact hpt i ξ hξm)
      linarith [Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
        mul_le_mul_of_nonneg_left (hsup_le i) (by positivity : 0 ≤ (1 / (N : ℝ)))]
    have hrisk_le : piecewiseLinearRisk H h ξHat ε hJ a b ≤
        Optimization.quadWassersteinDualObj (polyhedralSupport H h) ξHat w ε f lam := by
      rw [piecewiseLinearRisk_def]
      refine csSup_le ((wassersteinBall_nonempty hN hξ hε.le).image _) ?_
      rintro _ ⟨Q, hQ, rfl⟩; rw [← hball_eq] at hQ
      exact Optimization.integral_le_quadWassersteinDualObj hw hε.le hQ
        (Optimization.integrable_of_mem_quadTransportBall_of_quadGrowth hw hQ hf_cont.measurable
          (fun ξ _ ↦ hgrowth ξ)) hlam_mem
    exact hrisk_le.trans hdual_le
  have hleast : IsLeast S (piecewiseLinearRisk H h ξHat ε hJ a b) := ⟨hmem_S, hlb⟩
  exact ⟨hleast.csInf_eq.symm, hleast⟩

/-- **Proposition 1 (`prop:cvar_original_deterministic_constraint_bounded_support`, epigraph
equivalence)**: `piecewiseLinearRisk ≤ c` iff there exists a feasible `(lam, s, κ)` attaining
LMI objective `≤ c`. -/
theorem prop1_piecewiseLinearRisk_le_iff_exists_lmi {nH d N J : ℕ} (hN : 0 < N) (hJ : 0 < J)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε : ℝ} (hε : 0 < ε) (a : Fin J → Fin d → ℝ) (b : Fin J → ℝ) (c : ℝ) :
    piecewiseLinearRisk H h ξHat ε hJ a b ≤ c ↔
      ∃ lam s κ, PiecewiseLinearLMIFeasible H h ξHat a b lam s κ ∧
        lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i ≤ c := by
  have hleast := (prop1_piecewiseLinearRisk_eq_sInf hN hJ hξ hε a b).2
  exact ⟨fun hc ↦ let ⟨lam, s, κ, hf, heq⟩ := hleast.1; ⟨lam, s, κ, hf, heq ▸ hc⟩,
    fun ⟨lam, s, κ, hf, hobj⟩ ↦ (hleast.2 ⟨lam, s, κ, hf, rfl⟩).trans hobj⟩

/-- **Counterexample to literal eq. (15) at `lam = 0`**: for `Ξ = [-1, 2] × [-1, 3]` and `ε = 100`,
`piecewiseLinearRisk = 8.2` is attained at `lam = 0`, whereas every feasible `(lam, s, κ)` with
strictly positive `0 < lam` has objective strictly greater than `8.2` (so the `1 / (4 * lam)`
division in literal eq. (15) excludes the optimal multiplier `lam = 0`). -/
theorem exists_counterexample_prop1_literal_lambda_zero :
    let H : Matrix (Fin 4) (Fin 2) ℝ := ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
    let h : Fin 4 → ℝ := ![2, 1, 3, 1]
    let ξHat : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1 / 2, 1]]
    let a : Fin 1 → Fin 2 → ℝ := ![![1, 2]]
    let b : Fin 1 → ℝ := ![1 / 5]
    IsFullDimPolytope H h ∧
    (∀ i, ξHat i ∈ polyhedralSupport H h) ∧
    piecewiseLinearRisk H h ξHat 100 Nat.one_pos a b = 41 / 5 ∧
    (∃ s κ, PiecewiseLinearLMIFeasible H h ξHat a b 0 s κ ∧
      (0 : ℝ) * 100 + (1 / (2 : ℝ)) * ∑ i : Fin 2, s i = 41 / 5) ∧
    (∀ lam s κ, 0 < lam → PiecewiseLinearLMIFeasible H h ξHat a b lam s κ →
      41 / 5 < lam * 100 + (1 / (2 : ℝ)) * ∑ i : Fin 2, s i) := by
  intro H h ξHat a b
  have hfull : IsFullDimPolytope H h := by
    simpa [H, h] using isFullDimPolytope_box (a₀ := (-1 : ℝ)) (b₀ := 2) (a₁ := (-1 : ℝ)) (b₁ := 3)
      (by norm_num) (by norm_num)
  have hξ : ∀ i, ξHat i ∈ polyhedralSupport H h := fun i k ↦ by
    fin_cases i <;> fin_cases k <;> simp [H, h, ξHat, Matrix.mulVec, dotProduct] <;> norm_num
  let s₀ : Fin 2 → ℝ := ![41 / 5, 41 / 5]
  let κ₀ : Fin 2 → Fin 1 → Fin 4 → ℝ := fun _ _ ↦ ![1, 0, 2, 0]
  have hfeas₀ : PiecewiseLinearLMIFeasible H h ξHat a b 0 s₀ κ₀ := by
    refine ⟨le_rfl, fun i j k ↦ by fin_cases k <;> simp [κ₀], fun i j ↦ ?_⟩
    rw [posSemidef_quadLMI_four_smul_one_iff _ _ le_rfl]
    simp only [↓reduceIte]; fin_cases j; fin_cases i <;> dsimp <;> refine ⟨?_, ?_⟩
    · ext m; fin_cases m <;> simp [H, a, κ₀, Matrix.transpose]
    · simp [H, h, ξHat, a, b, s₀, κ₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num
    · ext m; fin_cases m <;> simp [H, a, κ₀, Matrix.transpose]
    · simp [H, h, ξHat, a, b, s₀, κ₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num
  have hobj₀ : (0 : ℝ) * 100 + (1 / (2 : ℝ)) * ∑ i : Fin 2, s₀ i = 41 / 5 := by
    simp [s₀, Fin.sum_univ_two]; norm_num
  have hrisk_le : piecewiseLinearRisk H h ξHat 100 Nat.one_pos a b ≤ 41 / 5 :=
    (prop1_piecewiseLinearRisk_le_iff_exists_lmi (by norm_num) Nat.one_pos hξ
      (by norm_num) a b (41 / 5)).mpr ⟨0, s₀, κ₀, hfeas₀, hobj₀.le⟩
  let ξStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
  have hξStar : ξStar ∈ polyhedralSupport H h := fun k ↦ by
    fin_cases k <;> simp [H, h, ξStar, Matrix.mulVec, dotProduct] <;> norm_num
  have hdirac_mem : Measure.dirac ξStar ∈ wassersteinBall H h ξHat 100 := by
    have hP₀ : IsProbabilityMeasure (empiricalNoiseMeasure ξHat) :=
      isProbabilityMeasure_empiricalNoiseMeasure (by norm_num) ξHat
    have hmem := Optimization.dirac_mem_transportAmbiguityBall_of_diam_le
      (c := fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ edist z.1 z.2 ^ (2 : ℝ))
      (empiricalNoiseMeasure_mem_wassersteinBall (by norm_num) hξ (by norm_num : (0 : ℝ) ≤ 100)).2.1
      hξStar (ε := 100) fun x hx ↦ by
        have hx0 : x.ofLp 0 ≤ 2 := by simpa [H, h, Matrix.mulVec, dotProduct] using hx 0
        have hx1 : -x.ofLp 0 ≤ 1 := by simpa [H, h, Matrix.mulVec, dotProduct] using hx 1
        have hx2 : x.ofLp 1 ≤ 3 := by simpa [H, h, Matrix.mulVec, dotProduct] using hx 2
        have hx3 : -x.ofLp 1 ≤ 1 := by simpa [H, h, Matrix.mulVec, dotProduct] using hx 3
        have hsq : ‖x - ξStar‖ ^ 2 ≤ 100 := by
          rw [norm_sub_sq_eq_dotProduct, dotProduct, Fin.sum_univ_two]
          simp only [Pi.sub_apply, ξStar, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
        rw [edist_dist, dist_eq_norm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hsq
    rwa [wassersteinBall_eq_quadTransportBall H h ξHat (by norm_num)] at hmem
  have hrisk_ge : 41 / 5 ≤ piecewiseLinearRisk H h ξHat 100 Nat.one_pos a b := by
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦
      Finset.univ.sup' ⟨⟨0, Nat.one_pos⟩, Finset.mem_univ _⟩ (fun j : Fin 1 ↦ a j ⬝ᵥ ξ.ofLp + b j)
    obtain ⟨hf_cont, _, _, _, _, hgrowth⟩ := piecewiseLinear_cont_growth Nat.one_pos a b
    have hbdd := Optimization.bddAbove_integral_quadTransportBall_of_quadGrowth
      (S := polyhedralSupport H h) (ξHat := ξHat) (isWeightVec_uniform (N := 2) (by norm_num))
      (ε := (100 : ℝ)) (by norm_num) hf_cont.measurable (fun ξ _ ↦ hgrowth ξ)
    rw [← empiricalNoiseMeasure_def, wassersteinBall_eq_quadTransportBall H h ξHat (by norm_num)]
      at hbdd
    have hdir := le_csSup hbdd ⟨Measure.dirac ξStar, hdirac_mem, rfl⟩
    have hint : ∫ ξ, f ξ ∂Measure.dirac ξStar = 41 / 5 := by
      rw [integral_dirac]; dsimp [f]; simp [a, b, ξStar, dotProduct]; norm_num
    exact hint ▸ hdir
  refine ⟨hfull, hξ, le_antisymm hrisk_le hrisk_ge, ⟨s₀, κ₀, hfeas₀, hobj₀⟩, ?_⟩
  rintro lam s κ hlam ⟨hlam0, hκ0, hlmi⟩
  have hs0 := inner_affine_le_of_quadLMI (ξHat 0) (a 0) (b 0) lam (s 0) hlam0 (κ 0 0)
    (hκ0 0 0) (hlmi 0 0) ξStar hξStar
  have hs1 := inner_affine_le_of_quadLMI (ξHat 1) (a 0) (b 0) lam (s 1) hlam0 (κ 1 0)
    (hκ0 1 0) (hlmi 1 0) ξStar hξStar
  have hn0 : ‖ξStar - ξHat 0‖ ^ 2 = 13 := by
    rw [norm_sub_sq_eq_dotProduct]; simp [ξStar, ξHat, dotProduct, Fin.sum_univ_two]; norm_num
  have hn1 : ‖ξStar - ξHat 1‖ ^ 2 = 25 / 4 := by
    rw [norm_sub_sq_eq_dotProduct]; simp [ξStar, ξHat, dotProduct, Fin.sum_univ_two]; norm_num
  have hd : a 0 ⬝ᵥ ξStar.ofLp + b 0 = 41 / 5 := by simp [a, b, ξStar, dotProduct]; norm_num
  rw [hn0, hd] at hs0; rw [hn1, hd] at hs1; simp only [Fin.sum_univ_two]; linarith

/-- **Counterexample to literal eq. (15) without sample-support membership**: when
`ξHat i ∈ Ξ` is omitted (`ξHat = ![(5, 0)]`, `Ξ = [-1, 2] × [-1, 3]`, `ε = 1`),
`wassersteinBall` is empty whereas the LMI reformulation of eq. (15) remains feasible and
unbounded below. -/
theorem exists_counterexample_prop1_missing_sample_mem :
    let H : Matrix (Fin 4) (Fin 2) ℝ := ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
    let h : Fin 4 → ℝ := ![2, 1, 3, 1]
    let ξHat : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![5, 0]]
    let a : Fin 1 → Fin 2 → ℝ := ![![1, 0]]
    let b : Fin 1 → ℝ := ![0]
    IsFullDimPolytope H h ∧
    wassersteinBall H h ξHat 1 = ∅ ∧
    ∀ M : ℝ, ∃ lam s κ, PiecewiseLinearLMIFeasible H h ξHat a b lam s κ ∧
      lam * 1 + (1 / (1 : ℝ)) * ∑ i : Fin 1, s i ≤ M := by
  intro H h ξHat a b
  have hfull : IsFullDimPolytope H h := by
    simpa [H, h] using isFullDimPolytope_box (a₀ := (-1 : ℝ)) (b₀ := 2) (a₁ := (-1 : ℝ)) (b₁ := 3)
      (by norm_num) (by norm_num)
  have hempty : wassersteinBall H h ξHat 1 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; intro Q hQ
    rw [← wassersteinBall_eq_quadTransportBall H h ξHat zero_le_one] at hQ
    have hprobQ : IsProbabilityMeasure Q := hQ.1
    have hP₀ : IsProbabilityMeasure (empiricalNoiseMeasure ξHat) :=
      isProbabilityMeasure_empiricalNoiseMeasure Nat.one_pos ξHat
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have h2_cast : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    have hW_le : TauCeti.wassersteinEDist 2 (empiricalNoiseMeasure ξHat) Q ≤ ENNReal.ofReal 1 :=
      (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp (by
        simpa [ENNReal.one_rpow] using (by
          rw [← h2, TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist (by norm_num)
            (by simp), h2]; exact hQ.2.2 :
          TauCeti.wassersteinEDist 2 (empiricalNoiseMeasure ξHat) Q ^ (2 : ℝ) ≤ ENNReal.ofReal 1))
    obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp
      (hW_le.trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)))
    have hπ_rpow : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π < ENNReal.ofReal 4 := by
      have hlin := TauCeti.eLpNorm_rpow_eq_lintegral (μ := π) (p := 2) (by norm_num) (by simp)
        measurable_edist.aemeasurable
      rw [h2] at hlin; simp_rw [h2_cast, ENNReal.rpow_natCast] at hlin ⊢
      have hpow := (ENNReal.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) < 2)).mpr hπ_lt
      simp only [h2_cast, ENNReal.rpow_natCast] at hpow
      rw [hlin, ← ENNReal.ofReal_pow (by norm_num),
        show ((2 : ℕ) : ℝ) ^ 2 = 4 by norm_num] at hpow
      exact hpow
    have hae_fst : ∀ᵐ z ∂π, z.1 = ξHat 0 :=
      hπ.measurePreserving_fst.quasiMeasurePreserving.ae (p := fun x ↦ x = ξHat 0) (by
        rw [ae_iff, empiricalNoiseMeasure_def, finiteProbMeasure_apply_of_measurableSingletonClass]
        simp)
    have hae_ge : ∀ᵐ z ∂π, ENNReal.ofReal 9 ≤ edist z.1 z.2 ^ (2 : ℝ) := by
      filter_upwards [hae_fst, hπ.measurePreserving_snd.quasiMeasurePreserving.ae
        (ae_iff.mpr hQ.2.1)] with z hz1 hz2
      have h0 : z.2.ofLp 0 ≤ 2 := by simpa [H, h, Matrix.mulVec, dotProduct] using hz2 0
      have hdist_sq : (9 : ℝ) ≤ ‖z.1 - z.2‖ ^ 2 := by
        rw [hz1, norm_sub_sq_eq_dotProduct, dotProduct, Fin.sum_univ_two]
        simp only [Pi.sub_apply, show (ξHat 0).ofLp 0 = 5 by simp [ξHat]]
        nlinarith [sq_nonneg ((ξHat 0).ofLp 1 - z.2.ofLp 1)]
      rw [edist_dist, dist_eq_norm, h2_cast, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hdist_sq
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hlow : ENNReal.ofReal 9 ≤ ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π :=
      (by simp : ENNReal.ofReal 9 = ∫⁻ _ : _, ENNReal.ofReal 9 ∂π).trans_le
        (lintegral_mono_ae hae_ge)
    have hlt9 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp (hlow.trans_lt hπ_rpow)
    linarith
  refine ⟨hfull, hempty, fun M ↦ ?_⟩
  let t : ℝ := max 1 (|M| + 10)
  have ht1 : 1 ≤ t := le_max_left _ _; have ht0 : 0 < t := by linarith
  let lam : ℝ := t / 2; let s : Fin 1 → ℝ := ![5 - 3 * t + (1 - t) ^ 2 / (2 * t)]
  let κ : Fin 1 → Fin 1 → Fin 4 → ℝ := fun _ _ ↦ ![t, 0, 0, 0]
  refine ⟨lam, s, κ, ⟨by positivity, fun _ _ k ↦ by fin_cases k <;> simp [κ, ht0.le],
    fun i j ↦ ?_⟩, ?_⟩
  · rw [posSemidef_quadLMI_four_smul_one_iff _ _ (by positivity)]
    have hlam_ne : lam ≠ 0 := by dsimp [lam]; linarith
    simp only [hlam_ne, ↓reduceIte]; fin_cases i; fin_cases j; dsimp
    have hv : (a 0 - Hᵀ *ᵥ κ 0 0) ⬝ᵥ (a 0 - Hᵀ *ᵥ κ 0 0) = (1 - t) ^ 2 := by
      simp [H, a, κ, dotProduct, Matrix.transpose, Fin.sum_univ_two]
      ring
    have hc : s 0 - b 0 - a 0 ⬝ᵥ (ξHat 0).ofLp - (h - H *ᵥ (ξHat 0).ofLp) ⬝ᵥ κ 0 0 =
        (1 - t) ^ 2 / (2 * t) := by
      simp [H, h, ξHat, a, b, s, κ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    rw [hv, hc, show 4 * lam = 2 * t by dsimp [lam]; ring]
  · have hobj_eq : lam * 1 + (1 / (1 : ℝ)) * ∑ i : Fin 1, s i = 4 - 2 * t + 1 / (2 * t) := by
      simp only [Fin.sum_univ_one, s, lam, Matrix.cons_val_zero]; field_simp; ring
    have hrec : 1 / (2 * t) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith [hobj_eq, hrec, le_max_right (1 : ℝ) (|M| + 10), le_abs_self M, neg_le_abs M]

end Proposition1

section Lemma6

/-- Joint piecewise-linear constraint loss `max_j (G_jᵀ (Φ *ᵥ ξ) - g_j)` (eq. (4), (8b)). -/
@[expose]
def jointSafetyLoss {p d J : ℕ} (hJ : 0 < J) (G : Fin J → Fin p → ℝ) (g : Fin J → ℝ)
    (Φ : Matrix (Fin p) (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ fun j : Fin J ↦ G j ⬝ᵥ (Φ *ᵥ ξ.ofLp) - g j

theorem jointSafetyLoss_def {p d J : ℕ} (hJ : 0 < J) (G : Fin J → Fin p → ℝ) (g : Fin J → ℝ)
    (Φ : Matrix (Fin p) (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    jointSafetyLoss hJ G g Φ ξ =
      Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ fun j : Fin J ↦ G j ⬝ᵥ (Φ *ᵥ ξ.ofLp) - g j :=
  rfl

/-- Distributionally robust joint CVaR safety constraint (eq. (4), (8b)). -/
@[expose]
def JointCVaRSafe {nH d N p J : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε γ : ℝ) (hJ : 0 < J)
    (G : Fin J → Fin p → ℝ) (g : Fin J → ℝ) (Φ : Matrix (Fin p) (Fin d) ℝ) : Prop :=
  ∀ Q ∈ wassersteinBall H h ξHat ε,
    ChanceConstrained.IsMeasureCVaRFeasible Q (jointSafetyLoss hJ G g Φ) γ

theorem jointCVaRSafe_def {nH d N p J : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε γ : ℝ) (hJ : 0 < J)
    (G : Fin J → Fin p → ℝ) (g : Fin J → ℝ) (Φ : Matrix (Fin p) (Fin d) ℝ) :
    JointCVaRSafe H h ξHat ε γ hJ G g Φ =
      (∀ Q ∈ wassersteinBall H h ξHat ε,
        ChanceConstrained.IsMeasureCVaRFeasible Q (jointSafetyLoss hJ G g Φ) γ) :=
  rfl

@[simp, grind =]
theorem jointCVaRSafe_iff {nH d N p J : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} {ε γ : ℝ} {hJ : 0 < J}
    {G : Fin J → Fin p → ℝ} {g : Fin J → ℝ} {Φ : Matrix (Fin p) (Fin d) ℝ} :
    JointCVaRSafe H h ξHat ε γ hJ G g Φ ↔
      ∀ Q ∈ wassersteinBall H h ξHat ε,
        ChanceConstrained.IsMeasureCVaRFeasible Q (jointSafetyLoss hJ G g Φ) γ :=
  Iff.rfl

/-- Distributionally robust row-wise (individual) CVaR safety constraints (eq. (13)). -/
@[expose]
def IndividualCVaRSafe {nH d N p J : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε γ : ℝ) (G : Fin J → Fin p → ℝ)
    (g : Fin J → ℝ) (Φ : Matrix (Fin p) (Fin d) ℝ) : Prop :=
  ∀ j : Fin J, ∀ Q ∈ wassersteinBall H h ξHat ε,
    ChanceConstrained.IsMeasureCVaRFeasible Q (fun ξ ↦ G j ⬝ᵥ (Φ *ᵥ ξ.ofLp) - g j) γ

theorem individualCVaRSafe_def {nH d N p J : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε γ : ℝ) (G : Fin J → Fin p → ℝ)
    (g : Fin J → ℝ) (Φ : Matrix (Fin p) (Fin d) ℝ) :
    IndividualCVaRSafe H h ξHat ε γ G g Φ =
      (∀ j : Fin J, ∀ Q ∈ wassersteinBall H h ξHat ε,
        ChanceConstrained.IsMeasureCVaRFeasible Q (fun ξ ↦ G j ⬝ᵥ (Φ *ᵥ ξ.ofLp) - g j) γ) :=
  rfl

@[simp, grind =]
theorem individualCVaRSafe_iff {nH d N p J : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} {ε γ : ℝ} {G : Fin J → Fin p → ℝ}
    {g : Fin J → ℝ} {Φ : Matrix (Fin p) (Fin d) ℝ} :
    IndividualCVaRSafe H h ξHat ε γ G g Φ ↔
      ∀ j : Fin J, ∀ Q ∈ wassersteinBall H h ξHat ε,
        ChanceConstrained.IsMeasureCVaRFeasible Q (fun ξ ↦ G j ⬝ᵥ (Φ *ᵥ ξ.ofLp) - g j) γ :=
  Iff.rfl

/-- Shared-`(ρ, τ)` convex LMI feasibility of Lemma 6 (`eq:lem_quad_constraints`, eq. (22)), with
`(J + 1)`-st appended entry `G_{last} = 0` and `g_{last} = -τ`. -/
@[expose]
def SharedCVaRLMIFeasible {nH d N p J : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε γ : ℝ) (Φ : Matrix (Fin p) (Fin d) ℝ)
    (G : Fin J → Fin p → ℝ) (g : Fin J → ℝ) : Prop :=
  ∃ (ρ τ : ℝ) (ζ : Fin N → ℝ) (κ : Fin N → Fin (J + 1) → Fin nH → ℝ),
    0 ≤ ρ ∧ ρ * ε + (γ - 1) / γ * τ + (1 / (N : ℝ)) * ∑ i : Fin N, ζ i ≤ 0 ∧
    (∀ i j k, 0 ≤ κ i j k) ∧ ∀ i j,
      (quadLMI (ζ i - γ⁻¹ * (Fin.snoc (α := fun _ ↦ Fin p → ℝ) G (0 : Fin p → ℝ) j ⬝ᵥ
          (Φ *ᵥ (ξHat i).ofLp) - Fin.snoc (α := fun _ ↦ ℝ) g (-τ) j) +
        (H *ᵥ (ξHat i).ofLp - h) ⬝ᵥ κ i j)
        (Φᵀ *ᵥ Fin.snoc (α := fun _ ↦ Fin p → ℝ) G (0 : Fin p → ℝ) j - γ • (Hᵀ *ᵥ κ i j))
        ((4 * ρ * γ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).PosSemidef

theorem sharedCVaRLMIFeasible_def {nH d N p J : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ)
    (h : Fin nH → ℝ) (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε γ : ℝ)
    (Φ : Matrix (Fin p) (Fin d) ℝ) (G : Fin J → Fin p → ℝ) (g : Fin J → ℝ) :
    SharedCVaRLMIFeasible H h ξHat ε γ Φ G g =
      (∃ (ρ τ : ℝ) (ζ : Fin N → ℝ) (κ : Fin N → Fin (J + 1) → Fin nH → ℝ),
        0 ≤ ρ ∧ ρ * ε + (γ - 1) / γ * τ + (1 / (N : ℝ)) * ∑ i : Fin N, ζ i ≤ 0 ∧
        (∀ i j k, 0 ≤ κ i j k) ∧ ∀ i j,
          (quadLMI (ζ i - γ⁻¹ * (Fin.snoc (α := fun _ ↦ Fin p → ℝ) G (0 : Fin p → ℝ) j ⬝ᵥ
              (Φ *ᵥ (ξHat i).ofLp) - Fin.snoc (α := fun _ ↦ ℝ) g (-τ) j) +
            (H *ᵥ (ξHat i).ofLp - h) ⬝ᵥ κ i j)
            (Φᵀ *ᵥ Fin.snoc (α := fun _ ↦ Fin p → ℝ) G (0 : Fin p → ℝ) j - γ • (Hᵀ *ᵥ κ i j))
            ((4 * ρ * γ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).PosSemidef) :=
  rfl

@[simp, grind =]
theorem sharedCVaRLMIFeasible_iff {nH d N p J : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} {ε γ : ℝ}
    {Φ : Matrix (Fin p) (Fin d) ℝ} {G : Fin J → Fin p → ℝ} {g : Fin J → ℝ} :
    SharedCVaRLMIFeasible H h ξHat ε γ Φ G g ↔
      ∃ (ρ τ : ℝ) (ζ : Fin N → ℝ) (κ : Fin N → Fin (J + 1) → Fin nH → ℝ),
        0 ≤ ρ ∧ ρ * ε + (γ - 1) / γ * τ + (1 / (N : ℝ)) * ∑ i : Fin N, ζ i ≤ 0 ∧
        (∀ i j k, 0 ≤ κ i j k) ∧ ∀ i j,
          (quadLMI (ζ i - γ⁻¹ * (Fin.snoc (α := fun _ ↦ Fin p → ℝ) G (0 : Fin p → ℝ) j ⬝ᵥ
              (Φ *ᵥ (ξHat i).ofLp) - Fin.snoc (α := fun _ ↦ ℝ) g (-τ) j) +
            (H *ᵥ (ξHat i).ofLp - h) ⬝ᵥ κ i j)
            (Φᵀ *ᵥ Fin.snoc (α := fun _ ↦ Fin p → ℝ) G (0 : Fin p → ℝ) j - γ • (Hᵀ *ᵥ κ i j))
            ((4 * ρ * γ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).PosSemidef :=
  Iff.rfl

/-- Per-row LMI feasibility for individual CVaR safety (eq. (13)), with independent `(ρ_j, τ_j)`
variables per constraint row `j : Fin J`. -/
@[expose]
def PerRowCVaRLMIFeasible {nH d N p J : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε γ : ℝ) (Φ : Matrix (Fin p) (Fin d) ℝ)
    (G : Fin J → Fin p → ℝ) (g : Fin J → ℝ) : Prop :=
  ∀ j : Fin J,
    SharedCVaRLMIFeasible H h ξHat ε γ Φ (fun _ : Fin 1 ↦ G j) (fun _ : Fin 1 ↦ g j)

theorem perRowCVaRLMIFeasible_def {nH d N p J : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ)
    (h : Fin nH → ℝ) (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε γ : ℝ)
    (Φ : Matrix (Fin p) (Fin d) ℝ) (G : Fin J → Fin p → ℝ) (g : Fin J → ℝ) :
    PerRowCVaRLMIFeasible H h ξHat ε γ Φ G g =
      (∀ j : Fin J,
        SharedCVaRLMIFeasible H h ξHat ε γ Φ (fun _ : Fin 1 ↦ G j) (fun _ : Fin 1 ↦ g j)) :=
  rfl

@[simp, grind =]
theorem perRowCVaRLMIFeasible_iff {nH d N p J : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} {ε γ : ℝ}
    {Φ : Matrix (Fin p) (Fin d) ℝ} {G : Fin J → Fin p → ℝ} {g : Fin J → ℝ} :
    PerRowCVaRLMIFeasible H h ξHat ε γ Φ G g ↔
      ∀ j : Fin J,
        SharedCVaRLMIFeasible H h ξHat ε γ Φ (fun _ : Fin 1 ↦ G j) (fun _ : Fin 1 ↦ g j) :=
  Iff.rfl

private lemma jointSafetyLoss_cont_growth {p d J : ℕ} (hJ : 0 < J)
    (G : Fin J → Fin p → ℝ) (g : Fin J → ℝ) (Φ : Matrix (Fin p) (Fin d) ℝ) :
    Continuous (jointSafetyLoss hJ G g Φ) ∧
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ ξ : EuclideanSpace ℝ (Fin d), |jointSafetyLoss hJ G g Φ ξ| ≤ C₁ + C₂ * ‖ξ‖ ^ 2 := by
  have heq : jointSafetyLoss hJ G g Φ = fun ξ ↦
      Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
        (fun j : Fin J ↦ (Φᵀ *ᵥ G j) ⬝ᵥ ξ.ofLp + (-g j)) := by
    ext ξ; rw [jointSafetyLoss_def]; congr 1; ext j; rw [transpose_mulVec_dotProduct]; ring
  rw [heq]; exact piecewiseLinear_cont_growth hJ (fun j ↦ Φᵀ *ᵥ G j) (fun j ↦ -g j)

private lemma wassersteinBall_convex_finset {nH d N : ℕ} {ι : Type*} {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hε : 0 ≤ ε)
    (s : Finset ι) :
    ∀ (α : ι → ℝ) (Qs : ι → Measure (EuclideanSpace ℝ (Fin d))),
      (∀ i ∈ s, 0 ≤ α i) → ∑ i ∈ s, α i = 1 →
      (∀ i ∈ s, Qs i ∈ wassersteinBall H h ξHat ε) →
      (∑ i ∈ s, ENNReal.ofReal (α i) • Qs i) ∈ wassersteinBall H h ξHat ε := by
  classical
  induction s using Finset.induction with
  | empty => intro α _ _ hsum _; simp at hsum
  | @insert a s ha ih =>
      intro α Qs hα hsum hQs
      rw [Finset.sum_insert ha] at hsum ⊢
      let t : ℝ := ∑ i ∈ s, α i
      have ht0 : 0 ≤ t := Finset.sum_nonneg fun i hi ↦ hα i (Finset.mem_insert_of_mem hi)
      have ha0 : 0 ≤ α a := hα a (Finset.mem_insert_self a s)
      rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
      · have hz : ∀ i ∈ s, α i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
          hα i (Finset.mem_insert_of_mem hi)).mp ht_zero.symm
        rw [Finset.sum_eq_zero fun i hi ↦ by simp [hz i hi], add_zero, show α a = 1 by linarith,
          ENNReal.ofReal_one, one_smul]
        exact hQs a (Finset.mem_insert_self a s)
      · have hQs_s := ih (fun i ↦ α i / t) Qs (fun i hi ↦ div_nonneg
          (hα i (Finset.mem_insert_of_mem hi)) ht_pos.le)
          (by rw [← Finset.sum_div, div_self ht_pos.ne'])
          (fun i hi ↦ hQs i (Finset.mem_insert_of_mem hi))
        have hscale : ENNReal.ofReal t • (∑ i ∈ s, ENNReal.ofReal (α i / t) • Qs i) =
            ∑ i ∈ s, ENNReal.ofReal (α i) • Qs i := by
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, ← ENNReal.ofReal_mul ht_pos.le]
          congr 2; field_simp [ht_pos.ne']
        rw [show α a = 1 - t by linarith, ← hscale]
        exact wassersteinBall_convex hε (hQs a (Finset.mem_insert_self a s)) hQs_s ht0 (by linarith)

private lemma jointCVaRSafe_implies_exists_forall_cvarShiftObj {nH d N p J : ℕ} (hN : 0 < N)
    (hJ : 0 < J) {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)}
    {ε γ : ℝ} (hε : 0 < ε) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {G : Fin J → Fin p → ℝ} {g : Fin J → ℝ}
    {Φ : Matrix (Fin p) (Fin d) ℝ} (hsafe : JointCVaRSafe H h ξHat ε γ hJ G g Φ) :
    ∃ τ : ℝ, ∀ Q ∈ wassersteinBall H h ξHat ε,
      ChanceConstrained.cvarShiftObj Q (jointSafetyLoss hJ G g Φ) γ (-τ) ≤ 0 := by
  classical
  let f := jointSafetyLoss hJ G g Φ
  obtain ⟨hf_cont, C₁, C₂, _, _, hgrowth⟩ := jointSafetyLoss_cont_growth hJ G g Φ
  let B := wassersteinBall H h ξHat ε
  let L : Measure (EuclideanSpace ℝ (Fin d)) → ℝ → ℝ :=
    fun Q τ ↦ ∫ ξ, max (f ξ + (γ - 1) * τ) (γ * τ) ∂Q
  have hQ_int : ∀ Q ∈ B, Integrable f Q := fun Q hQ ↦
    integrable_of_mem_wassersteinBall_of_quadGrowth hN hε.le hQ hf_cont.measurable
      (fun ξ _ ↦ hgrowth ξ)
  have hL_int : ∀ Q ∈ B, ∀ τ, Integrable (fun ξ ↦ max (f ξ + (γ - 1) * τ) (γ * τ)) Q :=
    fun Q hQ τ ↦ by
      have := isProbabilityMeasure_of_mem_wassersteinBall hQ
      exact ((hQ_int Q hQ).add (integrable_const _)).sup (integrable_const _)
  have hL_eq : ∀ Q ∈ B, ∀ τ : ℝ, L Q τ = γ * ChanceConstrained.cvarShiftObj Q f γ (-τ) := by
    intro Q hQ τ; have := isProbabilityMeasure_of_mem_wassersteinBall hQ
    have hint_sub : Integrable (fun ξ ↦ max (f ξ + (-τ)) 0) Q :=
      ((hQ_int Q hQ).add (integrable_const (-τ))).sup (integrable_const 0)
    rw [ChanceConstrained.cvarShiftObj_apply, mul_sub, ← mul_assoc, mul_inv_cancel₀ hγ.1.ne',
      one_mul, sub_eq_add_neg, ← mul_neg, neg_neg,
      ← show ∫ _ : EuclideanSpace ℝ (Fin d), γ * τ ∂Q = γ * τ by simp,
      ← integral_add hint_sub (integrable_const (γ * τ))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; rw [← max_add_add_right]; congr 1 <;> ring
  have hL_lip : ∀ Q ∈ B, ∀ τ₁ τ₂ : ℝ, |L Q τ₁ - L Q τ₂| ≤ (|γ - 1| + |γ|) * |τ₁ - τ₂| := by
    intro Q hQ τ₁ τ₂; have := isProbabilityMeasure_of_mem_wassersteinBall hQ
    rw [← integral_sub (hL_int Q hQ τ₁) (hL_int Q hQ τ₂)]
    refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦
      abs_nonneg _) (integrable_const ((|γ - 1| + |γ|) * |τ₁ - τ₂|)) (ae_of_all _ fun ξ ↦
        abs_max_sub_max_le
          (by rw [show f ξ + (γ - 1) * τ₁ - (f ξ + (γ - 1) * τ₂) = (γ - 1) * (τ₁ - τ₂) by ring,
                abs_mul]; nlinarith [abs_nonneg (γ - 1), abs_nonneg γ, abs_nonneg (τ₁ - τ₂)])
          (by rw [show γ * τ₁ - γ * τ₂ = γ * (τ₁ - τ₂) by ring, abs_mul]
              nlinarith [abs_nonneg (γ - 1), abs_nonneg γ, abs_nonneg (τ₁ - τ₂)]))).trans_eq
      (by simp))
  have hL_cont : ∀ Q ∈ B, Continuous (L Q) := fun Q hQ ↦
    continuous_of_lipschitz_dist (by positivity) fun t₁ t₂ ↦
      (Real.dist_eq t₁ t₂).symm ▸ hL_lip Q hQ t₁ t₂
  have hL_conv : ∀ Q ∈ B, ConvexOn ℝ Set.univ (L Q) := fun Q hQ ↦
    ⟨convex_univ, fun τ₁ _ τ₂ _ a b ha hb hab ↦ by
    have hpt : ∀ ξ, max (f ξ + (γ - 1) * (a • τ₁ + b • τ₂)) (γ * (a • τ₁ + b • τ₂)) ≤
        a * max (f ξ + (γ - 1) * τ₁) (γ * τ₁) + b * max (f ξ + (γ - 1) * τ₂) (γ * τ₂) := fun ξ ↦ by
      simp only [smul_eq_mul]
      refine max_le ?_ ?_
      · rw [show f ξ + (γ - 1) * (a * τ₁ + b * τ₂) =
            a * (f ξ + (γ - 1) * τ₁) + b * (f ξ + (γ - 1) * τ₂) by
            calc _ = (a + b) * f ξ + (γ - 1) * (a * τ₁ + b * τ₂) := by rw [hab, one_mul]
              _ = _ := by ring]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
      · rw [show γ * (a * τ₁ + b * τ₂) = a * (γ * τ₁) + b * (γ * τ₂) by ring]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    calc L Q (a • τ₁ + b • τ₂) ≤ ∫ ξ, (a * max (f ξ + (γ - 1) * τ₁) (γ * τ₁) +
          b * max (f ξ + (γ - 1) * τ₂) (γ * τ₂)) ∂Q :=
          integral_mono (hL_int Q hQ _) (((hL_int Q hQ τ₁).const_mul a).add
            ((hL_int Q hQ τ₂).const_mul b)) hpt
      _ = a • L Q τ₁ + b • L Q τ₂ := by
          rw [integral_add ((hL_int Q hQ τ₁).const_mul a) ((hL_int Q hQ τ₂).const_mul b),
            integral_const_mul, integral_const_mul]; rfl⟩
  have hbdd_abs : BddAbove ((fun Q : Measure (EuclideanSpace ℝ (Fin d)) ↦ ∫ ξ, |f ξ| ∂Q) '' B) := by
    have hbb := Optimization.bddAbove_integral_quadTransportBall_of_quadGrowth
      (S := polyhedralSupport H h) (ξHat := ξHat) (isWeightVec_uniform hN) hε.le
      hf_cont.abs.measurable (fun ξ _ ↦ by simpa [abs_abs] using hgrowth ξ)
    rwa [← empiricalNoiseMeasure_def, wassersteinBall_eq_quadTransportBall H h ξHat hε.le] at hbb
  obtain ⟨B₀', hB₀'⟩ := hbdd_abs
  let B₀ : ℝ := max B₀' 0; let R : ℝ := max 1 (B₀ / (1 - γ))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hτ_bd : ∀ Q ∈ B, ∀ τ : ℝ, L Q τ ≤ 0 → τ ∈ Set.Icc (-R) R := fun Q hQ τ hL ↦ by
    have := isProbabilityMeasure_of_mem_wassersteinBall hQ
    have hγτ : γ * τ ≤ L Q τ := (by simp : γ * τ = ∫ _ : EuclideanSpace ℝ (Fin d), γ * τ ∂Q).symm ▸
      integral_mono (integrable_const _) (hL_int Q hQ τ) fun _ ↦ le_max_right _ _
    have hf_le_L : (∫ ξ, f ξ ∂Q) + (γ - 1) * τ ≤ L Q τ := by
      rw [show (∫ ξ, f ξ ∂Q) + (γ - 1) * τ = ∫ ξ, f ξ + (γ - 1) * τ ∂Q by
        rw [integral_add (hQ_int Q hQ) (integrable_const _)]; simp]
      exact integral_mono ((hQ_int Q hQ).add (integrable_const _)) (hL_int Q hQ τ)
        fun _ ↦ le_max_left _ _
    have hf_lb : -B₀ ≤ ∫ ξ, f ξ ∂Q := (abs_le.mp (abs_integral_le_integral_abs.trans
      ((hB₀' ⟨Q, hQ, rfl⟩).trans (le_max_left _ _)))).1
    have hdiv := (le_div_iff₀' (sub_pos.mpr hγ.2)).mpr (by linarith : (1 - γ) * (-τ) ≤ B₀)
    exact ⟨by linarith [le_max_right (1 : ℝ) (B₀ / (1 - γ))], by nlinarith [hγ.1, hγτ, hL]⟩
  by_contra hnone; push Not at hnone
  have hcov : ∀ τ : Set.Icc (-R) R, ∃ Q ∈ B, 0 < L Q τ.1 := fun τ ↦
    let ⟨Q, hQ, hlt⟩ := hnone τ.1
    ⟨Q, hQ, (hL_eq Q hQ τ.1).symm ▸ mul_pos hγ.1 hlt⟩
  choose Q_cov hQ_cov_mem hQ_cov_pos using hcov
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover (fun τ ↦ {t : ℝ | 0 < L (Q_cov τ) t})
    (fun τ ↦ isOpen_lt continuous_const (hL_cont (Q_cov τ) (hQ_cov_mem τ)))
    (fun t ht ↦ Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hQ_cov_pos ⟨t, ht⟩⟩)
  have hs_ne : s.Nonempty := by
    rcases Set.mem_iUnion₂.mp (hs ⟨by linarith, by linarith⟩) with ⟨τ, hτ, _⟩; exact ⟨τ, hτ⟩
  let M : ℕ := s.card; have hM : 0 < M := Finset.card_pos.mpr hs_ne
  let Qs : Fin M → Measure (EuclideanSpace ℝ (Fin d)) := fun m ↦ Q_cov (s.equivFin.symm m).1
  have hQs_mem : ∀ m, Qs m ∈ B := fun m ↦ hQ_cov_mem _
  let ψ : ℝ → ℝ :=
    fun τ ↦ Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun m : Fin M ↦ L (Qs m) τ)
  have hψ_cont : Continuous ψ := continuous_of_lipschitz_dist (C := |γ - 1| + |γ|)
    (by positivity) fun t₁ t₂ ↦ by
      have hhalf : ∀ u₁ u₂ : ℝ, ψ u₁ - ψ u₂ ≤ (|γ - 1| + |γ|) * |u₁ - u₂| := fun u₁ u₂ ↦
        sub_le_iff_le_add.mpr (Finset.sup'_le _ _ fun m _ ↦ by
          linarith [(abs_le.mp (hL_lip (Qs m) (hQs_mem m) u₁ u₂)).2,
            Finset.le_sup' (fun m ↦ L (Qs m) u₂) (Finset.mem_univ m)])
      rw [Real.dist_eq]
      exact abs_le.mpr
        ⟨by have := hhalf t₂ t₁; rw [abs_sub_comm t₂ t₁] at this; linarith, hhalf t₁ t₂⟩
  obtain ⟨τ₀, hτ₀_mem, hτ₀_min⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMinOn
    ⟨0, by linarith, by linarith⟩ hψ_cont.continuousOn
  let δ : ℝ := ψ τ₀
  have hδ_pos : 0 < δ := by
    rcases Set.mem_iUnion₂.mp (hs hτ₀_mem) with ⟨τ', hτ', hU⟩
    have hlt : 0 < L (Qs (s.equivFin ⟨τ', hτ'⟩)) τ₀ := by
      simpa [Qs, Equiv.symm_apply_apply] using hU
    exact hlt.trans_le (Finset.le_sup' (fun m ↦ L (Qs m) τ₀) (Finset.mem_univ _))
  let Y : Set (Fin M → ℝ) := {α | (∀ m, 0 ≤ α m) ∧ ∑ m, α m = 1}
  let K : ℝ → (Fin M → ℝ) → ℝ := fun τ α ↦ ∑ m : Fin M, α m * L (Qs m) τ
  have hY_eq : Y = (⋂ m : Fin M, {α : Fin M → ℝ | (0 : ℝ) ≤ α m}) ∩
      {α : Fin M → ℝ | ∑ m : Fin M, α m = 1} := by
    ext α; simp [Y]
  have hY_closed : IsClosed Y := hY_eq ▸
    (isClosed_iInter fun m ↦ isClosed_le continuous_const (continuous_apply m)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun m _ ↦ continuous_apply m) continuous_const)
  have hY_comp : IsCompact Y :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset hY_closed
      fun α hα m _ ↦ ⟨hα.1 m, hα.2 ▸ Finset.single_le_sum (fun m' _ ↦ hα.1 m') (Finset.mem_univ m)⟩
  obtain ⟨αStar, hαStar_mem, hαStar_ge⟩ :=
    (Optimization.forall_exists_le_iff_exists_forall_le_of_convexOn_concaveOn
      (X := Set.Icc (-R) R) (Y := Y) (L := K) (c := δ)
      ⟨Pi.single ⟨0, hM⟩ 1, fun m ↦ by by_cases hm : m = ⟨0, hM⟩ <;> simp [hm], by simp⟩
      (fun α₁ h₁ α₂ h₂ a b ha hb hab ↦ ⟨fun m ↦ add_nonneg (mul_nonneg ha (h₁.1 m))
        (mul_nonneg hb (h₂.1 m)), by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, h₁.2, h₂.2, mul_one]; exact hab⟩)
      hY_comp
      (fun α _ ↦ (continuous_finsetSum _ fun m _ ↦
        continuous_const.mul (hL_cont (Qs m) (hQs_mem m))).continuousOn)
      (fun α hα ↦ ⟨convex_Icc (-R) R, fun τ₁ _ τ₂ _ a b ha hb hab ↦ by
        simp only [K]; simp_rw [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun m _ ↦ by
          have hc := (hL_conv (Qs m) (hQs_mem m)).2 (Set.mem_univ τ₁) (Set.mem_univ τ₂) ha hb hab
          simp only [smul_eq_mul] at hc
          nlinarith [mul_le_mul_of_nonneg_left hc (hα.1 m)]⟩)
      (fun τ _ ↦ (continuous_finsetSum _ fun m _ ↦
        (continuous_apply m).mul continuous_const).continuousOn)
      (fun τ _ ↦ ⟨(fun α₁ h₁ α₂ h₂ a b ha hb hab ↦ ⟨fun m ↦ add_nonneg (mul_nonneg ha (h₁.1 m))
        (mul_nonneg hb (h₂.1 m)), by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, h₁.2, h₂.2, mul_one]; exact hab⟩),
        fun α₁ _ α₂ _ a b _ _ _ ↦ by
          simp only [K, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
            Finset.sum_add_distrib, ← Finset.mul_sum]; exact le_rfl⟩)).mp fun τ hτ ↦ by
      obtain ⟨m, _, hm_eq⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, hM⟩, Finset.mem_univ _⟩)
        (fun m : Fin M ↦ L (Qs m) τ)
      refine ⟨Pi.single m 1, ⟨fun k ↦ by by_cases hk : k = m <;> simp [hk], by simp⟩, ?_⟩
      dsimp [K]
      rw [Finset.sum_eq_single m (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp),
        Pi.single_eq_same, one_mul, ← hm_eq]
      exact hτ₀_min hτ
  let QStar : Measure (EuclideanSpace ℝ (Fin d)) := ∑ m : Fin M, ENNReal.ofReal (αStar m) • Qs m
  obtain ⟨_, tStar, htStar⟩ := hsafe QStar (wassersteinBall_convex_finset hε.le Finset.univ αStar Qs
    (fun m _ ↦ hαStar_mem.1 m) hαStar_mem.2 (fun m _ ↦ hQs_mem m))
  let τStar : ℝ := -tStar
  have hQStar_mem := wassersteinBall_convex_finset hε.le Finset.univ αStar Qs
    (fun m _ ↦ hαStar_mem.1 m) hαStar_mem.2 (fun m _ ↦ hQs_mem m)
  have hL_le : L QStar τStar ≤ 0 := by
    rw [hL_eq QStar hQStar_mem τStar]
    simpa [τStar] using mul_nonpos_of_nonneg_of_nonpos hγ.1.le htStar
  have hL_eq_K : L QStar τStar = K τStar αStar := by
    have : ∀ m, IsProbabilityMeasure (Qs m) :=
      fun m ↦ isProbabilityMeasure_of_mem_wassersteinBall (hQs_mem m)
    dsimp [QStar, L, K]
    rw [integral_finsetSum_measure fun m _ ↦ (hL_int (Qs m) (hQs_mem m) τStar).smul_measure
      ENNReal.ofReal_ne_top]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hαStar_mem.1 m), smul_eq_mul]
  linarith [hδ_pos, hL_le, hL_eq_K, hαStar_ge τStar (hτ_bd QStar hQStar_mem τStar hL_le)]

/-- **Lemma 6 (`lem:drinc_constraints`)**: under `0 < N`, `0 < J`, `0 < ε`, `γ ∈ (0, 1)`, and
`∀ i, ξHat i ∈ polyhedralSupport H h`, the distributionally robust joint CVaR constraint
(`JointCVaRSafe`) is equivalent to the shared-`(ρ, τ)` LMI system (`SharedCVaRLMIFeasible`) of
eq. (22). -/
theorem lemma6_jointCVaRSafe_iff_sharedLMI {nH d N p J : ℕ} (hN : 0 < N) (hJ : 0 < J)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (G : Fin J → Fin p → ℝ) (g : Fin J → ℝ) (Φ : Matrix (Fin p) (Fin d) ℝ) :
    JointCVaRSafe H h ξHat ε γ hJ G g Φ ↔ SharedCVaRLMIFeasible H h ξHat ε γ Φ G g := by
  let f := jointSafetyLoss hJ G g Φ
  obtain ⟨hf_cont, _, _, _, _, hgrowth⟩ := jointSafetyLoss_cont_growth hJ G g Φ
  have hγ0 : γ ≠ 0 := hγ.1.ne'; have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hbridge : ∀ τ : ℝ,
      (∀ Q ∈ wassersteinBall H h ξHat ε, ChanceConstrained.cvarShiftObj Q f γ (-τ) ≤ 0) ↔
      ∃ (ρ : ℝ) (ζ : Fin N → ℝ) (κ : Fin N → Fin (J + 1) → Fin nH → ℝ),
        0 ≤ ρ ∧ ρ * ε + (γ - 1) / γ * τ + (1 / (N : ℝ)) * ∑ i : Fin N, ζ i ≤ 0 ∧
        (∀ i j k, 0 ≤ κ i j k) ∧ ∀ i j,
          (quadLMI (ζ i - γ⁻¹ * (Fin.snoc (α := fun _ ↦ Fin p → ℝ) G (0 : Fin p → ℝ) j ⬝ᵥ
              (Φ *ᵥ (ξHat i).ofLp) - Fin.snoc (α := fun _ ↦ ℝ) g (-τ) j) +
            (H *ᵥ (ξHat i).ofLp - h) ⬝ᵥ κ i j)
            (Φᵀ *ᵥ Fin.snoc (α := fun _ ↦ Fin p → ℝ) G (0 : Fin p → ℝ) j - γ • (Hᵀ *ᵥ κ i j))
            ((4 * ρ * γ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).PosSemidef := by
    intro τ
    let G_ext : Fin (J + 1) → Fin p → ℝ := Fin.snoc (α := fun _ ↦ Fin p → ℝ) G (0 : Fin p → ℝ)
    let g_ext : Fin (J + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) g (-τ)
    let a' : Fin (J + 1) → Fin d → ℝ := fun j ↦ γ⁻¹ • (Φᵀ *ᵥ G_ext j)
    let b' : Fin (J + 1) → ℝ := fun j ↦ γ⁻¹ * (-g_ext j + (γ - 1) * τ)
    let h_loss : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦
      Finset.univ.sup' ⟨⟨0, Nat.succ_pos J⟩, Finset.mem_univ _⟩ (fun j ↦ a' j ⬝ᵥ ξ.ofLp + b' j)
    have hh_eq : ∀ ξ : EuclideanSpace ℝ (Fin d), h_loss ξ = τ + γ⁻¹ * max (f ξ - τ) 0 := by
      intro ξ
      have hterm : ∀ j : Fin J,
          a' j.castSucc ⬝ᵥ ξ.ofLp + b' j.castSucc = τ + γ⁻¹ * (G j ⬝ᵥ (Φ *ᵥ ξ.ofLp) - g j - τ) :=
        fun j ↦ by simp only [a', b', G_ext, g_ext, Fin.snoc_castSucc, smul_dotProduct,
          smul_eq_mul, transpose_mulVec_dotProduct]; field_simp; ring
      have hlast : a' (Fin.last J) ⬝ᵥ ξ.ofLp + b' (Fin.last J) = τ := by
        simp only [a', b', G_ext, g_ext, Fin.snoc_last, Matrix.mulVec_zero, smul_zero,
          zero_dotProduct, zero_add, neg_neg]; field_simp; ring
      refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by
        induction k using Fin.lastCases with
        | last => rw [hlast]; nlinarith [inv_pos.mpr hγ.1, le_max_right (f ξ - τ) 0]
        | cast j =>
            have hle_f : G j ⬝ᵥ (Φ *ᵥ ξ.ofLp) - g j ≤ f ξ :=
              Finset.le_sup' (fun m : Fin J ↦ G m ⬝ᵥ (Φ *ᵥ ξ.ofLp) - g m) (Finset.mem_univ j)
            rw [hterm]
            nlinarith [inv_pos.mpr hγ.1, le_max_left (f ξ - τ) 0]) ?_
      rw [show τ + γ⁻¹ * max (f ξ - τ) 0 = max (τ + γ⁻¹ * (f ξ - τ)) τ by
        rw [mul_max_of_nonneg _ _ (inv_pos.mpr hγ.1).le, mul_zero, add_max, add_zero]]
      refine max_le ?_ (hlast ▸ Finset.le_sup' (fun k : Fin (J + 1) ↦ a' k ⬝ᵥ ξ.ofLp + b' k)
        (Finset.mem_univ (Fin.last J)))
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
        (fun j : Fin J ↦ G j ⬝ᵥ (Φ *ᵥ ξ.ofLp) - g j)
      have hj₀_eq : a' j₀.castSucc ⬝ᵥ ξ.ofLp + b' j₀.castSucc = τ + γ⁻¹ * (f ξ - τ) := by
        rw [hterm, ← hj₀]; rfl
      exact hj₀_eq ▸
        Finset.le_sup' (fun k : Fin (J + 1) ↦ a' k ⬝ᵥ ξ.ofLp + b' k) (Finset.mem_univ j₀.castSucc)
    have hint_cvar : ∀ Q ∈ wassersteinBall H h ξHat ε,
        ∫ ξ, h_loss ξ ∂Q = ChanceConstrained.cvarShiftObj Q f γ (-τ) := fun Q hQ ↦ by
      have := isProbabilityMeasure_of_mem_wassersteinBall hQ
      have hint_f := integrable_of_mem_wassersteinBall_of_quadGrowth hN hε.le hQ hf_cont.measurable
        (fun ξ _ ↦ hgrowth ξ)
      have hint_max := ((hint_f.sub (integrable_const τ)).sup (integrable_const 0)).const_mul γ⁻¹
      rw [ChanceConstrained.cvarShiftObj_apply, sub_neg_eq_add]
      calc ∫ ξ, h_loss ξ ∂Q = ∫ ξ, (τ + γ⁻¹ * max (f ξ - τ) 0) ∂Q :=
            integral_congr_ae (Filter.Eventually.of_forall hh_eq)
        _ = (∫ _ : EuclideanSpace ℝ (Fin d), τ ∂Q) + ∫ ξ, γ⁻¹ * max (f ξ - τ) 0 ∂Q :=
            integral_add (integrable_const τ) hint_max
        _ = γ⁻¹ * (∫ ξ, max (f ξ + (-τ)) 0 ∂Q) + τ := by
            rw [integral_const_mul]; simp [sub_eq_add_neg, add_comm]
    have hrisk_iff : (∀ Q ∈ wassersteinBall H h ξHat ε,
        ChanceConstrained.cvarShiftObj Q f γ (-τ) ≤ 0) ↔
        piecewiseLinearRisk H h ξHat ε (Nat.succ_pos J) a' b' ≤ 0 := ⟨fun hle ↦ by
      rw [piecewiseLinearRisk_def]
      refine csSup_le ((wassersteinBall_nonempty hN hξ hε.le).image _) ?_
      rintro _ ⟨Q, hQ, rfl⟩
      change ∫ ξ, h_loss ξ ∂Q ≤ 0
      rw [hint_cvar Q hQ]; exact hle Q hQ, fun hsup Q hQ ↦ by
      rw [← hint_cvar Q hQ]
      obtain ⟨hf_cont', _, _, _, _, hgrowth'⟩ := piecewiseLinear_cont_growth (Nat.succ_pos J) a' b'
      have hbdd := Optimization.bddAbove_integral_quadTransportBall_of_quadGrowth
        (S := polyhedralSupport H h) (ξHat := ξHat) (isWeightVec_uniform hN) hε.le
        hf_cont'.measurable (fun ξ _ ↦ hgrowth' ξ)
      rw [← empiricalNoiseMeasure_def, wassersteinBall_eq_quadTransportBall H h ξHat hε.le] at hbdd
      exact (le_csSup hbdd ⟨Q, hQ, rfl⟩).trans hsup⟩
    rw [hrisk_iff, prop1_piecewiseLinearRisk_le_iff_exists_lmi hN (Nat.succ_pos J) hξ hε a' b' 0]
    have hlmi_scale : ∀ (ρ c : ℝ) (v : Fin d → ℝ), 0 ≤ ρ →
        ((quadLMI c (γ⁻¹ • v) ((4 * ρ) • (1 : Matrix (Fin d) (Fin d) ℝ))).PosSemidef ↔
          (quadLMI c v ((4 * ρ * γ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).PosSemidef) := by
      intro ρ c v hρ
      rw [show 4 * ρ * γ ^ 2 = 4 * (ρ * γ ^ 2) by ring,
        posSemidef_quadLMI_four_smul_one_iff c (γ⁻¹ • v) hρ,
        posSemidef_quadLMI_four_smul_one_iff c v (mul_nonneg hρ (sq_nonneg γ))]
      by_cases hρ0 : ρ = 0
      · subst hρ0; simp [inv_ne_zero hγ0]
      · simp only [hρ0, mul_ne_zero hρ0 (pow_ne_zero 2 hγ0), ↓reduceIte, smul_dotProduct,
          dotProduct_smul, smul_eq_mul]
        rw [show γ⁻¹ * (γ⁻¹ * (v ⬝ᵥ v)) / (4 * ρ) = (v ⬝ᵥ v) / (4 * (ρ * γ ^ 2)) by field_simp]
    have hc_eq : ∀ (sv : ℝ) (i : Fin N) (j : Fin (J + 1)) (κij : Fin nH → ℝ),
        sv - b' j - a' j ⬝ᵥ (ξHat i).ofLp - (h - H *ᵥ (ξHat i).ofLp) ⬝ᵥ κij =
          (sv + (γ⁻¹ - 1) * τ) - γ⁻¹ * (G_ext j ⬝ᵥ (Φ *ᵥ (ξHat i).ofLp) - g_ext j) +
            (H *ᵥ (ξHat i).ofLp - h) ⬝ᵥ κij := fun sv i j κij ↦ by
      have hsub : (h - H *ᵥ (ξHat i).ofLp) ⬝ᵥ κij = -((H *ᵥ (ξHat i).ofLp - h) ⬝ᵥ κij) := by
        rw [← neg_dotProduct]; congr 1; ext k; simp
      simp only [a', b', smul_dotProduct, smul_eq_mul, transpose_mulVec_dotProduct, hsub]
      field_simp; ring
    have hb_eq : ∀ (j : Fin (J + 1)) (κij : Fin nH → ℝ),
        a' j - Hᵀ *ᵥ κij = γ⁻¹ • (Φᵀ *ᵥ G_ext j - γ • (Hᵀ *ᵥ κij)) := fun j κij ↦ by
      ext k; simp only [a', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp
    constructor
    · rintro ⟨ρ, s, κ, ⟨hρ0, hκ0, hlmi⟩, hobj⟩
      refine ⟨ρ, fun i ↦ s i + (γ⁻¹ - 1) * τ, κ, hρ0, ?_, hκ0, fun i j ↦ ?_⟩
      · have hsum :
            ∑ i : Fin N, (s i + (γ⁻¹ - 1) * τ) = (∑ i, s i) + (N : ℝ) * ((γ⁻¹ - 1) * τ) := by
          simp [Finset.sum_add_distrib, Finset.sum_const]
        rw [hsum]; have : ρ * ε + (γ - 1) / γ * τ + (1 / (N : ℝ)) *
          ((∑ i, s i) + (N : ℝ) * ((γ⁻¹ - 1) * τ)) = ρ * ε + (1 / (N : ℝ)) * ∑ i, s i := by
          field_simp; ring
        linarith
      · have hl := hlmi i j; rw [hc_eq, hb_eq, hlmi_scale ρ _ _ hρ0] at hl; exact hl
    · rintro ⟨ρ, ζ, κ, hρ0, hobj, hκ0, hlmi⟩
      refine ⟨ρ, fun i ↦ ζ i - (γ⁻¹ - 1) * τ, κ, ⟨hρ0, hκ0, fun i j ↦ ?_⟩, ?_⟩
      · rw [hc_eq, hb_eq, show ζ i - (γ⁻¹ - 1) * τ + (γ⁻¹ - 1) * τ = ζ i by ring,
          hlmi_scale ρ _ _ hρ0]; exact hlmi i j
      · have hsum :
            ∑ i : Fin N, (ζ i - (γ⁻¹ - 1) * τ) = (∑ i, ζ i) - (N : ℝ) * ((γ⁻¹ - 1) * τ) := by
          simp [Finset.sum_sub_distrib, Finset.sum_const]
        rw [hsum]; have : ρ * ε + (1 / (N : ℝ)) * ((∑ i, ζ i) - (N : ℝ) * ((γ⁻¹ - 1) * τ)) =
          ρ * ε + (γ - 1) / γ * τ + (1 / (N : ℝ)) * ∑ i, ζ i := by field_simp; ring
        linarith
  constructor
  · intro hs
    obtain ⟨τ, hτ⟩ := jointCVaRSafe_implies_exists_forall_cvarShiftObj hN hJ hε hγ hs
    obtain ⟨ρ, ζ, κ, h1, h2, h3, h4⟩ := (hbridge τ).mp hτ
    exact ⟨ρ, τ, ζ, κ, h1, h2, h3, h4⟩
  · rintro ⟨ρ, τ, ζ, κ, h1, h2, h3, h4⟩ Q hQ
    exact ⟨integrable_of_mem_wassersteinBall_of_quadGrowth hN hε.le hQ hf_cont.measurable
      (fun ξ _ ↦ hgrowth ξ), -τ, (hbridge τ).mpr ⟨ρ, ζ, κ, h1, h2, h3, h4⟩ Q hQ⟩

/-- Any solution of the shared-`(ρ, τ)` LMI of eq. (22) implies row-wise individual CVaR
feasibility (eq. (13)). -/
theorem lemma6_sharedLMI_implies_individualCVaRSafe {nH d N p J : ℕ} (hN : 0 < N) (hJ : 0 < J)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {G : Fin J → Fin p → ℝ} {g : Fin J → ℝ} {Φ : Matrix (Fin p) (Fin d) ℝ}
    (hlmi : SharedCVaRLMIFeasible H h ξHat ε γ Φ G g) :
    IndividualCVaRSafe H h ξHat ε γ G g Φ := by
  have hjoint := (lemma6_jointCVaRSafe_iff_sharedLMI hN hJ hξ hε hγ G g Φ).mpr hlmi
  intro j Q hQ; obtain ⟨hint_joint, t, ht⟩ := hjoint Q hQ
  have := isProbabilityMeasure_of_mem_wassersteinBall hQ
  let fj : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ G j ⬝ᵥ (Φ *ᵥ ξ.ofLp) - g j
  have hfj_eq : fj = fun ξ ↦ Finset.univ.sup' ⟨⟨0, Nat.one_pos⟩, Finset.mem_univ _⟩
      (fun _ : Fin 1 ↦ (Φᵀ *ᵥ G j) ⬝ᵥ ξ.ofLp + (-g j)) := by
    ext ξ; simp [fj, transpose_mulVec_dotProduct]; ring
  obtain ⟨hfj_cont, _, _, _, _, hfj_growth⟩ :=
    piecewiseLinear_cont_growth Nat.one_pos (fun _ : Fin 1 ↦ Φᵀ *ᵥ G j) (fun _ : Fin 1 ↦ -g j)
  have hint_fj : Integrable fj Q := integrable_of_mem_wassersteinBall_of_quadGrowth hN hε.le hQ
    (hfj_eq ▸ hfj_cont).measurable (fun ξ _ ↦ by simpa [hfj_eq] using hfj_growth ξ)
  refine ⟨hint_fj, t, ?_⟩
  rw [ChanceConstrained.cvarShiftObj_apply] at ht ⊢
  have hle_int : ∫ ξ, max (fj ξ + t) 0 ∂Q ≤ ∫ ξ, max (jointSafetyLoss hJ G g Φ ξ + t) 0 ∂Q :=
    integral_mono ((hint_fj.add (integrable_const t)).sup (integrable_const 0))
      ((hint_joint.add (integrable_const t)).sup (integrable_const 0)) fun ξ ↦
        max_le_max_right 0 (add_le_add (show fj ξ ≤ jointSafetyLoss hJ G g Φ ξ from
          Finset.le_sup' (fun k : Fin J ↦ G k ⬝ᵥ (Φ *ᵥ ξ.ofLp) - g k) (Finset.mem_univ j)) le_rfl)
  nlinarith [inv_pos.mpr hγ.1]

/-- Exact LMI reformulation of the literal row-wise individual CVaR constraints (eq. (13)):
each row `j` independently satisfies the `J = 1` specialization of Lemma 6 with its own `(ρ_j, τ_j)`
variables (`PerRowCVaRLMIFeasible`). -/
theorem lemma6_individualCVaRSafe_iff_perRowLMI {nH d N p J : ℕ} (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (G : Fin J → Fin p → ℝ) (g : Fin J → ℝ) (Φ : Matrix (Fin p) (Fin d) ℝ) :
    IndividualCVaRSafe H h ξHat ε γ G g Φ ↔ PerRowCVaRLMIFeasible H h ξHat ε γ Φ G g := by
  refine forall_congr' fun j ↦ ?_
  have heq : jointSafetyLoss Nat.one_pos (fun _ : Fin 1 ↦ G j) (fun _ : Fin 1 ↦ g j) Φ =
      fun ξ ↦ G j ⬝ᵥ (Φ *ᵥ ξ.ofLp) - g j := by ext ξ; simp [jointSafetyLoss_def]
  simpa only [jointCVaRSafe_iff, heq] using lemma6_jointCVaRSafe_iff_sharedLMI hN Nat.one_pos hξ
    hε hγ (fun _ : Fin 1 ↦ G j) (fun _ : Fin 1 ↦ g j) Φ

/-- **Separation witness between individual CVaR constraints (eq. (13)) and joint CVaR / shared LMI
(eq. (22))**: for `Ξ = [-20, 20]^2`, `N = 2`, `J = 2`, `ξHat = ![(1, -10), (-10, 1)]`, `γ = 3/5`,
`ε = 1/100`, `Φ = 1`, `G = ![e₀, e₁]`, `g = ![1/2, 1/2]`, row-wise CVaR constraints hold,
whereas both the shared LMI of eq. (22) and joint CVaR safety fail. -/
theorem exists_counterexample_lemma6_individual_vs_joint :
    let H : Matrix (Fin 4) (Fin 2) ℝ := ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
    let h : Fin 4 → ℝ := ![20, 20, 20, 20]
    let ξHat : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, -10], WithLp.toLp 2 ![-10, 1]]
    let G : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let g : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let Φ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let γ : ℝ := 3 / 5
    let ε : ℝ := 1 / 100
    IsFullDimPolytope H h ∧
    (∀ i, ξHat i ∈ polyhedralSupport H h) ∧
    IndividualCVaRSafe H h ξHat ε γ G g Φ ∧
    ¬ SharedCVaRLMIFeasible H h ξHat ε γ Φ G g ∧
    ¬ JointCVaRSafe H h ξHat ε γ (by norm_num) G g Φ := by
  intro H h ξHat G g Φ γ ε
  have hfull : IsFullDimPolytope H h := by
    simpa [H, h] using isFullDimPolytope_box (a₀ := (-20 : ℝ)) (b₀ := 20) (a₁ := (-20 : ℝ))
      (b₁ := 20) (by norm_num) (by norm_num)
  have hξ : ∀ i, ξHat i ∈ polyhedralSupport H h := fun i k ↦ by
    fin_cases i <;> fin_cases k <;> simp [H, h, ξHat, Matrix.mulVec, dotProduct] <;> norm_num
  have hnot_joint : ¬ JointCVaRSafe H h ξHat ε γ (by norm_num) G g Φ := by
    intro hjoint
    obtain ⟨_, t, ht⟩ := hjoint (empiricalNoiseMeasure ξHat)
      (empiricalNoiseMeasure_mem_wassersteinBall (by norm_num) hξ (by norm_num [ε]))
    have hf0 : jointSafetyLoss (by norm_num) G g Φ (ξHat 0) = 1 / 2 := le_antisymm
      (Finset.sup'_le _ _ fun j _ ↦ by
        fin_cases j <;> simp [Φ, G, g, ξHat, Matrix.mulVec, dotProduct] <;> norm_num)
      (le_trans (by simp [Φ, G, g, ξHat, Matrix.mulVec, dotProduct]; norm_num)
        (Finset.le_sup' (fun j : Fin 2 ↦ G j ⬝ᵥ (Φ *ᵥ (ξHat 0).ofLp) - g j) (Finset.mem_univ 0)))
    have hf1 : jointSafetyLoss (by norm_num) G g Φ (ξHat 1) = 1 / 2 := le_antisymm
      (Finset.sup'_le _ _ fun j _ ↦ by
        fin_cases j <;> simp [Φ, G, g, ξHat, Matrix.mulVec, dotProduct] <;> norm_num)
      (le_trans (by simp [Φ, G, g, ξHat, Matrix.mulVec, dotProduct]; norm_num)
        (Finset.le_sup' (fun j : Fin 2 ↦ G j ⬝ᵥ (Φ *ᵥ (ξHat 1).ofLp) - g j) (Finset.mem_univ 1)))
    rw [ChanceConstrained.cvarShiftObj_apply, empiricalNoiseMeasure_def,
      integral_finiteProbMeasure _ (fun _ ↦ by norm_num)] at ht
    simp only [Fin.sum_univ_two, smul_eq_mul, hf0, hf1] at ht; dsimp [γ] at ht
    rcases le_or_gt ((1 / 2 : ℝ) + t) 0 with hle | hlt
    · rw [max_eq_right hle] at ht; linarith
    · rw [max_eq_left hlt.le] at ht; linarith
  have hnot_shared : ¬ SharedCVaRLMIFeasible H h ξHat ε γ Φ G g := fun hlmi ↦
    hnot_joint ((lemma6_jointCVaRSafe_iff_sharedLMI (by norm_num) (by norm_num) hξ (by norm_num [ε])
      ⟨by norm_num [γ], by norm_num [γ]⟩ G g Φ).mpr hlmi)
  have hindiv : IndividualCVaRSafe H h ξHat ε γ G g Φ := by
    rw [lemma6_individualCVaRSafe_iff_perRowLMI (by norm_num) hξ (by norm_num [ε])
      ⟨by norm_num [γ], by norm_num [γ]⟩ G g Φ]
    intro j
    let ζ : Fin 2 → ℝ := if j = 0 then ![65 / 72, -(35 / 2) + 5 / 72]
      else ![-(35 / 2) + 5 / 72, 65 / 72]
    refine ⟨10, -(21 / 2), ζ, fun _ _ _ ↦ 0, by norm_num, ?_, fun _ _ _ ↦ le_rfl, fun i r ↦ ?_⟩
    · fin_cases j <;> simp [ζ, ε, γ, Fin.sum_univ_two] <;> norm_num
    · rw [show (4 : ℝ) * 10 * γ ^ 2 = 4 * (10 * γ ^ 2) by ring,
        posSemidef_quadLMI_four_smul_one_iff _ _ (by norm_num [γ])]
      simp only [show (10 : ℝ) * γ ^ 2 ≠ 0 by norm_num [γ], ↓reduceIte]
      induction r using Fin.lastCases with
      | last =>
          simp only [Fin.snoc_last]
          fin_cases j <;> fin_cases i <;>
            simp [ζ, H, h, ξHat, Φ, γ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
            norm_num
      | cast r₀ =>
          fin_cases r₀; fin_cases j <;> fin_cases i <;>
            simp [ζ, H, h, ξHat, G, g, Φ, γ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
            norm_num
  exact ⟨hfull, hξ, hindiv, hnot_shared, hnot_joint⟩

end Lemma6

end Papers.arxiv_2312_07324
