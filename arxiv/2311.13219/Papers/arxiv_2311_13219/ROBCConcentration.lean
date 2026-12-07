module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gao Huang, Song Li, Hang Xu, "Robust
   Outlier Bound Condition to Phase Retrieval with Adversarial Sparse Outliers",
   arXiv:2311.13219 (v1), https://arxiv.org/abs/2311.13219v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13219.AuxiliaryConcentration
public import Papers.arxiv_2311_13219.CriticalOutlierRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2311_13219.ROBCAlgebra
import TauCeti.Analysis.Normed.Group.Cover

/-!
# Concentration of Partial $\ell_1$ Measurements and Uniform $s$-ROBC on the Bilinear Cone

High-probability concentration guarantees for Gaussian quadratic measurements on the symmetric
bilinear cone `bilinearCone n`:

1. Explicit slope constant `robcSlopeConst = (1 - s^*)^2 / 128`, margin bounds for
   `minBalanceFun`, monotonicity of `HasROBC`, and equivalence of `0`-ROBC with cone-wide
   `\ell_1 / \ell_2` lower bounds.
2. Fixed-matrix lower and upper partial `\ell_1` concentration on `symOuter x y = x yᵀ + y xᵀ`
   combining one-sided empirical CDF Hoeffding bounds, indicator-threshold variational transfers,
   and sub-exponential Bernstein concentration for truncated correlated Gaussian products.
3. Converse fixed-matrix upper concentration selecting an explicit top-threshold subset `S` of
   cardinality `⌊s m⌋₊` with nonvanishing measurement entries.
4. Uniform `s`-ROBC across `bilinearCone n` via Euclidean unit-sphere covering and one-sided upper
   nuclear-norm RIP, together with the enhanced outlier-free `\ell_1 / \ell_2` lower bound
   `\frac{1}{m} ‖\mathcal{A}(X)‖₁ ≥ \frac{2\sqrt{2}}{\pi}(1 - γ) ‖X‖_F` on `bilinearCone n`.

## Main declarations

* **Slope constant & structural bridges**:
  `Papers.arxiv_2311_13219.robcSlopeConst`, `Papers.arxiv_2311_13219.robcSlopeConst_bounds`,
  `Papers.arxiv_2311_13219.minBalanceFun_le_scaledBalanceFun`,
  `Papers.arxiv_2311_13219.robcSlopeConst_mul_le_minBalanceFun_sub`,
  `Papers.arxiv_2311_13219.robcSlopeConst_half_le_minBalanceFun_margin`,
  `Papers.arxiv_2311_13219.HasROBC.mono_const`, `Papers.arxiv_2311_13219.hasROBC_zero_iff`,
  `Papers.arxiv_2311_13219.frobeniusNorm_symOuter_pos_of_ne_zero`.
* **Fixed-matrix ROBC concentration**:
  `Papers.arxiv_2311_13219.lemma3RateConst`,
  `Papers.arxiv_2311_13219.lemma3_fixed_symOuter_robc_parts_of_unit`,
  `Papers.arxiv_2311_13219.lemma3_fixed_symOuter_robc_parts`,
  `Papers.arxiv_2311_13219.lemma3_fixed_symOuter_robc_diff_of_unit`,
  `Papers.arxiv_2311_13219.lemma3_fixed_symOuter_robc_diff`.
* **Converse fixed-matrix upper bound**:
  `Papers.arxiv_2311_13219.lemma12Const`,
  `Papers.arxiv_2311_13219.lemma12_fixed_symOuter_upper_exact_card_of_unit`,
  `Papers.arxiv_2311_13219.lemma12_fixed_symOuter_upper_exact_card`,
  `Papers.arxiv_2311_13219.lemma12_fixed_symOuter_upper_of_unit`,
  `Papers.arxiv_2311_13219.lemma12_fixed_symOuter_upper`.
* **Uniform cone `s`-ROBC & outlier-free `\ell_1 / \ell_2` lower bound**:
  `Papers.arxiv_2311_13219.thm4SampleConst`, `Papers.arxiv_2311_13219.thm4RateConst`,
  `Papers.arxiv_2311_13219.theorem4_robc`,
  `Papers.arxiv_2311_13219.cor1SampleConst`, `Papers.arxiv_2311_13219.cor1RateConst`,
  `Papers.arxiv_2311_13219.corollary1_cone_l1_lower_bound`.

## Source correspondence

Corresponds to `Adversarial_PhaseLift.tex`, Section 3.2 (Theorem 4 at
`Adversarial_PhaseLift.tex:450`, Corollary 1 at `Adversarial_PhaseLift.tex:461`, Lemma 3 at
`Adversarial_PhaseLift.tex:473`, Eq. (13)-(14)), Section 3.3 (Eq. (19)-(20)), and Section 6.1
(Lemma 8 at `Adversarial_PhaseLift.tex:1141`) of `arXiv:2311.13219v1`.

## Formalization Notes

* The short proof of Corollary 1 in the source text invokes the global Lipschitz
  bound of Proposition 1(c) at `s₁ = 0`, where the quantile `F_ρ⁻¹(1 - s)` diverges as `s → 0⁺`
  (see `not_exists_global_lipschitz_minBalanceFun` in `CriticalOutlierRatio.lean`). The statement of
  Corollary 1 itself holds as stated and is proved directly in `corollary1_cone_l1_lower_bound` via
  untruncated sub-exponential Bernstein concentration and unit-sphere covering at `s = 0`.
-/

public section
noncomputable section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2311_13219

/-! ### 1. Quantitative Slope Constant, Balance Margin Bounds, and Zero-Outlier ROBC -/

/-- Explicit linear margin slope `(1 - s^*)^2 / 128` of the minimum balance function near the
critical outlier ratio `s^*`. -/
def robcSlopeConst : ℝ := (1 - criticalOutlierRatio) ^ 2 / 128

theorem robcSlopeConst_def : robcSlopeConst = (1 - criticalOutlierRatio) ^ 2 / 128 := by rfl

@[simp] theorem robcSlopeConst_pos : 0 < robcSlopeConst := by
  rw [robcSlopeConst_def]
  exact div_pos (sq_pos_of_pos (sub_pos.mpr criticalOutlierRatio_lt_one)) (by norm_num)

/-- Rational enclosure `1 / 200 < robcSlopeConst < 1 / 128` derived from `0 < s^* < 3 / 20`. -/
theorem robcSlopeConst_bounds : 1 / 200 < robcSlopeConst ∧ robcSlopeConst < 1 / 128 := by
  have hmem := criticalOutlierRatio_mem_Ioo; have hlt := criticalOutlierRatio_lt_three_twentieths
  rw [robcSlopeConst_def]; refine ⟨?_, ?_⟩
  · have := pow_lt_pow_left₀ (by linarith : (17 / 20 : ℝ) < 1 - criticalOutlierRatio)
      (by norm_num) two_ne_zero; linarith
  · have := pow_lt_pow_left₀ (by linarith [hmem.1] : 1 - criticalOutlierRatio < 1)
      (sub_nonneg.mpr hmem.2.le) two_ne_zero; linarith

/-- For every correlation `ρ ∈ [-1, 1]` and parameter `s ∈ ℝ`, the minimum balance function
bounds the scaled balance function from below: `minBalanceFun s ≤ scaledBalanceFun ρ s`. -/
theorem minBalanceFun_le_scaledBalanceFun {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (s : ℝ) :
    minBalanceFun s ≤ scaledBalanceFun ρ s := by
  rw [minBalanceFun_def]; rcases le_or_gt 0 ρ with h0 | hneg
  · exact csInf_le (bddBelow_image_scaledBalanceFun s) ⟨ρ, ⟨h0, hρ.2⟩, rfl⟩
  · rw [← scaledBalanceFun_neg_left ρ s]
    exact csInf_le (bddBelow_image_scaledBalanceFun s) ⟨-ρ, ⟨by linarith, by linarith [hρ.1]⟩, rfl⟩

/-- Linear lower bound `robcSlopeConst * γ ≤ minBalanceFun (criticalOutlierRatio - γ)` for every
`γ ∈ (0, criticalOutlierRatio)`. -/
theorem robcSlopeConst_mul_le_minBalanceFun_sub {γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) criticalOutlierRatio) :
    robcSlopeConst * γ ≤ minBalanceFun (criticalOutlierRatio - γ) := by
  have h := minBalanceFun_sub_criticalOutlierRatio_ge hγ
  rwa [minBalanceFun_criticalOutlierRatio, sub_zero, ← robcSlopeConst_def] at h

/-- Margin lower bound below the critical threshold: when `0 ≤ s`, `0 < γ`, and
`s + 2 * γ ≤ criticalOutlierRatio`, the `s`-ROBC constant satisfies
`robcSlopeConst * γ / 2 ≤ minBalanceFun (s + γ) - robcSlopeConst * γ / 2`. -/
theorem robcSlopeConst_half_le_minBalanceFun_margin {s γ : ℝ} (hs0 : 0 ≤ s) (hγ0 : 0 < γ)
    (hsγ : s + 2 * γ ≤ criticalOutlierRatio) :
    robcSlopeConst * γ / 2 ≤ minBalanceFun (s + γ) - robcSlopeConst * γ / 2 := by
  have hc := criticalOutlierRatio_mem_Ioo
  have hmono : minBalanceFun (criticalOutlierRatio - γ) ≤ minBalanceFun (s + γ) :=
    antitoneOn_minBalanceFun ⟨by linarith, by linarith [hc.2]⟩
      ⟨by linarith [hc.1], by linarith [hc.2]⟩ (by linarith)
  linarith [robcSlopeConst_mul_le_minBalanceFun_sub ⟨hγ0, by linarith⟩]

/-- Monotonicity of `HasROBC` with respect to the lower-bound constant. -/
theorem HasROBC.mono_const {m n : ℕ} {a : Fin m → Fin n → ℝ} {s c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (h : HasROBC a s c₂) : HasROBC a s c₁ := by
  rw [hasROBC_iff, hasROBCOn_iff] at h ⊢
  exact fun X hX S hS ↦ (mul_le_mul_of_nonneg_right hc (frobeniusNorm_nonneg X)).trans (h X hX S hS)

/-- At zero outlier fraction `s = 0`, `HasROBC a 0 c` is equivalent to the uniform `\ell_1 / \ell_2`
lower bound `c * frobeniusNorm X ≤ (1 / m) * measureL1 a X` across `bilinearCone n`. -/
theorem hasROBC_zero_iff {m n : ℕ} {a : Fin m → Fin n → ℝ} {c : ℝ} :
    HasROBC a 0 c ↔
      ∀ X ∈ bilinearCone n, c * frobeniusNorm X ≤ (1 / (m : ℝ)) * measureL1 a X := by
  rw [hasROBC_iff, hasROBCOn_iff]
  have hcompl (X : Matrix (Fin n) (Fin n) ℝ) :
      measureL1On a (∅ : Finset (Fin m))ᶜ X = measureL1 a X := by
    simp [measureL1On_def, measureL1_def]
  have hemp (X : Matrix (Fin n) (Fin n) ℝ) :
      measureL1On a (∅ : Finset (Fin m)) X = 0 := by simp [measureL1On_def]
  refine ⟨fun h X hX ↦ ?_, fun h X hX S hS ↦ ?_⟩
  · have h0 := h X hX ∅ (by simp)
    rwa [hcompl, hemp, sub_zero] at h0
  · rw [zero_mul] at hS
    have hcard0 : S.card = 0 := by exact_mod_cast le_antisymm hS (Nat.cast_nonneg S.card)
    rw [Finset.card_eq_zero.mp hcard0, hcompl, hemp, sub_zero]
    exact h X hX

private lemma p_vecNorm_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < vecNorm x := by
  refine lt_of_le_of_ne (by rw [vecNorm_def]; exact Real.sqrt_nonneg _) (Ne.symm fun h0 ↦ hx ?_)
  have hsq : dotProduct x x = 0 := by rw [← vecNorm_sq, h0, sq, mul_zero]
  rw [dotProduct_self_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsq
  ext i; exact sq_eq_zero_iff.mp (hsq i (Finset.mem_univ i))

private lemma p_unit_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    dotProduct ((vecNorm x)⁻¹ • x) ((vecNorm x)⁻¹ • x) = 1 := by
  have hnx : (vecNorm x) ≠ 0 := (p_vecNorm_pos_of_ne_zero hx).ne'
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, ← vecNorm_sq]; field_simp [hnx]

private lemma p_symOuter_eq_smul_unit {n : ℕ} {x y : Fin n → ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    symOuter x y =
      (vecNorm x * vecNorm y) • symOuter ((vecNorm x)⁻¹ • x) ((vecNorm y)⁻¹ • y) := by
  have hnx : (vecNorm x) ≠ 0 := (p_vecNorm_pos_of_ne_zero hx).ne'
  have hny : (vecNorm y) ≠ 0 := (p_vecNorm_pos_of_ne_zero hy).ne'
  conv_lhs => rw [show x = vecNorm x • ((vecNorm x)⁻¹ • x) by simp [smul_smul, hnx],
    show y = vecNorm y • ((vecNorm y)⁻¹ • y) by simp [smul_smul, hny]]
  rw [symOuter_smul_left, symOuter_smul_right, smul_smul]

/-- For nonzero vectors `x, y : Fin n → ℝ`, the symmetric outer product `symOuter x y` has strictly
positive Frobenius norm. -/
theorem frobeniusNorm_symOuter_pos_of_ne_zero {n : ℕ} {x y : Fin n → ℝ} (hx : x ≠ 0)
    (hy : y ≠ 0) : 0 < frobeniusNorm (symOuter x y) := by
  have hpos := mul_pos (p_vecNorm_pos_of_ne_zero hx) (p_vecNorm_pos_of_ne_zero hy)
  rw [p_symOuter_eq_smul_unit hx hy, frobeniusNorm_smul, abs_of_pos hpos]
  exact mul_pos hpos
    (frobeniusNorm_symOuter_pos_of_unit (p_unit_of_ne_zero hx) (p_unit_of_ne_zero hy))

private lemma p_measureL1On_div_frobeniusNorm_symOuter_eq_unit {m n : ℕ} (a : Fin m → Fin n → ℝ)
    (S : Finset (Fin m)) {x y : Fin n → ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    measureL1On a S (symOuter x y) / frobeniusNorm (symOuter x y) =
      measureL1On a S (symOuter ((vecNorm x)⁻¹ • x) ((vecNorm y)⁻¹ • y)) /
        frobeniusNorm (symOuter ((vecNorm x)⁻¹ • x) ((vecNorm y)⁻¹ • y)) := by
  have hpos := mul_pos (p_vecNorm_pos_of_ne_zero hx) (p_vecNorm_pos_of_ne_zero hy)
  rw [p_symOuter_eq_smul_unit hx hy, measureL1On_smul, frobeniusNorm_smul, abs_of_pos hpos,
    mul_div_mul_left _ _ hpos.ne']

/-! ### 2. Row-Projection Pushforwards and Truncated Product Sub-Exponential Concentration -/

private lemma p_measureReal_compl_ge_of_subset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B G : Set Ω} (hBm : MeasurableSet B) {p : ℝ} (hB : μ.real B ≤ p)
    (hsub : Bᶜ ⊆ G) : 1 - p ≤ μ.real G :=
  (by rw [measureReal_compl hBm, probReal_univ]; linarith : 1 - p ≤ μ.real Bᶜ).trans
    (measureReal_mono hsub)

private lemma p_measureReal_inter_compl_ge_of_subset {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E₁ B G : Set Ω} {p₁ p₂ : ℝ}
    (hE₁ : 1 - p₁ ≤ μ.real E₁) (hBm : MeasurableSet B) (hB : μ.real B ≤ p₂)
    (hsub : E₁ ∩ Bᶜ ⊆ G) : 1 - (p₁ + p₂) ≤ μ.real G := by
  have hsplit : μ.real (E₁ ∩ B) + μ.real (E₁ \ B) = μ.real E₁ := by
    rw [Measure.real, Measure.real, Measure.real,
      ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
      measure_inter_add_sdiff E₁ hBm]
  have hEB : μ.real (E₁ ∩ B) ≤ p₂ := (measureReal_mono inter_subset_right).trans hB
  change μ.real (E₁ ∩ B) + μ.real (E₁ ∩ Bᶜ) = μ.real E₁ at hsplit
  exact (by linarith : 1 - (p₁ + p₂) ≤ μ.real (E₁ ∩ Bᶜ)).trans (measureReal_mono hsub)

private lemma p_measurable_pairProj {n : ℕ} (u v : Fin n → ℝ) :
    Measurable (fun w : Fin n → ℝ ↦ (dotProduct w u, dotProduct w v)) := by
  have hdot (z : Fin n → ℝ) : Measurable (fun w : Fin n → ℝ ↦ dotProduct w z) := by
    simp only [dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).mul measurable_const
  exact (hdot u).prodMk (hdot v)

private lemma p_measurePreserving_row_pairProj {m n : ℕ} (i : Fin m) {u v : Fin n → ℝ}
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) :
    MeasurePreserving (fun a : Fin m → Fin n → ℝ ↦ (dotProduct (a i) u, dotProduct (a i) v))
      (stdGaussianMatrixMeasure m n) (bivariateStdGaussian (dotProduct u v)) := by
  have hm_pair := p_measurable_pairProj u v
  refine ⟨hm_pair.comp (measurable_pi_apply i), ?_⟩
  change (stdGaussianMatrixMeasure m n).map
      ((fun w : Fin n → ℝ ↦ (dotProduct w u, dotProduct w v)) ∘ fun a ↦ a i) = _
  rw [← Measure.map_map hm_pair (measurable_pi_apply i), map_row_stdGaussianMatrixMeasure,
    map_pair_dotProduct_stdGaussianVecMeasure hu hv]

private lemma p_row_absProd_iid (m : ℕ) {n : ℕ} {u v : Fin n → ℝ}
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) :
    let z_rv : Fin m → (Fin m → Fin n → ℝ) → ℝ :=
      fun i a ↦ absCorrProdRV (dotProduct (a i) u, dotProduct (a i) v)
    (∀ i : Fin m, Measurable (z_rv i)) ∧ iIndepFun z_rv (stdGaussianMatrixMeasure m n) ∧
      ∀ i : Fin m, (stdGaussianMatrixMeasure m n).map (z_rv i) =
        (bivariateStdGaussian (dotProduct u v)).map absCorrProdRV := by
  intro z_rv; refine ⟨fun i ↦ measurable_absCorrProdRV.comp
      ((p_measurable_pairProj u v).comp (measurable_pi_apply i)),
    (iIndepFun_rows_stdGaussianMatrixMeasure m n).comp
      (fun _ w ↦ absCorrProdRV (dotProduct w u, dotProduct w v))
      (fun _ ↦ measurable_absCorrProdRV.comp (p_measurable_pairProj u v)), fun i ↦ ?_⟩
  have hmp := p_measurePreserving_row_pairProj (m := m) i hu hv
  change (stdGaussianMatrixMeasure m n).map
    (absCorrProdRV ∘ fun a ↦ (dotProduct (a i) u, dotProduct (a i) v)) = _
  rw [← Measure.map_map measurable_absCorrProdRV hmp.measurable, hmp.map_eq]

private lemma p_inv_log_two_le_two : (Real.log 2)⁻¹ ≤ 2 := by
  have hexp_half : Real.exp (1 / 2) < 2 := by
    refine (sq_lt_sq₀ (Real.exp_nonneg _) zero_le_two).mp ?_
    rw [sq, ← Real.exp_add, add_halves]; linarith [Real.exp_one_lt_d9]
  rw [inv_le_iff_one_le_mul₀ (Real.log_pos one_lt_two)]
  linarith [(Real.lt_log_iff_exp_lt zero_lt_two).mpr hexp_half]

private def p_truncTerm (ρ : ℝ) (A : Set ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (2 / (1 + ρ ^ 2)) * A.indicator id (absCorrProdRV p)

private def p_truncMean (ρ : ℝ) (A : Set ℝ) : ℝ :=
  ∫ p, p_truncTerm ρ A p ∂(bivariateStdGaussian ρ)

private def p_truncBad (m : ℕ) {n : ℕ} (u v : Fin n → ℝ) (A : Set ℝ) (ε : ℝ) :
    Set (Fin m → Fin n → ℝ) :=
  {a | ε ≤ |(1 / (m : ℝ)) *
    (∑ i : Fin m, p_truncTerm (dotProduct u v) A (dotProduct (a i) u, dotProduct (a i) v)) -
    p_truncMean (dotProduct u v) A|}

private lemma p_measurable_truncTerm (ρ : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (p_truncTerm ρ A) :=
  measurable_const.mul ((measurable_id.indicator hA).comp measurable_absCorrProdRV)

private lemma p_centered_psiOrliczNorm_truncTerm_le {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    {A : Set ℝ} (hA : MeasurableSet A) :
    MemOrliczPsi 1 (fun p ↦ p_truncTerm ρ A p - p_truncMean ρ A) (bivariateStdGaussian ρ) ∧
      psiOrliczNorm 1 (fun p ↦ p_truncTerm ρ A p - p_truncMean ρ A) (bivariateStdGaussian ρ) ≤
        8 * Real.sqrt 2 := by
  have hΞ_meas : Measurable (p_truncTerm ρ A) := p_measurable_truncTerm ρ hA
  obtain ⟨hmem_Ξ, hnorm_Ξ⟩ := psiOrliczNorm_one_scaled_indicator_absCorrProdRV_le hρ A
  change MemOrliczPsi 1 (p_truncTerm ρ A) (bivariateStdGaussian ρ) at hmem_Ξ
  change psiOrliczNorm 1 (p_truncTerm ρ A) (bivariateStdGaussian ρ) ≤ 8 * Real.sqrt 2 / 3 at hnorm_Ξ
  let c : ℝ := -p_truncMean ρ A
  have hmem_c : MemOrliczPsi 1 (fun _ : ℝ × ℝ ↦ c) (bivariateStdGaussian ρ) := by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_const zero_lt_one c (bivariateStdGaussian ρ)]
    exact ENNReal.ofReal_ne_top
  have hnorm_c : psiOrliczNorm 1 (fun _ : ℝ × ℝ ↦ c) (bivariateStdGaussian ρ) ≤
      16 * Real.sqrt 2 / 3 := by
    have habs_int : |p_truncMean ρ A| ≤ 8 * Real.sqrt 2 / 3 :=
      (abs_integral_le_integral_abs (f := p_truncTerm ρ A)).trans
        ((integral_abs_le_psiOrliczNorm_one hΞ_meas.aestronglyMeasurable hmem_Ξ).trans hnorm_Ξ)
    rw [psiOrliczNorm_const zero_lt_one c (bivariateStdGaussian ρ), div_one, Real.rpow_one]
    rw [show |c| = |p_truncMean ρ A| from abs_neg _, div_eq_mul_inv]
    calc |p_truncMean ρ A| * (Real.log 2)⁻¹
        ≤ (8 * Real.sqrt 2 / 3) * 2 :=
          mul_le_mul habs_int p_inv_log_two_le_two (inv_nonneg.mpr (Real.log_nonneg one_le_two))
            (by positivity)
      _ = 16 * Real.sqrt 2 / 3 := by ring
  have hrewrite : (fun p : ℝ × ℝ ↦ p_truncTerm ρ A p - p_truncMean ρ A) =
      p_truncTerm ρ A + fun _ ↦ c := by ext p; simp [c, sub_eq_add_neg]
  rw [hrewrite]
  have hadd_e := eOrliczPsiNorm_add_le zero_lt_one le_rfl hΞ_meas.aestronglyMeasurable
    (aestronglyMeasurable_const (b := c)) (μ := bivariateStdGaussian ρ)
  rw [div_one, sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hadd_e
  have hmem_sum : MemOrliczPsi 1 (p_truncTerm ρ A + fun _ ↦ c) (bivariateStdGaussian ρ) := by
    rw [memOrliczPsi_iff]
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨memOrliczPsi_iff.mp hmem_Ξ, memOrliczPsi_iff.mp hmem_c⟩) hadd_e
  have hadd_n := psiOrliczNorm_add_le zero_lt_one le_rfl hΞ_meas.aestronglyMeasurable
    (aestronglyMeasurable_const (b := c)) hmem_Ξ hmem_c
  rw [div_one, sub_self, Real.rpow_zero, one_mul] at hadd_n
  exact ⟨hmem_sum, hadd_n.trans (by linarith)⟩

private lemma p_eOrliczPsiNorm_comp_measurePreserving {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {f : Ω₁ → Ω₂}
    (hf : MeasurePreserving f μ₁ μ₂) (g : Ω₂ → ℝ) (hg : Measurable g) :
    eOrliczPsiNorm 1 (fun ω ↦ g (f ω)) μ₁ = eOrliczPsiNorm 1 g μ₂ := by
  simp only [eOrliczPsiNorm_def]
  congr 1; ext c; congr 1; ext _
  rw [← hf.map_eq, lintegral_map _ hf.measurable]
  simp only [psiOrlicz_def]; fun_prop

private lemma p_measurableSet_truncBad (m : ℕ) {n : ℕ} (u v : Fin n → ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) (ε : ℝ) :
    MeasurableSet (p_truncBad m u v A ε) := by
  have hrow : ∀ i : Fin m, Measurable (fun a : Fin m → Fin n → ℝ ↦
      p_truncTerm (dotProduct u v) A (dotProduct (a i) u, dotProduct (a i) v)) :=
    fun i ↦ (p_measurable_truncTerm _ hA).comp
      ((p_measurable_pairProj u v).comp (measurable_pi_apply i))
  exact measurableSet_le measurable_const (continuous_abs.measurable.comp
    ((measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun i _ ↦ hrow i)).sub
      measurable_const))

private lemma p_integral_row_truncTerm {m n : ℕ} (i : Fin m) {u v : Fin n → ℝ}
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    ∫ a, p_truncTerm (dotProduct u v) A (dotProduct (a i) u, dotProduct (a i) v)
      ∂(stdGaussianMatrixMeasure m n) = p_truncMean (dotProduct u v) A := by
  have hmp := p_measurePreserving_row_pairProj (m := m) i hu hv
  have hmap := integral_map hmp.measurable.aemeasurable
    (p_measurable_truncTerm (dotProduct u v) hA).aestronglyMeasurable
    (μ := stdGaussianMatrixMeasure m n)
  rw [hmp.map_eq] at hmap
  exact hmap.symm

private lemma p_measureReal_truncBad_le {m n : ℕ} (hm : 1 ≤ m) {u v : Fin n → ℝ}
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) {A : Set ℝ} (hA : MeasurableSet A)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (stdGaussianMatrixMeasure m n).real (p_truncBad m u v A ε) ≤
      2 * Real.exp
        (-bernsteinSubexpConst * (m : ℝ) * min (ε ^ 2 / 128) (ε / (8 * Real.sqrt 2))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hρ : dotProduct u v ∈ Icc (-1 : ℝ) 1 := dotProduct_mem_Icc_of_unit hu hv
  let q : (Fin n → ℝ) → ℝ :=
    fun w ↦ p_truncTerm (dotProduct u v) A (dotProduct w u, dotProduct w v)
  have hq_meas : Measurable q := (p_measurable_truncTerm _ hA).comp (p_measurable_pairProj u v)
  let X : Fin m → (Fin m → Fin n → ℝ) → ℝ := fun i a ↦ q (a i)
  have hX_meas : ∀ i : Fin m, Measurable (X i) := fun i ↦ hq_meas.comp (measurable_pi_apply i)
  have hX_indep : iIndepFun X (stdGaussianMatrixMeasure m n) := by
    simpa only [Function.comp_def] using
      (iIndepFun_rows_stdGaussianMatrixMeasure m n).comp (fun _ ↦ q) (fun _ ↦ hq_meas)
  have hX_mean : ∀ i : Fin m,
      ∫ a, X i a ∂(stdGaussianMatrixMeasure m n) = p_truncMean (dotProduct u v) A :=
    fun i ↦ p_integral_row_truncTerm i hu hv hA
  obtain ⟨hmem₀, hle₀⟩ := p_centered_psiOrliczNorm_truncTerm_le hρ hA
  have hcomp_eq : ∀ i : Fin m,
      eOrliczPsiNorm 1 (fun a ↦ X i a - p_truncMean (dotProduct u v) A)
        (stdGaussianMatrixMeasure m n) =
      eOrliczPsiNorm 1 (fun p ↦ p_truncTerm (dotProduct u v) A p - p_truncMean (dotProduct u v) A)
        (bivariateStdGaussian (dotProduct u v)) := fun i ↦
    p_eOrliczPsiNorm_comp_measurePreserving (p_measurePreserving_row_pairProj (m := m) i hu hv)
      (fun p ↦ p_truncTerm (dotProduct u v) A p - p_truncMean (dotProduct u v) A)
      ((p_measurable_truncTerm (dotProduct u v) hA).sub measurable_const)
  have hmem : ∀ i : Fin m, MemOrliczPsi 1
      (fun a ↦ X i a - ∫ a', X i a' ∂(stdGaussianMatrixMeasure m n))
      (stdGaussianMatrixMeasure m n) := fun i ↦ by
    simp_rw [hX_mean i]; rw [memOrliczPsi_iff, hcomp_eq i]; exact memOrliczPsi_iff.mp hmem₀
  have hle : ∀ i : Fin m, psiOrliczNorm 1
      (fun a ↦ X i a - ∫ a', X i a' ∂(stdGaussianMatrixMeasure m n))
      (stdGaussianMatrixMeasure m n) ≤ 8 * Real.sqrt 2 := fun i ↦ by
    simp_rw [hX_mean i]; rw [psiOrliczNorm_def, hcomp_eq i, ← psiOrliczNorm_def]; exact hle₀
  have hset_eq : p_truncBad m u v A ε = {a | ε ≤ |(1 / (m : ℝ)) *
      ∑ i : Fin m, (X i a - ∫ a', X i a' ∂(stdGaussianMatrixMeasure m n))|} := by
    ext a
    simp only [p_truncBad, X, q, mem_ofPred_eq, hX_mean, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div, mul_sub,
      inv_mul_cancel_left₀ hm_pos.ne']
  rw [hset_eq]
  refine (lemma9_bernstein_subexponential hm (fun i ↦ (hX_meas i).aestronglyMeasurable)
    hX_indep (by positivity : (0 : ℝ) < 8 * Real.sqrt 2) hmem hle hε).trans_eq ?_
  have hK_sq : (8 * Real.sqrt 2) ^ 2 = (128 : ℝ) := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  rw [hK_sq]

private lemma p_min_bernstein_eq_of_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 8 * Real.sqrt 2) :
    min (ε ^ 2 / 128) (ε / (8 * Real.sqrt 2)) = ε ^ 2 / 128 := by
  refine min_eq_left ?_
  rw [show (128 : ℝ) = (8 * Real.sqrt 2) ^ 2 by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num,
    ← div_pow]
  have hdiv_le : ε / (8 * Real.sqrt 2) ≤ 1 := (div_le_one (by positivity)).mpr hε1
  nlinarith [div_nonneg hε0 (by positivity : (0 : ℝ) ≤ 8 * Real.sqrt 2)]

private lemma p_sum_indicator_Iic_one_eq_card_filter {m : ℕ} (z : Fin m → ℝ) (t : ℝ) :
    (∑ i : Fin m, (Iic t).indicator (1 : ℝ → ℝ) (z i)) =
      ((Finset.univ.filter fun i : Fin m ↦ z i ≤ t).card : ℝ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : z i ≤ t <;> simp [hi]

/-! ### 3. Fixed-Matrix Partial $\ell_1$ Concentration -/

/-- Explicit exponential rate constant `robcSlopeConst ^ 2 / 393216` for fixed-matrix partial
`\ell_1` ROBC concentration. -/
def lemma3RateConst : ℝ := robcSlopeConst ^ 2 / 393216

theorem lemma3RateConst_def : lemma3RateConst = robcSlopeConst ^ 2 / 393216 := by rfl

@[simp] theorem lemma3RateConst_pos : 0 < lemma3RateConst := by
  rw [lemma3RateConst_def]
  exact div_pos (sq_pos_of_pos robcSlopeConst_pos) (by norm_num)

private lemma p_lemma3RateConst_le_two : lemma3RateConst ≤ 2 := by
  have hb := robcSlopeConst_bounds.2
  have hpos := robcSlopeConst_pos
  rw [lemma3RateConst_def]; nlinarith

/-- **Fixed-matrix lower and upper partial `\ell_1` concentration on unit vectors**: for any
`m n : ℕ`, unit vectors `u, v : Fin n → ℝ`, `s : ℝ`, and `γ ∈ (0, criticalOutlierRatio)`, with
`ρ = dotProduct u v`, both the lower partial `\ell_1` bound on `Sᶜ` via `balanceH1 ρ (s + γ)` and
the upper partial `\ell_1` bound on `S` via `balanceH2 ρ (s + γ)` hold simultaneously across all
subsets `S ⊆ [m]` of size `|S| ≤ s m` with probability at least
`1 - 5 * exp (-lemma3RateConst * m * γ²)`. -/
theorem lemma3_fixed_symOuter_robc_parts_of_unit {m n : ℕ} {u v : Fin n → ℝ}
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) (s : ℝ) {γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) criticalOutlierRatio) :
    let ρ : ℝ := dotProduct u v
    1 - 5 * Real.exp (-lemma3RateConst * (m : ℝ) * γ ^ 2) ≤
      (stdGaussianMatrixMeasure m n).real
        {a | ∀ S : Finset (Fin m), (S.card : ℝ) ≤ s * (m : ℝ) →
          Real.sqrt (2 / (1 + ρ ^ 2)) * balanceH1 ρ (s + γ) - robcSlopeConst * γ / 8 ≤
            (1 / (m : ℝ)) *
              (measureL1On a Sᶜ (symOuter u v) / frobeniusNorm (symOuter u v)) ∧
          (1 / (m : ℝ)) *
              (measureL1On a S (symOuter u v) / frobeniusNorm (symOuter u v)) ≤
            Real.sqrt (2 / (1 + ρ ^ 2)) * balanceH2 ρ (s + γ) + robcSlopeConst * γ / 8} := by
  intro ρ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, mul_one]
    exact (by norm_num : (1 : ℝ) - 5 ≤ 0).trans measureReal_nonneg
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have : NeZero m := ⟨by omega⟩
  rcases lt_or_ge s 0 with hs_neg | hs0
  · rw [show {a : Fin m → Fin n → ℝ | ∀ S : Finset (Fin m), (S.card : ℝ) ≤ s * (m : ℝ) →
        Real.sqrt (2 / (1 + ρ ^ 2)) * balanceH1 ρ (s + γ) - robcSlopeConst * γ / 8 ≤
          (1 / (m : ℝ)) * (measureL1On a Sᶜ (symOuter u v) / frobeniusNorm (symOuter u v)) ∧
        (1 / (m : ℝ)) * (measureL1On a S (symOuter u v) / frobeniusNorm (symOuter u v)) ≤
          Real.sqrt (2 / (1 + ρ ^ 2)) * balanceH2 ρ (s + γ) + robcSlopeConst * γ / 8} = univ by
      ext a; simp only [mem_ofPred_eq, mem_univ, iff_true]; intro S hS
      exfalso; nlinarith [(Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card), hm_pos], probReal_univ]
    linarith [Real.exp_pos (-lemma3RateConst * (m : ℝ) * γ ^ 2)]
  have hρ : ρ ∈ Icc (-1 : ℝ) 1 := dotProduct_mem_Icc_of_unit hu hv
  have hγ_lt1 : γ < 1 := hγ.2.trans criticalOutlierRatio_lt_one
  set ε₁ : ℝ := robcSlopeConst * γ / 8
  have hε₁_pos : 0 < ε₁ := div_pos (mul_pos robcSlopeConst_pos hγ.1) (by norm_num)
  have hε₁_le_K : ε₁ ≤ 8 * Real.sqrt 2 := by
    have hb := robcSlopeConst_bounds.2
    have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [one_le_sqrt]; norm_num
    have hpos := robcSlopeConst_pos
    dsimp [ε₁]; nlinarith [hγ.1]
  have hexp_bern : -bernsteinSubexpConst * (m : ℝ) *
      min (ε₁ ^ 2 / 128) (ε₁ / (8 * Real.sqrt 2)) = -lemma3RateConst * (m : ℝ) * γ ^ 2 := by
    rw [p_min_bernstein_eq_of_le hε₁_pos.le hε₁_le_K, bernsteinSubexpConst_def, lemma3RateConst_def]
    dsimp [ε₁]; ring
  rcases le_or_gt 1 (s + γ) with hsγ_ge1 | hsγ_lt1
  · have hBm := p_measurableSet_truncBad m u v MeasurableSet.univ ε₁
    have hB_prob0 := p_measureReal_truncBad_le (m := m) hm hu hv MeasurableSet.univ hε₁_pos.le
    rw [hexp_bern] at hB_prob0
    have hB_prob : (stdGaussianMatrixMeasure m n).real (p_truncBad m u v univ ε₁) ≤
        5 * Real.exp (-lemma3RateConst * (m : ℝ) * γ ^ 2) :=
      hB_prob0.trans (by linarith [Real.exp_pos (-lemma3RateConst * (m : ℝ) * γ ^ 2)])
    refine p_measureReal_compl_ge_of_subset hBm hB_prob fun a ha S _ ↦ ?_
    have hμ_all : p_truncMean ρ univ = Real.sqrt (2 / (1 + ρ ^ 2)) * balanceH2 ρ (s + γ) := by
      simp only [p_truncMean, p_truncTerm, indicator_univ, id_eq]
      rw [integral_const_mul, integral_absCorrProdRV_eq_setIntegral hρ,
        balanceH2_of_one_le ρ hsγ_ge1]
    have hnot : |(1 / (m : ℝ)) *
        (∑ i : Fin m, p_truncTerm ρ univ (dotProduct (a i) u, dotProduct (a i) v)) -
        p_truncMean ρ univ| < ε₁ := not_le.mp ha
    refine ⟨?_, ?_⟩
    · rw [balanceH1_of_one_le ρ hsγ_ge1, mul_zero, zero_sub]
      have hnn : 0 ≤ (1 / (m : ℝ)) *
          (measureL1On a Sᶜ (symOuter u v) / frobeniusNorm (symOuter u v)) :=
        mul_nonneg (by positivity) (div_nonneg
          (by rw [measureL1On_eq_vecL1On]; exact vecL1On_nonneg _ _)
          (frobeniusNorm_nonneg (symOuter u v)))
      linarith
    · have hle_full : measureL1On a S (symOuter u v) ≤ measureL1 a (symOuter u v) := by
        rw [measureL1On_eq_vecL1On, measureL1_eq_vecL1]; exact vecL1On_le_vecL1 S _
      have hdiv_le := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hle_full (frobeniusNorm_nonneg (symOuter u v)))
        (by positivity : 0 ≤ 1 / (m : ℝ))
      have hfull_eq : (1 / (m : ℝ)) *
          (measureL1 a (symOuter u v) / frobeniusNorm (symOuter u v)) =
          (1 / (m : ℝ)) *
            ∑ i : Fin m, p_truncTerm ρ univ (dotProduct (a i) u, dotProduct (a i) v) := by
        rw [div_frobeniusNorm_measureL1_symOuter_of_unit a hu hv]; congr 1; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp [p_truncTerm, absCorrProdRV_apply, ρ]
      rw [hfull_eq] at hdiv_le; rw [hμ_all] at hnot
      linarith [(le_abs_self _).trans hnot.le]
  · have hl_mem : s + γ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hγ.1], hsγ_lt1⟩
    set t : ℝ := absCorrGaussianProdQuantile ρ (1 - (s + γ))
    obtain ⟨hz_meas, hz_indep, hz_law⟩ := p_row_absProd_iid m hu hv
    let z_rv : Fin m → (Fin m → Fin n → ℝ) → ℝ :=
      fun i a ↦ absCorrProdRV (dotProduct (a i) u, dotProduct (a i) v)
    let Q : Measure ℝ := (bivariateStdGaussian ρ).map absCorrProdRV
    have _ : IsProbabilityMeasure Q :=
      (Measure.isProbabilityMeasure_map_iff measurable_absCorrProdRV.aemeasurable).2 inferInstance
    have hcdf_t : cdf Q t = 1 - (s + γ) := by
      rw [cdf_map_absCorrProdRV hρ t,
        absCorrGaussianProdCDF_quantile hρ ⟨by linarith [hl_mem.2], by linarith [hl_mem.1]⟩]
    let B₁ : Set (Fin m → Fin n → ℝ) :=
      {a | cdf Q t + γ < empiricalCdfOfFintype (fun i ↦ z_rv i a) t}
    have hB₁m : MeasurableSet B₁ := measurableSet_lt measurable_const
      ((measurable_empiricalCdfOfFintype_apply t).comp (measurable_pi_iff.mpr hz_meas))
    have hB₁_prob : (stdGaussianMatrixMeasure m n).real B₁ ≤
        Real.exp (-lemma3RateConst * (m : ℝ) * γ ^ 2) := by
      refine (measureReal_empiricalCdfOfFintype_gt_le hz_meas hz_indep hz_law t hγ.1.le).trans
        (Real.exp_le_exp.mpr ?_)
      have hmul := mul_le_mul_of_nonneg_right p_lemma3RateConst_le_two
        (mul_nonneg hm_pos.le (sq_nonneg γ))
      linarith
    let B₂ : Set (Fin m → Fin n → ℝ) := p_truncBad m u v (Iic t) ε₁
    let B₃ : Set (Fin m → Fin n → ℝ) := p_truncBad m u v (Ioi t) ε₁
    have hB₂m : MeasurableSet B₂ := p_measurableSet_truncBad m u v measurableSet_Iic ε₁
    have hB₃m : MeasurableSet B₃ := p_measurableSet_truncBad m u v measurableSet_Ioi ε₁
    have hB₂_prob := p_measureReal_truncBad_le (m := m) hm hu hv (A := Iic t) measurableSet_Iic
      hε₁_pos.le
    have hB₃_prob := p_measureReal_truncBad_le (m := m) hm hu hv (A := Ioi t) measurableSet_Ioi
      hε₁_pos.le
    rw [hexp_bern] at hB₂_prob hB₃_prob
    have hunion_prob : (stdGaussianMatrixMeasure m n).real (B₁ ∪ B₂ ∪ B₃) ≤
        5 * Real.exp (-lemma3RateConst * (m : ℝ) * γ ^ 2) := by
      have h1 := ((measureReal_union_le (μ := stdGaussianMatrixMeasure m n) (B₁ ∪ B₂) B₃).trans
        (add_le_add (measureReal_union_le (μ := stdGaussianMatrixMeasure m n) B₁ B₂) le_rfl))
      linarith
    refine p_measureReal_compl_ge_of_subset ((hB₁m.union hB₂m).union hB₃m) hunion_prob
      fun a ha S hS ↦ ?_
    rw [mem_compl_iff, mem_union, mem_union, not_or, not_or] at ha
    obtain ⟨⟨ha₁, ha₂⟩, ha₃⟩ := ha
    have hcard_le : ((Finset.univ.filter fun i : Fin m ↦ z_rv i a ≤ t).card : ℝ) ≤
        (1 - s) * (m : ℝ) := by
      have hcdf_le : empiricalCdfOfFintype (fun i ↦ z_rv i a) t ≤ 1 - s := by
        have := not_lt.mp (show ¬ cdf Q t + γ < empiricalCdfOfFintype (fun i ↦ z_rv i a) t from
          ha₁)
        linarith [hcdf_t]
      rw [empiricalCdfOfFintype_apply, Fintype.card_fin,
        p_sum_indicator_Iic_one_eq_card_filter] at hcdf_le
      have hmul := mul_le_mul_of_nonneg_right hcdf_le hm_pos.le
      rwa [inv_mul_eq_div, div_mul_cancel₀ _ hm_pos.ne'] at hmul
    have hz_nn : ∀ i : Fin m, 0 ≤ z_rv i a := fun i ↦ by
      dsimp [z_rv]; rw [absCorrProdRV_apply]; positivity
    have hc_nn : 0 ≤ (1 / (m : ℝ)) * Real.sqrt (2 / (1 + ρ ^ 2)) := by positivity
    have hμ_lo : p_truncMean ρ (Iic t) = Real.sqrt (2 / (1 + ρ ^ 2)) * balanceH1 ρ (s + γ) := by
      simp only [p_truncMean, p_truncTerm]
      rw [integral_const_mul, integral_indicator_Iic_absCorrProdRV hρ t,
        balanceH1_of_mem_Ioo ρ hl_mem]
    have hμ_hi : p_truncMean ρ (Ioi t) = Real.sqrt (2 / (1 + ρ ^ 2)) * balanceH2 ρ (s + γ) := by
      simp only [p_truncMean, p_truncTerm]
      rw [integral_const_mul, integral_indicator_Ioi_absCorrProdRV hρ t,
        balanceH2_of_mem_Ioo ρ hl_mem]
    refine ⟨?_, ?_⟩
    · have hmul_lo := mul_le_mul_of_nonneg_left
        (sum_indicator_Iic_le_sum_compl_of_card_filter_le hz_nn hcard_le hS) hc_nn
      have hlhs : (1 / (m : ℝ)) * Real.sqrt (2 / (1 + ρ ^ 2)) *
          ∑ i : Fin m, (Iic t).indicator id (z_rv i a) =
          (1 / (m : ℝ)) *
            ∑ i : Fin m, p_truncTerm ρ (Iic t) (dotProduct (a i) u, dotProduct (a i) v) := by
        rw [mul_assoc]; congr 1; rw [Finset.mul_sum]; rfl
      have hrhs : (1 / (m : ℝ)) * Real.sqrt (2 / (1 + ρ ^ 2)) * ∑ i ∈ Sᶜ, z_rv i a =
          (1 / (m : ℝ)) * (measureL1On a Sᶜ (symOuter u v) / frobeniusNorm (symOuter u v)) := by
        rw [div_frobeniusNorm_measureL1On_symOuter_of_unit a Sᶜ hu hv, mul_assoc]
        simp [z_rv, absCorrProdRV_apply, ρ]
      rw [hlhs, hrhs] at hmul_lo
      have hdev : |(1 / (m : ℝ)) *
          (∑ i : Fin m, p_truncTerm ρ (Iic t) (dotProduct (a i) u, dotProduct (a i) v)) -
          p_truncMean ρ (Iic t)| < ε₁ := not_le.mp ha₂
      rw [hμ_lo] at hdev; linarith [(neg_le_abs _).trans hdev.le]
    · have hmul_hi := mul_le_mul_of_nonneg_left
        (sum_le_sum_indicator_Ioi_of_card_filter_le hz_nn hcard_le hS) hc_nn
      have hlhs : (1 / (m : ℝ)) * Real.sqrt (2 / (1 + ρ ^ 2)) * ∑ i ∈ S, z_rv i a =
          (1 / (m : ℝ)) * (measureL1On a S (symOuter u v) / frobeniusNorm (symOuter u v)) := by
        rw [div_frobeniusNorm_measureL1On_symOuter_of_unit a S hu hv, mul_assoc]
        simp [z_rv, absCorrProdRV_apply, ρ]
      have hrhs : (1 / (m : ℝ)) * Real.sqrt (2 / (1 + ρ ^ 2)) *
          ∑ i : Fin m, (Ioi t).indicator id (z_rv i a) =
          (1 / (m : ℝ)) *
            ∑ i : Fin m, p_truncTerm ρ (Ioi t) (dotProduct (a i) u, dotProduct (a i) v) := by
        rw [mul_assoc]; congr 1; rw [Finset.mul_sum]; rfl
      rw [hlhs, hrhs] at hmul_hi
      have hdev : |(1 / (m : ℝ)) *
          (∑ i : Fin m, p_truncTerm ρ (Ioi t) (dotProduct (a i) u, dotProduct (a i) v)) -
          p_truncMean ρ (Ioi t)| < ε₁ := not_le.mp ha₃
      rw [hμ_hi] at hdev; linarith [(le_abs_self _).trans hdev.le]

/-- **Fixed-matrix lower and upper partial `\ell_1` concentration** for general nonzero vectors
`x, y : Fin n → ℝ` with normalized correlation
`ρ = dotProduct ((vecNorm x)⁻¹ • x) ((vecNorm y)⁻¹ • y)`. -/
theorem lemma3_fixed_symOuter_robc_parts {m n : ℕ} {x y : Fin n → ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (s : ℝ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) criticalOutlierRatio) :
    let ρ : ℝ := dotProduct ((vecNorm x)⁻¹ • x) ((vecNorm y)⁻¹ • y)
    1 - 5 * Real.exp (-lemma3RateConst * (m : ℝ) * γ ^ 2) ≤
      (stdGaussianMatrixMeasure m n).real
        {a | ∀ S : Finset (Fin m), (S.card : ℝ) ≤ s * (m : ℝ) →
          Real.sqrt (2 / (1 + ρ ^ 2)) * balanceH1 ρ (s + γ) - robcSlopeConst * γ / 8 ≤
            (1 / (m : ℝ)) *
              (measureL1On a Sᶜ (symOuter x y) / frobeniusNorm (symOuter x y)) ∧
          (1 / (m : ℝ)) *
              (measureL1On a S (symOuter x y) / frobeniusNorm (symOuter x y)) ≤
            Real.sqrt (2 / (1 + ρ ^ 2)) * balanceH2 ρ (s + γ) + robcSlopeConst * γ / 8} := by
  intro ρ
  refine (lemma3_fixed_symOuter_robc_parts_of_unit (m := m) (p_unit_of_ne_zero hx)
    (p_unit_of_ne_zero hy) s hγ).trans_eq ?_
  congr 1; ext a; simp only [mem_ofPred_eq]
  refine forall₂_congr fun S _ ↦ ?_
  rw [p_measureL1On_div_frobeniusNorm_symOuter_eq_unit a Sᶜ hx hy,
    p_measureL1On_div_frobeniusNorm_symOuter_eq_unit a S hx hy]

/-- **Fixed-matrix `s`-ROBC difference concentration on unit vectors**: for unit vectors
`u, v : Fin n → ℝ`, `s : ℝ`, and `γ ∈ (0, criticalOutlierRatio)`, with probability at least
`1 - 5 * exp (-lemma3RateConst * m * γ²)`, every subset `|S| ≤ s m` satisfies
`(minBalanceFun (s + γ) - robcSlopeConst * γ / 4) * frobeniusNorm (symOuter u v) ≤
  (1 / m) * (measureL1On a Sᶜ (symOuter u v) - measureL1On a S (symOuter u v))`. -/
theorem lemma3_fixed_symOuter_robc_diff_of_unit {m n : ℕ} {u v : Fin n → ℝ}
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) (s : ℝ) {γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) criticalOutlierRatio) :
    1 - 5 * Real.exp (-lemma3RateConst * (m : ℝ) * γ ^ 2) ≤
      (stdGaussianMatrixMeasure m n).real
        {a | ∀ S : Finset (Fin m), (S.card : ℝ) ≤ s * (m : ℝ) →
          (minBalanceFun (s + γ) - robcSlopeConst * γ / 4) * frobeniusNorm (symOuter u v) ≤
            (1 / (m : ℝ)) *
              (measureL1On a Sᶜ (symOuter u v) - measureL1On a S (symOuter u v))} := by
  have hρ : dotProduct u v ∈ Icc (-1 : ℝ) 1 := dotProduct_mem_Icc_of_unit hu hv
  have hf : 0 < frobeniusNorm (symOuter u v) := frobeniusNorm_symOuter_pos_of_unit hu hv
  refine (lemma3_fixed_symOuter_robc_parts_of_unit (m := m) hu hv s hγ).trans
    (measureReal_mono fun a ha S hS ↦ ?_)
  obtain ⟨hlo, hhi⟩ := ha S hS
  have hmin_le := minBalanceFun_le_scaledBalanceFun hρ (s + γ)
  rw [scaledBalanceFun_def, balanceFun_def] at hmin_le
  refine (le_div_iff₀ hf).mp ?_
  rw [show ((1 / (m : ℝ)) * (measureL1On a Sᶜ (symOuter u v) - measureL1On a S (symOuter u v))) /
      frobeniusNorm (symOuter u v) =
      (1 / (m : ℝ)) * (measureL1On a Sᶜ (symOuter u v) / frobeniusNorm (symOuter u v)) -
        (1 / (m : ℝ)) * (measureL1On a S (symOuter u v) / frobeniusNorm (symOuter u v)) by ring]
  linarith

/-- **Fixed-matrix `s`-ROBC difference concentration** for general nonzero vectors
`x, y : Fin n → ℝ`. -/
theorem lemma3_fixed_symOuter_robc_diff {m n : ℕ} {x y : Fin n → ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (s : ℝ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) criticalOutlierRatio) :
    1 - 5 * Real.exp (-lemma3RateConst * (m : ℝ) * γ ^ 2) ≤
      (stdGaussianMatrixMeasure m n).real
        {a | ∀ S : Finset (Fin m), (S.card : ℝ) ≤ s * (m : ℝ) →
          (minBalanceFun (s + γ) - robcSlopeConst * γ / 4) * frobeniusNorm (symOuter x y) ≤
            (1 / (m : ℝ)) *
              (measureL1On a Sᶜ (symOuter x y) - measureL1On a S (symOuter x y))} := by
  have hpos := mul_pos (p_vecNorm_pos_of_ne_zero hx) (p_vecNorm_pos_of_ne_zero hy)
  refine (lemma3_fixed_symOuter_robc_diff_of_unit (m := m) (p_unit_of_ne_zero hx)
    (p_unit_of_ne_zero hy) s hγ).trans (measureReal_mono fun a ha S hS ↦ ?_)
  have h0 := mul_le_mul_of_nonneg_left (ha S hS) hpos.le
  rw [p_symOuter_eq_smul_unit hx hy, frobeniusNorm_smul, measureL1On_smul, measureL1On_smul,
    abs_of_pos hpos]
  set U := symOuter ((vecNorm x)⁻¹ • x) ((vecNorm y)⁻¹ • y)
  linarith [show (vecNorm x * vecNorm y) *
      ((minBalanceFun (s + γ) - robcSlopeConst * γ / 4) * frobeniusNorm U) =
      (minBalanceFun (s + γ) - robcSlopeConst * γ / 4) *
        ((vecNorm x * vecNorm y) * frobeniusNorm U) by ring,
    show (vecNorm x * vecNorm y) * ((1 / (m : ℝ)) * (measureL1On a Sᶜ U - measureL1On a S U)) =
      (1 / (m : ℝ)) * ((vecNorm x * vecNorm y) * measureL1On a Sᶜ U -
        (vecNorm x * vecNorm y) * measureL1On a S U) by ring]

/-! ### 4. Converse Fixed-Matrix Upper Concentration -/

/-- Explicit exponential rate constant `min 2 (min (r ^ 2 / 98304) (r / 3072))` for the converse
fixed-matrix partial `\ell_1` upper bound at accuracy parameter `r > 0`. -/
def lemma12Const (r : ℝ) : ℝ := min 2 (min (r ^ 2 / 98304) (r / 3072))

theorem lemma12Const_def (r : ℝ) :
    lemma12Const r = min 2 (min (r ^ 2 / 98304) (r / 3072)) := by rfl

theorem lemma12Const_pos {r : ℝ} (hr : 0 < r) : 0 < lemma12Const r := by
  rw [lemma12Const_def]
  exact lt_min zero_lt_two (lt_min (by positivity) (by positivity))

private lemma p_lemma12Const_mul_sq_le_bernstein {r γ : ℝ} (hr : 0 < r) (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    lemma12Const r * γ ^ 2 ≤
      bernsteinSubexpConst * min ((r * γ / 4) ^ 2 / 128) ((r * γ / 4) / (8 * Real.sqrt 2)) := by
  have hr_pos := hγ.1
  rw [bernsteinSubexpConst_def, mul_min_of_nonneg _ _ (by norm_num)]
  refine le_min ?_ ?_
  · calc lemma12Const r * γ ^ 2
        ≤ (r ^ 2 / 98304) * γ ^ 2 :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (sq_nonneg γ)
      _ = (1 / 48 : ℝ) * ((r * γ / 4) ^ 2 / 128) := by ring
  · have h8sq2 : 8 * Real.sqrt 2 ≤ 16 := by
      have : Real.sqrt 2 ≤ 2 := by
        rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq zero_le_two]]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    calc lemma12Const r * γ ^ 2
        ≤ (r / 3072) * γ ^ 2 :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (sq_nonneg γ)
      _ ≤ (r / 3072) * γ := mul_le_mul_of_nonneg_left (by nlinarith [hγ.1, hγ.2]) (by positivity)
      _ = (1 / 48 : ℝ) * ((r * γ / 4) / 16) := by ring
      _ ≤ (1 / 48 : ℝ) * ((r * γ / 4) / (8 * Real.sqrt 2)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (mul_nonneg hr.le hr_pos.le |> fun h ↦ div_nonneg h
              (by norm_num)) (by positivity) h8sq2) (by norm_num)

/-- **Converse fixed-matrix upper bound with exact subset cardinality on unit vectors**: for
`m ≥ 1`, unit vectors `u, v : Fin n → ℝ`, `s ∈ (0, 1)`, `γ ∈ (0, s)`, and `r > 0`, with probability
at least `1 - 5 * exp (-lemma12Const r * m * γ²)` there exists a subset `S ⊆ [m]` of exact
cardinality `S.card = ⌊s * m⌋₊` (`(S.card : ℝ) ≤ s * m`) such that every measurement entry
`measureOp a (symOuter u v) i` is nonzero and
`(1 / m) * (measureL1On a Sᶜ (symOuter u v) - measureL1On a S (symOuter u v)) /
  frobeniusNorm (symOuter u v) ≤ √(2 / (1 + ρ²)) * balanceFun ρ (s - γ) + r * γ / 2`. -/
theorem lemma12_fixed_symOuter_upper_exact_card_of_unit {m n : ℕ} (hm : 1 ≤ m)
    {u v : Fin n → ℝ} (hu : dotProduct u u = 1) (hv : dotProduct v v = 1)
    {s γ r : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hγ : γ ∈ Ioo (0 : ℝ) s) (hr : 0 < r) :
    let ρ : ℝ := dotProduct u v
    1 - 5 * Real.exp (-lemma12Const r * (m : ℝ) * γ ^ 2) ≤
      (stdGaussianMatrixMeasure m n).real
        {a | (∀ i : Fin m, measureOp a (symOuter u v) i ≠ 0) ∧
          ∃ S : Finset (Fin m),
            S.card = Nat.floor (s * (m : ℝ)) ∧
            (S.card : ℝ) ≤ s * (m : ℝ) ∧
            (1 / (m : ℝ)) *
              ((measureL1On a Sᶜ (symOuter u v) - measureL1On a S (symOuter u v)) /
                frobeniusNorm (symOuter u v)) ≤
              Real.sqrt (2 / (1 + ρ ^ 2)) * balanceFun ρ (s - γ) + r * γ / 2} := by
  intro ρ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have : NeZero m := ⟨by omega⟩
  have hρ : ρ ∈ Icc (-1 : ℝ) 1 := dotProduct_mem_Icc_of_unit hu hv
  have hsγ : s - γ ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hγ.2, by linarith [hs.2, hγ.1]⟩
  set t : ℝ := absCorrGaussianProdQuantile ρ (1 - (s - γ))
  obtain ⟨hz_meas, hz_indep, hz_law⟩ := p_row_absProd_iid m hu hv
  let z_rv : Fin m → (Fin m → Fin n → ℝ) → ℝ :=
    fun i a ↦ absCorrProdRV (dotProduct (a i) u, dotProduct (a i) v)
  let Q : Measure ℝ := (bivariateStdGaussian ρ).map absCorrProdRV
  have _ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff measurable_absCorrProdRV.aemeasurable).2 inferInstance
  have _ : NullSingletonClass Q := nullSingletonClass_map_absCorrProdRV hρ
  have hcdf_t : cdf Q t = 1 - (s - γ) := by
    rw [cdf_map_absCorrProdRV hρ t,
      absCorrGaussianProdCDF_quantile hρ ⟨by linarith [hsγ.2], by linarith [hsγ.1]⟩]
  let B₁ : Set (Fin m → Fin n → ℝ) :=
    {a | empiricalCdfOfFintype (fun i ↦ z_rv i a) t ≤ cdf Q t - γ}
  have hB₁m : MeasurableSet B₁ := measurableSet_le
    ((measurable_empiricalCdfOfFintype_apply t).comp (measurable_pi_iff.mpr hz_meas))
    measurable_const
  have hB₁_prob : (stdGaussianMatrixMeasure m n).real B₁ ≤
      Real.exp (-lemma12Const r * (m : ℝ) * γ ^ 2) := by
    refine (measureReal_empiricalCdfOfFintype_le_le hz_meas hz_indep hz_law t hγ.1.le).trans
      (Real.exp_le_exp.mpr ?_)
    have hc2 : lemma12Const r ≤ 2 := by rw [lemma12Const_def]; exact min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_right hc2 (mul_nonneg hm_pos.le (sq_nonneg γ))
    linarith
  set ε₁ : ℝ := r * γ / 4
  have hε₁_pos : 0 < ε₁ := div_pos (mul_pos hr hγ.1) (by norm_num)
  have hexp_le : Real.exp (-bernsteinSubexpConst * (m : ℝ) *
      min (ε₁ ^ 2 / 128) (ε₁ / (8 * Real.sqrt 2))) ≤
      Real.exp (-lemma12Const r * (m : ℝ) * γ ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have h := mul_le_mul_of_nonneg_left
      (p_lemma12Const_mul_sq_le_bernstein hr ⟨hγ.1, hγ.2.trans hs.2⟩) hm_pos.le
    dsimp [ε₁]; linarith
  let B₂ : Set (Fin m → Fin n → ℝ) := p_truncBad m u v (Iic t) ε₁
  let B₃ : Set (Fin m → Fin n → ℝ) := p_truncBad m u v (Ioi t) ε₁
  have hB₂m : MeasurableSet B₂ := p_measurableSet_truncBad m u v measurableSet_Iic ε₁
  have hB₃m : MeasurableSet B₃ := p_measurableSet_truncBad m u v measurableSet_Ioi ε₁
  have hB₂_prob : (stdGaussianMatrixMeasure m n).real B₂ ≤
      2 * Real.exp (-lemma12Const r * (m : ℝ) * γ ^ 2) :=
    (p_measureReal_truncBad_le (m := m) hm hu hv (A := Iic t) measurableSet_Iic
      hε₁_pos.le).trans (mul_le_mul_of_nonneg_left hexp_le zero_le_two)
  have hB₃_prob : (stdGaussianMatrixMeasure m n).real B₃ ≤
      2 * Real.exp (-lemma12Const r * (m : ℝ) * γ ^ 2) :=
    (p_measureReal_truncBad_le (m := m) hm hu hv (A := Ioi t) measurableSet_Ioi
      hε₁_pos.le).trans (mul_le_mul_of_nonneg_left hexp_le zero_le_two)
  let N₀ : Set (Fin m → Fin n → ℝ) := ⋃ i : Fin m, {a | z_rv i a = 0}
  have hN₀m : MeasurableSet N₀ :=
    MeasurableSet.iUnion fun i ↦ measurableSet_eq_fun (hz_meas i) measurable_const
  have hN₀_real : (stdGaussianMatrixMeasure m n).real N₀ = 0 := by
    have hN₀_null : (stdGaussianMatrixMeasure m n) N₀ = 0 := measure_iUnion_null fun i ↦ by
      have hs0 : ((stdGaussianMatrixMeasure m n).map (z_rv i)) {0} = 0 := by
        rw [hz_law i]; exact measure_singleton 0
      rwa [Measure.map_apply (hz_meas i) (measurableSet_singleton 0)] at hs0
    simp [Measure.real, hN₀_null]
  have hunion_prob : (stdGaussianMatrixMeasure m n).real (B₁ ∪ B₂ ∪ B₃ ∪ N₀) ≤
      5 * Real.exp (-lemma12Const r * (m : ℝ) * γ ^ 2) := by
    have h1 := (measureReal_union_le (B₁ ∪ B₂ ∪ B₃) N₀).trans
      (add_le_add ((measureReal_union_le (B₁ ∪ B₂) B₃).trans
        (add_le_add (measureReal_union_le B₁ B₂) le_rfl)) hN₀_real.le)
    linarith
  refine p_measureReal_compl_ge_of_subset (((hB₁m.union hB₂m).union hB₃m).union hN₀m) hunion_prob
    fun a ha ↦ ?_
  rw [mem_compl_iff, mem_union, mem_union, mem_union, not_or, not_or, not_or] at ha
  obtain ⟨⟨⟨ha₁, ha₂⟩, ha₃⟩, haN⟩ := ha
  refine ⟨fun i hzero ↦ ?_, ?_⟩
  · rw [measureOp_symOuter, mul_eq_zero, or_iff_right two_ne_zero] at hzero
    exact haN (mem_iUnion.mpr ⟨i, by simp [z_rv, absCorrProdRV_apply, mul_eq_zero.mp hzero]⟩)
  · have hA_gt : (1 - s) * (m : ℝ) <
        ((Finset.univ.filter fun i : Fin m ↦ z_rv i a ≤ t).card : ℝ) := by
      have hcdf_gt : 1 - s < empiricalCdfOfFintype (fun i ↦ z_rv i a) t := by
        have := not_le.mp (show ¬ empiricalCdfOfFintype (fun i ↦ z_rv i a) t ≤ cdf Q t - γ from
          ha₁)
        linarith [hcdf_t]
      rw [empiricalCdfOfFintype_apply, Fintype.card_fin,
        p_sum_indicator_Iic_one_eq_card_filter] at hcdf_gt
      have hmul := mul_lt_mul_of_pos_right hcdf_gt hm_pos
      rwa [inv_mul_eq_div, div_mul_cancel₀ _ hm_pos.ne'] at hmul
    let A_set : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ z_rv i a ≤ t
    let B_set : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ t < z_rv i a
    have hAB_sum : (A_set.card : ℝ) + (B_set.card : ℝ) = (m : ℝ) := by
      rw [show B_set = A_setᶜ by ext i; simp [A_set, B_set]]
      exact_mod_cast (Finset.card_add_card_compl A_set).trans (Fintype.card_fin m)
    set k : ℕ := Nat.floor (s * (m : ℝ))
    have hBk : B_set.card ≤ k := Nat.le_floor (by linarith)
    have hkm : k ≤ m := Nat.floor_le_of_le (by nlinarith [hs.2, hm_pos.le])
    have hk_le_sm : (k : ℝ) ≤ s * (m : ℝ) := Nat.floor_le (mul_nonneg hs.1.le hm_pos.le)
    have hz_nn : ∀ i : Fin m, 0 ≤ z_rv i a := fun i ↦ by
      dsimp [z_rv]; rw [absCorrProdRV_apply]; positivity
    obtain ⟨S, _, hScard, hsum_le⟩ :=
      exists_card_eq_sum_compl_sub_le_sum_indicator_Iic_sub_Ioi hz_nn t hBk hkm
    refine ⟨S, hScard, hScard ▸ hk_le_sm, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hsum_le
      (by positivity : 0 ≤ (1 / (m : ℝ)) * Real.sqrt (2 / (1 + ρ ^ 2)))
    have hlhs : (1 / (m : ℝ)) * Real.sqrt (2 / (1 + ρ ^ 2)) *
        ((∑ i ∈ Sᶜ, z_rv i a) - ∑ i ∈ S, z_rv i a) =
        (1 / (m : ℝ)) * ((measureL1On a Sᶜ (symOuter u v) - measureL1On a S (symOuter u v)) /
          frobeniusNorm (symOuter u v)) := by
      rw [sub_div, div_frobeniusNorm_measureL1On_symOuter_of_unit a Sᶜ hu hv,
        div_frobeniusNorm_measureL1On_symOuter_of_unit a S hu hv]
      simp only [z_rv, absCorrProdRV_apply]; ring
    have hrhs : (1 / (m : ℝ)) * Real.sqrt (2 / (1 + ρ ^ 2)) *
        ((∑ i : Fin m, (Iic t).indicator id (z_rv i a)) -
          ∑ i : Fin m, (Ioi t).indicator id (z_rv i a)) =
        (1 / (m : ℝ)) *
          (∑ i : Fin m, p_truncTerm ρ (Iic t) (dotProduct (a i) u, dotProduct (a i) v)) -
          (1 / (m : ℝ)) *
            (∑ i : Fin m, p_truncTerm ρ (Ioi t) (dotProduct (a i) u, dotProduct (a i) v)) := by
      rw [mul_sub, mul_assoc, mul_assoc]
      refine congrArg₂ (· - ·) ?_ ?_
      · congr 1; rw [Finset.mul_sum]; rfl
      · congr 1; rw [Finset.mul_sum]; rfl
    rw [hlhs, hrhs] at hmul
    have hμ_lo : p_truncMean ρ (Iic t) = Real.sqrt (2 / (1 + ρ ^ 2)) * balanceH1 ρ (s - γ) := by
      simp only [p_truncMean, p_truncTerm]
      rw [integral_const_mul, integral_indicator_Iic_absCorrProdRV hρ t,
        balanceH1_of_mem_Ioo ρ hsγ]
    have hμ_hi : p_truncMean ρ (Ioi t) = Real.sqrt (2 / (1 + ρ ^ 2)) * balanceH2 ρ (s - γ) := by
      simp only [p_truncMean, p_truncTerm]
      rw [integral_const_mul, integral_indicator_Ioi_absCorrProdRV hρ t,
        balanceH2_of_mem_Ioo ρ hsγ]
    have hdev_lo : |(1 / (m : ℝ)) *
        (∑ i : Fin m, p_truncTerm ρ (Iic t) (dotProduct (a i) u, dotProduct (a i) v)) -
        p_truncMean ρ (Iic t)| < ε₁ := not_le.mp ha₂
    have hdev_hi : |(1 / (m : ℝ)) *
        (∑ i : Fin m, p_truncTerm ρ (Ioi t) (dotProduct (a i) u, dotProduct (a i) v)) -
        p_truncMean ρ (Ioi t)| < ε₁ := not_le.mp ha₃
    rw [hμ_lo] at hdev_lo; rw [hμ_hi] at hdev_hi
    rw [balanceFun_def, mul_sub]
    have h2ε : 2 * ε₁ = r * γ / 2 := by dsimp [ε₁]; ring
    linarith [(le_abs_self _).trans hdev_lo.le, (neg_le_abs _).trans hdev_hi.le]

/-- **Converse fixed-matrix upper bound with exact subset cardinality** for general nonzero vectors
`x, y : Fin n → ℝ`. -/
theorem lemma12_fixed_symOuter_upper_exact_card {m n : ℕ} (hm : 1 ≤ m) {x y : Fin n → ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) {s γ r : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hγ : γ ∈ Ioo (0 : ℝ) s)
    (hr : 0 < r) :
    let ρ : ℝ := dotProduct ((vecNorm x)⁻¹ • x) ((vecNorm y)⁻¹ • y)
    1 - 5 * Real.exp (-lemma12Const r * (m : ℝ) * γ ^ 2) ≤
      (stdGaussianMatrixMeasure m n).real
        {a | (∀ i : Fin m, measureOp a (symOuter x y) i ≠ 0) ∧
          ∃ S : Finset (Fin m),
            S.card = Nat.floor (s * (m : ℝ)) ∧
            (S.card : ℝ) ≤ s * (m : ℝ) ∧
            (1 / (m : ℝ)) *
              ((measureL1On a Sᶜ (symOuter x y) - measureL1On a S (symOuter x y)) /
                frobeniusNorm (symOuter x y)) ≤
              Real.sqrt (2 / (1 + ρ ^ 2)) * balanceFun ρ (s - γ) + r * γ / 2} := by
  intro ρ; have hpos := mul_pos (p_vecNorm_pos_of_ne_zero hx) (p_vecNorm_pos_of_ne_zero hy)
  refine (lemma12_fixed_symOuter_upper_exact_card_of_unit (m := m) hm (p_unit_of_ne_zero hx)
    (p_unit_of_ne_zero hy) hs hγ hr).trans (measureReal_mono fun a ⟨hnez, S, hcard, hle, hub⟩ ↦ ?_)
  refine ⟨fun i h0 ↦ hnez i ?_, S, hcard, hle, ?_⟩
  · rw [p_symOuter_eq_smul_unit hx hy, measureOp_smul, Pi.smul_apply, smul_eq_mul,
      mul_eq_zero] at h0
    exact h0.resolve_left hpos.ne'
  · rwa [sub_div, p_measureL1On_div_frobeniusNorm_symOuter_eq_unit a Sᶜ hx hy,
      p_measureL1On_div_frobeniusNorm_symOuter_eq_unit a S hx hy, ← sub_div]

/-- **Converse fixed-matrix partial `\ell_1` upper bound on unit vectors**: for unit vectors
`u, v : Fin n → ℝ`, `s ∈ (0, 1)`, `γ ∈ (0, s)`, and `r > 0`, with probability at least
`1 - 5 * exp (-lemma12Const r * m * γ²)` there exists a subset `S ⊆ [m]` with `|S| ≤ s m` obeying
`(1 / m) * (measureL1On a Sᶜ (symOuter u v) - measureL1On a S (symOuter u v)) /
  frobeniusNorm (symOuter u v) ≤ √(2 / (1 + ρ²)) * balanceFun ρ (s - γ) + r * γ / 2`. -/
theorem lemma12_fixed_symOuter_upper_of_unit {m n : ℕ} {u v : Fin n → ℝ}
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) {s γ r : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hγ : γ ∈ Ioo (0 : ℝ) s) (hr : 0 < r) :
    let ρ : ℝ := dotProduct u v
    1 - 5 * Real.exp (-lemma12Const r * (m : ℝ) * γ ^ 2) ≤
      (stdGaussianMatrixMeasure m n).real
        {a | ∃ S : Finset (Fin m), (S.card : ℝ) ≤ s * (m : ℝ) ∧
          (1 / (m : ℝ)) *
            ((measureL1On a Sᶜ (symOuter u v) - measureL1On a S (symOuter u v)) /
              frobeniusNorm (symOuter u v)) ≤
            Real.sqrt (2 / (1 + ρ ^ 2)) * balanceFun ρ (s - γ) + r * γ / 2} := by
  intro ρ; rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, mul_one]
    exact (by norm_num : (1 : ℝ) - 5 ≤ 0).trans measureReal_nonneg
  exact (lemma12_fixed_symOuter_upper_exact_card_of_unit hm hu hv hs hγ hr).trans
    (measureReal_mono fun _ ⟨_, S, _, hle, hub⟩ ↦ ⟨S, hle, hub⟩)

/-- **Converse fixed-matrix partial `\ell_1` upper bound** for general nonzero vectors
`x, y : Fin n → ℝ` with normalized correlation
`ρ = dotProduct ((vecNorm x)⁻¹ • x) ((vecNorm y)⁻¹ • y)`. -/
theorem lemma12_fixed_symOuter_upper {m n : ℕ} {x y : Fin n → ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    {s γ r : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hγ : γ ∈ Ioo (0 : ℝ) s) (hr : 0 < r) :
    let ρ : ℝ := dotProduct ((vecNorm x)⁻¹ • x) ((vecNorm y)⁻¹ • y)
    1 - 5 * Real.exp (-lemma12Const r * (m : ℝ) * γ ^ 2) ≤
      (stdGaussianMatrixMeasure m n).real
        {a | ∃ S : Finset (Fin m), (S.card : ℝ) ≤ s * (m : ℝ) ∧
          (1 / (m : ℝ)) *
            ((measureL1On a Sᶜ (symOuter x y) - measureL1On a S (symOuter x y)) /
              frobeniusNorm (symOuter x y)) ≤
            Real.sqrt (2 / (1 + ρ ^ 2)) * balanceFun ρ (s - γ) + r * γ / 2} := by
  intro ρ; rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, mul_one]
    exact (by norm_num : (1 : ℝ) - 5 ≤ 0).trans measureReal_nonneg
  exact (lemma12_fixed_symOuter_upper_exact_card hm hx hy hs hγ hr).trans
    (measureReal_mono fun _ ⟨_, S, _, hle, hub⟩ ↦ ⟨S, hle, hub⟩)

/-! ### 5. Uniform `s`-ROBC and Cone $\ell_1 / \ell_2$ Lower Bound via Sphere Covering -/

private lemma p_one_lt_log_inv_of_lt_criticalOutlierRatio {γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) criticalOutlierRatio) : 1 < Real.log (γ⁻¹) := by
  have hγ_lt : γ < (20 / 3 : ℝ)⁻¹ :=
    (hγ.2.trans criticalOutlierRatio_lt_three_twentieths).trans_eq (by norm_num)
  have hinv_gt : (20 / 3 : ℝ) < γ⁻¹ := (lt_inv_comm₀ (by norm_num) hγ.1).mpr hγ_lt
  have hexp1 : Real.exp 1 < γ⁻¹ := by linarith [Real.exp_one_lt_d9]
  rwa [← Real.log_exp 1, Real.log_lt_log_iff (Real.exp_pos 1) (inv_pos.mpr hγ.1)]

private lemma p_exists_sphere_net (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N_net : Finset (EuclideanSpace ℝ (Fin n)),
      (∀ u₀ ∈ N_net, dotProduct u₀.ofLp u₀.ofLp = 1) ∧
      (∀ u : Fin n → ℝ, dotProduct u u = 1 →
        ∃ u₀ ∈ N_net, dotProduct u₀.ofLp u₀.ofLp = 1 ∧ vecNorm (u - u₀.ofLp) ≤ ε) ∧
      (N_net.card : ℝ) ≤ (3 / ε) ^ n := by
  let η : ℝ≥0 := ⟨ε, hε0.le⟩
  obtain ⟨N_net, hN_sub, hcover_m, hcard⟩ :=
    exists_finset_isCover_sphere_euclideanSpace n (η := η) (NNReal.coe_ne_zero.mp hε0.ne')
  have hunit_mem : ∀ u₀ ∈ N_net, dotProduct u₀.ofLp u₀.ofLp = 1 := fun u₀ hu₀ ↦ by
    have hsq := EuclideanSpace.norm_sq_eq u₀
    rw [(by simpa using hN_sub hu₀ : ‖u₀‖ = 1), one_pow] at hsq
    rw [dotProduct_self_eq_sum_sq]; simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
  refine ⟨N_net, hunit_mem, fun u hu ↦ ?_, ?_⟩
  · let uE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
    have huE_norm : ‖uE‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [EuclideanSpace.norm_sq_eq, one_pow, dotProduct_self_eq_sum_sq] at *
      simpa [uE, Real.norm_eq_abs, sq_abs] using hu
    obtain ⟨u₀, hu₀_mem, hdist⟩ :=
      hcover_m.exists_norm_sub_le (by simp [huE_norm] : uE ∈ sphere 0 1)
    have hvec_eq : vecNorm (u - u₀.ofLp) = ‖uE - u₀‖ :=
      (sq_eq_sq₀ (by rw [vecNorm_def]; exact Real.sqrt_nonneg _) (norm_nonneg _)).mp <| by
        rw [vecNorm_sq, dotProduct_self_eq_sum_sq, EuclideanSpace.norm_sq_eq]
        simp [uE, Real.norm_eq_abs, sq_abs]
    exact ⟨u₀, hu₀_mem, hunit_mem u₀ hu₀_mem, hvec_eq.trans_le hdist⟩
  · refine hcard.trans (pow_le_pow_left₀ (by positivity) ?_ n)
    change 1 + 2 / ε ≤ 3 / ε; have h1 : 1 ≤ 1 / ε := (one_le_div hε0).mpr hε1
    rw [show (3 : ℝ) / ε = 1 / ε + 2 / ε by ring]; linarith

private lemma p_measurable_measureL1On {m n : ℕ} (S : Finset (Fin m))
    (X : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (fun a : Fin m → Fin n → ℝ ↦ measureL1On a S X) := by
  simp only [measureL1On_def, measureOp_apply, dotProduct, Matrix.mulVec]
  exact Finset.measurable_sum S fun i _ ↦ continuous_abs.measurable.comp
    (Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp (measurable_pi_apply i)).mul
        (Finset.measurable_sum Finset.univ fun l _ ↦
          measurable_const.mul ((measurable_pi_apply l).comp (measurable_pi_apply i))))

private lemma p_net_prod_biUnion_tail {m n : ℕ} {N_net : Finset (EuclideanSpace ℝ (Fin n))}
    {ε K c₁ c₂ γ : ℝ} (hε0 : 0 < ε) (hK : 0 ≤ K)
    (hN_card : (N_net.card : ℝ) ≤ (3 / ε) ^ n)
    (hexp : 2 * (n : ℝ) * Real.log (3 / ε) - c₁ * (m : ℝ) * γ ^ 2 ≤ -c₂ * (m : ℝ) * γ ^ 2)
    {BadPair : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Set (Fin m → Fin n → ℝ)}
    (hprob : ∀ p ∈ N_net ×ˢ N_net,
      (stdGaussianMatrixMeasure m n).real (BadPair p) ≤
        K * Real.exp (-c₁ * (m : ℝ) * γ ^ 2)) :
    (stdGaussianMatrixMeasure m n).real (⋃ p ∈ N_net ×ˢ N_net, BadPair p) ≤
      K * Real.exp (-c₂ * (m : ℝ) * γ ^ 2) := by
  have hcard_prod : ((N_net ×ˢ N_net).card : ℝ) ≤ (3 / ε) ^ (2 * n) := by
    rw [Finset.card_product, Nat.cast_mul, ← sq, pow_mul']
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hN_card 2
  have hpow_exp : (3 / ε) ^ (2 * n) = Real.exp (2 * (n : ℝ) * Real.log (3 / ε)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; push_cast; ring_nf
  calc (stdGaussianMatrixMeasure m n).real (⋃ p ∈ N_net ×ˢ N_net, BadPair p)
      ≤ ((N_net ×ˢ N_net).card : ℝ) * (K * Real.exp (-c₁ * (m : ℝ) * γ ^ 2)) :=
        (measureReal_biUnion_finset_le _ _).trans
          ((Finset.sum_le_sum fun p hp ↦ hprob p hp).trans_eq (by simp [nsmul_eq_mul]))
    _ ≤ (3 / ε) ^ (2 * n) * (K * Real.exp (-c₁ * (m : ℝ) * γ ^ 2)) :=
        mul_le_mul_of_nonneg_right hcard_prod (mul_nonneg hK (Real.exp_nonneg _))
    _ = K * Real.exp (2 * (n : ℝ) * Real.log (3 / ε) - c₁ * (m : ℝ) * γ ^ 2) := by
        rw [hpow_exp, ← mul_left_comm, ← Real.exp_add]; ring_nf
    _ ≤ K * Real.exp (-c₂ * (m : ℝ) * γ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hK

/-- Explicit sample-complexity constant for uniform `s`-ROBC across `bilinearCone n`. -/
def thm4SampleConst : ℝ :=
  max (4 * upperNuclearRIPConstC / robcSlopeConst ^ 2) (68 / lemma3RateConst)

theorem thm4SampleConst_def :
    thm4SampleConst =
      max (4 * upperNuclearRIPConstC / robcSlopeConst ^ 2) (68 / lemma3RateConst) := by rfl

@[simp] theorem thm4SampleConst_pos : 0 < thm4SampleConst := by
  rw [thm4SampleConst_def]; exact lt_max_of_lt_left
    (div_pos (mul_pos (by norm_num) upperNuclearRIPConstC_pos) (sq_pos_of_pos robcSlopeConst_pos))

/-- Explicit exponential tail-rate constant for uniform `s`-ROBC across `bilinearCone n`. -/
def thm4RateConst : ℝ :=
  min (upperNuclearRIPConstc * robcSlopeConst ^ 2 / 4) (lemma3RateConst / 2)

theorem thm4RateConst_def :
    thm4RateConst =
      min (upperNuclearRIPConstc * robcSlopeConst ^ 2 / 4) (lemma3RateConst / 2) := by rfl

@[simp] theorem thm4RateConst_pos : 0 < thm4RateConst := by
  rw [thm4RateConst_def]; exact lt_min
    (div_pos (mul_pos upperNuclearRIPConstc_pos (sq_pos_of_pos robcSlopeConst_pos)) (by norm_num))
    (div_pos lemma3RateConst_pos zero_lt_two)

/-- **Uniform `s`-ROBC concentration on the symmetric bilinear cone**: for any
`γ ∈ (0, criticalOutlierRatio)` and `s : ℝ`, whenever `thm4SampleConst * (log (γ⁻¹) / γ²) * n ≤ m`,
an i.i.d. standard Gaussian sensing ensemble satisfies
`HasROBC a s (minBalanceFun (s + γ) - robcSlopeConst * γ / 2)` on `bilinearCone n` with probability
at least `1 - 7 * exp (-thm4RateConst * m * γ²)`. -/
theorem theorem4_robc {m n : ℕ} {s γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) criticalOutlierRatio)
    (hm : thm4SampleConst * (Real.log (γ⁻¹) / γ ^ 2) * (n : ℝ) ≤ (m : ℝ)) :
    1 - 7 * Real.exp (-thm4RateConst * (m : ℝ) * γ ^ 2) ≤
      (stdGaussianMatrixMeasure m n).real
        {a | HasROBC a s (minBalanceFun (s + γ) - robcSlopeConst * γ / 2)} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [show {a : Fin m → Fin 0 → ℝ |
        HasROBC a s (minBalanceFun (s + γ) - robcSlopeConst * γ / 2)} = univ by
      ext a; simp only [mem_ofPred_eq, mem_univ, iff_true, hasROBC_iff, hasROBCOn_iff]
      intro X _ S _; rw [(Subsingleton.elim X 0 : X = 0)]; simp, probReal_univ]
    linarith [Real.exp_pos (-thm4RateConst * (m : ℝ) * γ ^ 2)]
  have hlog_gt1 : 1 < Real.log (γ⁻¹) := p_one_lt_log_inv_of_lt_criticalOutlierRatio hγ
  have hm_pos_real : (0 : ℝ) < m := (mul_pos (mul_pos thm4SampleConst_pos
    (div_pos (zero_lt_one.trans hlog_gt1) (sq_pos_of_pos hγ.1)))
    (Nat.cast_pos.mpr hn_pos)).trans_le hm
  have hm1 : 1 ≤ m := by
    by_contra h0; have hm_zero : m = 0 := by omega
    subst hm_zero; simp at hm_pos_real
  rcases lt_or_ge s 0 with hs_neg | hs0
  · rw [show {a : Fin m → Fin n → ℝ |
        HasROBC a s (minBalanceFun (s + γ) - robcSlopeConst * γ / 2)} = univ by
      ext a; simp only [mem_ofPred_eq, mem_univ, iff_true, hasROBC_iff, hasROBCOn_iff]
      intro _ _ S hS; exfalso
      nlinarith [(Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card), hm_pos_real], probReal_univ]
    linarith [Real.exp_pos (-thm4RateConst * (m : ℝ) * γ ^ 2)]
  set δ : ℝ := robcSlopeConst * γ / 2
  set ε : ℝ := robcSlopeConst * γ / 96
  have hγ_lt1 : γ < 1 := hγ.2.trans criticalOutlierRatio_lt_one
  have hslope_pos := robcSlopeConst_pos
  have hslope_bounds := robcSlopeConst_bounds
  have hδ_pos : 0 < δ := div_pos (mul_pos hslope_pos hγ.1) zero_lt_two
  have hδ_le1 : δ ≤ 1 := by dsimp [δ]; nlinarith [hslope_bounds.2, hγ.1]
  have hε_pos : 0 < ε := div_pos (mul_pos hslope_pos hγ.1) (by norm_num)
  have hε_le1 : ε ≤ 1 := by dsimp [ε]; nlinarith [hslope_bounds.2, hγ.1]
  have hm_rip : upperNuclearRIPConstC * (n : ℝ) / δ ^ 2 ≤ (m : ℝ) := by
    have hC : 4 * upperNuclearRIPConstC / robcSlopeConst ^ 2 ≤ thm4SampleConst := by
      rw [thm4SampleConst_def]; exact le_max_left _ _
    rw [show upperNuclearRIPConstC * (n : ℝ) / δ ^ 2 =
        (4 * upperNuclearRIPConstC / robcSlopeConst ^ 2) * (1 / γ ^ 2) * (n : ℝ) by
      dsimp [δ]; field_simp [hslope_pos.ne', hγ.1.ne']; ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hC
      (div_le_div_of_nonneg_right hlog_gt1.le (sq_nonneg γ)) (by positivity)
      thm4SampleConst_pos.le) (Nat.cast_nonneg n)).trans hm
  have hE₁ : 1 - 2 * Real.exp (-thm4RateConst * (m : ℝ) * γ ^ 2) ≤
      (stdGaussianMatrixMeasure m n).real {a | HasUpperNuclearRIP a (1 + δ)} := by
    have hrip := lemma11_upperNuclearRIP hm1 ⟨hδ_pos, hδ_le1⟩ hm_rip
    have hc : thm4RateConst ≤ upperNuclearRIPConstc * robcSlopeConst ^ 2 / 4 := by
      rw [thm4RateConst_def]; exact min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_right hc (mul_nonneg hm_pos_real.le (sq_nonneg γ))
    have hexp_le : Real.exp (-upperNuclearRIPConstc * (m : ℝ) * δ ^ 2) ≤
        Real.exp (-thm4RateConst * (m : ℝ) * γ ^ 2) := Real.exp_le_exp.mpr <| by
      rw [show -upperNuclearRIPConstc * (m : ℝ) * δ ^ 2 =
        -(upperNuclearRIPConstc * robcSlopeConst ^ 2 / 4) * ((m : ℝ) * γ ^ 2) by dsimp [δ]; ring]
      linarith
    linarith
  obtain ⟨N_net, hN_unit, hN_cover, hN_card⟩ := p_exists_sphere_net n hε_pos hε_le1
  set c_net : ℝ := minBalanceFun (s + γ) - robcSlopeConst * γ / 4
  let BadPair (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
      Set (Fin m → Fin n → ℝ) :=
    {a | ∃ S : Finset (Fin m), (S.card : ℝ) ≤ s * (m : ℝ) ∧
      (1 / (m : ℝ)) * (measureL1On a Sᶜ (symOuter p.1.ofLp p.2.ofLp) -
        measureL1On a S (symOuter p.1.ofLp p.2.ofLp)) <
        c_net * frobeniusNorm (symOuter p.1.ofLp p.2.ofLp)}
  have hBadPair_meas : ∀ p, MeasurableSet (BadPair p) := fun p ↦ by
    rw [show BadPair p = ⋃ S : Finset (Fin m), {a | (S.card : ℝ) ≤ s * (m : ℝ) ∧
        (1 / (m : ℝ)) * (measureL1On a Sᶜ (symOuter p.1.ofLp p.2.ofLp) -
          measureL1On a S (symOuter p.1.ofLp p.2.ofLp)) <
          c_net * frobeniusNorm (symOuter p.1.ofLp p.2.ofLp)} by ext a; simp [BadPair]]
    refine MeasurableSet.iUnion fun S ↦ ?_
    by_cases hS : (S.card : ℝ) ≤ s * (m : ℝ)
    · simp only [hS, true_and]
      exact measurableSet_lt (measurable_const.mul
        ((p_measurable_measureL1On Sᶜ _).sub (p_measurable_measureL1On S _))) measurable_const
    · simp [hS]
  have hBadPair_prob : ∀ p ∈ N_net ×ˢ N_net,
      (stdGaussianMatrixMeasure m n).real (BadPair p) ≤
        5 * Real.exp (-lemma3RateConst * (m : ℝ) * γ ^ 2) := fun p hp ↦ by
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hgood := lemma3_fixed_symOuter_robc_diff_of_unit (m := m)
      (hN_unit p.1 hp1) (hN_unit p.2 hp2) s hγ
    have hcompl : (BadPair p)ᶜ = {a | ∀ S : Finset (Fin m), (S.card : ℝ) ≤ s * (m : ℝ) →
        c_net * frobeniusNorm (symOuter p.1.ofLp p.2.ofLp) ≤
          (1 / (m : ℝ)) * (measureL1On a Sᶜ (symOuter p.1.ofLp p.2.ofLp) -
            measureL1On a S (symOuter p.1.ofLp p.2.ofLp))} := by ext a; simp [BadPair]
    rw [← hcompl, measureReal_compl (hBadPair_meas p), probReal_univ] at hgood; linarith
  have hlog_3_div_ε : Real.log (3 / ε) ≤ 17 * Real.log (γ⁻¹) := by
    have hrew : 3 / ε = (288 / robcSlopeConst) * γ⁻¹ := by
      dsimp [ε]; field_simp [hslope_pos.ne', hγ.1.ne']; ring
    have h1 : 288 / robcSlopeConst ≤ 57600 := by
      rw [div_le_iff₀ hslope_pos]; linarith [hslope_bounds.1]
    have h3 : (2 : ℝ) ^ 16 ≤ Real.exp 16 := by
      rw [show Real.exp 16 = (Real.exp 1) ^ 16 by rw [← Real.exp_nat_mul]; norm_num]
      exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) 16
    have h288 := h1.trans ((by norm_num : (57600 : ℝ) ≤ 2 ^ 16).trans h3)
    rw [hrew, Real.log_mul (div_pos (by norm_num) hslope_pos).ne' (inv_pos.mpr hγ.1).ne']
    have hlog288 : Real.log (288 / robcSlopeConst) ≤ 16 := by
      rw [← Real.log_exp 16]; exact Real.log_le_log (div_pos (by norm_num) hslope_pos) h288
    linarith
  have hexp_net : 2 * (n : ℝ) * Real.log (3 / ε) - lemma3RateConst * (m : ℝ) * γ ^ 2 ≤
      -thm4RateConst * (m : ℝ) * γ ^ 2 := by
    have hc3_pos := lemma3RateConst_pos
    have hC2 : 68 / lemma3RateConst ≤ thm4SampleConst := by
      rw [thm4SampleConst_def]; exact le_max_right _ _
    have hm2 : (68 / lemma3RateConst) * (Real.log (γ⁻¹) / γ ^ 2) * (n : ℝ) ≤ (m : ℝ) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2
        (div_nonneg (by linarith) (sq_nonneg γ))) (Nat.cast_nonneg n)).trans hm
    have hmul_γ2 := mul_le_mul_of_nonneg_right hm2 (mul_nonneg hc3_pos.le (sq_nonneg γ))
    rw [show (68 / lemma3RateConst) * (Real.log (γ⁻¹) / γ ^ 2) * (n : ℝ) *
        (lemma3RateConst * γ ^ 2) = 68 * (n : ℝ) * Real.log (γ⁻¹) by
      field_simp [hc3_pos.ne', hγ.1.ne']] at hmul_γ2
    have hnet_le : 2 * (n : ℝ) * Real.log (3 / ε) ≤ 34 * (n : ℝ) * Real.log (γ⁻¹) := by
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hc2 : thm4RateConst ≤ lemma3RateConst / 2 := by
      rw [thm4RateConst_def]; exact min_le_right _ _
    have hmul_c2 := mul_le_mul_of_nonneg_right hc2 (mul_nonneg hm_pos_real.le (sq_nonneg γ))
    linarith
  let Bad₂ : Set (Fin m → Fin n → ℝ) := ⋃ p ∈ N_net ×ˢ N_net, BadPair p
  have hBad₂_meas : MeasurableSet Bad₂ :=
    (N_net ×ˢ N_net).measurableSet_biUnion fun p _ ↦ hBadPair_meas p
  have hBad₂_prob := p_net_prod_biUnion_tail hε_pos (by norm_num) hN_card hexp_net hBadPair_prob
  refine (by ring_nf : 1 - 7 * Real.exp (-thm4RateConst * (m : ℝ) * γ ^ 2) =
      1 - (2 * Real.exp (-thm4RateConst * (m : ℝ) * γ ^ 2) +
        5 * Real.exp (-thm4RateConst * (m : ℝ) * γ ^ 2))).trans_le
    (p_measureReal_inter_compl_ge_of_subset hE₁ hBad₂_meas hBad₂_prob ?_)
  rintro a ⟨hrip, ha_net⟩
  have hnet_all : ∀ x₀ ∈ N_net, ∀ y₀ ∈ N_net,
      dotProduct x₀.ofLp x₀.ofLp = 1 → dotProduct y₀.ofLp y₀.ofLp = 1 →
        ∀ S : Finset (Fin m), (S.card : ℝ) ≤ s * (m : ℝ) →
          c_net * frobeniusNorm (symOuter x₀.ofLp y₀.ofLp) ≤
            (1 / (m : ℝ)) * (measureL1On a Sᶜ (symOuter x₀.ofLp y₀.ofLp) -
              measureL1On a S (symOuter x₀.ofLp y₀.ofLp)) := by
    intro x₀ hx₀ y₀ hy₀ _ _ S hS; by_contra hlt; push Not at hlt
    exact ha_net (mem_biUnion (x := (x₀, y₀)) (Finset.mem_product.mpr ⟨hx₀, hy₀⟩) ⟨S, hS, hlt⟩)
  refine (hasROBC_of_euclidean_sphere_cover_and_upperNuclearRIP
    hN_cover hδ_pos.le hrip hnet_all).mono_const ?_
  have h12 : 12 * (1 + δ) * ε ≤ robcSlopeConst * γ / 4 := by
    have hmul := mul_le_mul_of_nonneg_right (show 12 * (1 + δ) ≤ 24 by linarith) hε_pos.le
    dsimp [ε] at hmul ⊢; linarith
  dsimp only [c_net]; linarith [show δ = robcSlopeConst * γ / 2 from rfl]

/-- Explicit sample-complexity constant for the outlier-free cone `\ell_1 / \ell_2` lower bound. -/
def cor1SampleConst : ℝ := max (4 * upperNuclearRIPConstC) 3538944

theorem cor1SampleConst_def :
    cor1SampleConst = max (4 * upperNuclearRIPConstC) 3538944 := by rfl

@[simp] theorem cor1SampleConst_pos : 0 < cor1SampleConst := by
  rw [cor1SampleConst_def]; exact lt_max_of_lt_right (by norm_num)

/-- Explicit exponential tail-rate constant for the outlier-free cone `\ell_1 / \ell_2` lower
bound. -/
def cor1RateConst : ℝ := min (upperNuclearRIPConstc / 4) (1 / 196608)

theorem cor1RateConst_def :
    cor1RateConst = min (upperNuclearRIPConstc / 4) (1 / 196608) := by rfl

@[simp] theorem cor1RateConst_pos : 0 < cor1RateConst := by
  rw [cor1RateConst_def]
  exact lt_min (div_pos upperNuclearRIPConstc_pos (by norm_num)) (by norm_num)

private lemma p_two_sqrt_two_div_pi_bounds :
    1 / 2 < 2 * Real.sqrt 2 / Real.pi ∧ 2 * Real.sqrt 2 / Real.pi < 1 := by
  have hsq_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq_lt : Real.sqrt 2 < 3 / 2 :=
    (Real.sqrt_lt_sqrt zero_le_two (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2))
  exact ⟨by rw [div_lt_div_iff₀ zero_lt_two Real.pi_pos]; linarith [Real.pi_lt_four],
    by rw [div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]⟩

/-- **Outlier-free cone `\ell_1 / \ell_2` lower bound**: for any `γ ∈ (0, criticalOutlierRatio)`,
whenever `cor1SampleConst * (log (γ⁻¹) / γ²) * n ≤ m`, an i.i.d. standard Gaussian sensing ensemble
satisfies `(2 * √2 / π) * (1 - γ) * frobeniusNorm X ≤ (1 / m) * measureL1 a X` simultaneously for
all `X ∈ bilinearCone n` with probability at least `1 - 4 * exp (-cor1RateConst * m * γ²)`. -/
theorem corollary1_cone_l1_lower_bound {m n : ℕ} {γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) criticalOutlierRatio)
    (hm : cor1SampleConst * (Real.log (γ⁻¹) / γ ^ 2) * (n : ℝ) ≤ (m : ℝ)) :
    1 - 4 * Real.exp (-cor1RateConst * (m : ℝ) * γ ^ 2) ≤
      (stdGaussianMatrixMeasure m n).real
        {a | ∀ X ∈ bilinearCone n,
          (2 * Real.sqrt 2 / Real.pi) * (1 - γ) * frobeniusNorm X ≤
            (1 / (m : ℝ)) * measureL1 a X} := by
  simp_rw [← hasROBC_zero_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [show {a : Fin m → Fin 0 → ℝ |
        HasROBC a 0 ((2 * Real.sqrt 2 / Real.pi) * (1 - γ))} = univ by
      ext a; simp only [mem_ofPred_eq, mem_univ, iff_true, hasROBC_zero_iff]
      intro X _; rw [(Subsingleton.elim X 0 : X = 0)]; simp, probReal_univ]
    linarith [Real.exp_pos (-cor1RateConst * (m : ℝ) * γ ^ 2)]
  have hlog_gt1 : 1 < Real.log (γ⁻¹) := p_one_lt_log_inv_of_lt_criticalOutlierRatio hγ
  have hγ_lt1 : γ < 1 := hγ.2.trans criticalOutlierRatio_lt_one
  have hm_pos_real : (0 : ℝ) < m := (mul_pos (mul_pos cor1SampleConst_pos
    (div_pos (zero_lt_one.trans hlog_gt1) (sq_pos_of_pos hγ.1)))
    (Nat.cast_pos.mpr hn_pos)).trans_le hm
  have hm1 : 1 ≤ m := by
    by_contra h0; have hm_zero : m = 0 := by omega
    subst hm_zero; simp at hm_pos_real
  set c₀ : ℝ := 2 * Real.sqrt 2 / Real.pi
  obtain ⟨hc₀_gt, hc₀_lt⟩ := p_two_sqrt_two_div_pi_bounds
  have hc₀_pos : 0 < c₀ := by linarith
  set δ : ℝ := 1 / 2
  set ε : ℝ := c₀ * γ / 36
  have hε_pos : 0 < ε := div_pos (mul_pos hc₀_pos hγ.1) (by norm_num)
  have hε_le1 : ε ≤ 1 := by dsimp [ε]; nlinarith [hγ.1]
  have hm_rip : upperNuclearRIPConstC * (n : ℝ) / δ ^ 2 ≤ (m : ℝ) := by
    have hC : 4 * upperNuclearRIPConstC ≤ cor1SampleConst := by
      rw [cor1SampleConst_def]; exact le_max_left _ _
    have h1_le_rat : 1 ≤ Real.log (γ⁻¹) / γ ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hγ.1)]; nlinarith [hγ.1, hγ_lt1]
    rw [show upperNuclearRIPConstC * (n : ℝ) / δ ^ 2 =
        (4 * upperNuclearRIPConstC) * 1 * (n : ℝ) by dsimp [δ]; ring]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul hC h1_le_rat zero_le_one cor1SampleConst_pos.le) (Nat.cast_nonneg n)).trans hm
  have hE₁ : 1 - 2 * Real.exp (-cor1RateConst * (m : ℝ) * γ ^ 2) ≤
      (stdGaussianMatrixMeasure m n).real {a | HasUpperNuclearRIP a (1 + δ)} := by
    have hrip := lemma11_upperNuclearRIP hm1 ⟨by dsimp [δ]; norm_num, by dsimp [δ]; norm_num⟩ hm_rip
    have hc : cor1RateConst ≤ upperNuclearRIPConstc / 4 := by
      rw [cor1RateConst_def]; exact min_le_left _ _
    have h1 : cor1RateConst * (m : ℝ) * γ ^ 2 ≤ cor1RateConst * (m : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (by nlinarith [hγ.1])
        (mul_nonneg cor1RateConst_pos.le hm_pos_real.le)
    have h2 := mul_le_mul_of_nonneg_right hc hm_pos_real.le
    have hexp_le : Real.exp (-upperNuclearRIPConstc * (m : ℝ) * δ ^ 2) ≤
        Real.exp (-cor1RateConst * (m : ℝ) * γ ^ 2) := Real.exp_le_exp.mpr <| by
      rw [show -upperNuclearRIPConstc * (m : ℝ) * δ ^ 2 =
        -(upperNuclearRIPConstc / 4) * (m : ℝ) by dsimp [δ]; ring]; linarith
    linarith
  obtain ⟨N_net, hN_unit, hN_cover, hN_card⟩ := p_exists_sphere_net n hε_pos hε_le1
  set c_net : ℝ := c₀ * (1 - γ / 2)
  let BadPair (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
      Set (Fin m → Fin n → ℝ) :=
    {a | (1 / (m : ℝ)) * measureL1 a (symOuter p.1.ofLp p.2.ofLp) <
      c_net * frobeniusNorm (symOuter p.1.ofLp p.2.ofLp)}
  have hBadPair_meas : ∀ p, MeasurableSet (BadPair p) := fun p ↦ by
    rw [show BadPair p = {a | (1 / (m : ℝ)) *
        measureL1On a Finset.univ (symOuter p.1.ofLp p.2.ofLp) <
        c_net * frobeniusNorm (symOuter p.1.ofLp p.2.ofLp)} by
      ext a; simp [BadPair, measureL1_def, measureL1On_def]]
    exact measurableSet_lt (measurable_const.mul (p_measurable_measureL1On Finset.univ _))
      measurable_const
  have hBadPair_prob : ∀ p ∈ N_net ×ˢ N_net,
      (stdGaussianMatrixMeasure m n).real (BadPair p) ≤
        2 * Real.exp (-(1 / 98304 : ℝ) * (m : ℝ) * γ ^ 2) := fun p hp ↦ by
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hu := hN_unit p.1 hp1; have hv := hN_unit p.2 hp2
    set ρ : ℝ := dotProduct p.1.ofLp p.2.ofLp
    have hρ : ρ ∈ Icc (-1 : ℝ) 1 := dotProduct_mem_Icc_of_unit hu hv
    have hf : 0 < frobeniusNorm (symOuter p.1.ofLp p.2.ofLp) :=
      frobeniusNorm_symOuter_pos_of_unit hu hv
    set ε₁ : ℝ := c₀ * (γ / 2)
    have hε₁_pos : 0 < ε₁ := mul_pos hc₀_pos (half_pos hγ.1)
    have hε₁_le_K : ε₁ ≤ 8 * Real.sqrt 2 := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := by rw [one_le_sqrt]; norm_num
      dsimp [ε₁]; nlinarith [hγ.1]
    have hμ_ge : c₀ ≤ p_truncMean ρ univ := by
      have hμ_eq : p_truncMean ρ univ = scaledBalanceFun ρ 0 := by
        simp only [p_truncMean, p_truncTerm, indicator_univ, id_eq]
        rw [integral_const_mul, integral_absCorrProdRV_eq_setIntegral hρ,
          scaledBalanceFun_def, balanceFun_zero]
      rw [hμ_eq, show c₀ = minBalanceFun 0 from minBalanceFun_zero.symm]
      exact minBalanceFun_le_scaledBalanceFun hρ 0
    have hsub : BadPair p ⊆ p_truncBad m p.1.ofLp p.2.ofLp univ ε₁ := by
      intro a ha; rw [p_truncBad, mem_ofPred_eq] at *
      change _ ≤ |1 / ↑m * _ - p_truncMean ρ univ|
      have hdiv_lt : (1 / (m : ℝ)) * (measureL1 a (symOuter p.1.ofLp p.2.ofLp) /
          frobeniusNorm (symOuter p.1.ofLp p.2.ofLp)) < c_net := by
        have := (div_lt_iff₀ hf).mpr ha
        linarith [show ((1 / (m : ℝ)) * measureL1 a (symOuter p.1.ofLp p.2.ofLp)) /
            frobeniusNorm (symOuter p.1.ofLp p.2.ofLp) =
          (1 / (m : ℝ)) * (measureL1 a (symOuter p.1.ofLp p.2.ofLp) /
            frobeniusNorm (symOuter p.1.ofLp p.2.ofLp)) by ring]
      rw [div_frobeniusNorm_measureL1_symOuter_of_unit a hu hv] at hdiv_lt
      have hsum_eq : (1 / (m : ℝ)) * (Real.sqrt (2 / (1 + ρ ^ 2)) *
          ∑ i : Fin m, |dotProduct (a i) p.1.ofLp * dotProduct (a i) p.2.ofLp|) =
          (1 / (m : ℝ)) * ∑ i : Fin m,
            p_truncTerm ρ univ (dotProduct (a i) p.1.ofLp, dotProduct (a i) p.2.ofLp) := by
        congr 1; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [p_truncTerm, absCorrProdRV_apply, ρ]
      rw [hsum_eq] at hdiv_lt; have hcn : c_net = c₀ - ε₁ := by dsimp [c_net, ε₁]; ring
      exact (by linarith : ε₁ ≤ -((1 / (m : ℝ)) * (∑ i : Fin m, p_truncTerm ρ univ
        (dotProduct (a i) p.1.ofLp, dotProduct (a i) p.2.ofLp)) - p_truncMean ρ univ)).trans
        (neg_le_abs _)
    refine (measureReal_mono hsub).trans ((p_measureReal_truncBad_le (m := m) hm1 hu hv
      MeasurableSet.univ hε₁_pos.le).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        zero_le_two))
    rw [p_min_bernstein_eq_of_le hε₁_pos.le hε₁_le_K, bernsteinSubexpConst_def]
    have hc₀_sq : (1 / 4 : ℝ) ≤ c₀ ^ 2 := by nlinarith
    have hε₁_sq : (1 / 2048 : ℝ) * γ ^ 2 ≤ ε₁ ^ 2 / 128 := by dsimp [ε₁]; nlinarith [sq_nonneg γ]
    nlinarith [hm_pos_real.le]
  have hlog_3_div_ε : Real.log (3 / ε) ≤ 9 * Real.log (γ⁻¹) := by
    have hrew : 3 / ε = (108 / c₀) * γ⁻¹ := by
      dsimp [ε]; field_simp [hc₀_pos.ne', hγ.1.ne']; ring
    have h1 : 108 / c₀ ≤ 216 := by rw [div_le_iff₀ hc₀_pos]; linarith
    have h3 : (2 : ℝ) ^ 8 ≤ Real.exp 8 := by
      rw [show Real.exp 8 = (Real.exp 1) ^ 8 by rw [← Real.exp_nat_mul]; norm_num]
      exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) 8
    have h108 := h1.trans ((by norm_num : (216 : ℝ) ≤ 2 ^ 8).trans h3)
    rw [hrew, Real.log_mul (div_pos (by norm_num) hc₀_pos).ne' (inv_pos.mpr hγ.1).ne']
    have hlog108 : Real.log (108 / c₀) ≤ 8 := by
      rw [← Real.log_exp 8]; exact Real.log_le_log (div_pos (by norm_num) hc₀_pos) h108
    linarith
  have hexp_net : 2 * (n : ℝ) * Real.log (3 / ε) - (1 / 98304 : ℝ) * (m : ℝ) * γ ^ 2 ≤
      -cor1RateConst * (m : ℝ) * γ ^ 2 := by
    have hC2 : (3538944 : ℝ) ≤ cor1SampleConst := by
      rw [cor1SampleConst_def]; exact le_max_right _ _
    have hm2 : 3538944 * (Real.log (γ⁻¹) / γ ^ 2) * (n : ℝ) ≤ (m : ℝ) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2
        (div_nonneg (by linarith) (sq_nonneg γ))) (Nat.cast_nonneg n)).trans hm
    have hmul_γ2 := mul_le_mul_of_nonneg_right hm2 (sq_nonneg γ)
    rw [show 3538944 * (Real.log (γ⁻¹) / γ ^ 2) * (n : ℝ) * γ ^ 2 =
        3538944 * (n : ℝ) * Real.log (γ⁻¹) by field_simp [hγ.1.ne']] at hmul_γ2
    have hnet_le : 2 * (n : ℝ) * Real.log (3 / ε) ≤ 18 * (n : ℝ) * Real.log (γ⁻¹) := by
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hc2 : cor1RateConst ≤ 1 / 196608 := by rw [cor1RateConst_def]; exact min_le_right _ _
    have hmul_c2 := mul_le_mul_of_nonneg_right hc2 (mul_nonneg hm_pos_real.le (sq_nonneg γ))
    linarith
  let Bad₂ : Set (Fin m → Fin n → ℝ) := ⋃ p ∈ N_net ×ˢ N_net, BadPair p
  have hBad₂_meas : MeasurableSet Bad₂ :=
    (N_net ×ˢ N_net).measurableSet_biUnion fun p _ ↦ hBadPair_meas p
  have hBad₂_prob := p_net_prod_biUnion_tail hε_pos zero_le_two hN_card hexp_net hBadPair_prob
  refine (by ring_nf : 1 - 4 * Real.exp (-cor1RateConst * (m : ℝ) * γ ^ 2) =
      1 - (2 * Real.exp (-cor1RateConst * (m : ℝ) * γ ^ 2) +
        2 * Real.exp (-cor1RateConst * (m : ℝ) * γ ^ 2))).trans_le
    (p_measureReal_inter_compl_ge_of_subset hE₁ hBad₂_meas hBad₂_prob ?_)
  rintro a ⟨hrip, ha_net⟩
  have hnet_all : ∀ x₀ ∈ N_net, ∀ y₀ ∈ N_net,
      dotProduct x₀.ofLp x₀.ofLp = 1 → dotProduct y₀.ofLp y₀.ofLp = 1 →
        ∀ S : Finset (Fin m), (S.card : ℝ) ≤ 0 * (m : ℝ) →
          c_net * frobeniusNorm (symOuter x₀.ofLp y₀.ofLp) ≤
            (1 / (m : ℝ)) * (measureL1On a Sᶜ (symOuter x₀.ofLp y₀.ofLp) -
              measureL1On a S (symOuter x₀.ofLp y₀.ofLp)) := by
    intro x₀ hx₀ y₀ hy₀ _ _ S hS; rw [zero_mul] at hS
    have hcard0 : S.card = 0 := by exact_mod_cast le_antisymm hS (Nat.cast_nonneg S.card)
    rw [Finset.card_eq_zero.mp hcard0]
    have hcompl : measureL1On a (∅ : Finset (Fin m))ᶜ (symOuter x₀.ofLp y₀.ofLp) =
        measureL1 a (symOuter x₀.ofLp y₀.ofLp) := by simp [measureL1On_def, measureL1_def]
    have hemp : measureL1On a (∅ : Finset (Fin m)) (symOuter x₀.ofLp y₀.ofLp) = 0 := by
      simp [measureL1On_def]
    rw [hcompl, hemp, sub_zero]; by_contra hlt; push Not at hlt
    exact ha_net (mem_biUnion (x := (x₀, y₀)) (Finset.mem_product.mpr ⟨hx₀, hy₀⟩) hlt)
  refine (hasROBC_of_euclidean_sphere_cover_and_upperNuclearRIP
    hN_cover (by dsimp [δ]; norm_num) hrip hnet_all).mono_const ?_
  dsimp [c_net, δ, ε]; linarith

/-- **Upper nuclear-norm RIP implies upper `\ell_1/\ell_2`-RIP on low-rank symmetric matrices**:
combining a lower `\ell_1/\ell_2` bound on rank-`≤ k` symmetric matrices with
`HasUpperNuclearRIP a C₀` yields `HasL1L2RIP a k c₁ (C₀ * √k)`. -/
theorem hasL1L2RIP_of_lower_and_hasUpperNuclearRIP {m n k : ℕ} {a : Fin m → Fin n → ℝ}
    {c₁ C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hlower : ∀ X : Matrix (Fin n) (Fin n) ℝ, X.IsSymm → X.rank ≤ k →
      c₁ * frobeniusNorm X ≤ (1 / (m : ℝ)) * measureL1 a X)
    (hupper : HasUpperNuclearRIP a C₀) :
    HasL1L2RIP a k c₁ (C₀ * Real.sqrt k) := by
  rw [hasL1L2RIP_iff]; rw [hasUpperNuclearRIP_iff] at hupper
  intro X hX hrank
  refine ⟨hlower X hX hrank, ?_⟩
  calc (1 / (m : ℝ)) * measureL1 a X
      ≤ C₀ * Matrix.traceNorm X := hupper X hX
    _ ≤ C₀ * (Real.sqrt k * frobeniusNorm X) :=
        mul_le_mul_of_nonneg_left (traceNorm_le_sqrt_rank_mul_frobeniusNorm hX hrank) hC₀
    _ = C₀ * Real.sqrt k * frobeniusNorm X := by ring

end Papers.arxiv_2311_13219
end
