module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadiusz Bochniak, Andrzej Sitarz,
   "Spectral interactions between strings in the Higgs background", arXiv:2304.14758v1,
   https://arxiv.org/abs/2304.14758, DOI: https://doi.org/10.1140/epjs/s11734-023-00832-6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14758.Integrals
public import Papers.arxiv_2304_14758.Invariants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Metric Formulation, Diagonal Zweibeins, and End-to-End Spectral Action

Completes `arXiv:2304.14758v1` under standard Lean axioms: wires symbol-calculus integrals
to matrix square-root invariants, evaluates diagonal constant zweibeins, reformulates invariants
via worldsheet metrics `g` and `h`, and proves zweibein gauge dependence beyond metric data.

## Main declarations

* `potentialIntegralVec_eq_v1InvariantFactor`, `potentialV1Vec_eq_v1InvariantFactor`,
  `potentialIntegralFrame_eq_v1InvariantFactor_transpose`,
  `integral_trace_symbolB2_eq_interactionPotential_transpose`,
  `integral_trace_symbolB2_eq_zero_of_det_neg`: end-to-end `V₁` and `𝔟₂` wiring.
* `diagonal_zweibein_ratio`, `trace_diagonal_zweibein_ratio`,
  `trace_transpose_mul_self_diagonal_zweibein_ratio`, `det_diagonal_zweibein_ratio`,
  `interactionPotential_diagonal_of_det_pos`, `interactionPotential_diagonal_of_pos_dets`,
  `exists_neg_det_diagonal_zweibeins_sign_discrepancy`: diagonal zweibein invariants and sign
  witness.
* `zweibeinInvMetric`, `zweibeinMetric`, `zweibeinInvMetric_entries`, `zweibeinMetric_entries`,
  `zweibein_ratio_entries_of_metric`, `abs_det_zweibein_ratio_eq_metric`, `metricProdSqrt`,
  `metricProdSqrt_mul_self`, `det_metricProdSqrt`, `det_zweibein_ratio_eq_det_sqrt_metric_of_pos`,
  `exists_opposite_orientation_det_ratio_ne_sqrt_metric`, `trace_covector_ratio_sq_eq_metric`,
  `interactionPotential_transpose_eq_metric_of_det_pos`,
  `exists_isometric_zweibeins_interactionPotential_ne`: worldsheet metric formulas, principal
  matrix square root of `g * h⁻¹`, and gauge-inequivalent isometric zweibeins.
* `metricDiagPotentialFactor`, `zweibeinInvMetric_diagonal`, `zweibeinMetric_diagonal`,
  `sqrt_zweibeinInvMetric_mul_zweibeinMetric_diagonal`,
  `interactionPotential_diagonal_metric_g_of_det_pos`,
  `interactionPotential_diagonal_metric_h_of_det_pos`,
  `exists_pos_det_diagonal_zweibeins_metric_sqrt_sign`: diagonal metric square-root formulas.

## Source correspondence

* Section 2 (`sn-article.tex:117–366`): end-to-end wiring from the `𝔟₂` trace integral to `V_int`.
* Section 2.1 (`sn-article.tex:371–385`): diagonal `K = diag(a₁, b₁)`, `L = diag(a₂, b₂)`.
* Section 3 (`sn-article.tex:386–441`): `g = (K Kᵀ)⁻¹`, `h = (L Lᵀ)⁻¹`, `X = L K⁻¹`,
  `det X = √(det(g h⁻¹)) = det(√(g h⁻¹))`.
* Section 3.1 (`sn-article.tex:442–453`): diagonal zweibeins via `√(g⁻¹ h)` and `√(h⁻¹ g)`.
-/

public section

namespace Papers.arxiv_2304_14758

open Matrix Complex MeasureTheory Filter
open scoped MatrixOrder

/-! ### End-to-end spectral action wiring (`V₁` and integrated `𝔟₂` trace) -/

/-- Nonsingularity of `K` and `L` from `0 < (L * K⁻¹).det`. -/
theorem det_ne_zero_of_mul_inv_det_pos {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hpos : 0 < (L * K⁻¹).det) : K.det ≠ 0 ∧ L.det ≠ 0 :=
  mul_ne_zero_iff.mp ((mul_inv_det_pos_iff K L).mp hpos).ne'

private lemma det_ne_zero_of_mul_inv_det_neg {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hneg : (L * K⁻¹).det < 0) : K.det ≠ 0 ∧ L.det ≠ 0 :=
  mul_ne_zero_iff.mp ((mul_inv_det_neg_iff K L).mp hneg).ne

private lemma inv_diagonal_fin_two {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (diagonal ![a, b])⁻¹ = diagonal ![a⁻¹, b⁻¹] := Matrix.inv_eq_right_inv (by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb])

private lemma inv_fin_two {a d c b : ℝ} (h : a * b - c * d ≠ 0) :
    (Matrix.of ![![a, d], ![c, b]])⁻¹ =
      (a * b - c * d)⁻¹ • Matrix.of ![![b, -d], ![-c, a]] := Matrix.inv_eq_right_inv (by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [h] <;> ring)

/-- Unconditional evaluation `potentialIntegralVec K L = π * v1InvariantFactor K L`. -/
theorem potentialIntegralVec_eq_v1InvariantFactor {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K.det ≠ 0) (hL : L.det ≠ 0) :
    potentialIntegralVec K L = Real.pi * v1InvariantFactor K L := by
  obtain ⟨S, Λ₁, Λ₂, hS, hΛ₁, hΛ₂, hdiag⟩ :=
    exists_orthogonal_diag_transpose_mul_self (det_mul_inv_ne_zero hK hL)
  rw [potentialIntegralVec_eq_trace K L S Λ₁ Λ₂ hK hS hΛ₁ hΛ₂
      (by simpa only [transpose_mul, Matrix.mul_assoc] using hdiag),
    mul_div_assoc, trace_ratio_eq_v1InvariantFactor hK hL hS hΛ₁ hΛ₂ hdiag]

/-- Invariant evaluation of `potentialV1Vec K L Φ κ` via `v1InvariantFactor K L`. -/
theorem potentialV1Vec_eq_v1InvariantFactor {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K.det ≠ 0) (hL : L.det ≠ 0) (Φ κ : ℂ) :
    potentialV1Vec K L Φ κ =
      2 * (Real.pi : ℂ) * κ * (Complex.normSq Φ : ℂ) * (v1InvariantFactor K L : ℂ) := by
  rw [potentialV1Vec_def, potentialIntegralVec_eq_v1InvariantFactor hK hL]; push_cast; ring

/-- Same-orientation evaluation (`0 < (L * K⁻¹).det`) of `potentialV1Vec K L Φ κ`. -/
theorem potentialV1Vec_of_det_pos {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hpos : 0 < (L * K⁻¹).det) (Φ κ : ℂ) :
    potentialV1Vec K L Φ κ = 2 * (Real.pi : ℂ) * κ * (Complex.normSq Φ : ℂ) *
      (((1 + (L * K⁻¹).det⁻¹ - 4 * (L * K⁻¹).trace /
        (((L * K⁻¹)ᵀ * (L * K⁻¹)).trace + 2 * (L * K⁻¹).det)) / |K.det| : ℝ) : ℂ) := by
  obtain ⟨hK, hL⟩ := det_ne_zero_of_mul_inv_det_pos hpos
  rw [potentialV1Vec_eq_v1InvariantFactor hK hL, v1InvariantFactor_of_det_pos hpos]

/-- Positively oriented specialization (`0 < (L * K⁻¹).det`, `0 < K.det`) of
`potentialV1Vec`. -/
theorem potentialV1Vec_of_det_pos_of_det_K_pos {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hpos : 0 < (L * K⁻¹).det) (hKpos : 0 < K.det) (Φ κ : ℂ) :
    potentialV1Vec K L Φ κ = 2 * (Real.pi : ℂ) * κ * (Complex.normSq Φ : ℂ) *
      (((1 + (L * K⁻¹).det⁻¹ - 4 * (L * K⁻¹).trace /
        (((L * K⁻¹)ᵀ * (L * K⁻¹)).trace + 2 * (L * K⁻¹).det)) / K.det : ℝ) : ℂ) := by
  rw [potentialV1Vec_of_det_pos hpos, abs_of_pos hKpos]

/-- Opposite-orientation evaluation (`(L * K⁻¹).det < 0`) of `potentialV1Vec K L Φ κ`. -/
theorem potentialV1Vec_of_det_neg {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hneg : (L * K⁻¹).det < 0) (Φ κ : ℂ) :
    potentialV1Vec K L Φ κ =
      2 * (Real.pi : ℂ) * κ * (Complex.normSq Φ : ℂ) * ((|K.det|⁻¹ + |L.det|⁻¹ : ℝ) : ℂ) := by
  obtain ⟨hK, hL⟩ := det_ne_zero_of_mul_inv_det_neg hneg
  rw [potentialV1Vec_eq_v1InvariantFactor hK hL, v1InvariantFactor_of_det_neg hneg]

/-- Evaluation of `potentialIntegralFrame K L` in terms of `v1InvariantFactor Kᵀ Lᵀ`. -/
theorem potentialIntegralFrame_eq_v1InvariantFactor_transpose
    {K L : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.det ≠ 0) (hL : L.det ≠ 0) :
    potentialIntegralFrame K L = Real.pi * v1InvariantFactor Kᵀ Lᵀ := by
  rw [potentialIntegralFrame_eq_potentialIntegralVec_transpose,
    potentialIntegralVec_eq_v1InvariantFactor (by rwa [det_transpose]) (by rwa [det_transpose])]

/-- Strict positivity of `v1InvariantFactor K L` for distinct nonsingular `K, L`. -/
theorem v1InvariantFactor_pos_of_ne {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K.det ≠ 0) (hL : L.det ≠ 0) (hKL : K ≠ L) : 0 < v1InvariantFactor K L := by
  let X := L * K⁻¹
  obtain ⟨S, Λ₁, Λ₂, hS, hΛ₁, hΛ₂, hdiag⟩ :=
    exists_orthogonal_diag_transpose_mul_self (det_mul_inv_ne_zero hK hL)
  rw [← trace_ratio_eq_v1InvariantFactor hK hL hS hΛ₁ hΛ₂ hdiag]
  let W := S - X * S
  have hW_ne : W ≠ 0 := fun hW ↦ by
    have hSS : S * Sᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hS
    have hX1 : X = 1 := by
      rw [← mul_one X, ← hSS, ← Matrix.mul_assoc, (sub_eq_zero.mp hW).symm, hSS]
    exact hKL (by rw [← one_mul K, ← hX1]; dsimp [X]
                  rw [Matrix.mul_assoc, nonsing_inv_mul K (isUnit_iff_ne_zero.mpr hK), mul_one])
  have htr_num : (Wᵀ * W * (diagonal ![Λ₁, Λ₂])⁻¹).trace =
      (W 0 0 ^ 2 + W 1 0 ^ 2) / Λ₁ + (W 1 1 ^ 2 + W 0 1 ^ 2) / Λ₂ := by
    rw [inv_diagonal_fin_two hΛ₁.ne' hΛ₂.ne']
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
  change 0 < (Wᵀ * W * (diagonal ![Λ₁, Λ₂])⁻¹).trace / ((diagonal ![Λ₁, Λ₂]).trace * |K.det|)
  refine div_pos (lt_of_le_of_ne (by rw [htr_num]; positivity) (fun h0 ↦ hW_ne ?_))
    (mul_pos (by
      rw [trace_fin_two]
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, diagonal_apply_eq,
        cons_val_zero, cons_val_one, cons_val_fin_one]
      exact add_pos hΛ₁ hΛ₂) (abs_pos.mpr hK))
  rw [← h0] at htr_num
  have h1 := div_nonneg (add_nonneg (sq_nonneg (W 0 0)) (sq_nonneg (W 1 0))) hΛ₁.le
  have h2 := div_nonneg (add_nonneg (sq_nonneg (W 1 1)) (sq_nonneg (W 0 1))) hΛ₂.le
  obtain ⟨ht1, ht2⟩ := (add_eq_zero_iff_of_nonneg h1 h2).mp htr_num.symm
  have hz {u v : ℝ} (h : u ^ 2 + v ^ 2 = 0) : u = 0 ∧ v = 0 :=
    ⟨sq_eq_zero_iff.mp (by linarith [sq_nonneg u, sq_nonneg v]),
     sq_eq_zero_iff.mp (by linarith [sq_nonneg u, sq_nonneg v])⟩
  obtain ⟨h00, h10⟩ := hz ((div_eq_zero_iff.mp ht1).resolve_right hΛ₁.ne')
  obtain ⟨h11, h01⟩ := hz ((div_eq_zero_iff.mp ht2).resolve_right hΛ₂.ne')
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

private lemma integrable_inv_frameNormSq_add_one_sq_local {K : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K.det ≠ 0) : Integrable (fun ξ : Fin 2 → ℝ ↦ ((frameNormSq K ξ + 1) ^ 2)⁻¹) :=
  Integrable.of_integral_ne_zero (by
    rw [integral_inv_frameNormSq_add_one_sq K hK]
    exact div_ne_zero Real.pi_ne_zero (abs_ne_zero.mpr hK))

private lemma integrable_trace_neg_symbolB0_symbolA0_symbolB0
    {K L : Matrix (Fin 2) (Fin 2) ℝ} (Φ κ : ℂ) (hK : K.det ≠ 0) (hL : L.det ≠ 0) :
    Integrable
      (fun ξ : Fin 2 → ℝ ↦ (-(symbolB0 K L ξ * symbolA0 Φ κ * symbolB0 K L ξ)).trace) := by
  have hf0 := (integrable_inv_frameNormSq_add_one_sq_local hK).add
    (integrable_inv_frameNormSq_add_one_sq_local hL)
  refine ((Complex.ofRealCLM.integrable_comp hf0).const_mul
    (-2 * κ * (Complex.normSq Φ : ℂ))).congr (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Complex.ofRealCLM_apply, trace_neg_symbolB0_symbolA0_symbolB0]; push_cast; ring

private lemma integrable_trace_symbolB0_symbolA1_symbolB0_symbolA1_symbolB0
    {K L : Matrix (Fin 2) (Fin 2) ℝ} (Φ χ κ : ℂ) (hK : K.det ≠ 0) (hL : L.det ≠ 0)
    (hχ : χ ^ 2 = κ) :
    Integrable (fun ξ : Fin 2 → ℝ ↦
      (symbolB0 K L ξ * symbolA1 K L Φ χ ξ * symbolB0 K L ξ *
        symbolA1 K L Φ χ ξ * symbolB0 K L ξ).trace) := by
  let g : (Fin 2 → ℝ) → ℝ := fun ξ ↦ frameNormSq (K - L) ξ *
    (((frameNormSq K ξ + 1) ^ 2 * (frameNormSq L ξ + 1))⁻¹ +
      ((frameNormSq K ξ + 1) * (frameNormSq L ξ + 1) ^ 2)⁻¹)
  have hg : Integrable g := by
    by_cases hKL : K = L
    · have hg0 : g = 0 := by ext ξ; dsimp [g]; rw [hKL, sub_self, frameNormSq_def]; simp
      rw [hg0]; exact integrable_zero _ _ _
    · refine Integrable.of_integral_ne_zero ?_
      rw [← potentialIntegralFrame_def K L,
        potentialIntegralFrame_eq_v1InvariantFactor_transpose hK hL]
      exact mul_ne_zero Real.pi_ne_zero (v1InvariantFactor_pos_of_ne (by rwa [det_transpose])
        (by rwa [det_transpose]) (fun h ↦ hKL (transpose_inj.mp h))).ne'
  refine ((Complex.ofRealCLM.integrable_comp hg).const_mul
    (2 * κ * (Complex.normSq Φ : ℂ))).congr (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [Complex.ofRealCLM_apply,
    trace_symbolB0_symbolA1_symbolB0_symbolA1_symbolB0 K L Φ χ κ hχ ξ]
  dsimp [g]; push_cast; simp only [_root_.mul_inv_rev]; ring

/-- End-to-end evaluation of the integrated second-order parametrix trace `∫ Tr(𝔟₂(ξ)) d²ξ`
as `interactionPotential Kᵀ Lᵀ Φ κ`. -/
theorem integral_trace_symbolB2_eq_interactionPotential_transpose
    {K L : Matrix (Fin 2) (Fin 2) ℝ} (Φ χ κ : ℂ)
    (hK : K.det ≠ 0) (hL : L.det ≠ 0) (hχ : χ ^ 2 = κ) :
    (∫ ξ : Fin 2 → ℝ, (symbolB2 K L Φ χ κ ξ).trace) = interactionPotential Kᵀ Lᵀ Φ κ := by
  have h1 := integrable_trace_neg_symbolB0_symbolA0_symbolB0 Φ κ hK hL
  have h2 := integrable_trace_symbolB0_symbolA1_symbolB0_symbolA1_symbolB0 Φ χ κ hK hL hχ
  simp_rw [symbolB2_def, trace_add]
  rw [integral_add h1 h2, integral_trace_neg_symbolB0_symbolA0_symbolB0 K L Φ κ hK hL,
    integral_trace_symbolB0_symbolA1_symbolB0_symbolA1_symbolB0 K L Φ χ κ hχ,
    potentialIntegralFrame_eq_v1InvariantFactor_transpose hK hL, interactionPotential_def,
    det_transpose, det_transpose]
  push_cast; ring

/-- For symmetric zweibeins `Kᵀ = K` and `Lᵀ = L`, the transpose potential equals
`interactionPotential K L Φ κ`. -/
theorem interactionPotential_transpose_eq_of_isSymm {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K.IsSymm) (hL : L.IsSymm) (Φ κ : ℂ) :
    interactionPotential Kᵀ Lᵀ Φ κ = interactionPotential K L Φ κ := by rw [hK.eq, hL.eq]

/-- End-to-end evaluation of `∫ Tr(𝔟₂(ξ)) d²ξ` for symmetric invertible zweibeins `K` and `L`. -/
theorem integral_trace_symbolB2_eq_interactionPotential_of_isSymm
    {K L : Matrix (Fin 2) (Fin 2) ℝ} (Φ χ κ : ℂ)
    (hK : K.det ≠ 0) (hL : L.det ≠ 0) (hKs : K.IsSymm) (hLs : L.IsSymm) (hχ : χ ^ 2 = κ) :
    (∫ ξ : Fin 2 → ℝ, (symbolB2 K L Φ χ κ ξ).trace) = interactionPotential K L Φ κ := by
  rw [integral_trace_symbolB2_eq_interactionPotential_transpose Φ χ κ hK hL hχ,
    interactionPotential_transpose_eq_of_isSymm hKs hLs]

/-- End-to-end vanishing of `∫ Tr(𝔟₂(ξ)) d²ξ` for opposite-orientation zweibeins
`(L * K⁻¹).det < 0`. -/
theorem integral_trace_symbolB2_eq_zero_of_det_neg
    {K L : Matrix (Fin 2) (Fin 2) ℝ} (Φ χ κ : ℂ)
    (hneg : (L * K⁻¹).det < 0) (hχ : χ ^ 2 = κ) :
    (∫ ξ : Fin 2 → ℝ, (symbolB2 K L Φ χ κ ξ).trace) = 0 := by
  obtain ⟨hK, hL⟩ := det_ne_zero_of_mul_inv_det_neg hneg
  have hnegt : (Lᵀ * (Kᵀ)⁻¹).det < 0 := by
    rw [mul_inv_det_neg_iff, det_transpose, det_transpose]
    exact (mul_inv_det_neg_iff K L).mp hneg
  rw [integral_trace_symbolB2_eq_interactionPotential_transpose Φ χ κ hK hL hχ,
    interactionPotential_of_det_neg hnegt]

/-- Genuine positively oriented non-symmetric zweibeins `K = diag(1, 2)` and upper-triangular
`L` with rows `[1, 1]` and `[0, 1]` showing `potentialIntegralFrame K L ≠ potentialIntegralVec K L`
and `interactionPotential Kᵀ Lᵀ 1 1 ≠ interactionPotential K L 1 1`. -/
theorem exists_zweibeins_potentialIntegralFrame_ne_potentialIntegralVec :
    ∃ K L : Matrix (Fin 2) (Fin 2) ℝ,
      0 < K.det ∧ 0 < L.det ∧ 0 < (L * K⁻¹).det ∧
        potentialIntegralFrame K L ≠ potentialIntegralVec K L ∧
        interactionPotential Kᵀ Lᵀ 1 1 ≠ interactionPotential K L 1 1 := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  have hKdet : K.det = 2 := by simp [K, det_fin_two]
  have hKpos : 0 < K.det := by linarith
  have hLpos : 0 < L.det := by simp [L, det_fin_two]
  have hKinv : K⁻¹ = Matrix.of ![![(1 : ℝ), 0], ![0, 1 / 2]] := by
    rw [show K = Matrix.of ![![1, 0], ![0, 2]] from rfl, inv_fin_two (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hKt : Kᵀ = K := by ext i j; fin_cases i <;> fin_cases j <;> simp [K]
  have hX : L * K⁻¹ = Matrix.of ![![(1 : ℝ), 1 / 2], ![0, 1 / 2]] := by
    rw [hKinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, Matrix.mul_apply, Fin.sum_univ_two]
  have hXt : Lᵀ * (Kᵀ)⁻¹ = Matrix.of ![![(1 : ℝ), 0], ![1, 1 / 2]] := by
    rw [hKt, hKinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, Matrix.mul_apply, Fin.sum_univ_two]
  have hXpos : 0 < (L * K⁻¹).det := by rw [hX, det_fin_two]; norm_num
  have hV_KL : interactionPotential K L 1 1 = (-12 / 5 : ℂ) * (Real.pi : ℂ) := by
    rw [interactionPotential_of_det_pos_of_det_K_pos hXpos hKpos 1 1, hKdet, Complex.normSq_one,
      show (L * K⁻¹).trace = 3 / 2 by rw [hX, trace_fin_two]; norm_num,
      show (L * K⁻¹).det = 1 / 2 by rw [hX, det_fin_two]; norm_num,
      show ((L * K⁻¹)ᵀ * (L * K⁻¹)).trace = 3 / 2 by
        rw [hX, trace_fin_two]; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num]
    push_cast; ring
  have hV_KtLt : interactionPotential Kᵀ Lᵀ 1 1 = (-24 / 13 : ℂ) * (Real.pi : ℂ) := by
    rw [interactionPotential_of_det_pos_of_det_K_pos (by rw [hXt, det_fin_two]; norm_num)
        (by rwa [det_transpose]) 1 1, det_transpose, hKdet, Complex.normSq_one,
      show (Lᵀ * (Kᵀ)⁻¹).trace = 3 / 2 by rw [hXt, trace_fin_two]; norm_num,
      show (Lᵀ * (Kᵀ)⁻¹).det = 1 / 2 by rw [hXt, det_fin_two]; norm_num,
      show ((Lᵀ * (Kᵀ)⁻¹)ᵀ * (Lᵀ * (Kᵀ)⁻¹)).trace = 9 / 4 by
        rw [hXt, trace_fin_two]; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num]
    push_cast; ring
  have hV_ne : interactionPotential Kᵀ Lᵀ 1 1 ≠ interactionPotential K L 1 1 := fun heq ↦ by
    rw [hV_KtLt, hV_KL] at heq; have h0 := sub_eq_zero.mpr heq
    ring_nf at h0; simp [Real.pi_ne_zero] at h0
  refine ⟨K, L, hKpos, hLpos, hXpos, ?_, hV_ne⟩
  rw [potentialIntegralFrame_eq_v1InvariantFactor_transpose hKpos.ne' hLpos.ne',
    potentialIntegralVec_eq_v1InvariantFactor hKpos.ne' hLpos.ne']
  exact fun heq ↦ hV_ne (by
    rw [interactionPotential_def, interactionPotential_def,
      mul_left_cancel₀ Real.pi_ne_zero heq, det_transpose, det_transpose])

/-! ### Section 2.1: Diagonal constant zweibeins -/

/-- Relative transition matrix `L * K⁻¹ = diag(a₂ / a₁, b₂ / b₁)` for diagonal zweibeins. -/
theorem diagonal_zweibein_ratio {a₁ b₁ : ℝ} (a₂ b₂ : ℝ) (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) :
    diagonal ![a₂, b₂] * (diagonal ![a₁, b₁])⁻¹ = diagonal ![a₂ / a₁, b₂ / b₁] := by
  rw [inv_diagonal_fin_two ha₁ hb₁, diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i <;> simp [div_eq_mul_inv]

/-- Trace of the diagonal zweibein ratio `(L * K⁻¹).trace = (a₁ b₂ + a₂ b₁) / (a₁ b₁)`. -/
theorem trace_diagonal_zweibein_ratio {a₁ b₁ : ℝ} (a₂ b₂ : ℝ) (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) :
    (diagonal ![a₂, b₂] * (diagonal ![a₁, b₁])⁻¹).trace = (a₁ * b₂ + a₂ * b₁) / (a₁ * b₁) := by
  rw [diagonal_zweibein_ratio a₂ b₂ ha₁ hb₁, trace_fin_two]; simp; field_simp; ring

/-- Gram trace `((L * K⁻¹)ᵀ * (L * K⁻¹)).trace = (a₁² b₂² + a₂² b₁²) / (a₁² b₁²)`. -/
theorem trace_transpose_mul_self_diagonal_zweibein_ratio {a₁ b₁ : ℝ} (a₂ b₂ : ℝ)
    (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) :
    ((diagonal ![a₂, b₂] * (diagonal ![a₁, b₁])⁻¹)ᵀ *
        (diagonal ![a₂, b₂] * (diagonal ![a₁, b₁])⁻¹)).trace =
      (a₁ ^ 2 * b₂ ^ 2 + a₂ ^ 2 * b₁ ^ 2) / (a₁ ^ 2 * b₁ ^ 2) := by
  rw [diagonal_zweibein_ratio a₂ b₂ ha₁ hb₁, diagonal_transpose, diagonal_mul_diagonal,
    trace_fin_two]; simp; field_simp; ring

/-- Determinant of the diagonal zweibein ratio `(L * K⁻¹).det = (a₂ b₂) / (a₁ b₁)`. -/
theorem det_diagonal_zweibein_ratio {a₁ b₁ : ℝ} (a₂ b₂ : ℝ) (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) :
    (diagonal ![a₂, b₂] * (diagonal ![a₁, b₁])⁻¹).det = (a₂ * b₂) / (a₁ * b₁) := by
  rw [diagonal_zweibein_ratio a₂ b₂ ha₁ hb₁, det_diagonal, Fin.prod_univ_two]; simp; field_simp

private lemma mul_pos_of_div_pos {a b : ℝ} (h : 0 < a / b) : 0 < b * a := by
  rcases div_pos_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_pos h2 h1
  · exact mul_pos_of_neg_of_neg h2 h1

/-- When `0 < (a₂ * b₂) / (a₁ * b₁)`, `a₁ * b₂ + a₂ * b₁ ≠ 0`. -/
theorem diagonal_zweibein_sum_ne_zero {a₁ b₁ a₂ b₂ : ℝ} (hpos : 0 < (a₂ * b₂) / (a₁ * b₁)) :
    a₁ * b₂ + a₂ * b₁ ≠ 0 := fun hsum ↦ by
  have hprod := mul_pos_of_div_pos hpos; clear hpos
  have hsq : (a₁ * b₂) * (a₂ * b₁) = (a₁ * b₁) * (a₂ * b₂) := by ring
  rw [eq_neg_of_add_eq_zero_left hsum] at hsq; nlinarith [sq_nonneg (a₂ * b₁)]

private lemma real_sign_mul_inv_abs {r : ℝ} (hr : r ≠ 0) : Real.sign r * |r|⁻¹ = r⁻¹ := by
  rcases hr.lt_or_gt with h | h <;>
    [rw [Real.sign_of_neg h, abs_of_neg h]; rw [Real.sign_of_pos h, abs_of_pos h]] <;> field_simp

private lemma real_div_abs_self {r : ℝ} (hr : r ≠ 0) : r / |r| = Real.sign r := by
  rw [div_eq_mul_inv]; rcases hr.lt_or_gt with h | h <;>
    [rw [abs_of_neg h, Real.sign_of_neg h]; rw [abs_of_pos h, Real.sign_of_pos h]] <;> field_simp

/-- Exact interaction potential for diagonal zweibeins when `0 < (a₂ b₂) / (a₁ b₁)`. -/
theorem interactionPotential_diagonal_of_det_pos {a₁ b₁ a₂ b₂ : ℝ}
    (hpos : 0 < (a₂ * b₂) / (a₁ * b₁)) (Φ κ : ℂ) :
    interactionPotential (diagonal ![a₁, b₁]) (diagonal ![a₂, b₂]) Φ κ =
      -8 * (Real.pi : ℂ) * κ * (Complex.normSq Φ : ℂ) *
        ((Real.sign (a₁ * b₁) / (a₁ * b₂ + a₂ * b₁) : ℝ) : ℂ) := by
  have hprod_ne : a₁ * b₁ ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at hpos; exact lt_irrefl 0 hpos
  have ha₁ := left_ne_zero_of_mul hprod_ne; have hb₁ := right_ne_zero_of_mul hprod_ne
  rw [interactionPotential_of_det_pos (by rwa [det_diagonal_zweibein_ratio a₂ b₂ ha₁ hb₁]),
    trace_diagonal_zweibein_ratio a₂ b₂ ha₁ hb₁,
    trace_transpose_mul_self_diagonal_zweibein_ratio a₂ b₂ ha₁ hb₁,
    det_diagonal_zweibein_ratio a₂ b₂ ha₁ hb₁,
    show (diagonal ![a₁, b₁]).det = a₁ * b₁ by simp [det_diagonal, Fin.prod_univ_two],
    show (a₁ ^ 2 * b₂ ^ 2 + a₂ ^ 2 * b₁ ^ 2) / (a₁ ^ 2 * b₁ ^ 2) + 2 * ((a₂ * b₂) / (a₁ * b₁)) =
      (a₁ * b₂ + a₂ * b₁) ^ 2 / (a₁ * b₁) ^ 2 by field_simp [ha₁, hb₁]; ring,
    ← real_div_abs_self hprod_ne]
  congr 2; field_simp [hprod_ne, abs_ne_zero.mpr hprod_ne, diagonal_zweibein_sum_ne_zero hpos]

/-- Positively oriented specialization (`0 < a₁ b₁` and `0 < a₂ b₂`) for diagonal zweibeins. -/
theorem interactionPotential_diagonal_of_pos_dets {a₁ b₁ a₂ b₂ : ℝ}
    (hK : 0 < a₁ * b₁) (hL : 0 < a₂ * b₂) (Φ κ : ℂ) :
    interactionPotential (diagonal ![a₁, b₁]) (diagonal ![a₂, b₂]) Φ κ =
      -8 * (Real.pi : ℂ) * κ * (Complex.normSq Φ : ℂ) *
        (((a₁ * b₂ + a₂ * b₁)⁻¹ : ℝ) : ℂ) := by
  rw [interactionPotential_diagonal_of_det_pos (div_pos hL hK), Real.sign_of_pos hK, one_div]

/-- Diagonal zweibeins with `(a₁ = -2, b₁ = 3)` and `(a₂ = -5, b₂ = 7)` satisfy
`0 < det(L * K⁻¹)`, yet carry the opposite sign from `-8 π (a₁ b₂ + a₂ b₁)⁻¹`. -/
theorem exists_neg_det_diagonal_zweibeins_sign_discrepancy :
    ∃ a₁ b₁ a₂ b₂ : ℝ,
      a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ a₂ ≠ 0 ∧ b₂ ≠ 0 ∧ (diagonal ![a₁, b₁]).det < 0 ∧
        0 < (diagonal ![a₂, b₂] * (diagonal ![a₁, b₁])⁻¹).det ∧
        interactionPotential (diagonal ![a₁, b₁]) (diagonal ![a₂, b₂]) 1 1 ≠
          -8 * (Real.pi : ℂ) * (((a₁ * b₂ + a₂ * b₁)⁻¹ : ℝ) : ℂ) := by
  refine ⟨-2, 3, -5, 7, by norm_num, by norm_num, by norm_num, by norm_num,
    by simp [det_diagonal, Fin.prod_univ_two],
    by rw [det_diagonal_zweibein_ratio (-5) 7 (by norm_num) (by norm_num)]; norm_num, fun heq ↦ ?_⟩
  rw [interactionPotential_diagonal_of_det_pos (by norm_num : 0 < ((-5 : ℝ) * 7) / (-2 * 3)) 1 1,
    Complex.normSq_one, Real.sign_of_neg (by norm_num)] at heq
  have h0 := sub_eq_zero.mpr heq; norm_num at h0
  exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp (by linear_combination -29 / 16 * h0))

/-! ### Section 3: Formulation in terms of metrics and gauge dependence -/

/-- Inverse worldsheet metric `g⁻¹ = K * Kᵀ` induced by a `2 × 2` zweibein matrix `K`. -/
def zweibeinInvMetric (K : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ := K * Kᵀ

theorem zweibeinInvMetric_def (K : Matrix (Fin 2) (Fin 2) ℝ) :
    zweibeinInvMetric K = K * Kᵀ := by rfl

/-- Worldsheet Riemannian metric `g = (K * Kᵀ)⁻¹` induced by a `2 × 2` zweibein matrix `K`. -/
noncomputable def zweibeinMetric (K : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (K * Kᵀ)⁻¹

theorem zweibeinMetric_def (K : Matrix (Fin 2) (Fin 2) ℝ) :
    zweibeinMetric K = (K * Kᵀ)⁻¹ := by rfl

/-- For any nonsingular zweibein `K`, `zweibeinInvMetric K` is positive definite. -/
theorem posDef_zweibeinInvMetric {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.det ≠ 0) :
    (zweibeinInvMetric K).PosDef := by
  rw [zweibeinInvMetric_def, show K * Kᵀ = (Kᵀ)ᵀ * Kᵀ by rw [transpose_transpose]]
  exact posDef_transpose_mul_self_of_det_ne_zero (by rwa [det_transpose])

/-- For any nonsingular zweibein `K`, `zweibeinMetric K` is positive definite. -/
theorem posDef_zweibeinMetric {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.det ≠ 0) :
    (zweibeinMetric K).PosDef := by
  rw [zweibeinMetric_def, ← zweibeinInvMetric_def]; exact (posDef_zweibeinInvMetric hK).inv

/-- Metric-inverse identity `g * g⁻¹ = I₂` for any nonsingular zweibein `K`. -/
theorem zweibeinMetric_mul_zweibeinInvMetric {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.det ≠ 0) :
    zweibeinMetric K * zweibeinInvMetric K = 1 := by
  have hdet : (zweibeinInvMetric K).det ≠ 0 := (posDef_zweibeinInvMetric hK).det_pos.ne'
  rw [zweibeinMetric_def, ← zweibeinInvMetric_def, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]

/-- Metric-inverse identity `g⁻¹ * g = I₂` for any nonsingular zweibein `K`. -/
theorem zweibeinInvMetric_mul_zweibeinMetric {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.det ≠ 0) :
    zweibeinInvMetric K * zweibeinMetric K = 1 := by
  have hdet : (zweibeinInvMetric K).det ≠ 0 := (posDef_zweibeinInvMetric hK).det_pos.ne'
  rw [zweibeinMetric_def, ← zweibeinInvMetric_def, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]

/-- Identification of `frameNormSq K ξ` with `ξ ⬝ᵥ (zweibeinInvMetric K *ᵥ ξ)`. -/
theorem frameNormSq_eq_zweibeinInvMetric (K : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    frameNormSq K ξ = ξ ⬝ᵥ (zweibeinInvMetric K *ᵥ ξ) := by
  rw [frameNormSq_eq_quadForm, zweibeinInvMetric_def]

/-- Explicit `2 × 2` entries of `g⁻¹ = zweibeinInvMetric K` for rows `[a₁, d₁]` and `[c₁, b₁]`. -/
theorem zweibeinInvMetric_entries (a₁ d₁ c₁ b₁ : ℝ) :
    zweibeinInvMetric (Matrix.of ![![a₁, d₁], ![c₁, b₁]]) =
      Matrix.of ![![a₁ ^ 2 + d₁ ^ 2, a₁ * c₁ + b₁ * d₁],
                  ![a₁ * c₁ + b₁ * d₁, b₁ ^ 2 + c₁ ^ 2]] := by
  rw [zweibeinInvMetric_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Explicit `2 × 2` entries of `g = zweibeinMetric K` when `a₁ b₁ - c₁ d₁ ≠ 0`. -/
theorem zweibeinMetric_entries {a₁ d₁ c₁ b₁ : ℝ} (hK : a₁ * b₁ - c₁ * d₁ ≠ 0) :
    zweibeinMetric (Matrix.of ![![a₁, d₁], ![c₁, b₁]]) =
      ((a₁ * b₁ - c₁ * d₁) ^ 2)⁻¹ •
        Matrix.of ![![b₁ ^ 2 + c₁ ^ 2, -(a₁ * c₁ + b₁ * d₁)],
                    ![-(a₁ * c₁ + b₁ * d₁), a₁ ^ 2 + d₁ ^ 2]] := by
  have hmul : (Matrix.of ![![a₁, d₁], ![c₁, b₁]] * (Matrix.of ![![a₁, d₁], ![c₁, b₁]])ᵀ) *
      Matrix.of ![![b₁ ^ 2 + c₁ ^ 2, -(a₁ * c₁ + b₁ * d₁)],
                  ![-(a₁ * c₁ + b₁ * d₁), a₁ ^ 2 + d₁ ^ 2]] =
      ((a₁ * b₁ - c₁ * d₁) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← zweibeinInvMetric_def, zweibeinInvMetric_entries]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [zweibeinMetric_def]; refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, hmul, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hK), one_smul]

/-- Square root of the inverse-metric determinant: `√(det g⁻¹) = |K.det|`. -/
theorem sqrt_det_zweibeinInvMetric (K : Matrix (Fin 2) (Fin 2) ℝ) :
    Real.sqrt (zweibeinInvMetric K).det = |K.det| := by
  rw [zweibeinInvMetric_def, det_mul, det_transpose, ← sq, Real.sqrt_sq_eq_abs]

/-- When `0 ≤ K.det`, `Real.sqrt (zweibeinInvMetric K).det = K.det`. -/
theorem sqrt_det_zweibeinInvMetric_of_det_nonneg {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : 0 ≤ K.det) :
    Real.sqrt (zweibeinInvMetric K).det = K.det := by
  rw [sqrt_det_zweibeinInvMetric, abs_of_nonneg hK]

/-- Negatively oriented invertible zweibein `K = diag(-1, 1)` showing `K.det ≠ √(det g⁻¹)`. -/
theorem exists_zweibein_det_ne_sqrt_det_invMetric :
    ∃ K : Matrix (Fin 2) (Fin 2) ℝ,
      K.det < 0 ∧ K.det ≠ Real.sqrt (zweibeinInvMetric K).det := by
  refine ⟨diagonal ![-1, 1], by simp [det_diagonal, Fin.prod_univ_two], ?_⟩
  rw [sqrt_det_zweibeinInvMetric]; simp [det_diagonal, Fin.prod_univ_two]; norm_num

/-- Square root of the metric determinant: `Real.sqrt (zweibeinMetric K).det = |K.det|⁻¹`. -/
theorem sqrt_det_zweibeinMetric {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.det ≠ 0) :
    Real.sqrt (zweibeinMetric K).det = |K.det|⁻¹ := by
  have hinv : (zweibeinMetric K).det = (zweibeinInvMetric K).det⁻¹ := eq_inv_of_mul_eq_one_left
    (by rw [← det_mul, zweibeinMetric_mul_zweibeinInvMetric hK, det_one])
  rw [hinv, Real.sqrt_inv, sqrt_det_zweibeinInvMetric]

/-- When `0 < K.det`, `Real.sqrt (zweibeinMetric K).det = K.det⁻¹`. -/
theorem sqrt_det_zweibeinMetric_of_det_pos {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : 0 < K.det) :
    Real.sqrt (zweibeinMetric K).det = K.det⁻¹ := by
  rw [sqrt_det_zweibeinMetric hK.ne', abs_of_pos hK]

/-- Explicit entrywise formula for `L * K⁻¹` in terms of `Real.sign K.det * √(det g)`. -/
theorem zweibein_ratio_entries_of_metric {a₁ d₁ c₁ b₁ : ℝ} (a₂ d₂ c₂ b₂ : ℝ)
    (hK : a₁ * b₁ - c₁ * d₁ ≠ 0) :
    Matrix.of ![![a₂, d₂], ![c₂, b₂]] * (Matrix.of ![![a₁, d₁], ![c₁, b₁]])⁻¹ =
      (Real.sign (Matrix.of ![![a₁, d₁], ![c₁, b₁]]).det *
          Real.sqrt (zweibeinMetric (Matrix.of ![![a₁, d₁], ![c₁, b₁]])).det) •
        Matrix.of ![![a₂ * b₁ - c₁ * d₂, a₁ * d₂ - a₂ * d₁],
                    ![b₁ * c₂ - c₁ * b₂, a₁ * b₂ - d₁ * c₂]] := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a₁, d₁], ![c₁, b₁]]
  have hKdet : K.det = a₁ * b₁ - c₁ * d₁ := by simp [K, det_fin_two]; ring
  have hKne : K.det ≠ 0 := by rwa [hKdet]
  rw [show (Matrix.of ![![a₁, d₁], ![c₁, b₁]]) = K from rfl, sqrt_det_zweibeinMetric hKne,
    real_sign_mul_inv_abs hKne, inv_fin_two hK, ← hKdet, Matrix.mul_smul]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Positively oriented specialization (`0 < a₁ b₁ - c₁ d₁`) without `Real.sign`. -/
theorem zweibein_ratio_entries_of_metric_of_det_pos {a₁ d₁ c₁ b₁ : ℝ} (a₂ d₂ c₂ b₂ : ℝ)
    (hK : 0 < a₁ * b₁ - c₁ * d₁) :
    Matrix.of ![![a₂, d₂], ![c₂, b₂]] * (Matrix.of ![![a₁, d₁], ![c₁, b₁]])⁻¹ =
      Real.sqrt (zweibeinMetric (Matrix.of ![![a₁, d₁], ![c₁, b₁]])).det •
        Matrix.of ![![a₂ * b₁ - c₁ * d₂, a₁ * d₂ - a₂ * d₁],
                    ![b₁ * c₂ - c₁ * b₂, a₁ * b₂ - d₁ * c₂]] := by
  rw [zweibein_ratio_entries_of_metric a₂ d₂ c₂ b₂ hK.ne',
    Real.sign_of_pos (by simp [det_fin_two]; linarith), one_mul]

/-- Absolute determinant ratio `|(L * K⁻¹).det| = √(det h⁻¹) / √(det g⁻¹)`. -/
theorem abs_det_zweibein_ratio_eq_div_sqrt_invMetric {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K.det ≠ 0) :
    |(L * K⁻¹).det| =
      Real.sqrt (zweibeinInvMetric L).det / Real.sqrt (zweibeinInvMetric K).det := by
  have hinv : K⁻¹.det = K.det⁻¹ := eq_inv_of_mul_eq_one_left
    (by rw [← det_mul, nonsing_inv_mul K (isUnit_iff_ne_zero.mpr hK), det_one])
  rw [det_mul, hinv, abs_mul, abs_inv, sqrt_det_zweibeinInvMetric, sqrt_det_zweibeinInvMetric,
    div_eq_mul_inv]

/-- Absolute determinant ratio `|(L * K⁻¹).det| = √(det (g * h⁻¹))` for nonsingular `K`. -/
theorem abs_det_zweibein_ratio_eq_metric {K L : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.det ≠ 0) :
    |(L * K⁻¹).det| = Real.sqrt (zweibeinMetric K * zweibeinInvMetric L).det := by
  rw [abs_det_zweibein_ratio_eq_div_sqrt_invMetric hK, det_mul,
    Real.sqrt_mul (posDef_zweibeinMetric hK).det_pos.le, sqrt_det_zweibeinMetric hK,
    sqrt_det_zweibeinInvMetric, sqrt_det_zweibeinInvMetric, mul_comm, div_eq_mul_inv]

/-- Same-orientation determinant ratio `(L * K⁻¹).det = √(det h⁻¹) / √(det g⁻¹)`. -/
theorem det_zweibein_ratio_eq_div_sqrt_invMetric_of_pos {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hpos : 0 < (L * K⁻¹).det) :
    (L * K⁻¹).det =
      Real.sqrt (zweibeinInvMetric L).det / Real.sqrt (zweibeinInvMetric K).det := by
  rw [← abs_of_pos hpos,
    abs_det_zweibein_ratio_eq_div_sqrt_invMetric (det_ne_zero_of_mul_inv_det_pos hpos).1]

/-- Same-orientation determinant ratio `(L * K⁻¹).det = √(det (g * h⁻¹))`. -/
theorem det_zweibein_ratio_eq_metric_of_pos {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hpos : 0 < (L * K⁻¹).det) :
    (L * K⁻¹).det = Real.sqrt (zweibeinMetric K * zweibeinInvMetric L).det := by
  rw [← abs_of_pos hpos, abs_det_zweibein_ratio_eq_metric (det_ne_zero_of_mul_inv_det_pos hpos).1]

/-- Principal real matrix square root `A^{1/2} (A^{1/2} B A^{1/2})^{1/2} A^{-1/2}` of the
product `A * B` of two symmetric positive-(semi)definite `2 × 2` real matrices (e.g. `g * h⁻¹`,
which need not be symmetric when `g` and `h⁻¹` do not commute). -/
noncomputable def metricProdSqrt (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  CFC.sqrt A * CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A) * hA.invSqrt

theorem metricProdSqrt_def (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef) :
    metricProdSqrt A B hA =
      CFC.sqrt A * CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A) * hA.invSqrt := by rfl

private lemma posSemidef_sqrt_mul_mul_sqrt {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : B.PosSemidef) : (CFC.sqrt A * B * CFC.sqrt A).PosSemidef := by
  have hS : (CFC.sqrt A).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hconj : CFC.sqrt A * B * CFC.sqrt A = CFC.sqrt A * B * (CFC.sqrt A)ᴴ := by
    rw [hS.eq]
  rw [hconj]
  exact hB.mul_mul_conjTranspose_same (CFC.sqrt A)

/-- The principal matrix square root satisfies `(metricProdSqrt A B hA)² = A * B`. -/
theorem metricProdSqrt_mul_self {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    metricProdSqrt A B hA * metricProdSqrt A B hA = A * B := by
  have hP : (CFC.sqrt A * B * CFC.sqrt A).PosSemidef := posSemidef_sqrt_mul_mul_sqrt hB
  calc
    metricProdSqrt A B hA * metricProdSqrt A B hA
        = CFC.sqrt A * CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A) *
            (hA.invSqrt * CFC.sqrt A) * CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A) * hA.invSqrt := by
          rw [metricProdSqrt_def]; simp only [Matrix.mul_assoc]
    _ = CFC.sqrt A * (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A) *
            CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)) * hA.invSqrt := by
          rw [hA.invSqrt_mul_sqrt, mul_one]; simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt A * CFC.sqrt A) * B * (CFC.sqrt A * hA.invSqrt) := by
          rw [CFC.sqrt_mul_sqrt_self _ hP.nonneg]; simp only [Matrix.mul_assoc]
    _ = A * B := by
          rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, hA.sqrt_mul_invSqrt, mul_one]

/-- Determinant of the principal matrix square root:
`(metricProdSqrt A B hA).det = Real.sqrt (A * B).det`. -/
theorem det_metricProdSqrt {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    (metricProdSqrt A B hA).det = Real.sqrt (A * B).det := by
  have hP : (CFC.sqrt A * B * CFC.sqrt A).PosSemidef := posSemidef_sqrt_mul_mul_sqrt hB
  have hS : (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).PosSemidef :=
    nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hunit : (CFC.sqrt A).det * hA.invSqrt.det = 1 := by
    rw [← det_mul, hA.sqrt_mul_invSqrt, det_one]
  have hPdet : (CFC.sqrt A * B * CFC.sqrt A).det = (A * B).det := by
    calc
      (CFC.sqrt A * B * CFC.sqrt A).det
          = (CFC.sqrt A).det * (CFC.sqrt A).det * B.det := by rw [det_mul, det_mul]; ring
      _ = (CFC.sqrt A * CFC.sqrt A).det * B.det := by rw [← det_mul]
      _ = (A * B).det := by rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, det_mul]
  have hdet_eq : (metricProdSqrt A B hA).det =
      (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).det := by
    rw [metricProdSqrt_def, det_mul, det_mul]
    calc
      (CFC.sqrt A).det * (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).det * hA.invSqrt.det
          = (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).det *
              ((CFC.sqrt A).det * hA.invSqrt.det) := by ring
      _ = (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).det := by rw [hunit, mul_one]
  have hsq : (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).det *
      (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).det =
      Real.sqrt (A * B).det * Real.sqrt (A * B).det := by
    rw [← det_mul, CFC.sqrt_mul_sqrt_self _ hP.nonneg, hPdet,
      Real.mul_self_sqrt (by rw [det_mul]; exact mul_nonneg hA.det_pos.le hB.det_nonneg)]
  rw [hdet_eq]
  exact (mul_self_inj hS.det_nonneg (Real.sqrt_nonneg _)).mp hsq

/-- Absolute determinant ratio expressed as `det(√(g * h⁻¹))` via `metricProdSqrt`. -/
theorem abs_det_zweibein_ratio_eq_det_sqrt_metric {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K.det ≠ 0) :
    |(L * K⁻¹).det| =
      (metricProdSqrt (zweibeinMetric K) (zweibeinInvMetric L) (posDef_zweibeinMetric hK)).det := by
  have hB : (zweibeinInvMetric L).PosSemidef := by
    rw [zweibeinInvMetric_def, show L * Lᵀ = Lᵀᴴ * Lᵀ by simp]
    exact posSemidef_conjTranspose_mul_self Lᵀ
  rw [abs_det_zweibein_ratio_eq_metric hK, det_metricProdSqrt (posDef_zweibeinMetric hK) hB]

/-- Same-orientation determinant ratio `(L * K⁻¹).det = det(√(g * h⁻¹))`. -/
theorem det_zweibein_ratio_eq_det_sqrt_metric_of_pos {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hpos : 0 < (L * K⁻¹).det) :
    (L * K⁻¹).det =
      (metricProdSqrt (zweibeinMetric K) (zweibeinInvMetric L)
        (posDef_zweibeinMetric (det_ne_zero_of_mul_inv_det_pos hpos).1)).det := by
  rw [← abs_of_pos hpos,
    abs_det_zweibein_ratio_eq_det_sqrt_metric (det_ne_zero_of_mul_inv_det_pos hpos).1]

/-- Opposite-orientation zweibeins `K = 1` and `L = diag(-1, 1)` showing that signed
`(L * K⁻¹).det = -1` differs from `√(det (g * h⁻¹)) = det(√(g * h⁻¹)) = 1`. -/
theorem exists_opposite_orientation_det_ratio_ne_sqrt_metric :
    ∃ (K L : Matrix (Fin 2) (Fin 2) ℝ) (hK : K.det ≠ 0),
      (L * K⁻¹).det < 0 ∧
        (L * K⁻¹).det ≠ Real.sqrt (zweibeinMetric K * zweibeinInvMetric L).det ∧
        (L * K⁻¹).det ≠
          (metricProdSqrt (zweibeinMetric K) (zweibeinInvMetric L)
            (posDef_zweibeinMetric hK)).det := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := 1
  let L : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, 1]
  have hK : K.det ≠ 0 := by simp [K]
  have hdet : (L * K⁻¹).det = -1 := by simp [K, L, det_diagonal, Fin.prod_univ_two]
  have hsqrt : Real.sqrt (zweibeinMetric K * zweibeinInvMetric L).det = 1 := by
    rw [← abs_det_zweibein_ratio_eq_metric hK, hdet]; norm_num
  have hmsqrt : (metricProdSqrt (zweibeinMetric K) (zweibeinInvMetric L)
      (posDef_zweibeinMetric hK)).det = 1 := by
    rw [← abs_det_zweibein_ratio_eq_det_sqrt_metric hK, hdet]; norm_num
  refine ⟨K, L, hK, by linarith, ?_, ?_⟩ <;> linarith

/-- Covector ratio trace identity `Tr(X_covᵀ X_cov) = Tr(h⁻¹ g)` for `X_cov = Lᵀ (Kᵀ)⁻¹`. -/
theorem trace_covector_ratio_sq_eq_metric {K L : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.det ≠ 0) :
    ((Lᵀ * (Kᵀ)⁻¹)ᵀ * (Lᵀ * (Kᵀ)⁻¹)).trace =
      (zweibeinInvMetric L * zweibeinMetric K).trace := by
  have hinv_prod : (Kᵀ)⁻¹ * K⁻¹ = zweibeinMetric K := by
    rw [zweibeinMetric_def]; refine (Matrix.inv_eq_right_inv ?_).symm
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Kᵀ (Kᵀ)⁻¹ K⁻¹,
      mul_nonsing_inv Kᵀ (isUnit_iff_ne_zero.mpr (by rwa [det_transpose])), one_mul,
      mul_nonsing_inv K (isUnit_iff_ne_zero.mpr hK)]
  rw [transpose_mul, transpose_transpose]
  nth_rw 1 [← transpose_nonsing_inv, transpose_transpose]
  rw [Matrix.mul_assoc, trace_mul_comm K⁻¹ (L * (Lᵀ * (Kᵀ)⁻¹)), ← Matrix.mul_assoc L Lᵀ,
    ← zweibeinInvMetric_def, Matrix.mul_assoc (zweibeinInvMetric L), hinv_prod]

/-- Partial metric reduction of `interactionPotential Kᵀ Lᵀ Φ κ` when `0 < K.det` and
`0 < (L * K⁻¹).det` (`sn-article.tex:432–440`): `|det K|⁻¹ = √(det g)`, `|det X_cov| =
√(det(g h⁻¹))`, and `Tr(X_covᵀ X_cov) = Tr(h⁻¹ g)`, leaving only `Tr(X_cov)` zweibein-dependent. -/
theorem interactionPotential_transpose_eq_metric_of_det_pos {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : 0 < K.det) (hpos : 0 < (L * K⁻¹).det) (Φ κ : ℂ) :
    interactionPotential Kᵀ Lᵀ Φ κ =
      -8 * (Real.pi : ℂ) * κ * (Complex.normSq Φ : ℂ) *
        ((Real.sqrt (zweibeinMetric K).det * (Lᵀ * (Kᵀ)⁻¹).trace /
          ((zweibeinInvMetric L * zweibeinMetric K).trace +
            2 * Real.sqrt (zweibeinMetric K * zweibeinInvMetric L).det) : ℝ) : ℂ) := by
  have hpost : 0 < (Lᵀ * (Kᵀ)⁻¹).det := by
    rw [mul_inv_det_pos_iff, det_transpose, det_transpose]
    exact (mul_inv_det_pos_iff K L).mp hpos
  have hdet_eq : (Lᵀ * (Kᵀ)⁻¹).det = Real.sqrt (zweibeinMetric K * zweibeinInvMetric L).det := by
    rw [← abs_of_pos hpost, det_mul, det_nonsing_inv, det_transpose, det_transpose,
      ← det_nonsing_inv, ← det_mul, abs_det_zweibein_ratio_eq_metric hK.ne']
  rw [interactionPotential_of_det_pos hpost Φ κ, det_transpose,
    sqrt_det_zweibeinMetric_of_det_pos hK, abs_of_pos hK,
    trace_covector_ratio_sq_eq_metric hK.ne', hdet_eq]
  congr 2; field_simp [hK.ne']

/-- Right orthogonal gauge invariance `zweibeinInvMetric (L * R) = zweibeinInvMetric L`. -/
theorem zweibeinInvMetric_mul_orthogonal {L R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    zweibeinInvMetric (L * R) = zweibeinInvMetric L := by
  rw [zweibeinInvMetric_def, zweibeinInvMetric_def, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc R Rᵀ Lᵀ, (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hR, one_mul]

/-- Right orthogonal gauge invariance `zweibeinMetric (L * R) = zweibeinMetric L`. -/
theorem zweibeinMetric_mul_orthogonal {L R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 2) ℝ) : zweibeinMetric (L * R) = zweibeinMetric L := by
  rw [zweibeinMetric_def, ← zweibeinInvMetric_def, zweibeinInvMetric_mul_orthogonal hR,
    zweibeinInvMetric_def, ← zweibeinMetric_def]

/-- Genuine positively oriented zweibeins `K, L₁, L₂` with identical worldsheet metrics whose
effective interaction potentials differ in both conventions. -/
theorem exists_isometric_zweibeins_interactionPotential_ne :
    ∃ K L₁ L₂ : Matrix (Fin 2) (Fin 2) ℝ,
      0 < K.det ∧ 0 < L₁.det ∧ 0 < L₂.det ∧
        zweibeinMetric L₁ = zweibeinMetric L₂ ∧
        zweibeinInvMetric L₁ = zweibeinInvMetric L₂ ∧
        interactionPotential K L₁ 1 1 ≠ interactionPotential K L₂ 1 1 ∧
        interactionPotential Kᵀ L₁ᵀ 1 1 ≠ interactionPotential Kᵀ L₂ᵀ 1 1 := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
  let L₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  let L₂ : Matrix (Fin 2) (Fin 2) ℝ := L₁ * R
  have hR : R ∈ Matrix.orthogonalGroup (Fin 2) ℝ := (Matrix.mem_orthogonalGroup_iff _ _).mpr (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two])
  have hKdet : K.det = 2 := by simp [K, det_diagonal, Fin.prod_univ_two]
  have hKpos : 0 < K.det := by linarith
  have hL₂det : L₂.det = 2 := by
    rw [det_mul, show L₁.det = 2 from hKdet, show R.det = 1 by simp [R, det_fin_two], mul_one]
  have hKinv : K⁻¹ = diagonal ![1, 1 / 2] := by
    rw [show K = diagonal ![1, 2] from rfl, inv_diagonal_fin_two one_ne_zero two_ne_zero]; norm_num
  have hX₁ : L₁ * K⁻¹ = 1 := mul_nonsing_inv K (isUnit_iff_ne_zero.mpr hKpos.ne')
  have hX₂ : L₂ * K⁻¹ = Matrix.of ![![(0 : ℝ), -1 / 2], ![2, 0]] := by
    dsimp [L₂]; rw [Matrix.mul_assoc, hKinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [L₁, R, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]; norm_num
  have hV₁ : interactionPotential K L₁ 1 1 = -2 * (Real.pi : ℂ) := by
    rw [interactionPotential_of_det_pos_of_det_K_pos (by rw [hX₁, det_one]; norm_num) hKpos 1 1,
      hKdet, hX₁, trace_one, Fintype.card_fin, transpose_one, one_mul, trace_one,
      Fintype.card_fin, det_one, Complex.normSq_one]; norm_num; ring
  have hKt : Kᵀ = K := diagonal_transpose _
  have hX₂t : L₂ᵀ * (Kᵀ)⁻¹ = Matrix.of ![![(0 : ℝ), 1], ![-1, 0]] := by
    rw [hKt, hKinv]; dsimp [L₂]; rw [transpose_mul, diagonal_transpose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨K, L₁, L₂, hKpos, hKpos, by linarith, (zweibeinMetric_mul_orthogonal hR).symm,
    (zweibeinInvMetric_mul_orthogonal hR).symm, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rw [hV₁, interactionPotential_of_det_pos_of_det_K_pos (by rw [hX₂, det_fin_two]; norm_num)
      hKpos, show (L₂ * K⁻¹).trace = 0 by rw [hX₂, trace_fin_two]; norm_num, zero_div,
      Complex.ofReal_zero, mul_zero] at heq; simp [Real.pi_ne_zero] at heq
  · rw [show interactionPotential Kᵀ L₁ᵀ 1 1 = -2 * (Real.pi : ℂ) by rw [hKt]; exact hV₁,
      interactionPotential_of_det_pos (by rw [hX₂t, det_fin_two]; norm_num),
      show (L₂ᵀ * (Kᵀ)⁻¹).trace = 0 by rw [hX₂t, trace_fin_two]; norm_num, zero_div,
      Complex.ofReal_zero, mul_zero] at heq; simp [Real.pi_ne_zero] at heq

/-! ### Section 3.1: Diagonal constant zweibeins in terms of metrics -/

/-- Spectral metric factor `V(M) = det(M) / Tr(M)` for diagonal metric square roots. -/
noncomputable def metricDiagPotentialFactor (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := M.det / M.trace

theorem metricDiagPotentialFactor_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    metricDiagPotentialFactor M = M.det / M.trace := by rfl

/-- Evaluation `metricDiagPotentialFactor (diagonal ![x, y]) = x * y / (x + y)`. -/
theorem metricDiagPotentialFactor_diagonal (x y : ℝ) :
    metricDiagPotentialFactor (diagonal ![x, y]) = x * y / (x + y) := by
  rw [metricDiagPotentialFactor_def, det_diagonal, trace_fin_two]; simp [Fin.prod_univ_two]

/-- Inverse metric `g⁻¹ = diag(a², b²)` of a diagonal zweibein `diag(a, b)`. -/
theorem zweibeinInvMetric_diagonal (a b : ℝ) :
    zweibeinInvMetric (diagonal ![a, b]) = diagonal ![a ^ 2, b ^ 2] := by
  rw [zweibeinInvMetric_def, diagonal_transpose, diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i <;> simp [sq]

/-- Metric `g = diag(a⁻², b⁻²)` of an invertible diagonal zweibein `diag(a, b)`. -/
theorem zweibeinMetric_diagonal {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    zweibeinMetric (diagonal ![a, b]) = diagonal ![(a ^ 2)⁻¹, (b ^ 2)⁻¹] := by
  rw [zweibeinMetric_def, ← zweibeinInvMetric_def, zweibeinInvMetric_diagonal,
    inv_diagonal_fin_two (pow_ne_zero 2 ha) (pow_ne_zero 2 hb)]

/-- Product `zweibeinInvMetric (diagonal ![a₁, b₁]) * zweibeinMetric (diagonal ![a₂, b₂])`. -/
theorem zweibeinInvMetric_diagonal_mul_zweibeinMetric_diagonal (a₁ b₁ : ℝ)
    {a₂ b₂ : ℝ} (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0) :
    zweibeinInvMetric (diagonal ![a₁, b₁]) * zweibeinMetric (diagonal ![a₂, b₂]) =
      diagonal ![(a₁ / a₂) ^ 2, (b₁ / b₂) ^ 2] := by
  rw [zweibeinInvMetric_diagonal, zweibeinMetric_diagonal ha₂ hb₂, diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i <;> simp [div_eq_mul_inv, mul_pow]

/-- Positive-definiteness of `g⁻¹ * h` for invertible diagonal zweibeins. -/
theorem posDef_zweibeinInvMetric_diagonal_mul_zweibeinMetric_diagonal
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0) :
    (zweibeinInvMetric (diagonal ![a₁, b₁]) * zweibeinMetric (diagonal ![a₂, b₂])).PosDef := by
  rw [zweibeinInvMetric_diagonal_mul_zweibeinMetric_diagonal a₁ b₁ ha₂ hb₂]
  exact PosDef.diagonal fun i ↦ by fin_cases i <;> exact sq_pos_of_ne_zero (by positivity)

/-- Matrix square root `CFC.sqrt (g⁻¹ h) = diagonal ![|a₁ / a₂|, |b₁ / b₂|]`. -/
theorem sqrt_zweibeinInvMetric_mul_zweibeinMetric_diagonal (a₁ b₁ : ℝ)
    {a₂ b₂ : ℝ} (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0) :
    CFC.sqrt (zweibeinInvMetric (diagonal ![a₁, b₁]) * zweibeinMetric (diagonal ![a₂, b₂])) =
      diagonal ![|a₁ / a₂|, |b₁ / b₂|] := by
  rw [zweibeinInvMetric_diagonal_mul_zweibeinMetric_diagonal a₁ b₁ ha₂ hb₂]
  have hsq : diagonal ![|a₁ / a₂|, |b₁ / b₂|] * diagonal ![|a₁ / a₂|, |b₁ / b₂|] =
      diagonal ![(a₁ / a₂) ^ 2, (b₁ / b₂) ^ 2] := by
    rw [diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp [sq]
  exact CFC.sqrt_unique hsq (nonneg_iff_posSemidef.mpr
    (PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp [abs_nonneg]))

/-- Positive-ratio specialization (`0 < a₁ / a₂`, `0 < b₁ / b₂`) of the metric square root. -/
theorem sqrt_zweibeinInvMetric_mul_zweibeinMetric_diagonal_of_pos
    {a₁ b₁ a₂ b₂ : ℝ} (ha : 0 < a₁ / a₂) (hb : 0 < b₁ / b₂) :
    CFC.sqrt (zweibeinInvMetric (diagonal ![a₁, b₁]) * zweibeinMetric (diagonal ![a₂, b₂])) =
      diagonal ![a₁ / a₂, b₁ / b₂] := by
  rw [sqrt_zweibeinInvMetric_mul_zweibeinMetric_diagonal a₁ b₁ (fun h ↦ by simp [h] at ha)
    (fun h ↦ by simp [h] at hb), abs_of_pos ha, abs_of_pos hb]

private lemma sign_eq_of_mul_pos {u v : ℝ} (huv : 0 < u * v) : Real.sign u = Real.sign v := by
  rcases mul_pos_iff.mp huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
    [rw [Real.sign_of_pos hu, Real.sign_of_pos hv]; rw [Real.sign_of_neg hu, Real.sign_of_neg hv]]

private lemma sign_mul_abs_eq_self (u : ℝ) : Real.sign u * |u| = u := by
  rcases lt_trichotomy u 0 with h | rfl | h <;>
    [rw [Real.sign_of_neg h, abs_of_neg h]; simp; rw [Real.sign_of_pos h, abs_of_pos h]] <;> ring

private lemma sign_sq_of_ne_zero {u : ℝ} (hu : u ≠ 0) : Real.sign u * Real.sign u = 1 := by
  rcases hu.lt_or_gt with h | h <;> [rw [Real.sign_of_neg h]; rw [Real.sign_of_pos h]] <;> norm_num

private lemma div_mul_pos_of_pos_ratios {a₁ b₁ a₂ b₂ : ℝ}
    (ha : 0 < a₁ / a₂) (hb : 0 < b₁ / b₂) : 0 < (a₂ * b₂) / (a₁ * b₁) := by
  have ha₁ : a₁ ≠ 0 := fun h ↦ by simp [h] at ha
  have hb₁ : b₁ ≠ 0 := fun h ↦ by simp [h] at hb
  have ha₂ : a₂ ≠ 0 := fun h ↦ by simp [h] at ha
  have hb₂ : b₂ ≠ 0 := fun h ↦ by simp [h] at hb
  rw [show (a₂ * b₂) / (a₁ * b₁) = ((a₁ / a₂) * (b₁ / b₂))⁻¹ by field_simp [ha₁, hb₁, ha₂, hb₂]]
  exact inv_pos.mpr (mul_pos ha hb)

/-- Metric `g`-form of the diagonal zweibein potential in the same-orientation regime
`0 < (a₂ * b₂) / (a₁ * b₁)`, recording `Real.sign (a₁ / a₂)` when `a₁ / a₂ < 0`. -/
theorem interactionPotential_diagonal_metric_g_of_det_pos {a₁ b₁ a₂ b₂ : ℝ}
    (hpos : 0 < (a₂ * b₂) / (a₁ * b₁)) (Φ κ : ℂ) :
    interactionPotential (diagonal ![a₁, b₁]) (diagonal ![a₂, b₂]) Φ κ =
      -8 * (Real.pi : ℂ) * κ * (Complex.normSq Φ : ℂ) *
        ((Real.sign (a₁ / a₂) * Real.sqrt (zweibeinMetric (diagonal ![a₁, b₁])).det *
          metricDiagPotentialFactor
            (CFC.sqrt (zweibeinInvMetric (diagonal ![a₁, b₁]) *
              zweibeinMetric (diagonal ![a₂, b₂]))) : ℝ) : ℂ) := by
  have hprod := mul_pos_of_div_pos hpos
  have hKne := left_ne_zero_of_mul hprod.ne'
  have ha₁ := left_ne_zero_of_mul hKne; have hb₁ := right_ne_zero_of_mul hKne
  have ha₂ := left_ne_zero_of_mul (right_ne_zero_of_mul hprod.ne')
  have hb₂ := right_ne_zero_of_mul (right_ne_zero_of_mul hprod.ne')
  have hKdet : (diagonal ![a₁, b₁]).det = a₁ * b₁ := by simp [det_diagonal, Fin.prod_univ_two]
  have hratios : 0 < (a₁ / a₂) * (b₁ / b₂) := by
    rw [show (a₁ / a₂) * (b₁ / b₂) = ((a₂ * b₂) / (a₁ * b₁))⁻¹ by field_simp [ha₁, hb₁, ha₂, hb₂]]
    exact inv_pos.mpr hpos
  have hs_eq := (sign_eq_of_mul_pos hratios).symm
  have hs_sq := sign_sq_of_ne_zero (div_ne_zero ha₁ ha₂)
  have hsne : Real.sign (a₁ / a₂) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hs_sq; norm_num at hs_sq
  have hden : |a₁ / a₂| + |b₁ / b₂| = Real.sign (a₁ / a₂) * (a₁ / a₂ + b₁ / b₂) := by
    calc |a₁ / a₂| + |b₁ / b₂|
          = Real.sign (a₁ / a₂) * (Real.sign (a₁ / a₂) * |a₁ / a₂| +
              Real.sign (b₁ / b₂) * |b₁ / b₂|) := by
            rw [mul_add, hs_eq, ← mul_assoc, hs_sq, one_mul, ← mul_assoc, hs_sq, one_mul]
      _ = Real.sign (a₁ / a₂) * (a₁ / a₂ + b₁ / b₂) := by
          rw [sign_mul_abs_eq_self, sign_mul_abs_eq_self]
  rw [interactionPotential_diagonal_of_det_pos hpos, sqrt_det_zweibeinMetric (by rwa [hKdet]),
    hKdet, sqrt_zweibeinInvMetric_mul_zweibeinMetric_diagonal a₁ b₁ ha₂ hb₂,
    metricDiagPotentialFactor_diagonal,
    show |a₁ / a₂| * |b₁ / b₂| = (a₁ * b₁) / (a₂ * b₂) by rw [← abs_mul, abs_of_pos hratios]; ring,
    hden, show a₁ / a₂ + b₁ / b₂ = (a₁ * b₂ + a₂ * b₁) / (a₂ * b₂) by field_simp [ha₂, hb₂],
    ← real_div_abs_self hKne]
  congr 2
  field_simp [hsne, hKne, ha₂, hb₂, diagonal_zweibein_sum_ne_zero hpos, abs_ne_zero.mpr hKne]

/-- Metric `h`-form of the diagonal zweibein potential in the same-orientation regime
`0 < (a₂ * b₂) / (a₁ * b₁)`. -/
theorem interactionPotential_diagonal_metric_h_of_det_pos {a₁ b₁ a₂ b₂ : ℝ}
    (hpos : 0 < (a₂ * b₂) / (a₁ * b₁)) (Φ κ : ℂ) :
    interactionPotential (diagonal ![a₁, b₁]) (diagonal ![a₂, b₂]) Φ κ =
      -8 * (Real.pi : ℂ) * κ * (Complex.normSq Φ : ℂ) *
        ((Real.sign (a₁ / a₂) * Real.sqrt (zweibeinMetric (diagonal ![a₂, b₂])).det *
          metricDiagPotentialFactor
            (CFC.sqrt (zweibeinInvMetric (diagonal ![a₂, b₂]) *
              zweibeinMetric (diagonal ![a₁, b₁]))) : ℝ) : ℂ) := by
  have hprod := mul_pos_of_div_pos hpos
  have hKne := left_ne_zero_of_mul hprod.ne'; have hLne := right_ne_zero_of_mul hprod.ne'
  have hpos' : 0 < (a₁ * b₁) / (a₂ * b₂) := by
    rw [show (a₁ * b₁) / (a₂ * b₂) = ((a₂ * b₂) / (a₁ * b₁))⁻¹ by field_simp [hKne, hLne]]
    exact inv_pos.mpr hpos
  have hsign_inv : Real.sign (a₂ / a₁) = Real.sign (a₁ / a₂) := by
    rw [show a₂ / a₁ = (a₁ / a₂)⁻¹ by
      field_simp [left_ne_zero_of_mul hKne, left_ne_zero_of_mul hLne], Real.sign_inv]
  rw [interactionPotential_comm (by simp [det_diagonal, Fin.prod_univ_two, hKne])
      (by simp [det_diagonal, Fin.prod_univ_two, hLne]),
    interactionPotential_diagonal_metric_g_of_det_pos hpos', hsign_inv]

/-- Positively oriented ratio specialization (`0 < a₁ / a₂`, `0 < b₁ / b₂`) of the metric
`g`-form without `Real.sign`. -/
theorem interactionPotential_diagonal_metric_g_of_pos_ratios {a₁ b₁ a₂ b₂ : ℝ}
    (ha : 0 < a₁ / a₂) (hb : 0 < b₁ / b₂) (Φ κ : ℂ) :
    interactionPotential (diagonal ![a₁, b₁]) (diagonal ![a₂, b₂]) Φ κ =
      -8 * (Real.pi : ℂ) * κ * (Complex.normSq Φ : ℂ) *
        ((Real.sqrt (zweibeinMetric (diagonal ![a₁, b₁])).det *
          metricDiagPotentialFactor
            (CFC.sqrt (zweibeinInvMetric (diagonal ![a₁, b₁]) *
              zweibeinMetric (diagonal ![a₂, b₂]))) : ℝ) : ℂ) := by
  rw [interactionPotential_diagonal_metric_g_of_det_pos (div_mul_pos_of_pos_ratios ha hb),
    Real.sign_of_pos ha, one_mul]

/-- Symmetric `h`-form of the diagonal metric potential when `0 < a₁ / a₂` and `0 < b₁ / b₂`. -/
theorem interactionPotential_diagonal_metric_h_of_pos_ratios {a₁ b₁ a₂ b₂ : ℝ}
    (ha : 0 < a₁ / a₂) (hb : 0 < b₁ / b₂) (Φ κ : ℂ) :
    interactionPotential (diagonal ![a₁, b₁]) (diagonal ![a₂, b₂]) Φ κ =
      -8 * (Real.pi : ℂ) * κ * (Complex.normSq Φ : ℂ) *
        ((Real.sqrt (zweibeinMetric (diagonal ![a₂, b₂])).det *
          metricDiagPotentialFactor
            (CFC.sqrt (zweibeinInvMetric (diagonal ![a₂, b₂]) *
              zweibeinMetric (diagonal ![a₁, b₁]))) : ℝ) : ℂ) := by
  rw [interactionPotential_diagonal_metric_h_of_det_pos (div_mul_pos_of_pos_ratios ha hb),
    Real.sign_of_pos ha, one_mul]

/-- Positively oriented diagonal zweibeins `K = diag(-2, -3)` and `L = diag(5, 7)` showing that
`CFC.sqrt (g⁻¹ h)` takes positive eigenvalues `|a₁ / a₂|, |b₁ / b₂|`, flipping the sign relative
to the signless metric formula. -/
theorem exists_pos_det_diagonal_zweibeins_metric_sqrt_sign :
    ∃ a₁ b₁ a₂ b₂ : ℝ,
      let K := diagonal ![a₁, b₁]
      let L := diagonal ![a₂, b₂]
      0 < K.det ∧ 0 < L.det ∧ 0 < (L * K⁻¹).det ∧
        Real.sqrt (zweibeinMetric K).det = (a₁ * b₁)⁻¹ ∧
        CFC.sqrt (zweibeinInvMetric K * zweibeinMetric L) ≠ diagonal ![a₁ / a₂, b₁ / b₂] ∧
        interactionPotential K L 1 1 ≠
          -8 * (Real.pi : ℂ) *
            ((Real.sqrt (zweibeinMetric K).det *
              metricDiagPotentialFactor
                (CFC.sqrt (zweibeinInvMetric K * zweibeinMetric L)) : ℝ) : ℂ) := by
  refine ⟨-2, -3, 5, 7, by simp [det_diagonal, Fin.prod_univ_two],
    by simp [det_diagonal, Fin.prod_univ_two],
    by rw [det_diagonal_zweibein_ratio 5 7 (by norm_num) (by norm_num)]; norm_num, ?_, ?_, ?_⟩
  · rw [sqrt_det_zweibeinMetric_of_det_pos (by simp [det_diagonal, Fin.prod_univ_two]),
      det_diagonal, Fin.prod_univ_two]; simp
  · rw [sqrt_zweibeinInvMetric_mul_zweibeinMetric_diagonal (-2) (-3) (by norm_num) (by norm_num)]
    exact fun heq ↦ by
      have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq; norm_num at h0
  · rw [interactionPotential_diagonal_metric_g_of_det_pos
        (by norm_num : 0 < ((5 : ℝ) * 7) / (-2 * -3)) 1 1, Complex.normSq_one,
      Real.sign_of_neg (by norm_num : (-2 : ℝ) / 5 < 0),
      sqrt_det_zweibeinMetric_of_det_pos (by simp [det_diagonal, Fin.prod_univ_two]), det_diagonal,
      Fin.prod_univ_two,
      sqrt_zweibeinInvMetric_mul_zweibeinMetric_diagonal (-2) (-3) (by norm_num) (by norm_num),
      metricDiagPotentialFactor_diagonal]
    norm_num
    exact fun heq ↦ by have h0 := sub_eq_zero.mpr heq; ring_nf at h0; simp [Real.pi_ne_zero] at h0

/-- Joint non-vacuity witness on upper-triangular zweibeins `K` (rows `[1, 1]`, `[0, 1]`) and
`L` (rows `[2, 1]`, `[0, 1]`): induced metrics are positive definite, the integrated `𝔟₂` trace
equals `interactionPotential Kᵀ Lᵀ 1 1`, and the interaction is nonzero. -/
theorem exists_nondiagonal_zweibeins_end_to_end_witness :
    ∃ K L : Matrix (Fin 2) (Fin 2) ℝ,
      K 0 1 ≠ 0 ∧ 0 < K.det ∧ 0 < L.det ∧ 0 < (L * K⁻¹).det ∧
        (zweibeinInvMetric K).PosDef ∧ (zweibeinMetric K).PosDef ∧
        (∫ ξ : Fin 2 → ℝ, (symbolB2 K L 1 1 1 ξ).trace) = interactionPotential Kᵀ Lᵀ 1 1 ∧
        interactionPotential Kᵀ Lᵀ 1 1 ≠ 0 := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 1]]
  have hKdet : K.det = 1 := by simp [K, det_fin_two]
  have hKpos : 0 < K.det := by linarith
  have hLpos : 0 < L.det := by simp [L, det_fin_two]
  have hX : L * K⁻¹ = Matrix.of ![![(2 : ℝ), -1], ![0, 1]] := by
    rw [show K = Matrix.of ![![1, 1], ![0, 1]] from rfl, inv_fin_two (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hXt : Lᵀ * (Kᵀ)⁻¹ = Matrix.of ![![(2 : ℝ), 0], ![0, 1]] := by
    rw [show Kᵀ = Matrix.of ![![1, 0], ![1, 1]] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [K],
      inv_fin_two (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨K, L, by simp [K], hKpos, hLpos, by rw [hX, det_fin_two]; norm_num,
    posDef_zweibeinInvMetric hKpos.ne', posDef_zweibeinMetric hKpos.ne',
    integral_trace_symbolB2_eq_interactionPotential_transpose 1 1 1 hKpos.ne' hLpos.ne' (one_pow 2),
    ?_⟩
  rw [interactionPotential_of_det_pos_of_det_K_pos (by rw [hXt, det_fin_two]; norm_num)
      (by rwa [det_transpose]) 1 1, det_transpose, hKdet, Complex.normSq_one,
    show (Lᵀ * (Kᵀ)⁻¹).trace = 3 by rw [hXt, trace_fin_two]; norm_num,
    show (Lᵀ * (Kᵀ)⁻¹).det = 2 by rw [hXt, det_fin_two]; norm_num,
    show ((Lᵀ * (Kᵀ)⁻¹)ᵀ * (Lᵀ * (Kᵀ)⁻¹)).trace = 5 by
      rw [hXt, trace_fin_two]; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num]
  norm_num [Real.pi_ne_zero]

end Papers.arxiv_2304_14758
