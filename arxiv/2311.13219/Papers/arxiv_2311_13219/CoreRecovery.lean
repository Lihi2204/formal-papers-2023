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

public import Papers.arxiv_2311_13219.Defs

/-!
# Deterministic Core Recovery Lemmas for Robust-PhaseLift

Deterministic norm-cone inequalities, subgradient pairing bounds, and Frobenius/exact recovery
guarantees under the `\ell_1`-bounded + adversarial sparse outlier observation equation
`bᵢ = ⟨aᵢ, x₀⟩² + ηᵢ + ξᵢ` from `s`-ROBC, one-sided upper nuclear-norm RIP, and an inexact dual
certificate.

## Main declarations

* `Papers.arxiv_2311_13219.measureL1On_compl_sub_measureL1On_le`,
  `Papers.arxiv_2311_13219.measureL1On_compl_sub_measureL1On_projTangent_le`: tangent/normal
  outlier error reductions.
* `Papers.arxiv_2311_13219.lemma6_tangent_frobenius_bound_raw`,
  `Papers.arxiv_2311_13219.lemma6_tangent_frobenius_bound`: tangent Frobenius bounds.
* `Papers.arxiv_2311_13219.lemma7_norm_cone_bound`,
  `Papers.arxiv_2311_13219.lemma7_norm_cone_bound_of_hasPSDUpperNuclearRIP`,
  `Papers.arxiv_2311_13219.lemma7_frobenius_recovery_of_perp`: norm-cone inequality and
  Frobenius error bound in terms of `‖H_{T^\perp}‖₁`.
* `Papers.arxiv_2311_13219.matInner_measureAdjoint_le_two_mul_vecL1_of_subgradient`,
  `Papers.arxiv_2311_13219.lemma6_core_recovery`,
  `Papers.arxiv_2311_13219.lemma6_core_recovery_of_hasPSDUpperNuclearRIP`,
  `Papers.arxiv_2311_13219.deterministic_recovery_of_robc_and_dualCertificate`,
  `Papers.arxiv_2311_13219.exact_recovery_of_robc_and_dualCertificate`: deterministic core
  recovery and noiseless exact recovery theorems.

## Source correspondence

Corresponds to `Adversarial_PhaseLift.tex`, Section 5.1.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Matrix Finset
open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2311_13219

variable {n m : ℕ}

private theorem isSymm_of_isHermitian_core {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian) :
    X.IsSymm := by
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hX

private lemma p_b_eq {a : Fin m → Fin n → ℝ} {x₀ : Fin n → ℝ} {η ξ b : Fin m → ℝ}
    (hb : ∀ i : Fin m, b i = (dotProduct (a i) x₀) ^ 2 + η i + ξ i) :
    b = measureOp a (rankOneLift x₀) + η + ξ := by
  ext i; rw [Pi.add_apply, Pi.add_apply, hb i, measureOp_rankOneLift]

private lemma p_measureOp_sub_b {a : Fin m → Fin n → ℝ} {x₀ : Fin n → ℝ} {η ξ b : Fin m → ℝ}
    (hb : ∀ i : Fin m, b i = (dotProduct (a i) x₀) ^ 2 + η i + ξ i)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    measureOp a X - b = measureOp a (X - rankOneLift x₀) - η - ξ := by
  rw [p_b_eq hb, measureOp_sub]; abel

private lemma p_measureOp_rankOneLift_sub_b {a : Fin m → Fin n → ℝ} {x₀ : Fin n → ℝ}
    {η ξ b : Fin m → ℝ} (hb : ∀ i : Fin m, b i = (dotProduct (a i) x₀) ^ 2 + η i + ξ i) :
    measureOp a (rankOneLift x₀) - b = -(η + ξ) := by
  rw [p_b_eq hb]; abel

/-- Under `bᵢ = ⟨aᵢ, x₀⟩² + ηᵢ + ξᵢ` with `\mathrm{supp}(η) ⊆ S`, if
`‖\mathcal{A}(X_hat) - b‖₁ ≤ ‖\mathcal{A}(X₀) - b‖₁`, then `H = X_hat - X₀` satisfies
`‖\mathcal{A}_{S^c}(H)‖₁ - ‖\mathcal{A}_S(H)‖₁ ≤ 2 ‖ξ_{S^c}‖₁`. -/
theorem measureL1On_compl_sub_measureL1On_le {a : Fin m → Fin n → ℝ} {x₀ : Fin n → ℝ}
    {S : Finset (Fin m)} {η ξ b : Fin m → ℝ} (hη_supp : ∀ i ∉ S, η i = 0)
    (hb : ∀ i : Fin m, b i = (dotProduct (a i) x₀) ^ 2 + η i + ξ i)
    {X_hat : Matrix (Fin n) (Fin n) ℝ}
    (hopt : vecL1 (measureOp a X_hat - b) ≤ vecL1 (measureOp a (rankOneLift x₀) - b)) :
    measureL1On a Sᶜ (X_hat - rankOneLift x₀) -
        measureL1On a S (X_hat - rankOneLift x₀) ≤ 2 * vecL1On Sᶜ ξ := by
  set H := X_hat - rankOneLift x₀
  have h1 : vecL1 (measureOp a H - η - ξ) ≤ vecL1 (η + ξ) := by
    have hL := p_measureOp_sub_b hb X_hat
    have hR : vecL1 (measureOp a (rankOneLift x₀) - b) = vecL1 (η + ξ) := by
      rw [p_measureOp_rankOneLift_sub_b hb, vecL1_neg]
    rwa [hL, hR] at hopt
  rw [← vecL1On_add_compl S (measureOp a H - η - ξ), ← vecL1On_add_compl S (η + ξ)] at h1
  have hS : vecL1On S (η + ξ) - measureL1On a S H ≤
      vecL1On S (measureOp a H - η - ξ) := by
    have htri := vecL1On_add_le S (measureOp a H - (η + ξ)) (-(measureOp a H))
    have hsimpl : measureOp a H - (η + ξ) + -measureOp a H = -(η + ξ) := by abel
    have hsub : measureOp a H - (η + ξ) = measureOp a H - η - ξ := by abel
    rw [hsimpl, vecL1On_neg, vecL1On_neg, hsub] at htri; rw [measureL1On_eq_vecL1On]; linarith
  have hSc_rhs : vecL1On Sᶜ (η + ξ) = vecL1On Sᶜ ξ := by
    rw [vecL1On_def, vecL1On_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_compl] at hi; simp [hη_supp i hi]
  have hSc_lhs : measureL1On a Sᶜ H - vecL1On Sᶜ ξ ≤
      vecL1On Sᶜ (measureOp a H - η - ξ) := by
    have heq : vecL1On Sᶜ (measureOp a H - η - ξ) = vecL1On Sᶜ (measureOp a H - ξ) := by
      rw [vecL1On_def, vecL1On_def]
      refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_compl] at hi; simp [hη_supp i hi]
    rw [heq, measureL1On_eq_vecL1On]; exact vecL1On_sub_ge Sᶜ (measureOp a H) ξ
  linarith

/-- Tangent/normal outlier error reduction for `H = X_hat - x₀ x₀ᵀ`. -/
theorem measureL1On_compl_sub_measureL1On_projTangent_le {a : Fin m → Fin n → ℝ} {x₀ : Fin n → ℝ}
    {S : Finset (Fin m)} {η ξ b : Fin m → ℝ} (hη_supp : ∀ i ∉ S, η i = 0)
    (hb : ∀ i : Fin m, b i = (dotProduct (a i) x₀) ^ 2 + η i + ξ i)
    {X_hat : Matrix (Fin n) (Fin n) ℝ}
    (hopt : vecL1 (measureOp a X_hat - b) ≤ vecL1 (measureOp a (rankOneLift x₀) - b)) :
    measureL1On a Sᶜ (projTangent x₀ (X_hat - rankOneLift x₀)) -
        measureL1On a S (projTangent x₀ (X_hat - rankOneLift x₀)) ≤
      measureL1 a (projTangentPerp x₀ (X_hat - rankOneLift x₀)) + 2 * vecL1On Sᶜ ξ := by
  set H := X_hat - rankOneLift x₀
  have hbase := measureL1On_compl_sub_measureL1On_le hη_supp hb hopt
  have hS : measureL1On a S H ≤
      measureL1On a S (projTangent x₀ H) + measureL1On a S (projTangentPerp x₀ H) := by
    conv_lhs => rw [eq_projTangent_add_projTangentPerp x₀ H]
    exact measureL1On_add_le a S _ _
  have hSc : measureL1On a Sᶜ (projTangent x₀ H) ≤
      measureL1On a Sᶜ H + measureL1On a Sᶜ (projTangentPerp x₀ H) := by
    rw [eq_sub_of_add_eq (add_projTangent_projTangentPerp x₀ H)]
    exact measureL1On_sub_le a Sᶜ H (projTangentPerp x₀ H)
  linarith [measureL1On_add_compl a S (projTangentPerp x₀ H)]

/-- **Raw tangent Frobenius bound**: under `HasTangentROBC` and `‖ξ‖₁ ≤ ε`,
`‖H_T‖_F ≤ \frac{1}{c} (\frac{1}{m} ‖\mathcal{A}(H_{T^\perp})‖₁ + \frac{2 ε}{m})`. -/
theorem lemma6_tangent_frobenius_bound_raw {a : Fin m → Fin n → ℝ} {x₀ : Fin n → ℝ}
    {S : Finset (Fin m)} {η ξ b : Fin m → ℝ} (hη_supp : ∀ i ∉ S, η i = 0) {ε : ℝ}
    (hξ_l1 : vecL1 ξ ≤ ε) (hb : ∀ i : Fin m, b i = (dotProduct (a i) x₀) ^ 2 + η i + ξ i)
    {s c : ℝ} (hrobc : HasTangentROBC a x₀ s c) (hc : 0 < c)
    (hS : (S.card : ℝ) ≤ s * (m : ℝ)) (hm : 0 < m)
    {X_hat : Matrix (Fin n) (Fin n) ℝ} (hX_symm : X_hat.IsSymm)
    (hopt : vecL1 (measureOp a X_hat - b) ≤ vecL1 (measureOp a (rankOneLift x₀) - b)) :
    frobeniusNorm (projTangent x₀ (X_hat - rankOneLift x₀)) ≤
      (1 / c) * ((1 / (m : ℝ)) * measureL1 a (projTangentPerp x₀ (X_hat - rankOneLift x₀)) +
        2 * ε / (m : ℝ)) := by
  set H := X_hat - rankOneLift x₀
  have hH_symm : H.IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, hX_symm.eq, (isSymm_rankOneLift x₀).eq]
  have hrobc_HT :=
    (hasROBCOn_iff.mp (hasTangentROBC_iff.mp hrobc)) (projTangent x₀ H)
      (projTangent_mem_tangentSpace hH_symm x₀) S hS
  have hsplit := measureL1On_compl_sub_measureL1On_projTangent_le hη_supp hb hopt
  have hξ : vecL1On Sᶜ ξ ≤ ε := (vecL1On_le_vecL1 Sᶜ ξ).trans hξ_l1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdiv : (1 / (m : ℝ)) *
      (measureL1On a Sᶜ (projTangent x₀ H) - measureL1On a S (projTangent x₀ H)) ≤
      (1 / (m : ℝ)) * measureL1 a (projTangentPerp x₀ H) + 2 * ε / (m : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      measureL1On a Sᶜ (projTangent x₀ H) - measureL1On a S (projTangent x₀ H) ≤
        measureL1 a (projTangentPerp x₀ H) + 2 * ε) (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    linarith [show (1 / (m : ℝ)) * (measureL1 a (projTangentPerp x₀ H) + 2 * ε) =
      (1 / (m : ℝ)) * measureL1 a (projTangentPerp x₀ H) + 2 * ε / (m : ℝ) by ring]
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hc]; exact hrobc_HT.trans hdiv

/-- **Nuclear-norm tangent Frobenius bound**: combining `lemma6_tangent_frobenius_bound_raw` with
`\frac{1}{m} ‖\mathcal{A}(H_{T^\perp})‖₁ ≤ C₀ ‖H_{T^\perp}‖₁` yields
`‖H_T‖_F ≤ \frac{C₀}{c} ‖H_{T^\perp}‖₁ + \frac{2}{c} \frac{ε}{m}`. -/
theorem lemma6_tangent_frobenius_bound {a : Fin m → Fin n → ℝ} {x₀ : Fin n → ℝ}
    {S : Finset (Fin m)} {η ξ b : Fin m → ℝ} (hη_supp : ∀ i ∉ S, η i = 0) {ε : ℝ}
    (hξ_l1 : vecL1 ξ ≤ ε) (hb : ∀ i : Fin m, b i = (dotProduct (a i) x₀) ^ 2 + η i + ξ i)
    {s c C₀ : ℝ} (hrobc : HasTangentROBC a x₀ s c) (hc : 0 < c)
    (hS : (S.card : ℝ) ≤ s * (m : ℝ)) (hm : 0 < m)
    {X_hat : Matrix (Fin n) (Fin n) ℝ} (hX_symm : X_hat.IsSymm)
    (hopt : vecL1 (measureOp a X_hat - b) ≤ vecL1 (measureOp a (rankOneLift x₀) - b))
    (hrip_perp :
      (1 / (m : ℝ)) * measureL1 a (projTangentPerp x₀ (X_hat - rankOneLift x₀)) ≤
        C₀ * Matrix.traceNorm (projTangentPerp x₀ (X_hat - rankOneLift x₀))) :
    frobeniusNorm (projTangent x₀ (X_hat - rankOneLift x₀)) ≤
      (C₀ / c) * Matrix.traceNorm (projTangentPerp x₀ (X_hat - rankOneLift x₀)) +
        (2 / c) * (ε / (m : ℝ)) := by
  have hraw := lemma6_tangent_frobenius_bound_raw hη_supp hξ_l1 hb hrobc hc hS hm hX_symm hopt
  have h1 := mul_le_mul_of_nonneg_left (add_le_add_right hrip_perp (2 * ε / (m : ℝ)))
    (by positivity : 0 ≤ 1 / c)
  linarith [show (1 / c) *
      (C₀ * Matrix.traceNorm (projTangentPerp x₀ (X_hat - rankOneLift x₀)) + 2 * ε / (m : ℝ)) =
    (C₀ / c) * Matrix.traceNorm (projTangentPerp x₀ (X_hat - rankOneLift x₀)) +
      (2 / c) * (ε / (m : ℝ)) by ring]

/-- **Norm-cone inequality** (`Lemma 7` at `Adversarial_PhaseLift.tex:1006`, Section 5.1):
if `s`-ROBC holds with constant `c` and
`\frac{1}{m} ‖\mathcal{A}(H_{T^\perp})‖₁ ≤ (1 + δ) ‖H_{T^\perp}‖₁` with `δ ≥ 0`, then
`\frac{c}{1 + δ} ‖H_T‖_F ≤ \frac{2}{m} ‖ξ‖₁ + ‖H_{T^\perp}‖₁`. -/
theorem lemma7_norm_cone_bound {a : Fin m → Fin n → ℝ} {x₀ : Fin n → ℝ} {S : Finset (Fin m)}
    {η ξ b : Fin m → ℝ} (hη_supp : ∀ i ∉ S, η i = 0)
    (hb : ∀ i : Fin m, b i = (dotProduct (a i) x₀) ^ 2 + η i + ξ i)
    {s c δ : ℝ} (hrobc : HasTangentROBC a x₀ s c) (hδ : 0 ≤ δ)
    (hS : (S.card : ℝ) ≤ s * (m : ℝ)) (hm : 0 < m)
    {X_hat : Matrix (Fin n) (Fin n) ℝ} (hX_symm : X_hat.IsSymm)
    (hopt : vecL1 (measureOp a X_hat - b) ≤ vecL1 (measureOp a (rankOneLift x₀) - b))
    (hrip_perp :
      (1 / (m : ℝ)) * measureL1 a (projTangentPerp x₀ (X_hat - rankOneLift x₀)) ≤
        (1 + δ) * Matrix.traceNorm (projTangentPerp x₀ (X_hat - rankOneLift x₀))) :
    (c / (1 + δ)) * frobeniusNorm (projTangent x₀ (X_hat - rankOneLift x₀)) ≤
      (2 / (m : ℝ)) * vecL1 ξ +
        Matrix.traceNorm (projTangentPerp x₀ (X_hat - rankOneLift x₀)) := by
  set H := X_hat - rankOneLift x₀
  have hH_symm : H.IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, hX_symm.eq, (isSymm_rankOneLift x₀).eq]
  have hrobc_HT :=
    (hasROBCOn_iff.mp (hasTangentROBC_iff.mp hrobc)) (projTangent x₀ H)
      (projTangent_mem_tangentSpace hH_symm x₀) S hS
  have hsplit := measureL1On_compl_sub_measureL1On_projTangent_le hη_supp hb hopt
  have hξ : vecL1On Sᶜ ξ ≤ vecL1 ξ := vecL1On_le_vecL1 Sᶜ ξ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : c * frobeniusNorm (projTangent x₀ H) ≤
      (2 / (m : ℝ)) * vecL1 ξ + (1 + δ) * Matrix.traceNorm (projTangentPerp x₀ H) := by
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      measureL1On a Sᶜ (projTangent x₀ H) - measureL1On a S (projTangent x₀ H) ≤
        measureL1 a (projTangentPerp x₀ H) + 2 * vecL1 ξ)
      (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    have hid : (1 / (m : ℝ)) * (measureL1 a (projTangentPerp x₀ H) + 2 * vecL1 ξ) =
        (1 / (m : ℝ)) * measureL1 a (projTangentPerp x₀ H) + (2 / (m : ℝ)) * vecL1 ξ := by
      ring
    linarith
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hξ_nonneg : 0 ≤ (2 / (m : ℝ)) * vecL1 ξ := mul_nonneg (by positivity) (vecL1_nonneg ξ)
  rw [div_mul_eq_mul_div, div_le_iff₀ h1δ_pos]; nlinarith

/-- **Norm-cone inequality from PSD upper nuclear RIP** (`Lemma 7` direct form): assumes
`HasPSDUpperNuclearRIP a (1 + δ)` (Eq. (32)) and `HasTangentROBC a x₀ s c` for PSD `X_hat`. -/
theorem lemma7_norm_cone_bound_of_hasPSDUpperNuclearRIP {a : Fin m → Fin n → ℝ} {x₀ : Fin n → ℝ}
    {S : Finset (Fin m)} {η ξ b : Fin m → ℝ} (hη_supp : ∀ i ∉ S, η i = 0)
    (hb : ∀ i : Fin m, b i = (dotProduct (a i) x₀) ^ 2 + η i + ξ i)
    (hx₀ : dotProduct x₀ x₀ = 1) {s c δ : ℝ} (hrobc : HasTangentROBC a x₀ s c)
    (hδ : 0 ≤ δ) (hS : (S.card : ℝ) ≤ s * (m : ℝ)) (hm : 0 < m)
    {X_hat : Matrix (Fin n) (Fin n) ℝ} (hX_psd : X_hat.PosSemidef)
    (hopt : vecL1 (measureOp a X_hat - b) ≤ vecL1 (measureOp a (rankOneLift x₀) - b))
    (hrip : HasPSDUpperNuclearRIP a (1 + δ)) :
    (c / (1 + δ)) * frobeniusNorm (projTangent x₀ (X_hat - rankOneLift x₀)) ≤
      (2 / (m : ℝ)) * vecL1 ξ +
        Matrix.traceNorm (projTangentPerp x₀ (X_hat - rankOneLift x₀)) :=
  lemma7_norm_cone_bound hη_supp hb hrobc hδ hS hm (isSymm_of_isHermitian_core hX_psd.isHermitian)
    hopt ((hasPSDUpperNuclearRIP_iff.mp hrip) _
      (posSemidef_projTangentPerp_sub_rankOneLift hX_psd hx₀))

/-- **Frobenius recovery bound in terms of `‖H_{T^\perp}‖₁` and `ε / m`**:
under the hypotheses of `lemma6_tangent_frobenius_bound` with unit `x₀` and `0 ≤ C₀`,
`‖X_hat - x₀ x₀ᵀ‖_F ≤ √((C₀ / c)² + 1) ‖H_{T^\perp}‖₁ + (2 / c) (ε / m)`. -/
theorem lemma7_frobenius_recovery_of_perp {a : Fin m → Fin n → ℝ} {x₀ : Fin n → ℝ}
    {S : Finset (Fin m)} {η ξ b : Fin m → ℝ} (hη_supp : ∀ i ∉ S, η i = 0) {ε : ℝ}
    (hξ_l1 : vecL1 ξ ≤ ε) (hb : ∀ i : Fin m, b i = (dotProduct (a i) x₀) ^ 2 + η i + ξ i)
    (hx₀ : dotProduct x₀ x₀ = 1) {s c C₀ : ℝ}
    (hrobc : HasTangentROBC a x₀ s c) (hc : 0 < c) (hC₀ : 0 ≤ C₀)
    (hS : (S.card : ℝ) ≤ s * (m : ℝ)) (hm : 0 < m)
    {X_hat : Matrix (Fin n) (Fin n) ℝ} (hX_symm : X_hat.IsSymm)
    (hopt : vecL1 (measureOp a X_hat - b) ≤ vecL1 (measureOp a (rankOneLift x₀) - b))
    (hrip_perp :
      (1 / (m : ℝ)) * measureL1 a (projTangentPerp x₀ (X_hat - rankOneLift x₀)) ≤
        C₀ * Matrix.traceNorm (projTangentPerp x₀ (X_hat - rankOneLift x₀))) :
    frobeniusNorm (X_hat - rankOneLift x₀) ≤
      Real.sqrt ((C₀ / c) ^ 2 + 1) *
        Matrix.traceNorm (projTangentPerp x₀ (X_hat - rankOneLift x₀)) +
        (2 / c) * (ε / (m : ℝ)) := by
  set H := X_hat - rankOneLift x₀
  have hH_symm : H.IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, hX_symm.eq, (isSymm_rankOneLift x₀).eq]
  have hT_le :=
    lemma6_tangent_frobenius_bound hη_supp hξ_l1 hb hrobc hc hS hm hX_symm hopt hrip_perp
  have hPerp_le := frobeniusNorm_le_traceNorm (isSymm_projTangentPerp hH_symm x₀)
  set t := Matrix.traceNorm (projTangentPerp x₀ H)
  set e := (2 / c) * (ε / (m : ℝ))
  set k := C₀ / c
  have ht : 0 ≤ t := Matrix.traceNorm_nonneg _
  have hε : 0 ≤ ε := (vecL1_nonneg ξ).trans hξ_l1
  have he : 0 ≤ e := by positivity
  have hk : 0 ≤ k := div_nonneg hC₀ (le_of_lt hc)
  have hk_le : k ≤ Real.sqrt (k ^ 2 + 1) := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _); rw [Real.sq_sqrt (by positivity)]; linarith [hk]
  have hT_sq := pow_le_pow_left₀ (frobeniusNorm_nonneg _) hT_le 2
  have hPerp_sq := pow_le_pow_left₀ (frobeniusNorm_nonneg _) hPerp_le 2
  have hsq : (frobeniusNorm H) ^ 2 ≤ (Real.sqrt (k ^ 2 + 1) * t + e) ^ 2 := by
    rw [frobeniusNorm_sq_eq_projTangent_add_projTangentPerp hx₀ H]
    calc (frobeniusNorm (projTangent x₀ H)) ^ 2 + (frobeniusNorm (projTangentPerp x₀ H)) ^ 2
        ≤ (k * t + e) ^ 2 + t ^ 2 := add_le_add hT_sq hPerp_sq
      _ = (Real.sqrt (k ^ 2 + 1)) ^ 2 * t ^ 2 + 2 * k * (t * e) + e ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; ring
      _ ≤ (Real.sqrt (k ^ 2 + 1)) ^ 2 * t ^ 2 +
            2 * Real.sqrt (k ^ 2 + 1) * (t * e) + e ^ 2 := by
          have hte : 0 ≤ t * e := mul_nonneg ht he; nlinarith
      _ = (Real.sqrt (k ^ 2 + 1) * t + e) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- **Deterministic Dual-Certificate Recovery** (negative-definite `Y` on `T^\perp` convention):
if `Y` satisfies `‖Y_T‖_F ≤ Δ`, `uᵀ Y u ≤ -c_R ‖u‖₂²` for all `u ⊥ x₀`, and
`-⟨H, Y⟩ ≤ ε / m`, and `c_R - Δ (C₀ / c) > 0`, then
`‖H_{T^\perp}‖₁ ≤ \frac{1 + 2 Δ / c}{c_R - Δ (C₀ / c)} \frac{ε}{m}`
and `‖X_hat - x₀ x₀ᵀ‖_F ≤ C_total * (ε / m)`. -/
theorem deterministic_recovery_of_robc_and_dualCertificate
    {a : Fin m → Fin n → ℝ} {x₀ : Fin n → ℝ} {S : Finset (Fin m)} {η ξ b : Fin m → ℝ}
    (hη_supp : ∀ i ∉ S, η i = 0) {ε : ℝ} (hξ_l1 : vecL1 ξ ≤ ε)
    (hb : ∀ i : Fin m, b i = (dotProduct (a i) x₀) ^ 2 + η i + ξ i)
    (hx₀ : dotProduct x₀ x₀ = 1) {s c C₀ Δ c_R : ℝ} (hrobc : HasTangentROBC a x₀ s c)
    (hc : 0 < c) (hC₀ : 0 ≤ C₀) (hΔ : 0 ≤ Δ)
    (hS : (S.card : ℝ) ≤ s * (m : ℝ)) (hm : 0 < m)
    {X_hat : Matrix (Fin n) (Fin n) ℝ} (hX_psd : X_hat.PosSemidef)
    (hopt : vecL1 (measureOp a X_hat - b) ≤ vecL1 (measureOp a (rankOneLift x₀) - b))
    (hrip_perp :
      (1 / (m : ℝ)) * measureL1 a (projTangentPerp x₀ (X_hat - rankOneLift x₀)) ≤
        C₀ * Matrix.traceNorm (projTangentPerp x₀ (X_hat - rankOneLift x₀)))
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY_T : frobeniusNorm (projTangent x₀ Y) ≤ Δ)
    (hY_perp : ∀ u : Fin n → ℝ,
      dotProduct u x₀ = 0 → dotProduct u (Y.mulVec u) ≤ -c_R * dotProduct u u)
    (hHY : -matInner (X_hat - rankOneLift x₀) Y ≤ ε / (m : ℝ))
    (hgap : 0 < c_R - Δ * (C₀ / c)) :
    Matrix.traceNorm (projTangentPerp x₀ (X_hat - rankOneLift x₀)) ≤
        ((1 + 2 * Δ / c) / (c_R - Δ * (C₀ / c))) * (ε / (m : ℝ)) ∧
      frobeniusNorm (X_hat - rankOneLift x₀) ≤
        (Real.sqrt ((C₀ / c) ^ 2 + 1) * ((1 + 2 * Δ / c) / (c_R - Δ * (C₀ / c))) + 2 / c) *
          (ε / (m : ℝ)) := by
  set H := X_hat - rankOneLift x₀
  have hX_symm : X_hat.IsSymm := isSymm_of_isHermitian_core hX_psd.isHermitian
  have hpairing_perp :
      matInner (projTangentPerp x₀ H) Y ≤ -c_R * Matrix.traceNorm (projTangentPerp x₀ H) :=
    matInner_le_of_posSemidef_of_quadForm_le_on_perp
      (posSemidef_projTangentPerp_sub_rankOneLift hX_psd hx₀)
      (projTangentPerp_mulVec_self hx₀ H) hY_perp
  have hdecomp : matInner H Y =
      matInner (projTangent x₀ H) (projTangent x₀ Y) + matInner (projTangentPerp x₀ H) Y := by
    rw [matInner_decomp hx₀ H Y, ← matInner_projTangentPerp_left x₀, projTangentPerp_idem hx₀]
  have hT_cs : |matInner (projTangent x₀ H) (projTangent x₀ Y)| ≤
      Δ * frobeniusNorm (projTangent x₀ H) := by
    calc |matInner (projTangent x₀ H) (projTangent x₀ Y)|
        ≤ frobeniusNorm (projTangent x₀ H) *
            frobeniusNorm (projTangent x₀ Y) := abs_matInner_le_frobeniusNorm _ _
      _ ≤ frobeniusNorm (projTangent x₀ H) * Δ :=
          mul_le_mul_of_nonneg_left hY_T (frobeniusNorm_nonneg _)
      _ = Δ * frobeniusNorm (projTangent x₀ H) := mul_comm _ _
  have hT_bound := lemma6_tangent_frobenius_bound hη_supp hξ_l1 hb hrobc hc hS hm hX_symm hopt
    hrip_perp
  have h1 : c_R * Matrix.traceNorm (projTangentPerp x₀ H) ≤
      Δ * frobeniusNorm (projTangent x₀ H) + ε / (m : ℝ) := by
    linarith [le_abs_self (matInner (projTangent x₀ H) (projTangent x₀ Y))]
  have h2 : (c_R - Δ * (C₀ / c)) * Matrix.traceNorm (projTangentPerp x₀ H) ≤
      (1 + 2 * Δ / c) * (ε / (m : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hT_bound hΔ
    have hid : Δ * ((C₀ / c) * Matrix.traceNorm (projTangentPerp x₀ H) +
        (2 / c) * (ε / (m : ℝ))) =
      Δ * (C₀ / c) * Matrix.traceNorm (projTangentPerp x₀ H) +
        (2 * Δ / c) * (ε / (m : ℝ)) := by ring
    linarith
  have hperp_final : Matrix.traceNorm (projTangentPerp x₀ H) ≤
      ((1 + 2 * Δ / c) / (c_R - Δ * (C₀ / c))) * (ε / (m : ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hgap]; exact h2
  refine ⟨hperp_final, ?_⟩
  have hrec := lemma7_frobenius_recovery_of_perp hη_supp hξ_l1 hb hx₀ hrobc hc hC₀ hS hm hX_symm
    hopt hrip_perp
  linarith [mul_le_mul_of_nonneg_left hperp_final (Real.sqrt_nonneg ((C₀ / c) ^ 2 + 1))]

/-- Subgradient dual-certificate pairing bound: if `y : Fin m → ℝ` satisfies
`y i * η i = -κ * |η i|` on `S` and `|y i| ≤ κ` for all `i`, then for any `X_hat` with
`‖\mathcal{A}(X_hat) - b‖₁ ≤ ‖\mathcal{A}(X₀) - b‖₁`,
`⟨X_hat - X₀, \mathcal{A}^*(y)⟩ ≤ 2 κ ‖ξ‖₁`. -/
theorem matInner_measureAdjoint_le_two_mul_vecL1_of_subgradient
    {a : Fin m → Fin n → ℝ} {x₀ : Fin n → ℝ} {S : Finset (Fin m)} {η ξ b : Fin m → ℝ}
    (hη_supp : ∀ i ∉ S, η i = 0) (hb : ∀ i : Fin m, b i = (dotProduct (a i) x₀) ^ 2 + η i + ξ i)
    {X_hat : Matrix (Fin n) (Fin n) ℝ}
    (hopt : vecL1 (measureOp a X_hat - b) ≤ vecL1 (measureOp a (rankOneLift x₀) - b))
    {y : Fin m → ℝ} {κ : ℝ} (hy_S : ∀ i ∈ S, y i * η i = -κ * |η i|)
    (hy_bound : ∀ i : Fin m, |y i| ≤ κ) :
    matInner (X_hat - rankOneLift x₀) (measureAdjoint a y) ≤ 2 * κ * vecL1 ξ := by
  set H := X_hat - rankOneLift x₀
  rw [← dotProduct_measureOp_eq_matInner_measureAdjoint]
  by_cases hm0 : 0 < m
  · let i₀ : Fin m := ⟨0, hm0⟩
    have hκ : 0 ≤ κ := (abs_nonneg (y i₀)).trans (hy_bound i₀)
    have h1 : vecL1 (measureOp a H - η - ξ) ≤ vecL1 η + vecL1 ξ := by
      have hL := p_measureOp_sub_b hb X_hat
      have hR : vecL1 (measureOp a (rankOneLift x₀) - b) = vecL1 (η + ξ) := by
        rw [p_measureOp_rankOneLift_sub_b hb, vecL1_neg]
      rw [hL, hR] at hopt; exact hopt.trans (vecL1_add_le η ξ)
    have hpoint (i : Fin m) :
        κ * |η i| + y i * (measureOp a H i - ξ i) ≤
          κ * |(measureOp a H - η - ξ) i| := by
      have hyη : y i * η i = -κ * |η i| := by
        by_cases hi : i ∈ S
        · exact hy_S i hi
        · simp [hη_supp i hi]
      have hrew : κ * |η i| + y i * (measureOp a H i - ξ i) =
          y i * (measureOp a H - η - ξ) i := by simp only [Pi.sub_apply]; linarith
      rw [hrew]
      calc y i * (measureOp a H - η - ξ) i
          ≤ |y i * (measureOp a H - η - ξ) i| := le_abs_self _
        _ = |y i| * |(measureOp a H - η - ξ) i| := abs_mul _ _
        _ ≤ κ * |(measureOp a H - η - ξ) i| :=
            mul_le_mul_of_nonneg_right (hy_bound i) (abs_nonneg _)
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpoint i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← vecL1_def] at hsum
    have hξ_dot : ∑ i : Fin m, y i * ξ i ≤ κ * vecL1 ξ := by
      rw [vecL1_def, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      calc y i * ξ i ≤ |y i * ξ i| := le_abs_self _
        _ = |y i| * |ξ i| := abs_mul _ _
        _ ≤ κ * |ξ i| := mul_le_mul_of_nonneg_right (hy_bound i) (abs_nonneg _)
    have hdot_split : dotProduct (measureOp a H) y =
        (∑ i : Fin m, y i * (measureOp a H i - ξ i)) + ∑ i : Fin m, y i * ξ i := by
      simp only [dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [mul_le_mul_of_nonneg_left h1 hκ]
  · have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0; subst hm_eq
    simp [dotProduct, vecL1_def]

/-- **Core Recovery Lemma** (`Lemma 6` at `Adversarial_PhaseLift.tex:985`, Section 5.1):
under `s`-ROBC with constant `c`, one-sided upper nuclear-norm RIP with constant `1 + δ`, and an
inexact dual certificate `Y = \mathcal{A}^*(y)` with `Y_{T^\perp} ⪰ lam₀ I_{T^\perp}`,
`‖Y_T‖_F ≤ Δ`, `yᵢ ηᵢ = -\frac{9 - β₀}{m} |ηᵢ|` on `S`, and `|yᵢ| ≤ \frac{9 - β₀}{m}`, if
`Ω := lam₀ \frac{c}{1 + δ} - Δ > 0`, then any `X_hat ⪰ 0` with
`‖\mathcal{A}(X_hat) - b‖₁ ≤ ‖\mathcal{A}(X₀) - b‖₁` satisfies
`‖X_hat - x₀ x₀ᵀ‖_F ≤ C₀ \frac{‖ξ‖₁}{m}` with
`C₀ = \frac{(18 - 2 β₀ + 2 lam₀)(1 + Δ / lam₀)}{Ω} + \frac{18 - 2 β₀}{lam₀}`. -/
theorem lemma6_core_recovery {a : Fin m → Fin n → ℝ} {x₀ : Fin n → ℝ} {S : Finset (Fin m)}
    {η ξ b : Fin m → ℝ} (hη_supp : ∀ i ∉ S, η i = 0)
    (hb : ∀ i : Fin m, b i = (dotProduct (a i) x₀) ^ 2 + η i + ξ i)
    (hx₀ : dotProduct x₀ x₀ = 1) {s c δ lam₀ Δ β₀ : ℝ}
    (hrobc : HasTangentROBC a x₀ s c) (hδ : 0 ≤ δ) (hlam₀ : 0 < lam₀) (hΔ : 0 ≤ Δ)
    (hS : (S.card : ℝ) ≤ s * (m : ℝ)) (hm : 0 < m)
    {X_hat : Matrix (Fin n) (Fin n) ℝ} (hX_psd : X_hat.PosSemidef)
    (hopt : vecL1 (measureOp a X_hat - b) ≤ vecL1 (measureOp a (rankOneLift x₀) - b))
    (hrip_perp :
      (1 / (m : ℝ)) * measureL1 a (projTangentPerp x₀ (X_hat - rankOneLift x₀)) ≤
        (1 + δ) * Matrix.traceNorm (projTangentPerp x₀ (X_hat - rankOneLift x₀)))
    {y : Fin m → ℝ} (hy_S : ∀ i ∈ S, y i * η i = -((9 - β₀) / (m : ℝ)) * |η i|)
    (hy_bound : ∀ i : Fin m, |y i| ≤ (9 - β₀) / (m : ℝ))
    (hY_T : frobeniusNorm (projTangent x₀ (measureAdjoint a y)) ≤ Δ)
    (hY_perp : ∀ u : Fin n → ℝ,
      dotProduct u x₀ = 0 →
        lam₀ * dotProduct u u ≤ dotProduct u ((measureAdjoint a y).mulVec u))
    (hΩ : 0 < lam₀ * (c / (1 + δ)) - Δ) :
    frobeniusNorm (X_hat - rankOneLift x₀) ≤
      (((18 - 2 * β₀ + 2 * lam₀) * (1 + Δ / lam₀)) / (lam₀ * (c / (1 + δ)) - Δ) +
        (18 - 2 * β₀) / lam₀) * (vecL1 ξ / (m : ℝ)) := by
  set H := X_hat - rankOneLift x₀
  set Y := measureAdjoint a y
  set κ := (9 - β₀) / (m : ℝ)
  set Ω := lam₀ * (c / (1 + δ)) - Δ
  have hX_symm : X_hat.IsSymm := isSymm_of_isHermitian_core hX_psd.isHermitian
  have hH_symm : H.IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, hX_symm.eq, (isSymm_rankOneLift x₀).eq]
  have hHY : matInner H Y ≤ 2 * κ * vecL1 ξ :=
    matInner_measureAdjoint_le_two_mul_vecL1_of_subgradient hη_supp hb hopt hy_S hy_bound
  have hpairing_perp :
      lam₀ * Matrix.traceNorm (projTangentPerp x₀ H) ≤ matInner (projTangentPerp x₀ H) Y :=
    matInner_ge_of_posSemidef_of_quadForm_ge_on_perp
      (posSemidef_projTangentPerp_sub_rankOneLift hX_psd hx₀)
      (projTangentPerp_mulVec_self hx₀ H) hY_perp
  have hdecomp : matInner H Y =
      matInner (projTangent x₀ H) (projTangent x₀ Y) + matInner (projTangentPerp x₀ H) Y := by
    rw [matInner_decomp hx₀ H Y, ← matInner_projTangentPerp_left x₀, projTangentPerp_idem hx₀]
  have hT_cs : |matInner (projTangent x₀ H) (projTangent x₀ Y)| ≤
      Δ * frobeniusNorm (projTangent x₀ H) := by
    calc |matInner (projTangent x₀ H) (projTangent x₀ Y)|
        ≤ frobeniusNorm (projTangent x₀ H) *
            frobeniusNorm (projTangent x₀ Y) := abs_matInner_le_frobeniusNorm _ _
      _ ≤ frobeniusNorm (projTangent x₀ H) * Δ :=
          mul_le_mul_of_nonneg_left hY_T (frobeniusNorm_nonneg _)
      _ = Δ * frobeniusNorm (projTangent x₀ H) := mul_comm _ _
  have hPerp_le_T : lam₀ * Matrix.traceNorm (projTangentPerp x₀ H) ≤
      Δ * frobeniusNorm (projTangent x₀ H) + 2 * κ * vecL1 ξ := by
    linarith [neg_le_abs (matInner (projTangent x₀ H) (projTangent x₀ Y))]
  have hcone := lemma7_norm_cone_bound hη_supp hb hrobc hδ hS hm hX_symm hopt hrip_perp
  have hΩ_HT : Ω * frobeniusNorm (projTangent x₀ H) ≤
      (18 - 2 * β₀ + 2 * lam₀) * (vecL1 ξ / (m : ℝ)) := by
    have hmul_cone := mul_le_mul_of_nonneg_left hcone (le_of_lt hlam₀)
    have hrew : lam₀ * ((2 / (m : ℝ)) * vecL1 ξ + Matrix.traceNorm (projTangentPerp x₀ H)) +
        2 * κ * vecL1 ξ =
      lam₀ * Matrix.traceNorm (projTangentPerp x₀ H) +
        (18 - 2 * β₀ + 2 * lam₀) * (vecL1 ξ / (m : ℝ)) := by simp only [κ]; ring
    have hΩ_expand : Ω * frobeniusNorm (projTangent x₀ H) =
        lam₀ * ((c / (1 + δ)) * frobeniusNorm (projTangent x₀ H)) -
          Δ * frobeniusNorm (projTangent x₀ H) := by simp only [Ω]; ring
    linarith
  have hHT_bound : frobeniusNorm (projTangent x₀ H) ≤
      ((18 - 2 * β₀ + 2 * lam₀) / Ω) * (vecL1 ξ / (m : ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hΩ]; exact hΩ_HT
  have hPerp_div : Matrix.traceNorm (projTangentPerp x₀ H) ≤
      (Δ / lam₀) * frobeniusNorm (projTangent x₀ H) +
        ((18 - 2 * β₀) / lam₀) * (vecL1 ξ / (m : ℝ)) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀' hlam₀]
    have hrew : 2 * κ * vecL1 ξ = (18 - 2 * β₀) * (vecL1 ξ / (m : ℝ)) := by simp only [κ]; ring
    linarith
  have hH_tri : frobeniusNorm H ≤
      frobeniusNorm (projTangent x₀ H) + Matrix.traceNorm (projTangentPerp x₀ H) := by
    calc frobeniusNorm H
        = frobeniusNorm (projTangent x₀ H + projTangentPerp x₀ H) := by
          rw [add_projTangent_projTangentPerp]
      _ ≤ frobeniusNorm (projTangent x₀ H) +
            frobeniusNorm (projTangentPerp x₀ H) := frobeniusNorm_add_le _ _
      _ ≤ frobeniusNorm (projTangent x₀ H) + Matrix.traceNorm (projTangentPerp x₀ H) :=
          add_le_add_right (frobeniusNorm_le_traceNorm (isSymm_projTangentPerp hH_symm x₀)) _
  have hmul_HT := mul_le_mul_of_nonneg_left hHT_bound (by positivity : 0 ≤ 1 + Δ / lam₀)
  calc frobeniusNorm H
      ≤ (1 + Δ / lam₀) * (((18 - 2 * β₀ + 2 * lam₀) / Ω) * (vecL1 ξ / (m : ℝ))) +
          ((18 - 2 * β₀) / lam₀) * (vecL1 ξ / (m : ℝ)) := by linarith
    _ = (((18 - 2 * β₀ + 2 * lam₀) * (1 + Δ / lam₀)) / Ω +
          (18 - 2 * β₀) / lam₀) * (vecL1 ξ / (m : ℝ)) := by ring

/-- **Core Recovery Lemma from PSD upper nuclear RIP** (`Lemma 6` direct form): assumes
`HasPSDUpperNuclearRIP a (1 + δ)` (Eq. (32)) directly instead of only on `H_{T^\perp}`. -/
theorem lemma6_core_recovery_of_hasPSDUpperNuclearRIP {a : Fin m → Fin n → ℝ} {x₀ : Fin n → ℝ}
    {S : Finset (Fin m)} {η ξ b : Fin m → ℝ} (hη_supp : ∀ i ∉ S, η i = 0)
    (hb : ∀ i : Fin m, b i = (dotProduct (a i) x₀) ^ 2 + η i + ξ i)
    (hx₀ : dotProduct x₀ x₀ = 1) {s c δ lam₀ Δ β₀ : ℝ}
    (hrobc : HasTangentROBC a x₀ s c) (hδ : 0 ≤ δ) (hlam₀ : 0 < lam₀) (hΔ : 0 ≤ Δ)
    (hS : (S.card : ℝ) ≤ s * (m : ℝ)) (hm : 0 < m)
    {X_hat : Matrix (Fin n) (Fin n) ℝ} (hX_psd : X_hat.PosSemidef)
    (hopt : vecL1 (measureOp a X_hat - b) ≤ vecL1 (measureOp a (rankOneLift x₀) - b))
    (hrip : HasPSDUpperNuclearRIP a (1 + δ))
    {y : Fin m → ℝ} (hy_S : ∀ i ∈ S, y i * η i = -((9 - β₀) / (m : ℝ)) * |η i|)
    (hy_bound : ∀ i : Fin m, |y i| ≤ (9 - β₀) / (m : ℝ))
    (hY_T : frobeniusNorm (projTangent x₀ (measureAdjoint a y)) ≤ Δ)
    (hY_perp : ∀ u : Fin n → ℝ,
      dotProduct u x₀ = 0 →
        lam₀ * dotProduct u u ≤ dotProduct u ((measureAdjoint a y).mulVec u))
    (hΩ : 0 < lam₀ * (c / (1 + δ)) - Δ) :
    frobeniusNorm (X_hat - rankOneLift x₀) ≤
      (((18 - 2 * β₀ + 2 * lam₀) * (1 + Δ / lam₀)) / (lam₀ * (c / (1 + δ)) - Δ) +
        (18 - 2 * β₀) / lam₀) * (vecL1 ξ / (m : ℝ)) :=
  lemma6_core_recovery hη_supp hb hx₀ hrobc hδ hlam₀ hΔ hS hm hX_psd hopt
    ((hasPSDUpperNuclearRIP_iff.mp hrip) _
      (posSemidef_projTangentPerp_sub_rankOneLift hX_psd hx₀))
    hy_S hy_bound hY_T hY_perp hΩ

/-- **Noiseless Exact Recovery Corollary**: when dense noise vanishes (`ξ = 0`),
`deterministic_recovery_of_robc_and_dualCertificate` yields exact recovery
`X_hat = x₀ x₀ᵀ`. -/
theorem exact_recovery_of_robc_and_dualCertificate
    {a : Fin m → Fin n → ℝ} {x₀ : Fin n → ℝ} {S : Finset (Fin m)} {η b : Fin m → ℝ}
    (hη_supp : ∀ i ∉ S, η i = 0)
    (hb : ∀ i : Fin m, b i = (dotProduct (a i) x₀) ^ 2 + η i)
    (hx₀ : dotProduct x₀ x₀ = 1) {s c C₀ Δ c_R : ℝ} (hrobc : HasTangentROBC a x₀ s c)
    (hc : 0 < c) (hC₀ : 0 ≤ C₀) (hΔ : 0 ≤ Δ)
    (hS : (S.card : ℝ) ≤ s * (m : ℝ)) (hm : 0 < m)
    {X_hat : Matrix (Fin n) (Fin n) ℝ} (hX_psd : X_hat.PosSemidef)
    (hopt : vecL1 (measureOp a X_hat - b) ≤ vecL1 (measureOp a (rankOneLift x₀) - b))
    (hrip_perp :
      (1 / (m : ℝ)) * measureL1 a (projTangentPerp x₀ (X_hat - rankOneLift x₀)) ≤
        C₀ * Matrix.traceNorm (projTangentPerp x₀ (X_hat - rankOneLift x₀)))
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY_T : frobeniusNorm (projTangent x₀ Y) ≤ Δ)
    (hY_perp : ∀ u : Fin n → ℝ,
      dotProduct u x₀ = 0 → dotProduct u (Y.mulVec u) ≤ -c_R * dotProduct u u)
    (hHY : -matInner (X_hat - rankOneLift x₀) Y ≤ 0)
    (hgap : 0 < c_R - Δ * (C₀ / c)) :
    X_hat = rankOneLift x₀ := by
  have hb' : ∀ i : Fin m, b i = (dotProduct (a i) x₀) ^ 2 + η i + (0 : Fin m → ℝ) i :=
    fun i ↦ by simpa using hb i
  have hξ_l1 : vecL1 (0 : Fin m → ℝ) ≤ 0 := by simp [vecL1_def]
  have hHY' : -matInner (X_hat - rankOneLift x₀) Y ≤ (0 : ℝ) / (m : ℝ) := by simpa using hHY
  have hrec := (deterministic_recovery_of_robc_and_dualCertificate hη_supp hξ_l1 hb' hx₀ hrobc hc
    hC₀ hΔ hS hm hX_psd hopt hrip_perp hY_T hY_perp hHY' hgap).2
  rw [zero_div, mul_zero] at hrec
  exact sub_eq_zero.mp (frobeniusNorm_eq_zero_iff.mp
    (le_antisymm hrec (frobeniusNorm_nonneg _)))

end Papers.arxiv_2311_13219
end
