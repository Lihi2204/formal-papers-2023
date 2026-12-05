module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro H. G. Lugão, Renato Portugal,
   "Quantum search by continuous-time quantum walk on t-designs", arXiv:2310.14141 (v1),
   https://arxiv.org/abs/2310.14141v1, DOI: https://doi.org/10.1007/s11128-024-04355-4. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14141.SamePartSecular

/-!
# Quantum Search on Symmetric `t`-Designs: Same-Part Search Bounds (Arbitrary `m`)

Formalizes the spectral row balance, optimal coupling `γ`, exact second-order resolvent sum `S₂`,
and uniform `O(√(m / v))` runtime and success-probability approximation bounds for `m` marked
vertices in the same part (`2 * m ≤ v`) in Section 3.2 ("All marked vertices are in the same
part", `sn-article.tex:445–462, 472–476`) of Lugão and Portugal (arXiv:2310.14141v1).

## Main declarations

- `Papers.arxiv_2310_14141.isSpectrallyRowBalanced_samePart`
- `samePartGamma`, `samePartGamma_def`, `samePartGamma_eq_split`, `samePartGamma_pos`
- `samePartSumTwo`, `samePartSumTwo_def`, `samePartSumTwo_pos`
- `sum_samePartWeights_div_samePartGamma_eq_one`, `sum_samePartWeights_div_sq_eq`
- `samePart_eps_eq`, `samePartGamma_mul_pred_eq`, `abs_samePartGamma_mul_pred_sub_one_le`
- `sub_sqrt_replication_sub_pairCount_ge`, `samePart_gap_ge`
- `samePartSumTwo_mul_pred_sq_eq`, `abs_samePartSumTwo_mul_pred_sq_sub_le`
- `samePart_eps_bounds`, `abs_samePart_tOpt_sub_le`, `abs_samePart_eps_sq_div_mu0_sub_le`
- `abs_searchSuccessProb_samePart_tOpt_sub_le`, `abs_searchSuccessProb_samePart_tLead_sub_le`

## Source correspondence

Corresponds to the parameter derivation, optimal time `t_{\mathrm{opt}}`, and success
probability `p_{\mathrm{succ}} = k / (k + 1) + O(√(m / v))` in Section 3.2
(`sn-article.tex:445–462, 472–476`) of `sn-article.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_14141

open scoped Finset Matrix ComplexConjugate

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i := by
  rcases i with ⟨_ | _ | _ | n, hn⟩; exacts [h0, h1, h2, by omega]

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by
  rcases i with ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

private lemma sqrt_six_lt : Real.sqrt 6 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

private lemma sqrt_two_le : Real.sqrt 2 ≤ 3 / 2 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private lemma designSpectralProj_samePart_apply {V : Type*} [DecidableEq V]
    (B : Finset (Finset V)) (t v k l : ℕ) {w w' : V ⊕ B} (hsame : w.isLeft = w'.isLeft) :
    designSpectralProj V B t v k l 0 w w' = (2 * (v : ℝ))⁻¹ ∧
      designSpectralProj V B t v k l 1 w w' =
        (2 : ℝ)⁻¹ * ((if w = w' then 1 else 0) - (v : ℝ)⁻¹) ∧
      designSpectralProj V B t v k l 2 w w' =
        (2 : ℝ)⁻¹ * ((if w = w' then 1 else 0) - (v : ℝ)⁻¹) ∧
      designSpectralProj V B t v k l 3 w w' = (2 * (v : ℝ))⁻¹ := by
  rcases w with p₁ | β₁ <;> rcases w' with p₂ | β₂ <;> simp_all [designSpectralProj_zero,
    designSpectralProj_one, designSpectralProj_two, designSpectralProj_three]

private lemma mid_pair_sum_one {k r lam2 : ℝ} (hdiff : 0 ≤ r - lam2)
    (hden : 0 < k ^ 2 - r + lam2) (hlt : Real.sqrt (r - lam2) < k) :
    (k - Real.sqrt (r - lam2))⁻¹ + (k + Real.sqrt (r - lam2))⁻¹ =
      2 * k / (k ^ 2 - r + lam2) := by
  set s := Real.sqrt (r - lam2)
  have h1 : k - s ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have h2 : k + s ≠ 0 := by linarith [Real.sqrt_nonneg (r - lam2)]
  have hds : k ^ 2 - s ^ 2 = k ^ 2 - r + lam2 := by rw [Real.sq_sqrt hdiff]; ring
  rw [← hds]; field_simp [h1, h2, (hds ▸ hden.ne' : k ^ 2 - s ^ 2 ≠ 0)]; ring

private lemma mid_pair_sum_two {k r lam2 : ℝ} (hdiff : 0 ≤ r - lam2)
    (hden : 0 < k ^ 2 - r + lam2) (hlt : Real.sqrt (r - lam2) < k) :
    ((k - Real.sqrt (r - lam2)) ^ 2)⁻¹ + ((k + Real.sqrt (r - lam2)) ^ 2)⁻¹ =
      2 * (k ^ 2 + r - lam2) / (k ^ 2 - r + lam2) ^ 2 := by
  set s := Real.sqrt (r - lam2)
  have h1 : k - s ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have h2 : k + s ≠ 0 := by linarith [Real.sqrt_nonneg (r - lam2)]
  have hds : k ^ 2 - s ^ 2 = k ^ 2 - r + lam2 := by rw [Real.sq_sqrt hdiff]; ring
  have hns : k ^ 2 + s ^ 2 = k ^ 2 + r - lam2 := by rw [Real.sq_sqrt hdiff]; ring
  rw [← hds, ← hns]; field_simp [h1, h2, (hds ▸ hden.ne' : k ^ 2 - s ^ 2 ≠ 0)]; ring

private lemma design_real_facts {V : Type*} [Fintype V] {t v k l : ℕ} {B : Finset (Finset V)}
    (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l) (hsym : #B = v) :
    3 ≤ v ∧ 2 ≤ k ∧ 0 < (k : ℝ) ∧ 0 < (v : ℝ) ∧
      0 ≤ (designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ) ∧
      0 < (k : ℝ) ^ 2 - (designReplication t v k l : ℝ) + (designPairCount t v k l : ℝ) ∧
      Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) < (k : ℝ) := by
  have ⟨hk2, hv3⟩ := symmetric_two_le_blockSize ht htv hB hsym
  have hsq := symmetric_sq_sub_eq ht htv hB hsym
  have hr := symmetric_replication_eq_blockSize ht htv hB hsym
  have hpair := symmetric_pairCount_pos_and_lt ht htv hB hsym
  refine ⟨hv3, hk2, Nat.cast_pos.mpr (by omega), Nat.cast_pos.mpr (by omega), ?_, ?_, hsq.2.2⟩
  · rw [hr]; exact sub_nonneg.mpr (Nat.cast_le.mpr hpair.2.le)
  · linarith [hsq.2.1]

/-! ### 3. Row Balance, Optimal Coupling, Exact `S₂`, and Uniform Approximation Bounds -/

section SamePartSearchBounds

/-- Spectral row balance of `designSpectralProj` on any same-part `m`-subset `W` (`m ≤ v`). -/
theorem isSpectrallyRowBalanced_samePart {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l m : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) {W : Finset (V ⊕ B)}
    (hW_part : InSamePart W) (hW_card : #W = m) (hmv : m ≤ v) :
    IsSpectrallyRowBalanced (designSpectralProj V B t v k l) W (samePartWeights v m) := by
  have hv3 := (symmetric_two_le_blockSize ht htv hB hsym).2
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [isSpectrallyRowBalanced_def]
  refine ⟨samePartWeights_nonneg hmv, fun i w ↦ ?_⟩
  have hconst : ∀ {a : Fin 4}, (∀ w' : W, designSpectralProj V B t v k l a w.1 w'.1 =
      (2 * (v : ℝ))⁻¹) → ∑ w' : W, designSpectralProj V B t v k l a w.1 w'.1 =
      (m : ℝ) / (2 * v) := fun h ↦ by
    simp_rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hW_card, nsmul_eq_mul]; ring
  have hmid : ∀ {a : Fin 4}, (∀ w' : W, designSpectralProj V B t v k l a w.1 w'.1 =
      (2 : ℝ)⁻¹ * ((if w.1 = w'.1 then 1 else 0) - (v : ℝ)⁻¹)) →
      ∑ w' : W, designSpectralProj V B t v k l a w.1 w'.1 = ((v : ℝ) - m) / (2 * v) := fun h ↦ by
    simp_rw [h, ← Subtype.ext_iff]
    simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hW_card,
      nsmul_eq_mul]
    field_simp [hv_ne]
  induction i using fin4_cases
  · rw [samePartWeights_zero]
    exact hconst fun w' ↦ (designSpectralProj_samePart_apply B t v k l
      (hW_part.isLeft_eq w.2 w'.2)).1
  · rw [samePartWeights_one]
    exact hmid fun w' ↦ (designSpectralProj_samePart_apply B t v k l
      (hW_part.isLeft_eq w.2 w'.2)).2.1
  · rw [samePartWeights_two]
    exact hmid fun w' ↦ (designSpectralProj_samePart_apply B t v k l
      (hW_part.isLeft_eq w.2 w'.2)).2.2.1
  · rw [samePartWeights_three]
    exact hconst fun w' ↦ (designSpectralProj_samePart_apply B t v k l
      (hW_part.isLeft_eq w.2 w'.2)).2.2.2

/-- Optimal coupling `γ` for `m` marked vertices in the same part (`sn-article.tex:447`). -/
noncomputable def samePartGamma (v k r lam2 m : ℝ) : ℝ :=
  ((4 * v - 3 * m) * k ^ 2 + m * (lam2 - r)) / (4 * k * v * (k ^ 2 - r + lam2))

/-- Definitional unfolding of `samePartGamma`. -/
theorem samePartGamma_def (v k r lam2 m : ℝ) :
    samePartGamma v k r lam2 m =
      ((4 * v - 3 * m) * k ^ 2 + m * (lam2 - r)) / (4 * k * v * (k ^ 2 - r + lam2)) := by rfl

/-- Exact second-order resolvent sum `S₂` for `m` marked vertices in the same part. -/
noncomputable def samePartSumTwo (v k r lam2 m : ℝ) : ℝ :=
  ((v - m) / v) * ((k ^ 2 + r - lam2) / (k ^ 2 - r + lam2) ^ 2) + m / (8 * v * k ^ 2)

/-- Definitional unfolding of `samePartSumTwo`. -/
theorem samePartSumTwo_def (v k r lam2 m : ℝ) :
    samePartSumTwo v k r lam2 m =
      ((v - m) / v) * ((k ^ 2 + r - lam2) / (k ^ 2 - r + lam2) ^ 2) + m / (8 * v * k ^ 2) := by rfl

/-- Split algebraic form `((v - m)/v)(k/(k² - r + λ₂)) + m/(4vk)` of `samePartGamma`. -/
theorem samePartGamma_eq_split {v k r lam2 m : ℝ} (hv : v ≠ 0) (hk : k ≠ 0)
    (hden : k ^ 2 - r + lam2 ≠ 0) :
    samePartGamma v k r lam2 m =
      ((v - m) / v) * (k / (k ^ 2 - r + lam2)) + m / (4 * v * k) := by
  rw [samePartGamma_def]; field_simp [hv, hk, hden]; ring

/-- Positivity of `samePartGamma` for `1 ≤ m ≤ v`. -/
theorem samePartGamma_pos {V : Type*} [Fintype V] {t v k l m : ℕ} {B : Finset (Finset V)}
    (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l) (hsym : #B = v)
    (hm : 1 ≤ m) (hmv : m ≤ v) :
    0 < samePartGamma v k (designReplication t v k l) (designPairCount t v k l) m := by
  obtain ⟨_, _, hk_pos, hv_pos, _, hden, _⟩ := design_real_facts ht htv hB hsym
  rw [samePartGamma_eq_split hv_pos.ne' hk_pos.ne' hden.ne']
  have h1 : 0 ≤ ((v : ℝ) - m) / v * (k / ((k : ℝ) ^ 2 - designReplication t v k l +
      designPairCount t v k l)) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hmv)) hv_pos.le)
      (div_nonneg hk_pos.le hden.le)
  have h2 : 0 < (m : ℝ) / (4 * (v : ℝ) * (k : ℝ)) :=
    div_pos (Nat.cast_pos.mpr hm) (mul_pos (mul_pos (by norm_num) hv_pos) hk_pos)
  linarith

/-- Positivity of `samePartSumTwo` for `1 ≤ m ≤ v`. -/
theorem samePartSumTwo_pos {V : Type*} [Fintype V] {t v k l m : ℕ} {B : Finset (Finset V)}
    (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l) (hsym : #B = v)
    (hm : 1 ≤ m) (hmv : m ≤ v) :
    0 < samePartSumTwo v k (designReplication t v k l) (designPairCount t v k l) m := by
  obtain ⟨_, _, hk_pos, hv_pos, hdiff, _, _⟩ := design_real_facts ht htv hB hsym
  rw [samePartSumTwo_def]
  have hnum : 0 ≤ (k : ℝ) ^ 2 + designReplication t v k l - designPairCount t v k l := by
    linarith [hdiff, sq_nonneg (k : ℝ)]
  have h1 : 0 ≤ ((v : ℝ) - m) / v * (((k : ℝ) ^ 2 + designReplication t v k l -
      designPairCount t v k l) / ((k : ℝ) ^ 2 - designReplication t v k l +
        designPairCount t v k l) ^ 2) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hmv)) hv_pos.le)
      (div_nonneg hnum (sq_nonneg _))
  have h2 : 0 < (m : ℝ) / (8 * (v : ℝ) * (k : ℝ) ^ 2) :=
    div_pos (Nat.cast_pos.mpr hm) (mul_pos (mul_pos (by norm_num) hv_pos) (sq_pos_of_pos hk_pos))
  linarith

private lemma sum_samePartWeights_div_eq_gamma {V : Type*} [Fintype V] {t v k l m : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) :
    ∑ j : Fin 3, samePartWeights v m j.succ /
        (designEigenvalue t v k l 0 - designEigenvalue t v k l j.succ) =
      samePartGamma v k (designReplication t v k l) (designPairCount t v k l) m := by
  obtain ⟨_, _, hk_pos, hv_pos, hdiff, hden, hlt⟩ := design_real_facts ht htv hB hsym
  rw [Fin.sum_univ_three, show (Fin.succ 0 : Fin 4) = 1 from rfl,
    show (Fin.succ 1 : Fin 4) = 2 from rfl, show (Fin.succ 2 : Fin 4) = 3 from rfl]
  simp only [samePartWeights_one, samePartWeights_two, samePartWeights_three,
    designEigenvalue_zero, designEigenvalue_one, designEigenvalue_two, designEigenvalue_three,
    sub_neg_eq_add]
  have hmid := mid_pair_sum_one hdiff hden hlt
  simp only [div_eq_mul_inv] at hmid ⊢
  rw [show (k : ℝ) + (k : ℝ) = 2 * (k : ℝ) by ring,
    show ((v : ℝ) - m) * (2 * (v : ℝ))⁻¹ * ((k : ℝ) - Real.sqrt _)⁻¹ +
      ((v : ℝ) - m) * (2 * (v : ℝ))⁻¹ * ((k : ℝ) + Real.sqrt _)⁻¹ =
      ((v : ℝ) - m) * (2 * (v : ℝ))⁻¹ *
        (((k : ℝ) - Real.sqrt _)⁻¹ + ((k : ℝ) + Real.sqrt _)⁻¹) by ring,
    hmid, samePartGamma_eq_split hv_pos.ne' hk_pos.ne' hden.ne']
  field_simp [hv_pos.ne', hk_pos.ne', hden.ne']; ring

/-- Optimality condition `∑ j, μ_{j+1} / (γ (φ_0 - φ_{j+1})) = 1` for `γ = samePartGamma`. -/
theorem sum_samePartWeights_div_samePartGamma_eq_one {V : Type*} [Fintype V] {t v k l m : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) (hm : 1 ≤ m) (hmv : m ≤ v) :
    let γ := samePartGamma v k (designReplication t v k l) (designPairCount t v k l) m
    ∑ j : Fin 3, samePartWeights v m j.succ /
        (γ * (designEigenvalue t v k l 0 - designEigenvalue t v k l j.succ)) = 1 := by
  intro γ
  have hγ_pos := samePartGamma_pos ht htv hB hsym hm hmv
  calc ∑ j : Fin 3, samePartWeights v m j.succ /
        (γ * (designEigenvalue t v k l 0 - designEigenvalue t v k l j.succ))
      = γ⁻¹ * ∑ j : Fin 3, samePartWeights v m j.succ /
          (designEigenvalue t v k l 0 - designEigenvalue t v k l j.succ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    _ = γ⁻¹ * γ := by rw [sum_samePartWeights_div_eq_gamma ht htv hB hsym]
    _ = 1 := inv_mul_cancel₀ hγ_pos.ne'

/-- Exact evaluation of `∑ j, μ_{j+1} / (φ_0 - φ_{j+1})²` as `samePartSumTwo`. -/
theorem sum_samePartWeights_div_sq_eq {V : Type*} [Fintype V] {t v k l m : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) :
    ∑ j : Fin 3, samePartWeights v m j.succ /
        (designEigenvalue t v k l 0 - designEigenvalue t v k l j.succ) ^ 2 =
      samePartSumTwo v k (designReplication t v k l) (designPairCount t v k l) m := by
  obtain ⟨_, _, hk_pos, hv_pos, hdiff, hden, hlt⟩ := design_real_facts ht htv hB hsym
  rw [Fin.sum_univ_three, show (Fin.succ 0 : Fin 4) = 1 from rfl,
    show (Fin.succ 1 : Fin 4) = 2 from rfl, show (Fin.succ 2 : Fin 4) = 3 from rfl]
  simp only [samePartWeights_one, samePartWeights_two, samePartWeights_three,
    designEigenvalue_zero, designEigenvalue_one, designEigenvalue_two, designEigenvalue_three,
    sub_neg_eq_add]
  have hmid := mid_pair_sum_two hdiff hden hlt
  simp only [div_eq_mul_inv] at hmid ⊢
  rw [show (k : ℝ) + (k : ℝ) = 2 * (k : ℝ) by ring,
    show ((v : ℝ) - m) * (2 * (v : ℝ))⁻¹ * (((k : ℝ) - Real.sqrt _) ^ 2)⁻¹ +
      ((v : ℝ) - m) * (2 * (v : ℝ))⁻¹ * (((k : ℝ) + Real.sqrt _) ^ 2)⁻¹ =
      ((v : ℝ) - m) * (2 * (v : ℝ))⁻¹ *
        ((((k : ℝ) - Real.sqrt _) ^ 2)⁻¹ + (((k : ℝ) + Real.sqrt _) ^ 2)⁻¹) by ring,
    hmid, samePartSumTwo_def]
  field_simp [hv_pos.ne', hk_pos.ne', hden.ne']; ring

/-- Exact formula `ε = γ √(m / (2 v S₂))` (`sn-article.tex:448`). -/
theorem samePart_eps_eq {V : Type*} [Fintype V] {t v k l m : ℕ} {B : Finset (Finset V)}
    (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l) (hsym : #B = v)
    (hm : 1 ≤ m) (hmv : m ≤ v) :
    let γ := samePartGamma v k (designReplication t v k l) (designPairCount t v k l) m
    let S₂ := samePartSumTwo v k (designReplication t v k l) (designPairCount t v k l) m
    Real.sqrt (samePartWeights v m 0 / ∑ j : Fin 3, samePartWeights v m j.succ /
        (γ * (designEigenvalue t v k l 0 - designEigenvalue t v k l j.succ)) ^ 2) =
      γ * Real.sqrt ((m : ℝ) / (2 * (v : ℝ) * S₂)) := by
  intro γ S₂
  have hγ_pos := samePartGamma_pos ht htv hB hsym hm hmv
  have hv_pos := (design_real_facts ht htv hB hsym).2.2.2.1
  have hS₂_pos := samePartSumTwo_pos ht htv hB hsym hm hmv
  have hsum : ∑ j : Fin 3, samePartWeights v m j.succ /
      (γ * (designEigenvalue t v k l 0 - designEigenvalue t v k l j.succ)) ^ 2 = S₂ / γ ^ 2 := by
    calc ∑ j : Fin 3, samePartWeights v m j.succ /
          (γ * (designEigenvalue t v k l 0 - designEigenvalue t v k l j.succ)) ^ 2
        = γ⁻¹ ^ 2 * ∑ j : Fin 3, samePartWeights v m j.succ /
            (designEigenvalue t v k l 0 - designEigenvalue t v k l j.succ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv, inv_pow]; ring
      _ = S₂ / γ ^ 2 := by rw [sum_samePartWeights_div_sq_eq ht htv hB hsym]; ring
  rw [hsum, samePartWeights_zero]
  have hid : ((m : ℝ) / (2 * (v : ℝ))) / (S₂ / γ ^ 2) =
      γ ^ 2 * ((m : ℝ) / (2 * (v : ℝ) * S₂)) := by
    field_simp [hv_pos.ne', hS₂_pos.ne', hγ_pos.ne']
  rw [hid, Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ_pos.le]

/-- Exact algebraic identity `γ (k - 1) = ((v - m)/v)((v - 1)/v) + m (k - 1) / (4 v k)`. -/
theorem samePartGamma_mul_pred_eq {V : Type*} [Fintype V] {t v k l m : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) :
    samePartGamma v k (designReplication t v k l) (designPairCount t v k l) m * ((k : ℝ) - 1) =
      (((v : ℝ) - m) / v) * (((v : ℝ) - 1) / v) + (m : ℝ) * (k - 1) / (4 * v * k) := by
  obtain ⟨hv3, hk2, hk_pos, hv_pos, _, hden, _⟩ := design_real_facts ht htv hB hsym
  have hk_ne : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : k ≠ 1))
  have hv_ne1 : (v : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : v ≠ 1))
  rw [samePartGamma_eq_split hv_pos.ne' hk_pos.ne' hden.ne', add_mul,
    show (((v : ℝ) - m) / v) * ((k : ℝ) / ((k : ℝ) ^ 2 - designReplication t v k l +
      designPairCount t v k l)) * ((k : ℝ) - 1) =
      (((v : ℝ) - m) / v) * ((k : ℝ) * ((k : ℝ) - 1) / ((k : ℝ) ^ 2 - designReplication t v k l +
        designPairCount t v k l)) by ring,
    symmetric_denom_eq ht htv hB hsym]
  field_simp [hv_pos.ne', hk_pos.ne', hk_ne, hv_ne1]

/-- Uniform bounds `γ (k - 1) ≤ 1`, `|γ (k - 1) - 1| ≤ 2 m / v`, `1 / 3 ≤ γ (k - 1)`
(`2 * m ≤ v`), and `1 / 2 ≤ γ (k - 1)` (`8 * m ≤ v`). -/
theorem abs_samePartGamma_mul_pred_sub_one_le {V : Type*} [Fintype V] {t v k l m : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) (hm : 1 ≤ m) (hmv : m ≤ v) :
    let γ := samePartGamma v k (designReplication t v k l) (designPairCount t v k l) m
    γ * ((k : ℝ) - 1) ≤ 1 ∧ |γ * ((k : ℝ) - 1) - 1| ≤ 2 * (m : ℝ) / v ∧
      (2 * m ≤ v → (1 / 3 : ℝ) ≤ γ * ((k : ℝ) - 1)) ∧
      (8 * m ≤ v → (1 / 2 : ℝ) ≤ γ * ((k : ℝ) - 1)) := by
  intro γ
  obtain ⟨hv3, hk2, hk_pos, hv_pos, _, _, _⟩ := design_real_facts ht htv hB hsym
  have hm_r : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmv_r : (m : ℝ) ≤ v := by exact_mod_cast hmv
  have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hv_r : (3 : ℝ) ≤ v := by exact_mod_cast hv3
  have heq := samePartGamma_mul_pred_eq ht htv hB hsym (m := m)
  change γ * ((k : ℝ) - 1) = _ at heq
  have hid : 1 - γ * ((k : ℝ) - 1) =
      3 * ((m : ℝ) / v) / 4 + ((v : ℝ) - m) / v ^ 2 + ((m : ℝ) / v) / (4 * k) := by
    rw [heq]; field_simp [hv_pos.ne', hk_pos.ne']; ring
  have hle1 : γ * ((k : ℝ) - 1) ≤ 1 := by
    have : 0 ≤ 3 * ((m : ℝ) / v) / 4 + ((v : ℝ) - m) / v ^ 2 + ((m : ℝ) / v) / (4 * k) := by
      have : 0 ≤ ((v : ℝ) - m) / v ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
      positivity
    linarith
  have habs : |γ * ((k : ℝ) - 1) - 1| ≤ 2 * (m : ℝ) / v := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith), hid]
    have hvm : ((v : ℝ) - m) / v ^ 2 ≤ (m : ℝ) / v := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hv_pos) hv_pos]; nlinarith
    have hmk : ((m : ℝ) / v) / (4 * k) ≤ ((m : ℝ) / v) / 4 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    rw [show 2 * (m : ℝ) / v = 2 * ((m : ℝ) / v) by ring]; linarith
  refine ⟨hle1, habs, fun h2m ↦ ?_, fun h8m ↦ ?_⟩
  · have h2m_r : 2 * (m : ℝ) ≤ v := by exact_mod_cast h2m
    have hp1 : (1 / 2 : ℝ) ≤ ((v : ℝ) - m) / v := by rw [le_div_iff₀ hv_pos]; linarith
    have hp2 : (2 / 3 : ℝ) ≤ ((v : ℝ) - 1) / v := by rw [le_div_iff₀ hv_pos]; linarith
    have hrem : 0 ≤ (m : ℝ) * (k - 1) / (4 * v * k) :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    rw [heq]; nlinarith
  · have h8m_r : 8 * (m : ℝ) ≤ v := by exact_mod_cast h8m
    have hp1 : (7 / 8 : ℝ) ≤ ((v : ℝ) - m) / v := by rw [le_div_iff₀ hv_pos]; linarith
    have hp2 : (7 / 8 : ℝ) ≤ ((v : ℝ) - 1) / v := by rw [le_div_iff₀ hv_pos]; linarith
    have hrem : 0 ≤ (m : ℝ) * (k - 1) / (4 * v * k) :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    rw [heq]; nlinarith

/-- Uniform spectral gap lower bound `k - √(r - λ₂) ≥ (k - 1) / 2`. -/
theorem sub_sqrt_replication_sub_pairCount_ge {V : Type*} [Fintype V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) :
    ((k : ℝ) - 1) / 2 ≤
      (k : ℝ) - Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) := by
  have hr := symmetric_replication_eq_blockSize ht htv hB hsym
  have hlam1 : (1 : ℝ) ≤ designPairCount t v k l := by
    exact_mod_cast (symmetric_pairCount_pos_and_lt ht htv hB hsym).1
  have hsub : (designReplication t v k l : ℝ) - designPairCount t v k l ≤
      (((k : ℝ) + 1) / 2) ^ 2 := by rw [hr]; nlinarith [sq_nonneg ((k : ℝ) - 1)]
  linarith [Real.sqrt_le_iff.mpr ⟨by positivity, hsub⟩]

/-- Uniform gap lower bound `Δ_min = 1 / 6 ≤ γ (φ_0 - φ_{j+1})` for all `j : Fin 3`. -/
theorem samePart_gap_ge {V : Type*} [Fintype V] {t v k l m : ℕ} {B : Finset (Finset V)}
    (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l) (hsym : #B = v)
    (hm : 1 ≤ m) (h2m : 2 * m ≤ v) (j : Fin 3) :
    (1 / 6 : ℝ) ≤
      samePartGamma v k (designReplication t v k l) (designPairCount t v k l) m *
        (designEigenvalue t v k l 0 - designEigenvalue t v k l j.succ) := by
  have hγ_pos := samePartGamma_pos ht htv hB hsym hm (by omega)
  have hγ_ge := (abs_samePartGamma_mul_pred_sub_one_le ht htv hB hsym hm (by omega)).2.2.1 h2m
  have hgap1 := sub_sqrt_replication_sub_pairCount_ge ht htv hB hsym
  have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast (symmetric_two_le_blockSize ht htv hB hsym).1
  have hsqrt_nn : 0 ≤ Real.sqrt ((designReplication t v k l : ℝ) -
      designPairCount t v k l) := Real.sqrt_nonneg _
  have hdiff_ge : ((k : ℝ) - 1) / 2 ≤
      designEigenvalue t v k l 0 - designEigenvalue t v k l j.succ := by
    induction j using fin3_cases
    · rw [show (Fin.succ 0 : Fin 4) = 1 from rfl, designEigenvalue_zero, designEigenvalue_one]
      exact hgap1
    · rw [show (Fin.succ 1 : Fin 4) = 2 from rfl, designEigenvalue_zero, designEigenvalue_two,
        sub_neg_eq_add]; linarith
    · rw [show (Fin.succ 2 : Fin 4) = 3 from rfl, designEigenvalue_zero, designEigenvalue_three,
        sub_neg_eq_add]; linarith
  calc (1 / 6 : ℝ) = (1 / 3 : ℝ) / 2 := by norm_num
    _ ≤ (samePartGamma v k (designReplication t v k l) (designPairCount t v k l) m *
          ((k : ℝ) - 1)) / 2 := by linarith
    _ = samePartGamma v k (designReplication t v k l) (designPairCount t v k l) m *
          (((k : ℝ) - 1) / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiff_ge hγ_pos.le

/-- Algebraic simplification of `samePartSumTwo * (k - 1)²`. -/
theorem samePartSumTwo_mul_pred_sq_eq {V : Type*} [Fintype V] {t v k l m : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) :
    samePartSumTwo v k (designReplication t v k l) (designPairCount t v k l) m *
        ((k : ℝ) - 1) ^ 2 =
      (((v : ℝ) - m) / v) * (((v : ℝ) - 1) / v) * (((k : ℝ) + 1) / k - 2 / v) +
        (m : ℝ) * (k - 1) ^ 2 / (8 * v * k ^ 2) := by
  obtain ⟨hv3, hk2, hk_pos, hv_pos, _, hden, _⟩ := design_real_facts ht htv hB hsym
  have hk_ne : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : k ≠ 1))
  have hv_ne1 : (v : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : v ≠ 1))
  rw [samePartSumTwo_def, add_mul,
    show (((v : ℝ) - m) / v) * (((k : ℝ) ^ 2 + designReplication t v k l -
        designPairCount t v k l) /
        ((k : ℝ) ^ 2 - designReplication t v k l + designPairCount t v k l) ^ 2) *
        ((k : ℝ) - 1) ^ 2 =
      (((v : ℝ) - m) / v) * ((((k : ℝ) ^ 2 + designReplication t v k l -
        designPairCount t v k l) * ((k : ℝ) - 1) ^ 2) /
        ((k : ℝ) ^ 2 - designReplication t v k l + designPairCount t v k l) ^ 2) by ring,
    symmetric_denom_eq ht htv hB hsym, symmetric_numer_eq ht htv hB hsym]
  field_simp [hv_pos.ne', hk_pos.ne', hk_ne, hv_ne1]

/-- Uniform bounds `1 / 6 ≤ S₂ (k - 1)² ≤ 2` and `|S₂ (k - 1)² - (k + 1) / k| ≤ 6 m / v`. -/
theorem abs_samePartSumTwo_mul_pred_sq_sub_le {V : Type*} [Fintype V] {t v k l m : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) (hm : 1 ≤ m) (h2m : 2 * m ≤ v) :
    let S₂ := samePartSumTwo v k (designReplication t v k l) (designPairCount t v k l) m
    (1 / 6 : ℝ) ≤ S₂ * ((k : ℝ) - 1) ^ 2 ∧ S₂ * ((k : ℝ) - 1) ^ 2 ≤ 2 ∧
      |S₂ * ((k : ℝ) - 1) ^ 2 - ((k : ℝ) + 1) / k| ≤ 6 * (m : ℝ) / v := by
  intro S₂
  obtain ⟨hv3, hk2, hk_pos, hv_pos, _, _, _⟩ := design_real_facts ht htv hB hsym
  have hkv_r : (k : ℝ) + 1 ≤ v := by
    exact_mod_cast symmetric_blockSize_lt_card_ground ht htv hB hsym
  have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hv_r : (3 : ℝ) ≤ v := by exact_mod_cast hv3
  have hm_r : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2m_r : 2 * (m : ℝ) ≤ v := by exact_mod_cast h2m
  have heq := samePartSumTwo_mul_pred_sq_eq ht htv hB hsym (m := m)
  change S₂ * ((k : ℝ) - 1) ^ 2 = _ at heq
  set p : ℝ := (((v : ℝ) - m) / v) * (((v : ℝ) - 1) / v)
  set c : ℝ := ((k : ℝ) + 1) / k
  have hp_ge : (1 / 3 : ℝ) ≤ p := by
    have h1 : (1 / 2 : ℝ) ≤ ((v : ℝ) - m) / v := by rw [le_div_iff₀ hv_pos]; linarith
    have h2 : (2 / 3 : ℝ) ≤ ((v : ℝ) - 1) / v := by rw [le_div_iff₀ hv_pos]; linarith
    nlinarith
  have hp_le : p ≤ 1 := by
    have h1 : ((v : ℝ) - m) / v ≤ 1 := div_le_one_of_le₀ (by linarith) hv_pos.le
    have h2 : ((v : ℝ) - 1) / v ≤ 1 := div_le_one_of_le₀ (by linarith) hv_pos.le
    exact (mul_le_mul h1 h2 (div_nonneg (by linarith) hv_pos.le) zero_le_one).trans_eq (one_mul 1)
  have hc_ge : (1 : ℝ) ≤ c := by rw [le_div_iff₀ hk_pos]; linarith
  have hc_le : c ≤ 3 / 2 := by rw [div_le_iff₀ hk_pos]; linarith
  have hsub_ge : (1 / 2 : ℝ) ≤ c - 2 / v := by
    have h2v : 2 / (v : ℝ) ≤ 2 / ((k : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_two (by positivity) hkv_r
    have hcalc : (1 / 2 : ℝ) ≤ ((k : ℝ) + 1) / k - 2 / (k + 1) := by
      rw [le_sub_iff_add_le, div_add_div _ _ two_ne_zero (by positivity),
        div_le_div_iff₀ (by positivity) hk_pos]
      nlinarith [sq_nonneg ((k : ℝ) - 1)]
    linarith
  have hrem_nn : 0 ≤ (m : ℝ) * (k - 1) ^ 2 / (8 * v * k ^ 2) := by positivity
  have hrem_le : (m : ℝ) * (k - 1) ^ 2 / (8 * v * k ^ 2) ≤ (m : ℝ) / (8 * v) := by
    have hk_sq : ((k : ℝ) - 1) ^ 2 ≤ k ^ 2 := by nlinarith
    calc (m : ℝ) * (k - 1) ^ 2 / (8 * v * k ^ 2) ≤ (m : ℝ) * k ^ 2 / (8 * v * k ^ 2) := by
          gcongr
      _ = (m : ℝ) / (8 * v) := by field_simp [hk_pos.ne']
  have hs_ge : (1 / 6 : ℝ) ≤ S₂ * ((k : ℝ) - 1) ^ 2 := by
    rw [heq]; nlinarith
  have hs_le : S₂ * ((k : ℝ) - 1) ^ 2 ≤ 2 := by
    rw [heq]
    have hpc : p * (c - 2 / v) ≤ 1 * (3 / 2) :=
      mul_le_mul hp_le (by linarith [show 0 ≤ 2 / (v : ℝ) by positivity]) (by linarith) zero_le_one
    have hm16 : (m : ℝ) / (8 * v) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hdiff_le : |S₂ * ((k : ℝ) - 1) ^ 2 - c| ≤ 6 * (m : ℝ) / v := by
    have hid : S₂ * ((k : ℝ) - 1) ^ 2 - c =
        (p - 1) * c - 2 * p / v + (m : ℝ) * (k - 1) ^ 2 / (8 * v * k ^ 2) := by
      rw [heq]; ring
    have h1p : 1 - p ≤ 2 * ((m : ℝ) / v) := by
      have hidp : 1 - p = (m : ℝ) / v + ((v : ℝ) - m) / v ^ 2 := by
        dsimp only [p]; field_simp [hv_pos.ne']; ring
      have hvm : ((v : ℝ) - m) / v ^ 2 ≤ (m : ℝ) / v := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hv_pos) hv_pos]; nlinarith
      linarith
    have hpc_abs : |(p - 1) * c| ≤ 3 * ((m : ℝ) / v) := by
      rw [abs_mul, abs_of_nonpos (by linarith), abs_of_pos (by linarith), neg_sub]
      calc (1 - p) * c ≤ (2 * ((m : ℝ) / v)) * (3 / 2) := by gcongr
        _ = 3 * ((m : ℝ) / v) := by ring
    have h2pv_abs : |2 * p / v| ≤ 2 * ((m : ℝ) / v) := by
      rw [abs_of_nonneg (div_nonneg (by linarith) hv_pos.le),
        show 2 * ((m : ℝ) / v) = 2 * (m : ℝ) / v by ring, div_le_div_iff₀ hv_pos hv_pos]
      nlinarith
    have hrem_abs : |(m : ℝ) * (k - 1) ^ 2 / (8 * v * k ^ 2)| ≤ (m : ℝ) / v := by
      rw [abs_of_nonneg hrem_nn]
      exact hrem_le.trans (by rw [div_le_div_iff₀ (by positivity) hv_pos]; nlinarith)
    rw [hid, show 6 * (m : ℝ) / v = 6 * ((m : ℝ) / v) by ring]
    exact ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans (by linarith)
  exact ⟨hs_ge, hs_le, hdiff_le⟩

private lemma samePart_reduced_param_facts {V : Type*} [Fintype V] {t v k l m : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) (hm : 1 ≤ m) (h2m : 2 * m ≤ v) :
    let γ := samePartGamma v k (designReplication t v k l) (designPairCount t v k l) m
    let S₂ := samePartSumTwo v k (designReplication t v k l) (designPairCount t v k l) m
    let eps := Real.sqrt (samePartWeights v m 0 / ∑ j : Fin 3, samePartWeights v m j.succ /
      (γ * (designEigenvalue t v k l 0 - designEigenvalue t v k l j.succ)) ^ 2)
    let g := γ * ((k : ℝ) - 1); let s := S₂ * ((k : ℝ) - 1) ^ 2; let c := ((k : ℝ) + 1) / k
    eps = Real.sqrt ((m : ℝ) / (2 * v)) * (g / Real.sqrt s) ∧
      eps ^ 2 / samePartWeights v m 0 = g ^ 2 / s ∧
      (1 / 3 : ℝ) ≤ g ∧ g ≤ 1 ∧ |g - 1| ≤ 2 * ((m : ℝ) / v) ∧
      (1 / 6 : ℝ) ≤ s ∧ s ≤ 2 ∧ |s - c| ≤ 6 * ((m : ℝ) / v) ∧ (1 : ℝ) ≤ c ∧ c ≤ 3 / 2 := by
  intro γ S₂ eps g s c
  obtain ⟨_, hk2, hk_pos, hv_pos, _, _, _⟩ := design_real_facts ht htv hB hsym
  have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk1_pos : (0 : ℝ) < k - 1 := by linarith
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hS₂_pos : 0 < S₂ := samePartSumTwo_pos ht htv hB hsym hm (by omega)
  have hγ_b := abs_samePartGamma_mul_pred_sub_one_le ht htv hB hsym hm (by omega)
  have hS₂_b := abs_samePartSumTwo_mul_pred_sq_sub_le ht htv hB hsym hm h2m
  have heps_eq : eps = Real.sqrt ((m : ℝ) / (2 * v)) * (g / Real.sqrt s) := by
    have he := samePart_eps_eq ht htv hB hsym hm (by omega)
    dsimp only at he; change eps = γ * Real.sqrt ((m : ℝ) / (2 * v * S₂)) at he
    have hs_eq : (m : ℝ) / (2 * v * S₂) = ((m : ℝ) / (2 * v)) * (((k : ℝ) - 1) ^ 2 / s) := by
      dsimp only [s]; field_simp [hv_pos.ne', hS₂_pos.ne', hk1_pos.ne']
    rw [he, hs_eq, Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq hk1_pos.le]
    dsimp only [g]; ring
  have heps_sq : eps ^ 2 / samePartWeights v m 0 = g ^ 2 / s := by
    have he := samePart_eps_eq ht htv hB hsym hm (by omega)
    dsimp only at he; change eps = γ * Real.sqrt ((m : ℝ) / (2 * v * S₂)) at he
    rw [he, mul_pow, Real.sq_sqrt (by positivity), samePartWeights_zero]
    dsimp only [g, s]; field_simp [hv_pos.ne', hm_r.ne', hS₂_pos.ne', hk1_pos.ne']
  refine ⟨heps_eq, heps_sq, hγ_b.2.2.1 h2m, hγ_b.1, by simpa [mul_div_assoc] using hγ_b.2.1,
    hS₂_b.1, hS₂_b.2.1, by simpa [mul_div_assoc] using hS₂_b.2.2,
    (le_div_iff₀ hk_pos).mpr (by linarith), (div_le_iff₀ hk_pos).mpr (by linarith)⟩

/-- Uniform bounds on `ε`: `(1 / 6) √(m/v) ≤ ε ≤ 2 √(m/v)` and
`|ε - √(m k / (2 v (k + 1)))| ≤ 20 (m/v) √(m/v)`. -/
theorem samePart_eps_bounds {V : Type*} [Fintype V] {t v k l m : ℕ} {B : Finset (Finset V)}
    (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l) (hsym : #B = v)
    (hm : 1 ≤ m) (h2m : 2 * m ≤ v) :
    let γ := samePartGamma v k (designReplication t v k l) (designPairCount t v k l) m
    let eps := Real.sqrt (samePartWeights v m 0 / ∑ j : Fin 3, samePartWeights v m j.succ /
      (γ * (designEigenvalue t v k l 0 - designEigenvalue t v k l j.succ)) ^ 2)
    (1 / 6 : ℝ) * Real.sqrt ((m : ℝ) / v) ≤ eps ∧ eps ≤ 2 * Real.sqrt ((m : ℝ) / v) ∧
      |eps - Real.sqrt ((m : ℝ) * k / (2 * v * (k + 1)))| ≤
        20 * ((m : ℝ) / v) * Real.sqrt ((m : ℝ) / v) := by
  intro γ eps
  obtain ⟨_, _, hk_pos, hv_pos, _, _, _⟩ := design_real_facts ht htv hB hsym
  obtain ⟨heps_eq, _, hg_ge, hg_le, hg_err, hs_ge, hs_le, hs_err, hc_ge, _⟩ :=
    samePart_reduced_param_facts ht htv hB hsym hm h2m
  change eps = _ at heps_eq
  set S₂ := samePartSumTwo v k (designReplication t v k l) (designPairCount t v k l) m
  set g := γ * ((k : ℝ) - 1); set s := S₂ * ((k : ℝ) - 1) ^ 2; set c := ((k : ℝ) + 1) / k
  have hsqrt_s_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_c_ge : (1 : ℝ) ≤ Real.sqrt c := Real.one_le_sqrt.mpr hc_ge
  have hinv_s : (Real.sqrt s)⁻¹ ≤ 5 / 2 := by
    have h1 : 1 / Real.sqrt 6 ≤ Real.sqrt s := by
      rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]; exact Real.sqrt_le_sqrt hs_ge
    calc (Real.sqrt s)⁻¹ ≤ (1 / Real.sqrt 6)⁻¹ := inv_anti₀ (by positivity) h1
      _ = Real.sqrt 6 := by simp
      _ ≤ 5 / 2 := sqrt_six_lt.le
  have hmv_split : Real.sqrt ((m : ℝ) / (2 * v)) = Real.sqrt ((m : ℝ) / v) / Real.sqrt 2 := by
    rw [← Real.sqrt_div (by positivity)]; congr 1; ring
  have hmv_le : Real.sqrt ((m : ℝ) / (2 * v)) ≤ Real.sqrt ((m : ℝ) / v) :=
    Real.sqrt_le_sqrt ((div_le_div_iff₀ (by positivity) hv_pos).mpr (by nlinarith))
  have hlow : (1 / 6 : ℝ) * Real.sqrt ((m : ℝ) / v) ≤ eps := by
    rw [heps_eq, hmv_split]
    have hgr : (1 / 3 : ℝ) / Real.sqrt 2 ≤ g / Real.sqrt s :=
      div_le_div₀ (by linarith) hg_ge hsqrt_s_pos (Real.sqrt_le_sqrt hs_le)
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    calc (1 / 6 : ℝ) * Real.sqrt ((m : ℝ) / v)
        = (Real.sqrt ((m : ℝ) / v) / Real.sqrt 2) * ((1 / 3 : ℝ) / Real.sqrt 2) := by
          rw [div_mul_div_comm, ← sq, h2]; ring
      _ ≤ _ := by gcongr
  have hhigh : eps ≤ 2 * Real.sqrt ((m : ℝ) / v) := by
    rw [heps_eq, hmv_split]
    have hgs : g / Real.sqrt s ≤ 5 / 2 :=
      (div_eq_mul_inv g _ ▸
        mul_le_mul hg_le hinv_s (by positivity) zero_le_one).trans_eq (one_mul _)
    have h54 : (5 : ℝ) / (2 * Real.sqrt 2) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : (5 : ℝ) ^ 2 ≤ (2 * (2 * Real.sqrt 2)) ^ 2 := by
        rw [show 2 * (2 * Real.sqrt 2) = 4 * Real.sqrt 2 by ring,
          mul_pow, Real.sq_sqrt zero_le_two]
        norm_num
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    calc Real.sqrt ((m : ℝ) / v) / Real.sqrt 2 * (g / Real.sqrt s)
        ≤ Real.sqrt ((m : ℝ) / v) / Real.sqrt 2 * (5 / 2) := by gcongr
      _ = Real.sqrt ((m : ℝ) / v) * (5 / (2 * Real.sqrt 2)) := by ring
      _ ≤ Real.sqrt ((m : ℝ) / v) * 2 := by gcongr
      _ = 2 * Real.sqrt ((m : ℝ) / v) := by ring
  have hdiff : |eps - Real.sqrt ((m : ℝ) * k / (2 * v * (k + 1)))| ≤
      20 * ((m : ℝ) / v) * Real.sqrt ((m : ℝ) / v) := by
    have hinv_diff : |(Real.sqrt s)⁻¹ - (Real.sqrt c)⁻¹| ≤ 5 / 2 * |s - c| := by
      have hid : (Real.sqrt s)⁻¹ - (Real.sqrt c)⁻¹ =
          (c - s) / (Real.sqrt s * Real.sqrt c * (Real.sqrt c + Real.sqrt s)) := by
        have hmul : (Real.sqrt c - Real.sqrt s) * (Real.sqrt c + Real.sqrt s) = c - s := by
          linear_combination Real.sq_sqrt (by linarith : 0 ≤ c) - Real.sq_sqrt (by linarith : 0 ≤ s)
        field_simp [hsqrt_s_pos.ne', (by linarith : 0 < Real.sqrt c).ne',
          (by linarith : Real.sqrt c + Real.sqrt s ≠ 0)]
        linear_combination hmul
      have hden_ge : Real.sqrt s ≤ Real.sqrt s * Real.sqrt c * (Real.sqrt c + Real.sqrt s) := by
        have : 1 ≤ Real.sqrt c * (Real.sqrt c + Real.sqrt s) := by nlinarith
        calc Real.sqrt s = Real.sqrt s * 1 := (mul_one _).symm
          _ ≤ Real.sqrt s * (Real.sqrt c * (Real.sqrt c + Real.sqrt s)) := by gcongr
          _ = _ := by ring
      rw [hid, abs_div, abs_sub_comm,
        abs_of_pos (by positivity : 0 < Real.sqrt s * Real.sqrt c * (Real.sqrt c + Real.sqrt s))]
      calc |s - c| / (Real.sqrt s * Real.sqrt c * (Real.sqrt c + Real.sqrt s))
          ≤ |s - c| / Real.sqrt s :=
            div_le_div_of_nonneg_left (abs_nonneg _) hsqrt_s_pos hden_ge
        _ = (Real.sqrt s)⁻¹ * |s - c| := by rw [div_eq_mul_inv, mul_comm]
        _ ≤ 5 / 2 * |s - c| := by gcongr
    have hgs_diff : |g / Real.sqrt s - 1 / Real.sqrt c| ≤ 20 * ((m : ℝ) / v) := by
      rw [show g / Real.sqrt s - 1 / Real.sqrt c =
          (g - 1) * (Real.sqrt s)⁻¹ + ((Real.sqrt s)⁻¹ - (Real.sqrt c)⁻¹) by ring]
      calc |(g - 1) * (Real.sqrt s)⁻¹ + ((Real.sqrt s)⁻¹ - (Real.sqrt c)⁻¹)|
            ≤ |(g - 1) * (Real.sqrt s)⁻¹| + |(Real.sqrt s)⁻¹ - (Real.sqrt c)⁻¹| := abs_add_le _ _
        _ = |g - 1| * (Real.sqrt s)⁻¹ + |(Real.sqrt s)⁻¹ - (Real.sqrt c)⁻¹| := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hsqrt_s_pos)]
        _ ≤ (2 * ((m : ℝ) / v)) * (5 / 2) + 5 / 2 * (6 * ((m : ℝ) / v)) := by
            gcongr; exact hinv_diff.trans (mul_le_mul_of_nonneg_left hs_err (by norm_num))
        _ = 20 * ((m : ℝ) / v) := by ring
    have heps0 : Real.sqrt ((m : ℝ) * k / (2 * v * (k + 1))) =
        Real.sqrt ((m : ℝ) / (2 * v)) / Real.sqrt c := by
      rw [← Real.sqrt_div (by positivity)]; congr 1; dsimp only [c]
      field_simp [hv_pos.ne', hk_pos.ne']
    rw [heps_eq, heps0, show Real.sqrt ((m : ℝ) / (2 * v)) * (g / Real.sqrt s) -
        Real.sqrt ((m : ℝ) / (2 * v)) / Real.sqrt c =
        Real.sqrt ((m : ℝ) / (2 * v)) * (g / Real.sqrt s - 1 / Real.sqrt c) by ring,
      abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul hmv_le hgs_diff (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring)
  exact ⟨hlow, hhigh, hdiff⟩

/-- Uniform error bound `|t_opt - π √(k + 1) / √(2 m k) * √v| ≤ 90 √(m / v)`
(`sn-article.tex:457`, Eq. 13). -/
theorem abs_samePart_tOpt_sub_le {V : Type*} [Fintype V] {t v k l m : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) (hm : 1 ≤ m) (h2m : 2 * m ≤ v) :
    let γ := samePartGamma v k (designReplication t v k l) (designPairCount t v k l) m
    let eps := Real.sqrt (samePartWeights v m 0 / ∑ j : Fin 3, samePartWeights v m j.succ /
      (γ * (designEigenvalue t v k l 0 - designEigenvalue t v k l j.succ)) ^ 2)
    |Real.pi / (2 * eps) -
        Real.pi * Real.sqrt ((k : ℝ) + 1) / Real.sqrt (2 * m * k) * Real.sqrt v| ≤
      90 * Real.sqrt ((m : ℝ) / v) := by
  intro γ eps
  obtain ⟨_, _, hk_pos, hv_pos, _, _, _⟩ := design_real_facts ht htv hB hsym
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨heps_eq, _, hg_ge, _, hg_err, hs_ge, _, hs_err, hc_ge, hc_le⟩ :=
    samePart_reduced_param_facts ht htv hB hsym hm h2m
  change eps = _ at heps_eq
  set S₂ := samePartSumTwo v k (designReplication t v k l) (designPairCount t v k l) m
  set g := γ * ((k : ℝ) - 1); set s := S₂ * ((k : ℝ) - 1) ^ 2; set c := ((k : ℝ) + 1) / k
  have htopt_eq : Real.pi / (2 * eps) =
      (Real.pi / 2) * Real.sqrt (2 * v / m) * (Real.sqrt s / g) := by
    rw [heps_eq, div_eq_mul_inv, mul_inv, mul_inv,
      show (Real.sqrt ((m : ℝ) / (2 * v)))⁻¹ = Real.sqrt (2 * v / m) by
        rw [← Real.sqrt_inv, inv_div]]
    field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < s)).ne', (by linarith : g ≠ 0)]
  have htlead_eq : Real.pi * Real.sqrt ((k : ℝ) + 1) / Real.sqrt (2 * m * k) * Real.sqrt v =
      (Real.pi / 2) * Real.sqrt (2 * v / m) * Real.sqrt c := by
    have h2 : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two,
      Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_div (by positivity)]
    field_simp [(Real.sqrt_pos.mpr hm_r).ne', (Real.sqrt_pos.mpr hk_pos).ne']
    rw [h2]
  have hdiff_fac : |Real.sqrt s / g - Real.sqrt c| ≤ 30 * ((m : ℝ) / v) := by
    have hid : Real.sqrt s / g - Real.sqrt c =
        (Real.sqrt s - Real.sqrt c) / g + Real.sqrt c * ((1 - g) / g) := by
      field_simp [(by linarith : g ≠ 0)]; ring
    have h1 : |(Real.sqrt s - Real.sqrt c) / g| ≤ 18 * ((m : ℝ) / v) := by
      have hid_sc : Real.sqrt s - Real.sqrt c = (s - c) / (Real.sqrt s + Real.sqrt c) :=
        eq_div_of_mul_eq (by linarith [Real.sqrt_nonneg s, Real.one_le_sqrt.mpr hc_ge])
          (by linear_combination Real.sq_sqrt (by linarith : 0 ≤ s) -
            Real.sq_sqrt (by linarith : 0 ≤ c))
      have hden_ge : 1 ≤ Real.sqrt s + Real.sqrt c := by
        linarith [Real.sqrt_nonneg s, Real.one_le_sqrt.mpr hc_ge]
      rw [abs_div, abs_of_pos (by linarith : 0 < g), hid_sc, abs_div,
        abs_of_pos (by linarith : 0 < Real.sqrt s + Real.sqrt c)]
      calc |s - c| / (Real.sqrt s + Real.sqrt c) / g ≤ |s - c| / 1 / (1 / 3) := by gcongr
        _ ≤ 18 * ((m : ℝ) / v) := by linarith
    have h2 : |Real.sqrt c * ((1 - g) / g)| ≤ 12 * ((m : ℝ) / v) := by
      have hsqrt_c_le : Real.sqrt c ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by linarith : 0 < g),
        abs_sub_comm]
      calc Real.sqrt c * (|g - 1| / g) ≤ 2 * (|g - 1| / (1 / 3)) := by gcongr
        _ ≤ 12 * ((m : ℝ) / v) := by linarith
    rw [hid]; exact (abs_add_le _ _).trans (by linarith)
  have hprod : Real.sqrt (2 * (v : ℝ) / m) * ((m : ℝ) / v) =
      Real.sqrt 2 * Real.sqrt ((m : ℝ) / v) := by
    calc Real.sqrt (2 * (v : ℝ) / m) * ((m : ℝ) / v)
        = (Real.sqrt (2 * (v : ℝ) / m) * Real.sqrt ((m : ℝ) / v)) * Real.sqrt ((m : ℝ) / v) := by
          rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
      _ = Real.sqrt 2 * Real.sqrt ((m : ℝ) / v) := by
          rw [← Real.sqrt_mul (by positivity),
            show (2 * (v : ℝ) / m) * ((m : ℝ) / v) = 2 by field_simp [hm_r.ne', hv_pos.ne']]
  rw [htopt_eq, htlead_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))]
  calc (Real.pi / 2) * Real.sqrt (2 * (v : ℝ) / m) * |Real.sqrt s / g - Real.sqrt c|
      ≤ (Real.pi / 2) * Real.sqrt (2 * (v : ℝ) / m) * (30 * ((m : ℝ) / v)) := by gcongr
    _ = 15 * Real.pi * (Real.sqrt (2 * (v : ℝ) / m) * ((m : ℝ) / v)) := by ring
    _ = 15 * Real.pi * Real.sqrt 2 * Real.sqrt ((m : ℝ) / v) := by rw [hprod]; ring
    _ ≤ 15 * 4 * (3 / 2) * Real.sqrt ((m : ℝ) / v) := by
        gcongr; exacts [Real.pi_le_four, sqrt_two_le]
    _ = 90 * Real.sqrt ((m : ℝ) / v) := by ring

/-- Uniform bound `|ε² / μ₀ - k / (k + 1)| ≤ 60 (m / v)` (`O(1 / v)` when `m = 1`). -/
theorem abs_samePart_eps_sq_div_mu0_sub_le {V : Type*} [Fintype V] {t v k l m : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) (hm : 1 ≤ m) (h2m : 2 * m ≤ v) :
    let γ := samePartGamma v k (designReplication t v k l) (designPairCount t v k l) m
    let eps := Real.sqrt (samePartWeights v m 0 / ∑ j : Fin 3, samePartWeights v m j.succ /
      (γ * (designEigenvalue t v k l 0 - designEigenvalue t v k l j.succ)) ^ 2)
    |eps ^ 2 / samePartWeights v m 0 - (k : ℝ) / (k + 1)| ≤ 60 * (m : ℝ) / v := by
  intro γ eps
  have hk_pos := (design_real_facts ht htv hB hsym).2.2.1
  obtain ⟨_, heps_sq, hg_ge, hg_le, hg_err, hs_ge, _, hs_err, hc_ge, _⟩ :=
    samePart_reduced_param_facts ht htv hB hsym hm h2m
  set S₂ := samePartSumTwo v k (designReplication t v k l) (designPairCount t v k l) m
  set g := γ * ((k : ℝ) - 1); set s := S₂ * ((k : ℝ) - 1) ^ 2; set c := ((k : ℝ) + 1) / k
  have hk_eq : (k : ℝ) / (k + 1) = 1 / c := by dsimp only [c]; field_simp [hk_pos.ne']
  have hid : g ^ 2 / s - 1 / c = (g - 1) * (g + 1) / s + (c - s) / (s * c) := by
    field_simp [(by linarith : s ≠ 0), (by linarith : c ≠ 0)]; ring
  have h1 : |(g - 1) * (g + 1) / s| ≤ 24 * ((m : ℝ) / v) := by
    rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < s), abs_of_nonneg (by linarith : 0 ≤ g + 1)]
    calc |g - 1| * (g + 1) / s ≤ (2 * ((m : ℝ) / v)) * (1 + 1) / (1 / 6) := by gcongr
      _ = 24 * ((m : ℝ) / v) := by ring
  have h2 : |(c - s) / (s * c)| ≤ 36 * ((m : ℝ) / v) := by
    rw [abs_div, abs_sub_comm, abs_of_pos (by positivity : 0 < s * c)]
    calc |s - c| / (s * c) ≤ (6 * ((m : ℝ) / v)) / ((1 / 6) * 1) := by gcongr
      _ = 36 * ((m : ℝ) / v) := by ring
  rw [heps_sq, hk_eq, hid, show 60 * (m : ℝ) / v = 60 * ((m : ℝ) / v) by ring]
  exact (abs_add_le _ _).trans (by linarith)

private lemma mv_le_sqrt_mv {v m : ℕ} (hv_pos : (0 : ℝ) < v) (h2m : 2 * m ≤ v) :
    (m : ℝ) / v ≤ Real.sqrt ((m : ℝ) / v) := by
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm_le_v : (m : ℝ) ≤ v := by
    have : 2 * (m : ℝ) ≤ v := by exact_mod_cast h2m
    linarith
  have hle1 : (m : ℝ) / v ≤ 1 := (div_le_one hv_pos).mpr hm_le_v
  calc (m : ℝ) / v = Real.sqrt ((m : ℝ) / v) * Real.sqrt ((m : ℝ) / v) :=
        (Real.mul_self_sqrt (by positivity)).symm
    _ ≤ 1 * Real.sqrt ((m : ℝ) / v) := by gcongr; exact Real.sqrt_le_one.mpr hle1
    _ = Real.sqrt ((m : ℝ) / v) := one_mul _

/-- Full-graph success probability bound at `t_opt = π / (2ε)` (`1 ≤ m`, `2 * m ≤ v`,
`sn-article.tex:474`). -/
theorem abs_searchSuccessProb_samePart_tOpt_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l m : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) {W : Finset (V ⊕ B)}
    (hW_part : InSamePart W) (hW_card : #W = m) (hm : 1 ≤ m) (h2m : 2 * m ≤ v) :
    let γ := samePartGamma v k (designReplication t v k l) (designPairCount t v k l) m
    let eps := Real.sqrt (samePartWeights v m 0 / ∑ j : Fin 3, samePartWeights v m j.succ /
      (γ * (designEigenvalue t v k l 0 - designEigenvalue t v k l j.succ)) ^ 2)
    |searchSuccessProb (designLeviGraph V B) γ W (Real.pi / (2 * eps)) - (k : ℝ) / (k + 1)| ≤
      828 * Real.sqrt ((m : ℝ) / v) := by
  intro γ eps
  have hv3 := (symmetric_two_le_blockSize ht htv hB hsym).2
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hμ₀ : 0 < samePartWeights v m 0 := by
    rw [samePartWeights_zero]; exact div_pos (Nat.cast_pos.mpr hm) (by positivity)
  have hcore := abs_searchSuccessProb_at_tOpt_sub_le (Finset.card_pos.mp (hW_card ▸ hm))
    (isSpectralDecomp4_design ht htv hB hsym) (designSpectralProj_zero_eq hB hsym)
    (isSpectrallyRowBalanced_samePart ht htv hB hsym hW_part hW_card (by omega))
    γ (1 / 6) (by norm_num) (samePart_gap_ge ht htv hB hsym hm h2m) hμ₀
    (sum_samePartWeights (by omega))
    (sum_samePartWeights_div_samePartGamma_eq_one ht htv hB hsym hm (by omega))
  have heps_le := (samePart_eps_bounds ht htv hB hsym hm h2m).2.1
  have hmu0_err := abs_samePart_eps_sq_div_mu0_sub_le ht htv hB hsym hm h2m
  dsimp only at hcore heps_le hmu0_err
  have hmv_le := mv_le_sqrt_mv hv_pos h2m
  have hmu0_s : |eps ^ 2 / samePartWeights v m 0 - (k : ℝ) / (k + 1)| ≤
      60 * Real.sqrt ((m : ℝ) / v) := by
    rw [mul_div_assoc] at hmu0_err; exact hmu0_err.trans (by gcongr)
  exact (abs_sub_le _ (eps ^ 2 / samePartWeights v m 0) _).trans (by linarith)

/-- Full-graph success probability bound at `t_lead = π √(k + 1) / √(2 m k) * √v`
(`1 ≤ m`, `2 * m ≤ v`, `sn-article.tex:457,474`). -/
theorem abs_searchSuccessProb_samePart_tLead_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l m : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) {W : Finset (V ⊕ B)}
    (hW_part : InSamePart W) (hW_card : #W = m) (hm : 1 ≤ m) (h2m : 2 * m ≤ v) :
    let γ := samePartGamma v k (designReplication t v k l) (designPairCount t v k l) m
    let t_lead := Real.pi * Real.sqrt ((k : ℝ) + 1) / Real.sqrt (2 * m * k) * Real.sqrt v
    |searchSuccessProb (designLeviGraph V B) γ W t_lead - (k : ℝ) / (k + 1)| ≤
      1008 * Real.sqrt ((m : ℝ) / v) := by
  intro γ t_lead
  have hv3 := (symmetric_two_le_blockSize ht htv hB hsym).2
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hμ₀ : 0 < samePartWeights v m 0 := by
    rw [samePartWeights_zero]; exact div_pos (Nat.cast_pos.mpr hm) (by positivity)
  have hcore := abs_searchSuccessProb_at_approxTime_sub_le (Finset.card_pos.mp (hW_card ▸ hm))
    (isSpectralDecomp4_design ht htv hB hsym) (designSpectralProj_zero_eq hB hsym)
    (isSpectrallyRowBalanced_samePart ht htv hB hsym hW_part hW_card (by omega))
    γ (1 / 6) t_lead (by norm_num) (samePart_gap_ge ht htv hB hsym hm h2m) hμ₀
    (sum_samePartWeights (by omega))
    (sum_samePartWeights_div_samePartGamma_eq_one ht htv hB hsym hm (by omega))
  set eps := Real.sqrt (samePartWeights v m 0 / ∑ j : Fin 3, samePartWeights v m j.succ /
    (γ * (designEigenvalue t v k l 0 - designEigenvalue t v k l j.succ)) ^ 2)
  have heps_le := (samePart_eps_bounds ht htv hB hsym hm h2m).2.1
  have ht_err := abs_samePart_tOpt_sub_le ht htv hB hsym hm h2m
  have hmu0_err := abs_samePart_eps_sq_div_mu0_sub_le ht htv hB hsym hm h2m
  dsimp only at hcore heps_le ht_err hmu0_err
  have hmv_le := mv_le_sqrt_mv hv_pos h2m
  have hsqrt_mu0 : Real.sqrt (samePartWeights v m 0) ≤ Real.sqrt ((m : ℝ) / v) := by
    rw [samePartWeights_zero]; apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (by positivity) hv_pos]; nlinarith
  have htime : 2 * Real.sqrt (samePartWeights v m 0) * |t_lead - Real.pi / (2 * eps)| ≤
      180 * Real.sqrt ((m : ℝ) / v) := by
    calc 2 * Real.sqrt (samePartWeights v m 0) * |t_lead - Real.pi / (2 * eps)|
        ≤ 2 * Real.sqrt ((m : ℝ) / v) * (90 * Real.sqrt ((m : ℝ) / v)) := by
          gcongr; rw [abs_sub_comm]; exact ht_err
      _ = 180 * ((m : ℝ) / v) := by
          rw [show 2 * Real.sqrt ((m : ℝ) / v) * (90 * Real.sqrt ((m : ℝ) / v)) =
            180 * (Real.sqrt ((m : ℝ) / v) * Real.sqrt ((m : ℝ) / v)) by ring,
            Real.mul_self_sqrt (by positivity)]
      _ ≤ 180 * Real.sqrt ((m : ℝ) / v) := by gcongr
  have hmu0_s : |eps ^ 2 / samePartWeights v m 0 - (k : ℝ) / (k + 1)| ≤
      60 * Real.sqrt ((m : ℝ) / v) := by
    rw [mul_div_assoc] at hmu0_err; exact hmu0_err.trans (by gcongr)
  exact (abs_sub_le _ (eps ^ 2 / samePartWeights v m 0) _).trans (by linarith)

end SamePartSearchBounds

end Papers.arxiv_2310_14141
