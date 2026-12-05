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

public import Papers.arxiv_2310_14141.QuantumSearchCore
public import Papers.arxiv_2310_14141.SpectralDecomposition
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Quantum Search on Symmetric `t`-Designs: Resolvent Sums & Circulant Secular Reduction

Formalizes the diagonal and same-part resolvent sums and the circulant `m × m` secular matrix
factorization from Section 3.1 (`sn-article.tex:272–290`), Section 3.2 Case 3
(`sn-article.tex:400–408`), and Section 3.2 "All marked vertices are in the same part"
(`sn-article.tex:426–445`) of Lugão and Portugal (arXiv:2310.14141v1).

## Main declarations

- **Resolvent sums**: `Papers.arxiv_2310_14141.spectralProj_mulVec_single_dot_self`,
  `designSpectralProj_mulVec_single_dot_self`, `secularSumOne_diag_eq`, `secularSumTwo_diag_eq`,
  `InSamePart`, `inSamePart_def`, `inSamePart_image_inl`, `inSamePart_image_inr`,
  `inSamePart_singleton`, `inSamePart_pair`, `InSamePart.isLeft_eq`,
  `secularSumOne_samePart_ne_eq`, `secularSumTwo_samePart_ne_eq`
- **Circulant `m × m` secular reduction**: `det_sub_smul_one_add_smul_allOnesMatrix`,
  `mulVec_allOnes_circulant`, `mulVec_sumZero_circulant`, `sumLinearMap`, `sumLinearMap_def`,
  `sumLinearMap_apply`, `finrank_ker_sumLinearMap`, `ker_sumLinearMap_le_eigenspace`,
  `samePartWeights`, `samePartWeights_def`, `samePartWeights_zero`..`three`,
  `sum_samePartWeights`, `samePartWeights_nonneg`, `samePartSecularDiag`,
  `samePartSecularDiag_def`, `samePartSecularOff`, `samePartSecularOff_def`,
  `secularMatrix_samePart_eq`, `samePartSecularDiag_sub_samePartSecularOff`,
  `samePartSecularDiag_sub_samePartSecularOff_eq_zero_iff`,
  `samePartSecularDiag_add_mul_samePartSecularOff`, `det_secularMatrix_samePart_eq`,
  `overlap_uniform_eq_zero_of_sum_eq_zero`

## Source correspondence

Corresponds to the resolvent sum evaluations (`sn-article.tex:278–288`, `400–408`) and the
circulant `m × m` secular determinant factorization and zero-sum subspace orthogonality
(`sn-article.tex:426–445`) of `sn-article.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_14141

open scoped Finset Matrix ComplexConjugate

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by
  rcases i with ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

/-! ### 1. Diagonal Spectral Norms and Single-Marked / Same-Part Resolvent Sums -/

section ResolventSums

/-- For any symmetric idempotent projector matrix `E`, `‖E |w⟩‖² = E w w`. -/
theorem spectralProj_mulVec_single_dot_self {V : Type*} [Fintype V] [DecidableEq V]
    {E : Matrix V V ℝ} (hSym : E.IsSymm) (hIdem : E * E = E) (w : V) :
    (E *ᵥ Pi.single w 1) ⬝ᵥ (E *ᵥ Pi.single w 1) = E w w := by
  calc (E *ᵥ Pi.single w 1) ⬝ᵥ (E *ᵥ Pi.single w 1)
      = (Pi.single w 1 ᵥ* Eᵀ) ⬝ᵥ (E *ᵥ Pi.single w 1) := by
        rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    _ = Pi.single w 1 ⬝ᵥ (Eᵀ *ᵥ (E *ᵥ Pi.single w 1)) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = Pi.single w 1 ⬝ᵥ ((E * E) *ᵥ Pi.single w 1) := by rw [hSym.eq, Matrix.mulVec_mulVec]
    _ = E w w := by simp [hIdem]

/-- Specialization of `spectralProj_mulVec_single_dot_self` to `designSpectralProj`. -/
theorem designSpectralProj_mulVec_single_dot_self {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) (i : Fin 4) (w : V ⊕ B) :
    (designSpectralProj V B t v k l i *ᵥ Pi.single w 1) ⬝ᵥ
        (designSpectralProj V B t v k l i *ᵥ Pi.single w 1) =
      designSpectralProj V B t v k l i w w :=
  spectralProj_mulVec_single_dot_self (designSpectralProj_isSymm B t v k l i)
    (designSpectralProj_mul_self ht htv hB hsym i) w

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

private lemma secularSumOne_samePart_aux {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) {w w' : V ⊕ B}
    (hsame : w.isLeft = w'.isLeft) :
    secularSumOne (designEigenvalue t v k l) (designSpectralProj V B t v k l) w w' =
      (if w = w' then ((v : ℝ) - 1) / v else -(1 : ℝ) / v) *
        ((k : ℝ) / ((k : ℝ) ^ 2 - (designReplication t v k l : ℝ) +
          (designPairCount t v k l : ℝ))) + 1 / (4 * (v : ℝ) * (k : ℝ)) := by
  obtain ⟨_, _, hk_pos, hv_pos, hdiff, hden, hlt⟩ := design_real_facts ht htv hB hsym
  obtain ⟨_, hE1, hE2, hE3⟩ := designSpectralProj_samePart_apply B t v k l hsame
  rw [secularSumOne_def, Fin.sum_univ_three, show (Fin.succ 0 : Fin 4) = 1 from rfl,
    show (Fin.succ 1 : Fin 4) = 2 from rfl, show (Fin.succ 2 : Fin 4) = 3 from rfl]
  simp only [designEigenvalue_zero, designEigenvalue_one, designEigenvalue_two,
    designEigenvalue_three, hE1, hE2, hE3]
  have hmid := mid_pair_sum_one hdiff hden hlt
  simp only [div_eq_mul_inv, sub_neg_eq_add] at hmid ⊢
  rw [show (k : ℝ) + (k : ℝ) = 2 * (k : ℝ) by ring,
    show (2 : ℝ)⁻¹ * ((if w = w' then (1 : ℝ) else 0) - (v : ℝ)⁻¹) *
        ((k : ℝ) - Real.sqrt _)⁻¹ +
      (2 : ℝ)⁻¹ * ((if w = w' then (1 : ℝ) else 0) - (v : ℝ)⁻¹) * ((k : ℝ) + Real.sqrt _)⁻¹ =
      (2 : ℝ)⁻¹ * ((if w = w' then (1 : ℝ) else 0) - (v : ℝ)⁻¹) *
        (((k : ℝ) - Real.sqrt _)⁻¹ + ((k : ℝ) + Real.sqrt _)⁻¹) by ring, hmid]
  split_ifs <;> field_simp [hv_pos.ne', hk_pos.ne', hden.ne'] <;> ring

private lemma secularSumTwo_samePart_aux {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) {w w' : V ⊕ B}
    (hsame : w.isLeft = w'.isLeft) :
    secularSumTwo (designEigenvalue t v k l) (designSpectralProj V B t v k l) w w' =
      (if w = w' then ((v : ℝ) - 1) / v else -(1 : ℝ) / v) *
        (((k : ℝ) ^ 2 + (designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) /
          ((k : ℝ) ^ 2 - (designReplication t v k l : ℝ) +
            (designPairCount t v k l : ℝ)) ^ 2) + 1 / (8 * (v : ℝ) * (k : ℝ) ^ 2) := by
  obtain ⟨_, _, hk_pos, hv_pos, hdiff, hden, hlt⟩ := design_real_facts ht htv hB hsym
  obtain ⟨_, hE1, hE2, hE3⟩ := designSpectralProj_samePart_apply B t v k l hsame
  rw [secularSumTwo_def, Fin.sum_univ_three, show (Fin.succ 0 : Fin 4) = 1 from rfl,
    show (Fin.succ 1 : Fin 4) = 2 from rfl, show (Fin.succ 2 : Fin 4) = 3 from rfl]
  simp only [designEigenvalue_zero, designEigenvalue_one, designEigenvalue_two,
    designEigenvalue_three, hE1, hE2, hE3]
  have hmid := mid_pair_sum_two hdiff hden hlt
  simp only [div_eq_mul_inv, sub_neg_eq_add] at hmid ⊢
  rw [show (k : ℝ) + (k : ℝ) = 2 * (k : ℝ) by ring,
    show (2 : ℝ)⁻¹ * ((if w = w' then (1 : ℝ) else 0) - (v : ℝ)⁻¹) *
        (((k : ℝ) - Real.sqrt _) ^ 2)⁻¹ +
      (2 : ℝ)⁻¹ * ((if w = w' then (1 : ℝ) else 0) - (v : ℝ)⁻¹) *
        (((k : ℝ) + Real.sqrt _) ^ 2)⁻¹ =
      (2 : ℝ)⁻¹ * ((if w = w' then (1 : ℝ) else 0) - (v : ℝ)⁻¹) *
        ((((k : ℝ) - Real.sqrt _) ^ 2)⁻¹ + (((k : ℝ) + Real.sqrt _) ^ 2)⁻¹) by ring, hmid]
  split_ifs <;> field_simp [hv_pos.ne', hk_pos.ne', hden.ne'] <;> ring

/-- Closed-form diagonal evaluation of `S_1` (`secularSumOne`) (`sn-article.tex:282`). -/
theorem secularSumOne_diag_eq {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) (w : V ⊕ B) :
    secularSumOne (designEigenvalue t v k l) (designSpectralProj V B t v k l) w w =
      ((v : ℝ) - 1) / (v : ℝ) *
        ((k : ℝ) / ((k : ℝ) ^ 2 - (designReplication t v k l : ℝ) +
          (designPairCount t v k l : ℝ))) + 1 / (4 * (v : ℝ) * (k : ℝ)) := by
  simpa using secularSumOne_samePart_aux ht htv hB hsym (w' := w) rfl

/-- Closed-form diagonal evaluation of `S_2` (`secularSumTwo`) (`sn-article.tex:286`). -/
theorem secularSumTwo_diag_eq {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) (w : V ⊕ B) :
    secularSumTwo (designEigenvalue t v k l) (designSpectralProj V B t v k l) w w =
      ((v : ℝ) - 1) / (v : ℝ) *
        (((k : ℝ) ^ 2 + (designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) /
          ((k : ℝ) ^ 2 - (designReplication t v k l : ℝ) +
            (designPairCount t v k l : ℝ)) ^ 2) + 1 / (8 * (v : ℝ) * (k : ℝ) ^ 2) := by
  simpa using secularSumTwo_samePart_aux ht htv hB hsym (w' := w) rfl

/-- Predicate asserting that all vertices of `W : Finset (V₁ ⊕ V₂)` lie in the same part. -/
def InSamePart {V₁ V₂ : Type*} (W : Finset (V₁ ⊕ V₂)) : Prop :=
  (∀ w ∈ W, ∃ p, w = Sum.inl p) ∨ (∀ w ∈ W, ∃ q, w = Sum.inr q)

/-- Definitional characterization of `InSamePart`. -/
theorem inSamePart_def {V₁ V₂ : Type*} (W : Finset (V₁ ⊕ V₂)) :
    InSamePart W ↔ (∀ w ∈ W, ∃ p, w = Sum.inl p) ∨ (∀ w ∈ W, ∃ q, w = Sum.inr q) := Iff.rfl

/-- Any point-part subset `S.image Sum.inl` satisfies `InSamePart`. -/
theorem inSamePart_image_inl {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂] (S : Finset V₁) :
    InSamePart (S.image (Sum.inl : V₁ → V₁ ⊕ V₂)) :=
  Or.inl fun _ hw ↦ let ⟨p, _, hp⟩ := Finset.mem_image.mp hw; ⟨p, hp.symm⟩

/-- Any block-part subset `T.image Sum.inr` satisfies `InSamePart`. -/
theorem inSamePart_image_inr {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂] (T : Finset V₂) :
    InSamePart (T.image (Sum.inr : V₂ → V₁ ⊕ V₂)) :=
  Or.inr fun _ hw ↦ let ⟨q, _, hq⟩ := Finset.mem_image.mp hw; ⟨q, hq.symm⟩

/-- Any singleton subset `{w}` satisfies `InSamePart`. -/
theorem inSamePart_singleton {V₁ V₂ : Type*} (w : V₁ ⊕ V₂) :
    InSamePart ({w} : Finset (V₁ ⊕ V₂)) := by
  rcases w with p | q
  · exact Or.inl fun u hu ↦ ⟨p, Finset.mem_singleton.mp hu⟩
  · exact Or.inr fun u hu ↦ ⟨q, Finset.mem_singleton.mp hu⟩

/-- Any pair `{w₁, w₂}` with `w₁.isLeft = w₂.isLeft` satisfies `InSamePart`. -/
theorem inSamePart_pair {V₁ V₂ : Type*} [DecidableEq (V₁ ⊕ V₂)] {w₁ w₂ : V₁ ⊕ V₂}
    (hsame : w₁.isLeft = w₂.isLeft) : InSamePart ({w₁, w₂} : Finset (V₁ ⊕ V₂)) := by
  rcases w₁ with p₁ | q₁ <;> rcases w₂ with p₂ | q₂
  · exact Or.inl fun u hu ↦ by
      rcases Finset.mem_insert.mp hu with rfl | hu2
      exacts [⟨p₁, rfl⟩, ⟨p₂, Finset.mem_singleton.mp hu2⟩]
  · simp at hsame
  · simp at hsame
  · exact Or.inr fun u hu ↦ by
      rcases Finset.mem_insert.mp hu with rfl | hu2
      exacts [⟨q₁, rfl⟩, ⟨q₂, Finset.mem_singleton.mp hu2⟩]

/-- Two members of `W` satisfying `InSamePart W` lie on the same side of `V₁ ⊕ V₂`. -/
theorem InSamePart.isLeft_eq {V₁ V₂ : Type*} {W : Finset (V₁ ⊕ V₂)} (hW : InSamePart W)
    {w w' : V₁ ⊕ V₂} (hw : w ∈ W) (hw' : w' ∈ W) : w.isLeft = w'.isLeft := by
  rcases hW with hL | hR
  · obtain ⟨p, rfl⟩ := hL w hw; obtain ⟨p', rfl⟩ := hL w' hw'; rfl
  · obtain ⟨q, rfl⟩ := hR w hw; obtain ⟨q', rfl⟩ := hR w' hw'; rfl

/-- Off-diagonal evaluation of `S^{(1)}_{w, w'}` for `w ≠ w'` in the same part
(`sn-article.tex:404`). -/
theorem secularSumOne_samePart_ne_eq {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {w w' : V ⊕ B} (hsame : w.isLeft = w'.isLeft) (hne : w ≠ w') :
    secularSumOne (designEigenvalue t v k l) (designSpectralProj V B t v k l) w w' =
      -(k : ℝ) / ((v : ℝ) * ((k : ℝ) ^ 2 - (designReplication t v k l : ℝ) +
        (designPairCount t v k l : ℝ))) + 1 / (4 * (v : ℝ) * (k : ℝ)) := by
  obtain ⟨_, _, hk_pos, hv_pos, _, hden, _⟩ := design_real_facts ht htv hB hsym
  rw [secularSumOne_samePart_aux ht htv hB hsym hsame, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  field_simp [hv_pos.ne', hk_pos.ne', hden.ne']

/-- Off-diagonal evaluation of `S^{(2)}_{w, w'}` for `w ≠ w'` in the same part
(`sn-article.tex:405`). -/
theorem secularSumTwo_samePart_ne_eq {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {w w' : V ⊕ B} (hsame : w.isLeft = w'.isLeft) (hne : w ≠ w') :
    secularSumTwo (designEigenvalue t v k l) (designSpectralProj V B t v k l) w w' =
      -((k : ℝ) ^ 2 + (designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) /
        ((v : ℝ) * ((k : ℝ) ^ 2 - (designReplication t v k l : ℝ) +
          (designPairCount t v k l : ℝ)) ^ 2) + 1 / (8 * (v : ℝ) * (k : ℝ) ^ 2) := by
  obtain ⟨_, _, hk_pos, hv_pos, _, hden, _⟩ := design_real_facts ht htv hB hsym
  rw [secularSumTwo_samePart_aux ht htv hB hsym hsame, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  field_simp [hv_pos.ne', hk_pos.ne', hden.ne']

end ResolventSums

/-! ### 2. Circulant `m × m` Matrix Spectrum and Secular Factorization -/

section CirculantSecular

/-- Determinant of the `m × m` circulant matrix `(a - b) I + b J` (`sn-article.tex:439`). -/
theorem det_sub_smul_one_add_smul_allOnesMatrix {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hcard : Fintype.card α = m) (hm : 1 ≤ m) (a b : ℝ) :
    ((a - b) • (1 : Matrix α α ℝ) + b • allOnesMatrix α α).det =
      (a - b) ^ (m - 1) * (a + ((m : ℝ) - 1) * b) := by
  by_cases hab : a - b = 0
  · obtain rfl : a = b := sub_eq_zero.mp hab
    simp only [sub_self, zero_smul, zero_add]
    by_cases hm1 : m = 1
    · subst hm1; obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hcard
      rw [Matrix.det_unique, Matrix.smul_apply, allOnesMatrix_apply, smul_eq_mul, mul_one]
      norm_num
    · obtain ⟨x, y, hxy⟩ :=
        Fintype.one_lt_card_iff.mp (hcard ▸ lt_of_le_of_ne hm (Ne.symm hm1))
      rw [Matrix.det_zero_of_row_eq hxy (funext fun _ ↦ by simp),
        zero_pow (by omega : m - 1 ≠ 0), zero_mul]
  · let r : ℝ := b / (a - b)
    have hfac : (a - b) • (1 : Matrix α α ℝ) + b • allOnesMatrix α α =
        (a - b) • ((1 : Matrix α α ℝ) + r • allOnesMatrix α α) := by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, allOnesMatrix_apply, r]
      field_simp [hab]
    have hrJ : r • allOnesMatrix α α =
        Matrix.replicateCol Unit (fun _ : α ↦ r) *
          Matrix.replicateRow Unit (fun _ : α ↦ (1 : ℝ)) := by ext i j; simp [Matrix.mul_apply]
    have hdot : (fun _ : α ↦ (1 : ℝ)) ⬝ᵥ (fun _ : α ↦ r) = (m : ℝ) * r := by
      simp [dotProduct, hcard]
    have hpow : (a - b) ^ m = (a - b) ^ (m - 1) * (a - b) := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [hfac, Matrix.det_smul, hrJ, Matrix.det_one_add_replicateCol_mul_replicateRow, hcard,
      hdot, hpow]
    dsimp only [r]; field_simp [hab]; ring

/-- The all-ones vector is an `(a + (m - 1) b)`-eigenvector of `(a - b) I + b J`. -/
theorem mulVec_allOnes_circulant {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hcard : Fintype.card α = m) (a b : ℝ) :
    ((a - b) • (1 : Matrix α α ℝ) + b • allOnesMatrix α α) *ᵥ (fun _ ↦ (1 : ℝ)) =
      (a + ((m : ℝ) - 1) * b) • (fun _ ↦ (1 : ℝ)) := by
  ext x; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp [Matrix.mulVec, dotProduct, hcard]; ring

/-- Every zero-sum vector `u` (`∑ x, u x = 0`) is an `(a - b)`-eigenvector of
`(a - b) I + b J`. -/
theorem mulVec_sumZero_circulant {α : Type*} [Fintype α] [DecidableEq α] (a b : ℝ)
    {u : α → ℝ} (hu : ∑ x : α, u x = 0) :
    ((a - b) • (1 : Matrix α α ℝ) + b • allOnesMatrix α α) *ᵥ u = (a - b) • u := by
  ext x; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp [Matrix.mulVec, dotProduct, hu]

/-- Coordinate-sum linear functional `u ↦ ∑ x, u x` on `α → ℝ`. -/
def sumLinearMap (α : Type*) [Fintype α] : (α → ℝ) →ₗ[ℝ] ℝ where
  toFun u := ∑ x : α, u x
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

/-- Definitional unfolding of `sumLinearMap`. -/
theorem sumLinearMap_def (α : Type*) [Fintype α] :
    (sumLinearMap α : (α → ℝ) → ℝ) = fun u ↦ ∑ x : α, u x := by rfl

/-- Evaluation of `sumLinearMap`. -/
@[simp, grind =]
theorem sumLinearMap_apply (α : Type*) [Fintype α] (u : α → ℝ) :
    sumLinearMap α u = ∑ x : α, u x := by rfl

/-- The hyperplane `{u : α → ℝ // ∑ x, u x = 0}` has dimension `m - 1` (`sn-article.tex:439`). -/
theorem finrank_ker_sumLinearMap {α : Type*} [Fintype α] {m : ℕ} (hcard : Fintype.card α = m)
    (hm : 1 ≤ m) :
    Module.finrank ℝ (LinearMap.ker (sumLinearMap α)) = m - 1 := by
  classical
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
  have hrange : LinearMap.range (sumLinearMap α) = ⊤ :=
    eq_top_iff.mpr fun c _ ↦ ⟨Pi.single x₀ c, by simp⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker (sumLinearMap α)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_pi, hcard] at hdim; omega

/-- Every vector in `ker (sumLinearMap α)` lies in the `(a - b)`-eigenspace of
`(a - b) I + b J`. -/
theorem ker_sumLinearMap_le_eigenspace {α : Type*} [Fintype α] [DecidableEq α] (a b : ℝ) :
    LinearMap.ker (sumLinearMap α) ≤
      Module.End.eigenspace
        (Matrix.toLin' ((a - b) • (1 : Matrix α α ℝ) + b • allOnesMatrix α α))
        (a - b) := fun u hu ↦ by
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  exact mulVec_sumZero_circulant a b (LinearMap.mem_ker.mp hu)

/-- Spectral weights `![m/(2v), (v-m)/(2v), (v-m)/(2v), m/(2v)]` for `m` same-part vertices. -/
noncomputable def samePartWeights (v m : ℕ) : Fin 4 → ℝ :=
  ![(m : ℝ) / (2 * (v : ℝ)), ((v : ℝ) - (m : ℝ)) / (2 * (v : ℝ)),
    ((v : ℝ) - (m : ℝ)) / (2 * (v : ℝ)), (m : ℝ) / (2 * (v : ℝ))]

/-- Definitional unfolding of `samePartWeights`. -/
theorem samePartWeights_def (v m : ℕ) :
    samePartWeights v m =
      ![(m : ℝ) / (2 * (v : ℝ)), ((v : ℝ) - (m : ℝ)) / (2 * (v : ℝ)),
        ((v : ℝ) - (m : ℝ)) / (2 * (v : ℝ)), (m : ℝ) / (2 * (v : ℝ))] := by rfl

/-- Evaluation of `samePartWeights v m` at index `0`. -/
@[simp, grind =]
theorem samePartWeights_zero (v m : ℕ) :
    samePartWeights v m 0 = (m : ℝ) / (2 * (v : ℝ)) := by rfl

/-- Evaluation of `samePartWeights v m` at index `1`. -/
@[simp, grind =]
theorem samePartWeights_one (v m : ℕ) :
    samePartWeights v m 1 = ((v : ℝ) - (m : ℝ)) / (2 * (v : ℝ)) := by rfl

/-- Evaluation of `samePartWeights v m` at index `2`. -/
@[simp, grind =]
theorem samePartWeights_two (v m : ℕ) :
    samePartWeights v m 2 = ((v : ℝ) - (m : ℝ)) / (2 * (v : ℝ)) := by rfl

/-- Evaluation of `samePartWeights v m` at index `3`. -/
@[simp, grind =]
theorem samePartWeights_three (v m : ℕ) :
    samePartWeights v m 3 = (m : ℝ) / (2 * (v : ℝ)) := by rfl

/-- Normalization `∑ l : Fin 4, samePartWeights v m l = 1` when `v ≠ 0`. -/
theorem sum_samePartWeights {v m : ℕ} (hv : v ≠ 0) : ∑ l : Fin 4, samePartWeights v m l = 1 := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv
  rw [Fin.sum_univ_four]
  simp only [samePartWeights_zero, samePartWeights_one, samePartWeights_two, samePartWeights_three]
  field_simp [hv_ne]; ring

/-- Nonnegativity of `samePartWeights v m` when `m ≤ v`. -/
theorem samePartWeights_nonneg {v m : ℕ} (hmv : m ≤ v) (l : Fin 4) :
    0 ≤ samePartWeights v m l := by
  have hm_le : (m : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr hmv
  induction l using fin4_cases
  · rw [samePartWeights_zero]; exact div_nonneg (Nat.cast_nonneg m) (by positivity)
  · rw [samePartWeights_one]; exact div_nonneg (by linarith) (by positivity)
  · rw [samePartWeights_two]; exact div_nonneg (by linarith) (by positivity)
  · rw [samePartWeights_three]; exact div_nonneg (Nat.cast_nonneg m) (by positivity)

/-- Common diagonal entry `a(γ, λ)` of `secularMatrix` on a same-part subset `W`. -/
noncomputable def samePartSecularDiag (v k r lam2 γ lam : ℝ) : ℝ :=
  1 + (2 * v)⁻¹ / (lam + γ * k) +
    ((2 : ℝ)⁻¹ * (1 - v⁻¹)) / (lam + γ * Real.sqrt (r - lam2)) +
    ((2 : ℝ)⁻¹ * (1 - v⁻¹)) / (lam - γ * Real.sqrt (r - lam2)) + (2 * v)⁻¹ / (lam - γ * k)

/-- Definitional unfolding of `samePartSecularDiag`. -/
theorem samePartSecularDiag_def (v k r lam2 γ lam : ℝ) :
    samePartSecularDiag v k r lam2 γ lam =
      1 + (2 * v)⁻¹ / (lam + γ * k) +
        ((2 : ℝ)⁻¹ * (1 - v⁻¹)) / (lam + γ * Real.sqrt (r - lam2)) +
        ((2 : ℝ)⁻¹ * (1 - v⁻¹)) / (lam - γ * Real.sqrt (r - lam2)) +
        (2 * v)⁻¹ / (lam - γ * k) := by rfl

/-- Common off-diagonal entry `b(γ, λ)` of `secularMatrix` on a same-part subset `W`. -/
noncomputable def samePartSecularOff (v k r lam2 γ lam : ℝ) : ℝ :=
  (2 * v)⁻¹ / (lam + γ * k) + ((2 : ℝ)⁻¹ * (-v⁻¹)) / (lam + γ * Real.sqrt (r - lam2)) +
    ((2 : ℝ)⁻¹ * (-v⁻¹)) / (lam - γ * Real.sqrt (r - lam2)) + (2 * v)⁻¹ / (lam - γ * k)

/-- Definitional unfolding of `samePartSecularOff`. -/
theorem samePartSecularOff_def (v k r lam2 γ lam : ℝ) :
    samePartSecularOff v k r lam2 γ lam =
      (2 * v)⁻¹ / (lam + γ * k) + ((2 : ℝ)⁻¹ * (-v⁻¹)) / (lam + γ * Real.sqrt (r - lam2)) +
        ((2 : ℝ)⁻¹ * (-v⁻¹)) / (lam - γ * Real.sqrt (r - lam2)) +
        (2 * v)⁻¹ / (lam - γ * k) := by rfl

/-- Circulant decomposition `Λ_λ = (a - b) I + b J` for a same-part subset `W`
(`sn-article.tex:430-438`). -/
theorem secularMatrix_samePart_eq {V : Type*} [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} {W : Finset (V ⊕ B)} (hW_part : InSamePart W) (γ lam : ℝ) :
    let r := (designReplication t v k l : ℝ)
    let lam2 := (designPairCount t v k l : ℝ)
    let a := samePartSecularDiag v k r lam2 γ lam
    let b := samePartSecularOff v k r lam2 γ lam
    secularMatrix (designEigenvalue t v k l) (designSpectralProj V B t v k l) γ lam W =
      (a - b) • (1 : Matrix W W ℝ) + b • allOnesMatrix W W := by
  intro r lam2 a b; ext w w'
  obtain ⟨hE0, hE1, hE2, hE3⟩ :=
    designSpectralProj_samePart_apply B t v k l (hW_part.isLeft_eq w.2 w'.2)
  rw [secularMatrix_apply, Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.one_apply, allOnesMatrix_apply, smul_eq_mul, smul_eq_mul, mul_one]
  simp only [designEigenvalue_zero, designEigenvalue_one, designEigenvalue_two,
    designEigenvalue_three, hE0, hE1, hE2, hE3]
  by_cases hww : w = w'
  · subst hww
    simp only [↓reduceIte, mul_one, sub_add_cancel, a, samePartSecularDiag_def, r, lam2]
    ring
  · have hval : w.1 ≠ w'.1 := fun h ↦ hww (Subtype.ext h)
    simp only [hww, hval, ↓reduceIte, zero_sub, mul_zero, zero_add, b, samePartSecularOff_def,
      r, lam2]
    ring

/-- Cancellation of `±k` poles in `a - b` (`sn-article.tex:441`):
`a - b = 1 + λ / (λ² - γ² (r - λ₂))`. -/
theorem samePartSecularDiag_sub_samePartSecularOff {v k r lam2 γ lam : ℝ}
    (h1 : lam + γ * k ≠ 0) (h2 : lam - γ * k ≠ 0)
    (h3 : lam + γ * Real.sqrt (r - lam2) ≠ 0) (h4 : lam - γ * Real.sqrt (r - lam2) ≠ 0)
    (hdiff : 0 ≤ r - lam2) :
    samePartSecularDiag v k r lam2 γ lam - samePartSecularOff v k r lam2 γ lam =
      1 + lam / (lam ^ 2 - γ ^ 2 * (r - lam2)) := by
  set s := Real.sqrt (r - lam2)
  have hmul : (lam + γ * s) * (lam - γ * s) = lam ^ 2 - γ ^ 2 * s ^ 2 := by ring
  have hden_s : lam ^ 2 - γ ^ 2 * s ^ 2 ≠ 0 := hmul ▸ mul_ne_zero h3 h4
  have hs_sub : lam ^ 2 - γ ^ 2 * s ^ 2 = lam ^ 2 - γ ^ 2 * (r - lam2) := by
    rw [Real.sq_sqrt hdiff]
  rw [← hs_sub, samePartSecularDiag_def, samePartSecularOff_def]
  change 1 + (2 * v)⁻¹ / (lam + γ * k) + ((2 : ℝ)⁻¹ * (1 - v⁻¹)) / (lam + γ * s) +
      ((2 : ℝ)⁻¹ * (1 - v⁻¹)) / (lam - γ * s) + (2 * v)⁻¹ / (lam - γ * k) -
      ((2 * v)⁻¹ / (lam + γ * k) + ((2 : ℝ)⁻¹ * (-v⁻¹)) / (lam + γ * s) +
        ((2 : ℝ)⁻¹ * (-v⁻¹)) / (lam - γ * s) + (2 * v)⁻¹ / (lam - γ * k)) = _
  field_simp [h1, h2, h3, h4, hden_s]; ring

/-- Root characterization for the degenerate circulant branch `a - b = 0` (`sn-article.tex:441`
remark): away from the unperturbed poles, `a - b = 0 ↔ λ² + λ - γ² (r - λ₂) = 0`. By
`overlap_uniform_eq_zero_of_sum_eq_zero`, every `u ∈ ker (sumLinearMap W)` produces zero overlap
with `uniformInitialState`. -/
theorem samePartSecularDiag_sub_samePartSecularOff_eq_zero_iff {v k r lam2 γ lam : ℝ}
    (h1 : lam + γ * k ≠ 0) (h2 : lam - γ * k ≠ 0)
    (h3 : lam + γ * Real.sqrt (r - lam2) ≠ 0) (h4 : lam - γ * Real.sqrt (r - lam2) ≠ 0)
    (hdiff : 0 ≤ r - lam2) :
    samePartSecularDiag v k r lam2 γ lam - samePartSecularOff v k r lam2 γ lam = 0 ↔
      lam ^ 2 + lam - γ ^ 2 * (r - lam2) = 0 := by
  have hden : lam ^ 2 - γ ^ 2 * (r - lam2) ≠ 0 := by
    have hmul : (lam + γ * Real.sqrt (r - lam2)) * (lam - γ * Real.sqrt (r - lam2)) =
        lam ^ 2 - γ ^ 2 * (r - lam2) := by
      calc (lam + γ * Real.sqrt (r - lam2)) * (lam - γ * Real.sqrt (r - lam2))
          = lam ^ 2 - γ ^ 2 * (Real.sqrt (r - lam2)) ^ 2 := by ring
        _ = lam ^ 2 - γ ^ 2 * (r - lam2) := by rw [Real.sq_sqrt hdiff]
    exact hmul ▸ mul_ne_zero h3 h4
  rw [samePartSecularDiag_sub_samePartSecularOff h1 h2 h3 h4 hdiff,
    show 1 + lam / (lam ^ 2 - γ ^ 2 * (r - lam2)) =
      (lam ^ 2 + lam - γ ^ 2 * (r - lam2)) / (lam ^ 2 - γ ^ 2 * (r - lam2)) by
        rw [one_add_div hden]; ring,
    div_eq_zero_iff, or_iff_left hden]

/-- Exact identity for the uniform eigenvalue `a + (m - 1) b` of `Λ_λ` (`sn-article.tex:443`). -/
theorem samePartSecularDiag_add_mul_samePartSecularOff (v m : ℕ) (hv : v ≠ 0)
    {t k l : ℕ} (γ lam : ℝ) :
    samePartSecularDiag v k (designReplication t v k l) (designPairCount t v k l) γ lam +
        ((m : ℝ) - 1) *
          samePartSecularOff v k (designReplication t v k l) (designPairCount t v k l) γ lam =
      1 + ∑ i : Fin 4, samePartWeights v m i / (lam + γ * designEigenvalue t v k l i) := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv
  rw [Fin.sum_univ_four, samePartSecularDiag_def, samePartSecularOff_def]
  simp only [samePartWeights_zero, samePartWeights_one, samePartWeights_two, samePartWeights_three,
    designEigenvalue_zero, designEigenvalue_one, designEigenvalue_two, designEigenvalue_three,
    mul_neg, sub_eq_add_neg]
  have h0 : (2 * (v : ℝ))⁻¹ + ((m : ℝ) - 1) * (2 * (v : ℝ))⁻¹ = (m : ℝ) / (2 * (v : ℝ)) := by
    field_simp [hv_ne]; ring
  have h1 : (2 : ℝ)⁻¹ * (1 + -(v : ℝ)⁻¹) + ((m : ℝ) - 1) * -((2 : ℝ)⁻¹ * (v : ℝ)⁻¹) =
      ((v : ℝ) + -(m : ℝ)) / (2 * (v : ℝ)) := by field_simp [hv_ne]; ring
  set s := Real.sqrt ((designReplication t v k l : ℝ) + -(designPairCount t v k l : ℝ))
  calc 1 + (2 * (v : ℝ))⁻¹ / (lam + γ * k) +
        ((2 : ℝ)⁻¹ * (1 + -(v : ℝ)⁻¹)) / (lam + γ * s) +
        ((2 : ℝ)⁻¹ * (1 + -(v : ℝ)⁻¹)) / (lam + -(γ * s)) +
        (2 * (v : ℝ))⁻¹ / (lam + -(γ * k)) +
        ((m : ℝ) - 1) * ((2 * (v : ℝ))⁻¹ / (lam + γ * k) +
          -((2 : ℝ)⁻¹ * (v : ℝ)⁻¹) / (lam + γ * s) +
          -((2 : ℝ)⁻¹ * (v : ℝ)⁻¹) / (lam + -(γ * s)) + (2 * (v : ℝ))⁻¹ / (lam + -(γ * k)))
      = 1 + ((2 * (v : ℝ))⁻¹ + ((m : ℝ) - 1) * (2 * (v : ℝ))⁻¹) / (lam + γ * k) +
          ((2 : ℝ)⁻¹ * (1 + -(v : ℝ)⁻¹) + ((m : ℝ) - 1) * -((2 : ℝ)⁻¹ * (v : ℝ)⁻¹)) /
            (lam + γ * s) +
          ((2 : ℝ)⁻¹ * (1 + -(v : ℝ)⁻¹) + ((m : ℝ) - 1) * -((2 : ℝ)⁻¹ * (v : ℝ)⁻¹)) /
            (lam + -(γ * s)) +
          ((2 * (v : ℝ))⁻¹ + ((m : ℝ) - 1) * (2 * (v : ℝ))⁻¹) / (lam + -(γ * k)) := by ring
    _ = _ := by rw [h0, h1]; ring

/-- Determinant factorization of `secularMatrix` for `m` marked vertices in the same part
(`sn-article.tex:439-443`). -/
theorem det_secularMatrix_samePart_eq {V : Type*} [Fintype V] [DecidableEq V] {t v k l m : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {W : Finset (V ⊕ B)} (hW_part : InSamePart W) (hW_card : #W = m)
    (hm : 1 ≤ m) {γ lam : ℝ} (hreg : ∀ i : Fin 4, lam + γ * designEigenvalue t v k l i ≠ 0) :
    (secularMatrix (designEigenvalue t v k l) (designSpectralProj V B t v k l) γ lam W).det =
      (1 + lam / (lam ^ 2 - γ ^ 2 *
          ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)))) ^ (m - 1) *
        (1 + ∑ i : Fin 4, samePartWeights v m i / (lam + γ * designEigenvalue t v k l i)) := by
  obtain ⟨hv3, _, _, _, hdiff, _, _⟩ := design_real_facts ht htv hB hsym
  have h1 : lam + γ * (k : ℝ) ≠ 0 := by simpa using hreg 0
  have h2 : lam - γ * (k : ℝ) ≠ 0 := by simpa [sub_eq_add_neg, mul_neg] using hreg 3
  have h3 : lam + γ * Real.sqrt ((designReplication t v k l : ℝ) -
      (designPairCount t v k l : ℝ)) ≠ 0 := by simpa using hreg 1
  have h4 : lam - γ * Real.sqrt ((designReplication t v k l : ℝ) -
      (designPairCount t v k l : ℝ)) ≠ 0 := by simpa [sub_eq_add_neg, mul_neg] using hreg 2
  rw [secularMatrix_samePart_eq hW_part γ lam,
    det_sub_smul_one_add_smul_allOnesMatrix ((Fintype.card_coe W).trans hW_card) hm,
    samePartSecularDiag_sub_samePartSecularOff h1 h2 h3 h4 hdiff,
    samePartSecularDiag_add_mul_samePartSecularOff v m (by omega) γ lam]

/-- Any `searchHamiltonian` eigenvector from a zero-sum vector `u` in `ker Λ_λ` is orthogonal to
the uniform initial state (`sn-article.tex:439-441`). -/
theorem overlap_uniform_eq_zero_of_sum_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) {γ lam : ℝ}
    (hreg : ∀ i : Fin 4, lam + γ * designEigenvalue t v k l i ≠ 0) (W : Finset (V ⊕ B))
    {u : W → ℝ} (hu_ker : secularMatrix (designEigenvalue t v k l)
      (designSpectralProj V B t v k l) γ lam W *ᵥ u = 0)
    (hu_sum : ∑ w : W, u w = 0) :
    uniformInitialState (V ⊕ B) ⬝ᵥ
      (ker_secularMatrix_equiv_eigenspace (isSpectralDecomp4_design ht htv hB hsym) hreg W
        ⟨u, hu_ker⟩).1 = 0 := by
  have hov := (overlap_eigenvector_uniform (isSpectralDecomp4_design ht htv hB hsym)
    (designSpectralProj_zero_eq hB hsym) γ lam W u).1
  rw [ker_secularMatrix_equiv_eigenspace_apply, hov, hu_sum, mul_zero]

end CirculantSecular

end Papers.arxiv_2310_14141
