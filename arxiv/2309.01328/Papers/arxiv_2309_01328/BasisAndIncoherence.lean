module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Feng Cai, Jae Kyu Choi, Jingyang Li,
   Guojian Yin, "Restoration Guarantee of Image Inpainting via Low Rank Patch Matrix
   Completion", arXiv:2309.01328 (v1), https://arxiv.org/abs/2309.01328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01328.Defs

/-!
# Sampling Basis Properties, Operator Norm Bounds, and Tangent Space Incoherence

Formalization of Observation 3.1, Lemma 3.2, and Lemma 3.3 from Section 3 of
`arXiv:2309.01328v1`, together with orthogonal projection identities for the sampling operators
`projB` ($\bmB$), `projBCompl` ($\bmB^{\perp}$), `distinctSampleOpB` ($\bmB_{\La}'$), and
tangent-space projection `tangentProj` ($\calP_{\TT}$).

## Main declarations

- **Observation 3.1 (`obs:Bomega`) & lifting identities**: `frobInner_samplingBasis_self`,
  `frobNorm_samplingBasis`, `frobInner_samplingBasis_eq_zero`, `sum_pixelOccurrence_eq`,
  `sum_pixelOccurrence_cast_eq`, `liftBlockDiag_eq_sum_samplingBasis`,
  `liftBlockDiag_injective`, `projB_liftBlockDiag`, `projBCompl_liftBlockDiag`.
- **Sampling operator projections & Parseval**: `frobInner_projB_symm`, `projB_projB`,
  `projBCompl_projBCompl`, `distinctSampleOpB_distinctSampleOpB`, `frobInner_projB_projBCompl`,
  `frobNorm_sq_eq_projB_add_projBCompl`, `sum_frobInner_samplingBasis_sq_le`,
  `projB_distinctSampleOpB`, `distinctSampleOpB_projB`,
  `projB_sub_distinctSampleOpB_singleSampleOpB`.
- **Block-SVD & tangent projection identities**: `BlockCompactSVD.U_transpose_mul_U`,
  `BlockCompactSVD.V_transpose_mul_V`, `liftBlockDiag_eq_U_mul_diagonal_mul_V_transpose`,
  `frobInner_tangentProj_symm`, `tangentProj_tangentProj`, `tangentProjCompl_tangentProjCompl`,
  `frobInner_tangentProj_tangentProjCompl`, `frobNorm_sq_eq_tangentProj_add_tangentProjCompl`,
  `frobNorm_tangentProj_sq_le`, `tangentProj_U_mul_V_transpose`, `frobNorm_U_mul_V_transpose_sq`.
- **Lemma 3.2 (`lemma:opnorm:B:general`)**: `inv_sqrt_pixelOccurrence_le_basisOpNorm`,
  `basisOpNorm_le_four_mul_inv_sqrt_pixelOccurrence`, `min_pixelOccurrence_ge`,
  `max_pixelOccurrence_le`, `basisOpNorm_le_upper`, `basisOpNorm_div_le`.
- **Lemma 3.3 (`lemma:incoh`)**: `frobNorm_tangentProj_samplingBasis_sq_le`,
  `bTwoNorm_tangentProj_inv_mul_samplingBasis_sq_le`.

## Source correspondence

Corresponds to `template.tex`, Section 3 (`template.tex:447-517`):
- Observation 3.1 (`\label{obs:Bomega}`, `template.tex:449-458`).
- Lemma 3.2 (`\label{lemma:opnorm:B:general}`, `template.tex:460-485`).
- Lemma 3.3 (`\label{lemma:incoh}`, `template.tex:490-517`).
-/

namespace Papers.arxiv_2309_01328

open Finset Matrix
open scoped BigOperators

public section

noncomputable section

/-! ### 1. Bilinearity of `frobInner` and Observation 3.1 (`obs:Bomega`) -/

section Bilinearity

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma frobInner_zero_left (B : Matrix ι κ ℝ) : frobInner 0 B = 0 := by
  simp [frobInner_eq_sum]

lemma frobInner_zero_right (A : Matrix ι κ ℝ) : frobInner A 0 = 0 := by
  simp [frobInner_eq_sum]

lemma frobInner_add_left (A₁ A₂ B : Matrix ι κ ℝ) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  simp only [frobInner_eq_sum, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma frobInner_add_right (A B₁ B₂ : Matrix ι κ ℝ) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  simp only [frobInner_eq_sum, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma frobInner_sub_left (A₁ A₂ B : Matrix ι κ ℝ) :
    frobInner (A₁ - A₂) B = frobInner A₁ B - frobInner A₂ B := by
  simp only [frobInner_eq_sum, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma frobInner_sub_right (A B₁ B₂ : Matrix ι κ ℝ) :
    frobInner A (B₁ - B₂) = frobInner A B₁ - frobInner A B₂ := by
  simp only [frobInner_eq_sum, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma frobInner_smul_left (c : ℝ) (A B : Matrix ι κ ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp only [frobInner_eq_sum, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma frobInner_smul_right (c : ℝ) (A B : Matrix ι κ ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_symm, frobInner_smul_left, frobInner_symm]

lemma frobInner_sum_left {α : Type*} (s : Finset α) (f : α → Matrix ι κ ℝ) (B : Matrix ι κ ℝ) :
    frobInner (∑ x ∈ s, f x) B = ∑ x ∈ s, frobInner (f x) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobInner_zero_left]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_left, ih]

lemma frobInner_sum_right {α : Type*} (A : Matrix ι κ ℝ) (s : Finset α) (f : α → Matrix ι κ ℝ) :
    frobInner A (∑ x ∈ s, f x) = ∑ x ∈ s, frobInner A (f x) := by
  rw [frobInner_symm, frobInner_sum_left]
  exact Finset.sum_congr rfl fun x _ ↦ frobInner_symm _ _

lemma frobNorm_smul (c : ℝ) (A : Matrix ι κ ℝ) : frobNorm (c • A) = |c| * frobNorm A := by
  rw [frobNorm_def, frobInner_smul_left, frobInner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, frobNorm_def]

end Bilinearity

lemma samplingBasis_eq_zero_of_occurrence_eq_zero {N K n N_p : ℕ}
    (φ : PatchMap N K n N_p) {ω : Pixel N} (hω : pixelOccurrence φ ω = 0) :
    samplingBasis φ ω = 0 := by
  ext ⟨k₁, i⟩ ⟨k₂, j⟩
  simp [samplingBasis_apply, hω]

/-- Observation 3.1(1): each normalized sampling basis matrix `B_ω` with `c_ω > 0` has unit
Frobenius self-inner product `⟨B_ω, B_ω⟩ = 1`. -/
lemma frobInner_samplingBasis_self {N K n N_p : ℕ} {φ : PatchMap N K n N_p} {ω : Pixel N}
    (hω : 0 < pixelOccurrence φ ω) :
    frobInner (samplingBasis φ ω) (samplingBasis φ ω) = 1 := by
  rw [frobInner_eq_sum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := Fin K) (α₂ := Fin N_p)]
  set r : ℝ := (Real.sqrt (pixelOccurrence φ ω : ℝ))⁻¹
  have hterm : ∀ (k₁ : Fin K) (i : PatchCoord n) (k₂ : Fin K) (j : Fin N_p),
      samplingBasis φ ω (k₁, i) (k₂, j) * samplingBasis φ ω (k₁, i) (k₂, j) =
        if k₁ = k₂ ∧ φ k₁ i j = ω then r ^ 2 else 0 := by
    intro k₁ i k₂ j
    simp only [samplingBasis_apply]
    split_ifs <;> simp [r, sq]
  have hsum_k₂ : ∀ (k₁ : Fin K) (i : PatchCoord n),
      (∑ k₂ : Fin K, ∑ j : Fin N_p,
        samplingBasis φ ω (k₁, i) (k₂, j) * samplingBasis φ ω (k₁, i) (k₂, j)) =
      ∑ j : Fin N_p, if φ k₁ i j = ω then r ^ 2 else 0 := by
    intro k₁ i
    rw [Finset.sum_eq_single k₁]
    · exact Finset.sum_congr rfl fun j _ ↦ by simpa using hterm k₁ i k₁ j
    · intro k₂ _ hne
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hterm]
      simp [Ne.symm hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ k₁))
  calc ∑ k₁ : Fin K, ∑ i : PatchCoord n, ∑ k₂ : Fin K, ∑ j : Fin N_p,
        samplingBasis φ ω (k₁, i) (k₂, j) * samplingBasis φ ω (k₁, i) (k₂, j)
      = ∑ k₁ : Fin K, ∑ i : PatchCoord n, ∑ j : Fin N_p, if φ k₁ i j = ω then r ^ 2 else 0 :=
        Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun i _ ↦ hsum_k₂ k₁ i
    _ = ∑ t : Fin K × PatchCoord n × Fin N_p, if φ t.1 t.2.1 t.2.2 = ω then r ^ 2 else 0 := by
        symm
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        exact Fintype.sum_prod_type (f := fun p : PatchCoord n × Fin N_p ↦
          if φ k₁ p.1 p.2 = ω then r ^ 2 else 0)
    _ = ∑ t ∈ Finset.univ.filter (fun t : Fin K × PatchCoord n × Fin N_p ↦ φ t.1 t.2.1 t.2.2 = ω),
          r ^ 2 := by
        rw [Finset.sum_filter]
    _ = (pixelOccurrence φ ω : ℝ) * r ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, pixelOccurrence_def]
    _ = 1 := by
        have hc_pos : (0 : ℝ) < (pixelOccurrence φ ω : ℝ) := Nat.cast_pos.mpr hω
        dsimp only [r]
        rw [inv_pow, Real.sq_sqrt hc_pos.le, mul_inv_cancel₀ hc_pos.ne']

/-- Observation 3.1(1): each normalized sampling basis matrix `B_ω` with `c_ω > 0` has unit
Frobenius norm `‖B_ω‖_F = 1`. -/
lemma frobNorm_samplingBasis {N K n N_p : ℕ} {φ : PatchMap N K n N_p} {ω : Pixel N}
    (hω : 0 < pixelOccurrence φ ω) :
    frobNorm (samplingBasis φ ω) = 1 := by
  rw [frobNorm_def, frobInner_samplingBasis_self hω, Real.sqrt_one]

/-- Observation 3.1(2): distinct sampling basis matrices `B_{ω₁}` and `B_{ω₂}` (`ω₁ ≠ ω₂`) have
disjoint supports and are Frobenius-orthogonal. -/
lemma frobInner_samplingBasis_eq_zero {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    {ω₁ ω₂ : Pixel N} (hne : ω₁ ≠ ω₂) :
    frobInner (samplingBasis φ ω₁) (samplingBasis φ ω₂) = 0 := by
  rw [frobInner_eq_sum]
  refine Finset.sum_eq_zero fun ⟨k₁, i⟩ _ ↦ Finset.sum_eq_zero fun ⟨k₂, j⟩ _ ↦ ?_
  simp only [samplingBasis_apply]
  split_ifs with h1 h2
  · exact False.elim (hne (h1.2.symm.trans h2.2))
  · simp
  · simp
  · simp

/-- Observation 3.1(3): the pixel occurrence counts partition the `K * n^2 * N_p` lifted entries,
so `∑_{ω ∈ [N]^2} c_ω = K * n^2 * N_p`. -/
lemma sum_pixelOccurrence_eq {N K n N_p : ℕ} (φ : PatchMap N K n N_p) :
    ∑ ω : Pixel N, pixelOccurrence φ ω = K * n ^ 2 * N_p := by
  classical
  simp_rw [pixelOccurrence_def]
  rw [← Finset.card_biUnion]
  · have huniv :
        (Finset.univ.biUnion fun ω : Pixel N ↦
          Finset.univ.filter fun t : Fin K × PatchCoord n × Fin N_p ↦ φ t.1 t.2.1 t.2.2 = ω) =
        Finset.univ := by
      ext t
      simp
    rw [huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, sq]
    ring
  · intro ω₁ _ ω₂ _ hne
    refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    exact hne (ht₁.symm.trans ht₂)

/-- Real-valued version of `sum_pixelOccurrence_eq`. -/
lemma sum_pixelOccurrence_cast_eq {N K n N_p : ℕ} (φ : PatchMap N K n N_p) :
    ∑ ω : Pixel N, (pixelOccurrence φ ω : ℝ) = (K * n ^ 2 * N_p : ℝ) := by
  exact_mod_cast sum_pixelOccurrence_eq φ

/-- Expansion of the block-diagonal lifting operator `G(z)` in the sampling basis `{B_ω}`. -/
lemma liftBlockDiag_eq_sum_samplingBasis {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    (hpos : ∀ ω : Pixel N, 0 < pixelOccurrence φ ω) (z : Image N) :
    liftBlockDiag φ z =
      ∑ ω : Pixel N, (z ω * Real.sqrt (pixelOccurrence φ ω : ℝ)) • samplingBasis φ ω := by
  classical
  ext ⟨k₁, i⟩ ⟨k₂, j⟩
  simp only [liftBlockDiag_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    samplingBasis_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [↓reduceIte, true_and]
    rw [Finset.sum_eq_single (φ k₁ i j)]
    · have hc_pos : (0 : ℝ) < (pixelOccurrence φ (φ k₁ i j) : ℝ) :=
        Nat.cast_pos.mpr (hpos (φ k₁ i j))
      have hsqrt_ne : Real.sqrt (pixelOccurrence φ (φ k₁ i j) : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr hc_pos).ne'
      simp [mul_assoc, mul_inv_cancel₀ hsqrt_ne]
    · intro ω _ hne
      simp [Ne.symm hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · simp [hk]

/-- Injectivity of `G` when every pixel occurs at least once across the patch groups. -/
lemma liftBlockDiag_injective {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    (hpos : ∀ ω : Pixel N, 0 < pixelOccurrence φ ω) :
    Function.Injective (liftBlockDiag φ) := by
  intro z₁ z₂ h
  ext ω
  have hcard : 0 < (Finset.univ.filter fun t : Fin K × PatchCoord n × Fin N_p ↦
      φ t.1 t.2.1 t.2.2 = ω).card := by
    rw [← pixelOccurrence_def]; exact hpos ω
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hcard
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  have hentry := congrFun (congrFun h (t.1, t.2.1)) (t.1, t.2.2)
  simpa [liftBlockDiag_apply, ht] using hentry

lemma frobInner_liftBlockDiag_samplingBasis {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    (hpos : ∀ ω : Pixel N, 0 < pixelOccurrence φ ω) (z : Image N) (ω : Pixel N) :
    frobInner (liftBlockDiag φ z) (samplingBasis φ ω) =
      z ω * Real.sqrt (pixelOccurrence φ ω : ℝ) := by
  classical
  rw [liftBlockDiag_eq_sum_samplingBasis hpos z, frobInner_sum_left, Finset.sum_eq_single ω]
  · rw [frobInner_smul_left, frobInner_samplingBasis_self (hpos ω), mul_one]
  · intro α _ hne
    rw [frobInner_smul_left, frobInner_samplingBasis_eq_zero φ hne, mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ ω))

/-- `projB` acts as the identity on `range(G)`. -/
lemma projB_liftBlockDiag {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    (hpos : ∀ ω : Pixel N, 0 < pixelOccurrence φ ω) (z : Image N) :
    projB φ (liftBlockDiag φ z) = liftBlockDiag φ z := by
  rw [projB_def]
  simp_rw [singleSampleOpB_def, frobInner_liftBlockDiag_samplingBasis hpos z]
  exact (liftBlockDiag_eq_sum_samplingBasis hpos z).symm

/-- `range(G) ⊆ ker(projBCompl)`. -/
lemma projBCompl_liftBlockDiag {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    (hpos : ∀ ω : Pixel N, 0 < pixelOccurrence φ ω) (z : Image N) :
    projBCompl φ (liftBlockDiag φ z) = 0 := by
  rw [projBCompl_def, projB_liftBlockDiag hpos z, sub_self]

/-! ### 2. Orthogonal Projection Properties of `projB`, `projBCompl`, and `distinctSampleOpB` -/

lemma singleSampleOpB_eq_zero_of_occurrence_eq_zero {N K n N_p : ℕ}
    (φ : PatchMap N K n N_p) {ω : Pixel N} (hω : pixelOccurrence φ ω = 0)
    (M : LiftedMatrix K n N_p) :
    singleSampleOpB φ ω M = 0 := by
  rw [singleSampleOpB_def, samplingBasis_eq_zero_of_occurrence_eq_zero φ hω, smul_zero]

lemma frobInner_singleSampleOpB_symm {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    (ω : Pixel N) (A B : LiftedMatrix K n N_p) :
    frobInner (singleSampleOpB φ ω A) B = frobInner A (singleSampleOpB φ ω B) := by
  simp only [singleSampleOpB_def, frobInner_smul_left, frobInner_smul_right]
  rw [frobInner_symm B, mul_comm]

lemma frobInner_projB_symm {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    (A B : LiftedMatrix K n N_p) :
    frobInner (projB φ A) B = frobInner A (projB φ B) := by
  simp only [projB_def, frobInner_sum_left, frobInner_sum_right]
  exact Finset.sum_congr rfl fun ω _ ↦ frobInner_singleSampleOpB_symm φ ω A B

lemma frobInner_projBCompl_symm {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    (A B : LiftedMatrix K n N_p) :
    frobInner (projBCompl φ A) B = frobInner A (projBCompl φ B) := by
  simp only [projBCompl_def, frobInner_sub_left, frobInner_sub_right]
  rw [frobInner_projB_symm]

lemma frobInner_sampleOpB_symm {N K n N_p m : ℕ} (φ : PatchMap N K n N_p)
    (Λ : Fin m → Pixel N) (A B : LiftedMatrix K n N_p) :
    frobInner (sampleOpB φ Λ A) B = frobInner A (sampleOpB φ Λ B) := by
  simp only [sampleOpB_def, frobInner_sum_left, frobInner_sum_right]
  exact Finset.sum_congr rfl fun i _ ↦ frobInner_singleSampleOpB_symm φ (Λ i) A B

lemma frobInner_distinctSampleOpB_symm {N K n N_p m : ℕ} (φ : PatchMap N K n N_p)
    (Λ : Fin m → Pixel N) (A B : LiftedMatrix K n N_p) :
    frobInner (distinctSampleOpB φ Λ A) B = frobInner A (distinctSampleOpB φ Λ B) := by
  simp only [distinctSampleOpB_def, frobInner_sum_left, frobInner_sum_right]
  exact Finset.sum_congr rfl fun ω _ ↦ frobInner_singleSampleOpB_symm φ ω A B

lemma singleSampleOpB_singleSampleOpB {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    (ω : Pixel N) (M : LiftedMatrix K n N_p) :
    singleSampleOpB φ ω (singleSampleOpB φ ω M) = singleSampleOpB φ ω M := by
  rcases Nat.eq_zero_or_pos (pixelOccurrence φ ω) with h0 | hpos
  · simp [singleSampleOpB_eq_zero_of_occurrence_eq_zero φ h0]
  · simp only [singleSampleOpB_def, frobInner_smul_left, frobInner_samplingBasis_self hpos,
      mul_one]

lemma singleSampleOpB_singleSampleOpB_of_ne {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    {ω₁ ω₂ : Pixel N} (hne : ω₁ ≠ ω₂) (M : LiftedMatrix K n N_p) :
    singleSampleOpB φ ω₁ (singleSampleOpB φ ω₂ M) = 0 := by
  simp only [singleSampleOpB_def, frobInner_smul_left,
    frobInner_samplingBasis_eq_zero φ hne.symm, mul_zero, zero_smul]

lemma projB_singleSampleOpB {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    (ω : Pixel N) (M : LiftedMatrix K n N_p) :
    projB φ (singleSampleOpB φ ω M) = singleSampleOpB φ ω M := by
  rw [projB_def, Finset.sum_eq_single ω]
  · exact singleSampleOpB_singleSampleOpB φ ω M
  · intro α _ hne
    exact singleSampleOpB_singleSampleOpB_of_ne φ hne M
  · intro hmem; exact False.elim (hmem (Finset.mem_univ ω))

private lemma singleSampleOpB_sum {N K n N_p : ℕ} {α : Type*} (φ : PatchMap N K n N_p)
    (ω : Pixel N) (s : Finset α) (f : α → LiftedMatrix K n N_p) :
    singleSampleOpB φ ω (∑ x ∈ s, f x) = ∑ x ∈ s, singleSampleOpB φ ω (f x) := by
  simp only [singleSampleOpB_def, frobInner_sum_left, Finset.sum_smul]

/-- Idempotence `B(B(M)) = B(M)`. -/
lemma projB_projB {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (M : LiftedMatrix K n N_p) :
    projB φ (projB φ M) = projB φ M := by
  rw [projB_def, projB_def]
  simp_rw [singleSampleOpB_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω _ ↦ by rw [← projB_def, projB_singleSampleOpB]

/-- Idempotence `B^⊥(B^⊥(M)) = B^⊥(M)`. -/
lemma projBCompl_projBCompl {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    (M : LiftedMatrix K n N_p) :
    projBCompl φ (projBCompl φ M) = projBCompl φ M := by
  simp only [projBCompl_def]
  have hlin : projB φ (M - projB φ M) = projB φ M - projB φ (projB φ M) := by
    simp only [projB_def, singleSampleOpB_def, frobInner_sub_left, sub_smul, Finset.sum_sub_distrib]
  rw [hlin, projB_projB, sub_self, sub_zero]

lemma distinctSampleOpB_singleSampleOpB_of_mem {N K n N_p m : ℕ} (φ : PatchMap N K n N_p)
    (Λ : Fin m → Pixel N) {ω : Pixel N} (hω : ω ∈ Finset.univ.image Λ)
    (M : LiftedMatrix K n N_p) :
    distinctSampleOpB φ Λ (singleSampleOpB φ ω M) = singleSampleOpB φ ω M := by
  rw [distinctSampleOpB_def, Finset.sum_eq_single ω]
  · exact singleSampleOpB_singleSampleOpB φ ω M
  · intro α _ hne
    exact singleSampleOpB_singleSampleOpB_of_ne φ hne M
  · intro hmem; exact False.elim (hmem hω)

/-- Idempotence `B'_Λ(B'_Λ(M)) = B'_Λ(M)` of the distinct-support sampling projector. -/
lemma distinctSampleOpB_distinctSampleOpB {N K n N_p m : ℕ} (φ : PatchMap N K n N_p)
    (Λ : Fin m → Pixel N) (M : LiftedMatrix K n N_p) :
    distinctSampleOpB φ Λ (distinctSampleOpB φ Λ M) = distinctSampleOpB φ Λ M := by
  rw [distinctSampleOpB_def, distinctSampleOpB_def]
  simp_rw [singleSampleOpB_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω hω ↦ by
    rw [← distinctSampleOpB_def, distinctSampleOpB_singleSampleOpB_of_mem φ Λ hω]

/-- Mutual orthogonality `⟨B(A), B^⊥(B)⟩ = 0`. -/
lemma frobInner_projB_projBCompl {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    (A B : LiftedMatrix K n N_p) :
    frobInner (projB φ A) (projBCompl φ B) = 0 := by
  rw [projBCompl_def, frobInner_sub_right, ← frobInner_projB_symm, projB_projB, sub_self]

/-- Pythagorean decomposition `‖M‖_F^2 = ‖B(M)‖_F^2 + ‖B^⊥(M)‖_F^2`. -/
lemma frobNorm_sq_eq_projB_add_projBCompl {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    (M : LiftedMatrix K n N_p) :
    frobNorm M ^ 2 = frobNorm (projB φ M) ^ 2 + frobNorm (projBCompl φ M) ^ 2 := by
  have hsplit : M = projB φ M + projBCompl φ M := by rw [projBCompl_def, add_sub_cancel]
  conv_lhs => rw [hsplit]
  rw [frobNorm_sq, frobNorm_sq, frobNorm_sq, frobInner_add_left, frobInner_add_right,
    frobInner_add_right, frobInner_projB_projBCompl, frobInner_symm (projBCompl φ M),
    frobInner_projB_projBCompl]
  ring

lemma frobNorm_projB_sq_eq_sum {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    (M : LiftedMatrix K n N_p) :
    frobNorm (projB φ M) ^ 2 = ∑ ω : Pixel N, (frobInner M (samplingBasis φ ω)) ^ 2 := by
  rw [frobNorm_sq, ← frobInner_projB_symm, projB_projB, projB_def, frobInner_sum_left]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [singleSampleOpB_def, frobInner_smul_left, frobInner_symm (samplingBasis φ ω), sq]

/-- Parseval inequality `∑_{ω ∈ [N]^2} ⟨M, B_ω⟩^2 ≤ ‖M‖_F^2`. -/
lemma sum_frobInner_samplingBasis_sq_le {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    (M : LiftedMatrix K n N_p) :
    ∑ ω : Pixel N, (frobInner M (samplingBasis φ ω)) ^ 2 ≤ frobNorm M ^ 2 := by
  rw [← frobNorm_projB_sq_eq_sum, frobNorm_sq_eq_projB_add_projBCompl φ M]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma projB_distinctSampleOpB {N K n N_p m : ℕ} (φ : PatchMap N K n N_p)
    (Λ : Fin m → Pixel N) (M : LiftedMatrix K n N_p) :
    projB φ (distinctSampleOpB φ Λ M) = distinctSampleOpB φ Λ M := by
  rw [projB_def, distinctSampleOpB_def]
  simp_rw [singleSampleOpB_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω _ ↦ by rw [← projB_def, projB_singleSampleOpB]

lemma distinctSampleOpB_projB {N K n N_p m : ℕ} (φ : PatchMap N K n N_p)
    (Λ : Fin m → Pixel N) (M : LiftedMatrix K n N_p) :
    distinctSampleOpB φ Λ (projB φ M) = distinctSampleOpB φ Λ M := by
  rw [distinctSampleOpB_def, distinctSampleOpB_def, projB_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [singleSampleOpB_sum, Finset.sum_eq_single ω]
  · exact singleSampleOpB_singleSampleOpB φ ω M
  · intro α _ hne
    exact singleSampleOpB_singleSampleOpB_of_ne φ hne.symm M
  · intro hmem; exact False.elim (hmem (Finset.mem_univ ω))

lemma projB_sub_distinctSampleOpB_singleSampleOpB {N K n N_p m : ℕ} (φ : PatchMap N K n N_p)
    (Λ : Fin m → Pixel N) {ω : Pixel N} (hω : ω ∈ Finset.univ.image Λ)
    (M : LiftedMatrix K n N_p) :
    projB φ (singleSampleOpB φ ω M) - distinctSampleOpB φ Λ (singleSampleOpB φ ω M) = 0 := by
  rw [projB_singleSampleOpB, distinctSampleOpB_singleSampleOpB_of_mem φ Λ hω, sub_self]

/-! ### 3. Block-Diagonal Compact SVD and Tangent Space Projection `tangentProj` -/

private def blockDiagMat {K : ℕ} {α : Type*} {r_k : Fin K → ℕ}
    (A_k : (k : Fin K) → Matrix α (Fin (r_k k)) ℝ) :
    Matrix (Fin K × α) (Σ k : Fin K, Fin (r_k k)) ℝ :=
  fun p q ↦ if h : p.1 = q.1 then A_k p.1 p.2 (h ▸ q.2) else 0

private lemma blockDiagMat_transpose_mul_self {K : ℕ} {α : Type*} [Fintype α]
    {r_k : Fin K → ℕ} (A_k : (k : Fin K) → Matrix α (Fin (r_k k)) ℝ)
    (hA : ∀ k : Fin K, (A_k k)ᵀ * A_k k = 1) :
    (blockDiagMat A_k)ᵀ * blockDiagMat A_k = 1 := by
  classical
  ext ⟨k₁, s₁⟩ ⟨k₂, s₂⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockDiagMat, Fintype.sum_prod_type]
  by_cases hk : k₁ = k₂
  · subst hk
    rw [Finset.sum_eq_single k₁]
    · have hentry := congrFun (congrFun (hA k₁) s₁) s₂
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hentry
    · intro k _ hne; simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ k₁))
  · have hzero : (∑ k : Fin K, ∑ i : α,
        (if h : k = k₁ then A_k k i (h ▸ s₁) else 0) *
          (if h : k = k₂ then A_k k i (h ▸ s₂) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hk1 : k = k₁
      · subst hk1; simp [hk]
      · simp [hk1]
    rw [hzero]
    simp [hk]

private lemma blockDiagMat_mul_diagonal_mul_transpose {K : ℕ} {α β : Type*}
    {r_k : Fin K → ℕ} (U_k : (k : Fin K) → Matrix α (Fin (r_k k)) ℝ)
    (V_k : (k : Fin K) → Matrix β (Fin (r_k k)) ℝ)
    (σ_k : (k : Fin K) → Fin (r_k k) → ℝ) :
    blockDiagMat U_k * Matrix.diagonal (fun q : Σ k : Fin K, Fin (r_k k) ↦ σ_k q.1 q.2) *
      (blockDiagMat V_k)ᵀ =
    fun p q ↦ if p.1 = q.1 then
      (U_k p.1 * Matrix.diagonal (σ_k p.1) * (V_k p.1)ᵀ) p.2 q.2 else 0 := by
  classical
  have hleft (k₁ : Fin K) (i : α) (k : Fin K) (s : Fin (r_k k)) :
      (blockDiagMat U_k * Matrix.diagonal (fun q : Σ k : Fin K, Fin (r_k k) ↦ σ_k q.1 q.2))
        (k₁, i) ⟨k, s⟩ = if h : k₁ = k then U_k k₁ i (h ▸ s) * σ_k k s else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single s]
      · simp only [Matrix.diagonal_apply, ↓reduceIte]
        by_cases h : k₁ = k <;> simp [blockDiagMat, h]
      · intro s' _ hne
        have hne' : (⟨k, s'⟩ : Σ k, Fin (r_k k)) ≠ ⟨k, s⟩ :=
          fun heq ↦ hne (eq_of_heq (Sigma.mk.inj heq).2)
        simp [hne']
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro k' _ hne
      refine Finset.sum_eq_zero fun s' _ ↦ ?_
      have hne' : (⟨k', s'⟩ : Σ k, Fin (r_k k)) ≠ ⟨k, s⟩ := fun heq ↦ hne (Sigma.mk.inj heq).1
      simp [hne']
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  ext ⟨k₁, i⟩ ⟨k₂, j⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  simp_rw [hleft, Matrix.transpose_apply, blockDiagMat]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single k₁]
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq']
    · intro k _ hne
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp [Ne.symm hne]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hk1 : k₁ = k
    · subst hk1
      rw [dite_eq_right_iff.mpr (fun h : k₂ = k₁ ↦ False.elim (hk h.symm)), mul_zero]
    · simp [hk1]

/-- Orthonormality `Uᵀ * U = 1` of the block-diagonal left singular vector matrix `U`. -/
lemma BlockCompactSVD.U_transpose_mul_U {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) :
    S.Uᵀ * S.U = 1 := by
  have hU : S.U = blockDiagMat S.U_k := by ext p q; exact S.U_apply p q
  rw [hU]
  exact blockDiagMat_transpose_mul_self S.U_k S.U_orthonormal

/-- Orthonormality `Vᵀ * V = 1` of the block-diagonal right singular vector matrix `V`. -/
lemma BlockCompactSVD.V_transpose_mul_V {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) :
    S.Vᵀ * S.V = 1 := by
  have hV : S.V = blockDiagMat S.V_k := by ext p q; exact S.V_apply p q
  rw [hV]
  exact blockDiagMat_transpose_mul_self S.V_k S.V_orthonormal

/-- Block-diagonal compact SVD factorization `G(z*) = U * Σ * Vᵀ`. -/
lemma liftBlockDiag_eq_U_mul_diagonal_mul_V_transpose {N K n N_p : ℕ}
    {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    (S : BlockCompactSVD φ z_star r_k) :
    liftBlockDiag φ z_star =
      S.U * Matrix.diagonal (fun q : Σ k : Fin K, Fin (r_k k) ↦ S.σ_k q.1 q.2) * S.Vᵀ := by
  have hU : S.U = blockDiagMat S.U_k := by ext p q; exact S.U_apply p q
  have hV : S.V = blockDiagMat S.V_k := by ext p q; exact S.V_apply p q
  rw [hU, hV, blockDiagMat_mul_diagonal_mul_transpose]
  ext ⟨k₁, i⟩ ⟨k₂, j⟩
  rw [liftBlockDiag_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [↓reduceIte, ← S.svd_eq k₁, patchGroupMatrix_apply]
  · simp [hk]

private lemma projU_transpose {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) :
    (S.U * S.Uᵀ)ᵀ = S.U * S.Uᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma projV_transpose {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) :
    (S.V * S.Vᵀ)ᵀ = S.V * S.Vᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma projU_mul_projU {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) :
    (S.U * S.Uᵀ) * (S.U * S.Uᵀ) = S.U * S.Uᵀ := by
  calc (S.U * S.Uᵀ) * (S.U * S.Uᵀ)
      = S.U * (S.Uᵀ * S.U) * S.Uᵀ := by simp only [Matrix.mul_assoc]
    _ = S.U * S.Uᵀ := by rw [S.U_transpose_mul_U, Matrix.mul_one]

private lemma projV_mul_projV {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) :
    (S.V * S.Vᵀ) * (S.V * S.Vᵀ) = S.V * S.Vᵀ := by
  calc (S.V * S.Vᵀ) * (S.V * S.Vᵀ)
      = S.V * (S.Vᵀ * S.V) * S.Vᵀ := by simp only [Matrix.mul_assoc]
    _ = S.V * S.Vᵀ := by rw [S.V_transpose_mul_V, Matrix.mul_one]

lemma tangentProj_smul {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k)
    (c : ℝ) (M : LiftedMatrix K n N_p) :
    tangentProj S (c • M) = c • tangentProj S M := by
  simp only [tangentProj_def, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]

lemma tangentProj_add {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k)
    (A B : LiftedMatrix K n N_p) :
    tangentProj S (A + B) = tangentProj S A + tangentProj S B := by
  simp only [tangentProj_def, Matrix.mul_add, Matrix.add_mul]
  abel

lemma tangentProj_sub {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k)
    (A B : LiftedMatrix K n N_p) :
    tangentProj S (A - B) = tangentProj S A - tangentProj S B := by
  simp only [tangentProj_def, Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- Symmetry `⟨P_T(A), B⟩ = ⟨A, P_T(B)⟩` of the tangent space orthogonal projector. -/
lemma frobInner_tangentProj_symm {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k)
    (A B : LiftedMatrix K n N_p) :
    frobInner (tangentProj S A) B = frobInner A (tangentProj S B) := by
  simp only [frobInner_eq_trace_transpose_mul, tangentProj_def, Matrix.transpose_sub,
    Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add,
    Matrix.trace_sub, Matrix.trace_add]
  have h1 : (Aᵀ * (S.U * S.Uᵀ) * B).trace = (Aᵀ * (S.U * S.Uᵀ * B)).trace := by
    simp only [Matrix.mul_assoc]
  have h2 : (S.V * (S.Vᵀ * Aᵀ) * B).trace = (Aᵀ * (B * S.V * S.Vᵀ)).trace := by
    have ht : S.V * (S.Vᵀ * Aᵀ) * B = (S.V * S.Vᵀ) * (Aᵀ * B) := by
      simp only [Matrix.mul_assoc]
    rw [ht, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h3 : (S.V * (S.Vᵀ * (Aᵀ * (S.U * S.Uᵀ))) * B).trace =
      (Aᵀ * (S.U * S.Uᵀ * B * S.V * S.Vᵀ)).trace := by
    have ht : S.V * (S.Vᵀ * (Aᵀ * (S.U * S.Uᵀ))) * B = (S.V * S.Vᵀ) * (Aᵀ * S.U * S.Uᵀ * B) := by
      simp only [Matrix.mul_assoc]
    rw [ht, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1, h2, h3]

/-- Idempotence `P_T(P_T(M)) = P_T(M)`. -/
lemma tangentProj_tangentProj {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k)
    (M : LiftedMatrix K n N_p) :
    tangentProj S (tangentProj S M) = tangentProj S M := by
  set P := S.U * S.Uᵀ
  set Q := S.V * S.Vᵀ
  have hP : P * P = P := projU_mul_projU S
  have hQ : Q * Q = Q := projV_mul_projV S
  have hdef : ∀ X : LiftedMatrix K n N_p, tangentProj S X = P * X + X * Q - P * X * Q := by
    intro X; rw [tangentProj_def]; simp only [P, Q, Matrix.mul_assoc]
  rw [hdef, hdef]
  have h1 : P * (P * M + M * Q - P * M * Q) = P * M := by
    calc P * (P * M + M * Q - P * M * Q)
        = (P * P) * M + P * M * Q - (P * P) * M * Q := by
          simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]
      _ = P * M := by rw [hP]; abel
  have h2 : (P * M + M * Q - P * M * Q) * Q = M * Q := by
    calc (P * M + M * Q - P * M * Q) * Q
        = P * M * Q + M * (Q * Q) - P * M * (Q * Q) := by
          simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc]
      _ = M * Q := by rw [hQ]; abel
  have h3 : P * (P * M + M * Q - P * M * Q) * Q = P * M * Q := by
    rw [h1]
  rw [h3, h1, h2]

/-- Idempotence `P_T^⊥(P_T^⊥(M)) = P_T^⊥(M)`. -/
lemma tangentProjCompl_tangentProjCompl {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k)
    (M : LiftedMatrix K n N_p) :
    tangentProjCompl S (tangentProjCompl S M) = tangentProjCompl S M := by
  rw [tangentProjCompl_def, tangentProjCompl_def, tangentProj_sub, tangentProj_tangentProj]
  abel

/-- Mutual orthogonality `⟨P_T(A), P_T^⊥(B)⟩ = 0`. -/
lemma frobInner_tangentProj_tangentProjCompl {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k)
    (A B : LiftedMatrix K n N_p) :
    frobInner (tangentProj S A) (tangentProjCompl S B) = 0 := by
  rw [tangentProjCompl_def, frobInner_sub_right, ← frobInner_tangentProj_symm,
    tangentProj_tangentProj, sub_self]

/-- Pythagorean decomposition `‖M‖_F^2 = ‖P_T(M)‖_F^2 + ‖P_T^⊥(M)‖_F^2`. -/
lemma frobNorm_sq_eq_tangentProj_add_tangentProjCompl {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k)
    (M : LiftedMatrix K n N_p) :
    frobNorm M ^ 2 = frobNorm (tangentProj S M) ^ 2 + frobNorm (tangentProjCompl S M) ^ 2 := by
  have hsplit : M = tangentProj S M + tangentProjCompl S M := by
    rw [tangentProjCompl_def, add_sub_cancel]
  conv_lhs => rw [hsplit]
  rw [frobNorm_sq, frobNorm_sq, frobNorm_sq, frobInner_add_left, frobInner_add_right,
    frobInner_add_right, frobInner_tangentProj_tangentProjCompl,
    frobInner_symm (tangentProjCompl S M), frobInner_tangentProj_tangentProjCompl]
  ring

/-- Tangent projection norm bound `‖P_T(M)‖_F^2 ≤ ‖Uᵀ M‖_F^2 + ‖M V‖_F^2`. -/
lemma frobNorm_tangentProj_sq_le {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k)
    (M : LiftedMatrix K n N_p) :
    frobNorm (tangentProj S M) ^ 2 ≤ frobNorm (S.Uᵀ * M) ^ 2 + frobNorm (M * S.V) ^ 2 := by
  set P := S.U * S.Uᵀ
  set Q := S.V * S.Vᵀ
  set R := M * Q - P * M * Q
  have hPT : tangentProj S M = P * M + R := by
    rw [tangentProj_def]
    simp only [P, Q, R, Matrix.mul_assoc]
    abel
  have horth1 : frobInner (P * M) R = 0 := by
    rw [frobInner_eq_trace_transpose_mul]
    have hmul : (P * M)ᵀ * R = 0 := by
      have hPR : P * R = 0 := by
        calc P * (M * Q - P * M * Q)
            = P * M * Q - (P * P) * M * Q := by
              simp only [Matrix.mul_sub, Matrix.mul_assoc]
          _ = 0 := by rw [projU_mul_projU S, sub_self]
      calc (P * M)ᵀ * R = Mᵀ * (Pᵀ * R) := by rw [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Mᵀ * (P * R) := by rw [projU_transpose S]
        _ = 0 := by rw [hPR, Matrix.mul_zero]
    rw [hmul, Matrix.trace_zero]
  have hnorm_PT : frobNorm (tangentProj S M) ^ 2 = frobNorm (P * M) ^ 2 + frobNorm R ^ 2 := by
    rw [hPT, frobNorm_sq, frobNorm_sq, frobNorm_sq, frobInner_add_left, frobInner_add_right,
      frobInner_add_right, horth1, frobInner_symm R, horth1]
    ring
  have horth2 : frobInner (P * M * Q) R = 0 := by
    rw [frobInner_eq_trace_transpose_mul]
    have hmul : (P * M * Q)ᵀ * R = 0 := by
      have hPR : P * R = 0 := by
        calc P * (M * Q - P * M * Q)
            = P * M * Q - (P * P) * M * Q := by
              simp only [Matrix.mul_sub, Matrix.mul_assoc]
          _ = 0 := by rw [projU_mul_projU S, sub_self]
      calc (P * M * Q)ᵀ * R = Qᵀ * Mᵀ * (Pᵀ * R) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Qᵀ * Mᵀ * (P * R) := by rw [projU_transpose S]
        _ = 0 := by rw [hPR, Matrix.mul_zero]
    rw [hmul, Matrix.trace_zero]
  have hMQ : M * Q = P * M * Q + R := by dsimp only [R]; abel
  have hnorm_MQ : frobNorm (M * Q) ^ 2 = frobNorm (P * M * Q) ^ 2 + frobNorm R ^ 2 := by
    conv_lhs => rw [hMQ]
    rw [frobNorm_sq, frobNorm_sq, frobNorm_sq, frobInner_add_left, frobInner_add_right,
      frobInner_add_right, horth2, frobInner_symm R, horth2]
    ring
  have hnorm_PM : frobNorm (P * M) ^ 2 = frobNorm (S.Uᵀ * M) ^ 2 := by
    rw [frobNorm_sq, frobNorm_sq, frobInner_eq_trace_transpose_mul,
      frobInner_eq_trace_transpose_mul]
    congr 1
    calc (P * M)ᵀ * (P * M) = Mᵀ * ((Pᵀ * P) * M) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Mᵀ * ((P * P) * M) := by rw [projU_transpose S]
      _ = Mᵀ * (S.U * (S.Uᵀ * M)) := by rw [projU_mul_projU S]; simp only [Matrix.mul_assoc]
      _ = (S.Uᵀ * M)ᵀ * (S.Uᵀ * M) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hnorm_MV : frobNorm (M * Q) ^ 2 = frobNorm (M * S.V) ^ 2 := by
    rw [frobNorm_sq, frobNorm_sq, frobInner_eq_trace_transpose_mul,
      frobInner_eq_trace_transpose_mul]
    have h1 : ((M * Q)ᵀ * (M * Q)).trace = (Q * (Qᵀ * (Mᵀ * M))).trace := by
      have hmat : (M * Q)ᵀ * (M * Q) = (Qᵀ * (Mᵀ * M)) * Q := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hmat, Matrix.trace_mul_comm]
    have h2 : ((M * S.V)ᵀ * (M * S.V)).trace = (Q * (Mᵀ * M)).trace := by
      have hmat : (M * S.V)ᵀ * (M * S.V) = (S.Vᵀ * (Mᵀ * M)) * S.V := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hmat, Matrix.trace_mul_comm]
      simp only [Q, Matrix.mul_assoc]
    rw [h1, h2, projV_transpose S, ← Matrix.mul_assoc, projV_mul_projV S]
  nlinarith [sq_nonneg (frobNorm (P * M * Q))]

/-- `U * Vᵀ` lies in the tangent space: `P_T(U * Vᵀ) = U * Vᵀ`. -/
lemma tangentProj_U_mul_V_transpose {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) :
    tangentProj S (S.U * S.Vᵀ) = S.U * S.Vᵀ := by
  rw [tangentProj_def]
  have h1 : S.U * S.Uᵀ * (S.U * S.Vᵀ) = S.U * S.Vᵀ := by
    calc S.U * S.Uᵀ * (S.U * S.Vᵀ)
        = S.U * (S.Uᵀ * S.U) * S.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = S.U * S.Vᵀ := by rw [S.U_transpose_mul_U, Matrix.mul_one]
  have h2 : S.U * S.Vᵀ * S.V * S.Vᵀ = S.U * S.Vᵀ := by
    calc S.U * S.Vᵀ * S.V * S.Vᵀ
        = S.U * (S.Vᵀ * S.V) * S.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = S.U * S.Vᵀ := by rw [S.V_transpose_mul_V, Matrix.mul_one]
  have h3 : S.U * S.Uᵀ * (S.U * S.Vᵀ) * S.V * S.Vᵀ = S.U * S.Vᵀ := by
    calc S.U * S.Uᵀ * (S.U * S.Vᵀ) * S.V * S.Vᵀ
        = (S.U * S.Uᵀ * (S.U * S.Vᵀ)) * S.V * S.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = S.U * S.Vᵀ * S.V * S.Vᵀ := by rw [h1]
      _ = S.U * S.Vᵀ := h2
  rw [h3, h1, h2, add_sub_cancel_right]

/-- Squared Frobenius norm `‖U * Vᵀ‖_F^2 = r` equals the total rank `totalRank r_k`. -/
lemma frobNorm_U_mul_V_transpose_sq {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) :
    frobNorm (S.U * S.Vᵀ) ^ 2 = totalRank r_k := by
  rw [frobNorm_sq, frobInner_eq_trace_transpose_mul]
  have hmat : (S.U * S.Vᵀ)ᵀ * (S.U * S.Vᵀ) = S.V * S.Vᵀ := by
    calc (S.U * S.Vᵀ)ᵀ * (S.U * S.Vᵀ)
        = S.V * (S.Uᵀ * S.U) * S.Vᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = S.V * S.Vᵀ := by rw [S.U_transpose_mul_U, Matrix.mul_one]
  rw [hmat, Matrix.trace_mul_comm, S.V_transpose_mul_V, Matrix.trace_one,
    Fintype.card_sigma, totalRank_def]
  simp

/-! ### 4. Lemma 3.2 (`lemma:opnorm:B:general`): Operator Norm Bounds for `B_ω` -/

lemma basisOpNorm_nonneg {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (ω : Pixel N) :
    0 ≤ basisOpNorm φ ω := by
  rw [basisOpNorm_def]; exact specNorm_nonneg _

/-- Lemma 3.2 (lower bound): `c_ω^{-1/2} ≤ b_ω` for every pixel `ω ∈ [N]^2`. -/
lemma inv_sqrt_pixelOccurrence_le_basisOpNorm {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν) (ω : Pixel N) :
    (Real.sqrt (pixelOccurrence φ ω : ℝ))⁻¹ ≤ basisOpNorm φ ω := by
  open scoped Matrix.Norms.L2Operator in
  have hcard : 0 < (Finset.univ.filter fun t : Fin K × PatchCoord n × Fin N_p ↦
      φ t.1 t.2.1 t.2.2 = ω).card := by
    rw [← pixelOccurrence_def]; exact hA.occurrence_pos ω
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hcard
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  rw [basisOpNorm_def, specNorm_def]
  have hentry : samplingBasis φ ω (t.1, t.2.1) (t.1, t.2.2) =
      (Real.sqrt (pixelOccurrence φ ω : ℝ))⁻¹ := by
    simp [samplingBasis_apply, ht]
  have hnonneg : 0 ≤ (Real.sqrt (pixelOccurrence φ ω : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc (Real.sqrt (pixelOccurrence φ ω : ℝ))⁻¹
      = ‖samplingBasis φ ω (t.1, t.2.1) (t.1, t.2.2)‖ := by
        rw [hentry, Real.norm_of_nonneg hnonneg]
    _ ≤ ‖samplingBasis φ ω‖ :=
        Matrix.norm_apply_le_l2_opNorm (samplingBasis φ ω) (t.1, t.2.1) (t.1, t.2.2)

lemma basisOpNorm_pos {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν) (ω : Pixel N) :
    0 < basisOpNorm φ ω := by
  have hc_pos : (0 : ℝ) < (pixelOccurrence φ ω : ℝ) := Nat.cast_pos.mpr (hA.occurrence_pos ω)
  exact lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr hc_pos))
    (inv_sqrt_pixelOccurrence_le_basisOpNorm hA ω)

/-- Lemma 3.2 (upper bound): `b_ω ≤ 4 c_ω^{-1/2}` via Schur's test (`row_sparsity`,
`col_sparsity`). -/
lemma basisOpNorm_le_four_mul_inv_sqrt_pixelOccurrence {N K n N_p : ℕ}
    {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν) (ω : Pixel N) :
    basisOpNorm φ ω ≤ 4 * (Real.sqrt (pixelOccurrence φ ω : ℝ))⁻¹ := by
  open scoped Matrix.Norms.L2Operator in
  set c : ℝ := (Real.sqrt (pixelOccurrence φ ω : ℝ))⁻¹
  have hc_nonneg : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hrow : ∀ p : LiftedRow K n, Matrix.rowL1Norm (samplingBasis φ ω) p ≤ 4 * c := by
    intro ⟨k₁, i⟩
    rw [Matrix.rowL1Norm_def, Fintype.sum_prod_type, Finset.sum_eq_single k₁]
    · have hsum : (∑ j : Fin N_p, ‖samplingBasis φ ω (k₁, i) (k₁, j)‖) =
          ∑ j : Fin N_p, if φ k₁ i j = ω then c else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [samplingBasis_apply, true_and, c]
        split_ifs
        · exact Real.norm_of_nonneg hc_nonneg
        · simp
      rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast hA.row_sparsity ω k₁ i) hc_nonneg
    · intro k₂ _ hne
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [samplingBasis_apply, Ne.symm hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ k₁))
  have hcol : ∀ q : LiftedCol K N_p, Matrix.colL1Norm (samplingBasis φ ω) q ≤ 4 * c := by
    intro ⟨k₂, j⟩
    rw [Matrix.colL1Norm_def, Fintype.sum_prod_type, Finset.sum_eq_single k₂]
    · have hsum : (∑ i : PatchCoord n, ‖samplingBasis φ ω (k₂, i) (k₂, j)‖) =
          ∑ i : PatchCoord n, if φ k₂ i j = ω then c else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [samplingBasis_apply, true_and, c]
        split_ifs
        · exact Real.norm_of_nonneg hc_nonneg
        · simp
      rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast hA.col_sparsity ω k₂ j) hc_nonneg
    · intro k₁ _ hne
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [samplingBasis_apply, hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ k₂))
  rw [basisOpNorm_def, specNorm_def]
  have hschur := Matrix.l2_opNorm_le_sqrt_mul_of_rowL1_colL1 (samplingBasis φ ω)
    (mul_nonneg (by norm_num) hc_nonneg) (mul_nonneg (by norm_num) hc_nonneg) hrow hcol
  exact hschur.trans_eq (Real.sqrt_mul_self (mul_nonneg (by norm_num) hc_nonneg))

/-- Lemma 3.2 (minimum occurrence bound): `c_ω ≥ K N_p n^2 / (M N^2)`. -/
lemma min_pixelOccurrence_ge {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν) (hN : 1 ≤ N) (ω : Pixel N) :
    (K * N_p * n ^ 2 : ℝ) / (M * (N : ℝ) ^ 2) ≤ (pixelOccurrence φ ω : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < M * (N : ℝ) ^ 2 := mul_pos hA.M_pos (sq_pos_of_pos hN_pos)
  rw [div_le_iff₀ hden_pos]
  have hsum : ∑ α : Pixel N, (pixelOccurrence φ α : ℝ) ≤
      ∑ _α : Pixel N, M * (pixelOccurrence φ ω : ℝ) :=
    Finset.sum_le_sum fun α _ ↦ hA.occurrence_ratio α ω
  rw [sum_pixelOccurrence_cast_eq, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, ← sq] at hsum
  linarith

/-- Lemma 3.2 (maximum occurrence bound): `c_ω ≤ M K N_p n^2 / N^2`. -/
lemma max_pixelOccurrence_le {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν) (hN : 1 ≤ N) (ω : Pixel N) :
    (pixelOccurrence φ ω : ℝ) ≤ M * (K * N_p * n ^ 2 : ℝ) / (N : ℝ) ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ (sq_pos_of_pos hN_pos)]
  have hsum : (∑ _α : Pixel N, (pixelOccurrence φ ω : ℝ)) ≤
      ∑ α : Pixel N, M * (pixelOccurrence φ α : ℝ) :=
    Finset.sum_le_sum fun α _ ↦ hA.occurrence_ratio ω α
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, ← sq, ← Finset.mul_sum, sum_pixelOccurrence_cast_eq] at hsum
  linarith

/-- Lemma 3.2 (uniform spectral norm bound): `b_ω ≤ 4 √(M N^2 / (K N_p n^2))`. -/
lemma basisOpNorm_le_upper {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hNp : 1 ≤ N_p) (ω : Pixel N) :
    basisOpNorm φ ω ≤ 4 * Real.sqrt ((M * (N : ℝ) ^ 2) / (K * N_p * n ^ 2 : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNp_pos : (0 : ℝ) < (N_p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum_pos : 0 < (K * N_p * n ^ 2 : ℝ) :=
    mul_pos (mul_pos hK_pos hNp_pos) (sq_pos_of_pos hn_pos)
  have hden_pos : 0 < M * (N : ℝ) ^ 2 := mul_pos hA.M_pos (sq_pos_of_pos hN_pos)
  have hmin := min_pixelOccurrence_ge hA hN ω
  have hsqrt_le : Real.sqrt ((K * N_p * n ^ 2 : ℝ) / (M * (N : ℝ) ^ 2)) ≤
      Real.sqrt (pixelOccurrence φ ω : ℝ) := Real.sqrt_le_sqrt hmin
  have hsqrt_pos : 0 < Real.sqrt ((K * N_p * n ^ 2 : ℝ) / (M * (N : ℝ) ^ 2)) :=
    Real.sqrt_pos.mpr (div_pos hnum_pos hden_pos)
  have hinv_le : (Real.sqrt (pixelOccurrence φ ω : ℝ))⁻¹ ≤
      Real.sqrt ((M * (N : ℝ) ^ 2) / (K * N_p * n ^ 2 : ℝ)) := by
    calc (Real.sqrt (pixelOccurrence φ ω : ℝ))⁻¹
        ≤ (Real.sqrt ((K * N_p * n ^ 2 : ℝ) / (M * (N : ℝ) ^ 2)))⁻¹ :=
          inv_anti₀ hsqrt_pos hsqrt_le
      _ = Real.sqrt (((K * N_p * n ^ 2 : ℝ) / (M * (N : ℝ) ^ 2))⁻¹) := (Real.sqrt_inv _).symm
      _ = Real.sqrt ((M * (N : ℝ) ^ 2) / (K * N_p * n ^ 2 : ℝ)) := by rw [inv_div]
  exact (basisOpNorm_le_four_mul_inv_sqrt_pixelOccurrence hA ω).trans
    (mul_le_mul_of_nonneg_left hinv_le (by norm_num))

/-- Lemma 3.2 (basis norm ratio bound): `b_{ω₁} / b_{ω₂} ≤ 4 √M`. -/
lemma basisOpNorm_div_le {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν) (ω₁ ω₂ : Pixel N) :
    basisOpNorm φ ω₁ / basisOpNorm φ ω₂ ≤ 4 * Real.sqrt M := by
  have hc1_pos : (0 : ℝ) < (pixelOccurrence φ ω₁ : ℝ) := Nat.cast_pos.mpr (hA.occurrence_pos ω₁)
  have hc2_pos : (0 : ℝ) < (pixelOccurrence φ ω₂ : ℝ) := Nat.cast_pos.mpr (hA.occurrence_pos ω₂)
  have h1 := basisOpNorm_le_four_mul_inv_sqrt_pixelOccurrence hA ω₁
  have h2 := inv_sqrt_pixelOccurrence_le_basisOpNorm hA ω₂
  have hinv2_pos : 0 < (Real.sqrt (pixelOccurrence φ ω₂ : ℝ))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr hc2_pos)
  have hratio : (pixelOccurrence φ ω₂ : ℝ) / (pixelOccurrence φ ω₁ : ℝ) ≤ M :=
    (div_le_iff₀ hc1_pos).mpr (hA.occurrence_ratio ω₂ ω₁)
  calc basisOpNorm φ ω₁ / basisOpNorm φ ω₂
      ≤ (4 * (Real.sqrt (pixelOccurrence φ ω₁ : ℝ))⁻¹) /
          (Real.sqrt (pixelOccurrence φ ω₂ : ℝ))⁻¹ :=
        div_le_div₀ (by positivity) h1 hinv2_pos h2
    _ = 4 * Real.sqrt ((pixelOccurrence φ ω₂ : ℝ) / (pixelOccurrence φ ω₁ : ℝ)) := by
        rw [Real.sqrt_div hc2_pos.le, div_eq_mul_inv, inv_inv, div_eq_mul_inv]
        ring
    _ ≤ 4 * Real.sqrt M :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio) (by norm_num)

/-! ### 5. Lemma 3.3 (`lemma:incoh`): Tangent Space Incoherence Bounds -/

private lemma sq_sum_le_card_mul_sum_sq_real {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using hcs

private lemma frobNorm_U_transpose_mul_samplingBasis_sq_le {N K n N_p : ℕ}
    {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hK : 1 ≤ K) (hn : 1 ≤ n) (hr : 0 < totalRank r_k) (ω : Pixel N) :
    frobNorm (S.Uᵀ * samplingBasis φ ω) ^ 2 ≤
      4 * (ν * (totalRank r_k : ℝ) / (K * n ^ 2 : ℝ)) := by
  classical
  set c : ℝ := (pixelOccurrence φ ω : ℝ)
  have hc_pos : 0 < c := Nat.cast_pos.mpr (hA.occurrence_pos ω)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (K * n ^ 2 : ℝ) := mul_pos hK_pos (sq_pos_of_pos hn_pos)
  have hr_pos : (0 : ℝ) < (totalRank r_k : ℝ) := Nat.cast_pos.mpr hr
  have hrow_U : ∀ row : LiftedRow K n,
      (∑ q : Σ k : Fin K, Fin (r_k k), (S.U row q) ^ 2) ≤
        ν * (totalRank r_k : ℝ) / (K * n ^ 2 : ℝ) := by
    intro row
    rw [le_div_iff₀ hN1_pos]
    have hinc := hA.incoh_U row
    rw [div_mul_eq_mul_div] at hinc
    rw [div_le_iff₀ hr_pos] at hinc
    linarith
  let F : Fin K → Fin N_p → Finset (PatchCoord n) :=
    fun k₂ j ↦ Finset.univ.filter fun i : PatchCoord n ↦ φ k₂ i j = ω
  have hcol_sum : ∀ (k₂ : Fin K) (j : Fin N_p),
      (∑ q, ((S.Uᵀ * samplingBasis φ ω) q (k₂, j)) ^ 2) ≤
        c⁻¹ * (ν * (totalRank r_k : ℝ) / (K * n ^ 2 : ℝ)) * (4 * ((F k₂ j).card : ℝ)) := by
    intro k₂ j
    have hentry : ∀ q : Σ k : Fin K, Fin (r_k k),
        ((S.Uᵀ * samplingBasis φ ω) q (k₂, j)) ^ 2 ≤
          c⁻¹ * ((F k₂ j).card : ℝ) * ∑ i ∈ F k₂ j, (S.U (k₂, i) q) ^ 2 := by
      intro q
      have hmul : (S.Uᵀ * samplingBasis φ ω) q (k₂, j) =
          (Real.sqrt c)⁻¹ * ∑ i ∈ F k₂ j, S.U (k₂, i) q := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k₂]
        · simp only [Matrix.transpose_apply, samplingBasis_apply, true_and, F,
            Finset.sum_filter, c]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
        · intro k₁ _ hne
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          simp [samplingBasis_apply, hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ k₂))
      rw [hmul, mul_pow, inv_pow, Real.sq_sqrt hc_pos.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq_real _ _)
        (inv_nonneg.mpr hc_pos.le)
    have hcard_le : ((F k₂ j).card : ℝ) ≤ 4 := by exact_mod_cast hA.col_sparsity ω k₂ j
    have hcoeff_nonneg : 0 ≤ ν * (totalRank r_k : ℝ) / (K * n ^ 2 : ℝ) := by
      have := hA.ν_pos.le; positivity
    calc ∑ q, ((S.Uᵀ * samplingBasis φ ω) q (k₂, j)) ^ 2
        ≤ ∑ q, c⁻¹ * ((F k₂ j).card : ℝ) * ∑ i ∈ F k₂ j, (S.U (k₂, i) q) ^ 2 :=
          Finset.sum_le_sum fun q _ ↦ hentry q
      _ = c⁻¹ * ((F k₂ j).card : ℝ) * ∑ i ∈ F k₂ j, ∑ q, (S.U (k₂, i) q) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ c⁻¹ * ((F k₂ j).card : ℝ) *
            ∑ _i ∈ F k₂ j, (ν * (totalRank r_k : ℝ) / (K * n ^ 2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum fun i _ ↦ hrow_U (k₂, i)
      _ = c⁻¹ * (ν * (totalRank r_k : ℝ) / (K * n ^ 2 : ℝ)) *
            (((F k₂ j).card : ℝ) * ((F k₂ j).card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ c⁻¹ * (ν * (totalRank r_k : ℝ) / (K * n ^ 2 : ℝ)) * (4 * ((F k₂ j).card : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hcard_le (Nat.cast_nonneg _)
  have hsum_card : (∑ k₂ : Fin K, ∑ j : Fin N_p, ((F k₂ j).card : ℝ)) = c := by
    have hnat : (∑ k₂ : Fin K, ∑ j : Fin N_p, (F k₂ j).card) = pixelOccurrence φ ω := by
      rw [pixelOccurrence_def,
        ← Fintype.sum_prod_type (f := fun p : Fin K × Fin N_p ↦ (F p.1 p.2).card)]
      let emb : Fin K × Fin N_p → PatchCoord n → Fin K × PatchCoord n × Fin N_p :=
        fun p i ↦ (p.1, i, p.2)
      have hemb_inj : ∀ p, Function.Injective (emb p) := by
        intro p i₁ i₂ h
        exact (Prod.mk.inj (Prod.mk.inj h).2).1
      have hcard_eq : ∀ p : Fin K × Fin N_p,
          (F p.1 p.2).card = ((F p.1 p.2).map ⟨emb p, hemb_inj p⟩).card := by
        intro p; rw [Finset.card_map]
      simp_rw [hcard_eq]
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨k, i, j⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk, emb, F, Finset.mem_filter]
        constructor
        · rintro ⟨⟨k', j'⟩, i', hφ, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, hi⟩
          rcases Prod.mk.inj hi with ⟨rfl, rfl⟩
          exact hφ
        · intro hφ
          exact ⟨(k, j), i, hφ, rfl⟩
      · intro p₁ _ p₂ _ hne
        refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, emb] at ht₁ ht₂
        rcases ht₁ with ⟨i₁, _, rfl⟩
        rcases ht₂ with ⟨i₂, _, heq⟩
        rcases Prod.mk.inj heq with ⟨hk, hi⟩
        rcases Prod.mk.inj hi with ⟨_, hj⟩
        exact hne (Prod.ext hk.symm hj.symm)
    dsimp only [c]
    exact_mod_cast hnat
  rw [frobNorm_sq_eq_sum, Finset.sum_comm]
  calc ∑ col : LiftedCol K N_p, ∑ q, ((S.Uᵀ * samplingBasis φ ω) q col) ^ 2
      = ∑ k₂ : Fin K, ∑ j : Fin N_p, ∑ q, ((S.Uᵀ * samplingBasis φ ω) q (k₂, j)) ^ 2 := by
        rw [Fintype.sum_prod_type]
    _ ≤ ∑ k₂ : Fin K, ∑ j : Fin N_p,
          c⁻¹ * (ν * (totalRank r_k : ℝ) / (K * n ^ 2 : ℝ)) * (4 * ((F k₂ j).card : ℝ)) :=
        Finset.sum_le_sum fun k₂ _ ↦ Finset.sum_le_sum fun j _ ↦ hcol_sum k₂ j
    _ = 4 * (ν * (totalRank r_k : ℝ) / (K * n ^ 2 : ℝ)) *
          (c⁻¹ * ∑ k₂ : Fin K, ∑ j : Fin N_p, ((F k₂ j).card : ℝ)) := by
        simp_rw [← Finset.mul_sum]; ring
    _ = 4 * (ν * (totalRank r_k : ℝ) / (K * n ^ 2 : ℝ)) := by
        rw [hsum_card, inv_mul_cancel₀ hc_pos.ne', mul_one]

private lemma frobNorm_samplingBasis_mul_V_sq_le {N K n N_p : ℕ}
    {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hK : 1 ≤ K) (hNp : 1 ≤ N_p) (hr : 0 < totalRank r_k) (ω : Pixel N) :
    frobNorm (samplingBasis φ ω * S.V) ^ 2 ≤
      4 * (ν * (totalRank r_k : ℝ) / (K * N_p : ℝ)) := by
  classical
  set c : ℝ := (pixelOccurrence φ ω : ℝ)
  have hc_pos : 0 < c := Nat.cast_pos.mpr (hA.occurrence_pos ω)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNp_pos : (0 : ℝ) < (N_p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN2_pos : (0 : ℝ) < (K * N_p : ℝ) := mul_pos hK_pos hNp_pos
  have hr_pos : (0 : ℝ) < (totalRank r_k : ℝ) := Nat.cast_pos.mpr hr
  have hcol_V : ∀ col : LiftedCol K N_p,
      (∑ q : Σ k : Fin K, Fin (r_k k), (S.V col q) ^ 2) ≤
        ν * (totalRank r_k : ℝ) / (K * N_p : ℝ) := by
    intro col
    rw [le_div_iff₀ hN2_pos]
    have hinc := hA.incoh_V col
    rw [div_mul_eq_mul_div] at hinc
    rw [div_le_iff₀ hr_pos] at hinc
    linarith
  let F : Fin K → PatchCoord n → Finset (Fin N_p) :=
    fun k₁ i ↦ Finset.univ.filter fun j : Fin N_p ↦ φ k₁ i j = ω
  have hrow_sum : ∀ (k₁ : Fin K) (i : PatchCoord n),
      (∑ q, ((samplingBasis φ ω * S.V) (k₁, i) q) ^ 2) ≤
        c⁻¹ * (ν * (totalRank r_k : ℝ) / (K * N_p : ℝ)) * (4 * ((F k₁ i).card : ℝ)) := by
    intro k₁ i
    have hentry : ∀ q : Σ k : Fin K, Fin (r_k k),
        ((samplingBasis φ ω * S.V) (k₁, i) q) ^ 2 ≤
          c⁻¹ * ((F k₁ i).card : ℝ) * ∑ j ∈ F k₁ i, (S.V (k₁, j) q) ^ 2 := by
      intro q
      have hmul : (samplingBasis φ ω * S.V) (k₁, i) q =
          (Real.sqrt c)⁻¹ * ∑ j ∈ F k₁ i, S.V (k₁, j) q := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k₁]
        · simp only [samplingBasis_apply, true_and, F, Finset.sum_filter, c]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
        · intro k₂ _ hne
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [samplingBasis_apply, Ne.symm hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ k₁))
      rw [hmul, mul_pow, inv_pow, Real.sq_sqrt hc_pos.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq_real _ _)
        (inv_nonneg.mpr hc_pos.le)
    have hcard_le : ((F k₁ i).card : ℝ) ≤ 4 := by exact_mod_cast hA.row_sparsity ω k₁ i
    have hcoeff_nonneg : 0 ≤ ν * (totalRank r_k : ℝ) / (K * N_p : ℝ) := by
      have := hA.ν_pos.le; positivity
    calc ∑ q, ((samplingBasis φ ω * S.V) (k₁, i) q) ^ 2
        ≤ ∑ q, c⁻¹ * ((F k₁ i).card : ℝ) * ∑ j ∈ F k₁ i, (S.V (k₁, j) q) ^ 2 :=
          Finset.sum_le_sum fun q _ ↦ hentry q
      _ = c⁻¹ * ((F k₁ i).card : ℝ) * ∑ j ∈ F k₁ i, ∑ q, (S.V (k₁, j) q) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ c⁻¹ * ((F k₁ i).card : ℝ) *
            ∑ _j ∈ F k₁ i, (ν * (totalRank r_k : ℝ) / (K * N_p : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum fun j _ ↦ hcol_V (k₁, j)
      _ = c⁻¹ * (ν * (totalRank r_k : ℝ) / (K * N_p : ℝ)) *
            (((F k₁ i).card : ℝ) * ((F k₁ i).card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ c⁻¹ * (ν * (totalRank r_k : ℝ) / (K * N_p : ℝ)) * (4 * ((F k₁ i).card : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hcard_le (Nat.cast_nonneg _)
  have hsum_card : (∑ k₁ : Fin K, ∑ i : PatchCoord n, ((F k₁ i).card : ℝ)) = c := by
    have hnat : (∑ k₁ : Fin K, ∑ i : PatchCoord n, (F k₁ i).card) = pixelOccurrence φ ω := by
      rw [pixelOccurrence_def,
        ← Fintype.sum_prod_type (f := fun p : Fin K × PatchCoord n ↦ (F p.1 p.2).card)]
      let emb : Fin K × PatchCoord n → Fin N_p → Fin K × PatchCoord n × Fin N_p :=
        fun p j ↦ (p.1, p.2, j)
      have hemb_inj : ∀ p, Function.Injective (emb p) := by
        intro p j₁ j₂ h
        exact (Prod.mk.inj (Prod.mk.inj h).2).2
      have hcard_eq : ∀ p : Fin K × PatchCoord n,
          (F p.1 p.2).card = ((F p.1 p.2).map ⟨emb p, hemb_inj p⟩).card := by
        intro p; rw [Finset.card_map]
      simp_rw [hcard_eq]
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨k, i, j⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk, emb, F, Finset.mem_filter]
        constructor
        · rintro ⟨⟨k', i'⟩, j', hφ, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, hi⟩
          rcases Prod.mk.inj hi with ⟨rfl, rfl⟩
          exact hφ
        · intro hφ
          exact ⟨(k, i), j, hφ, rfl⟩
      · intro p₁ _ p₂ _ hne
        refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, emb] at ht₁ ht₂
        rcases ht₁ with ⟨j₁, _, rfl⟩
        rcases ht₂ with ⟨j₂, _, heq⟩
        rcases Prod.mk.inj heq with ⟨hk, hi⟩
        rcases Prod.mk.inj hi with ⟨hi', _⟩
        exact hne (Prod.ext hk.symm hi'.symm)
    dsimp only [c]
    exact_mod_cast hnat
  rw [frobNorm_sq_eq_sum, Fintype.sum_prod_type]
  calc ∑ k₁ : Fin K, ∑ i : PatchCoord n, ∑ q, ((samplingBasis φ ω * S.V) (k₁, i) q) ^ 2
      ≤ ∑ k₁ : Fin K, ∑ i : PatchCoord n,
          c⁻¹ * (ν * (totalRank r_k : ℝ) / (K * N_p : ℝ)) * (4 * ((F k₁ i).card : ℝ)) :=
        Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun i _ ↦ hrow_sum k₁ i
    _ = 4 * (ν * (totalRank r_k : ℝ) / (K * N_p : ℝ)) *
          (c⁻¹ * ∑ k₁ : Fin K, ∑ i : PatchCoord n, ((F k₁ i).card : ℝ)) := by
        simp_rw [← Finset.mul_sum]; ring
    _ = 4 * (ν * (totalRank r_k : ℝ) / (K * N_p : ℝ)) := by
        rw [hsum_card, inv_mul_cancel₀ hc_pos.ne', mul_one]

/-- Lemma 3.3(1): tangent-space Frobenius energy bound
`‖P_T(B_ω)‖_F^2 ≤ 8 c_s^{-2} M K^{-1} ν r / N^2`. -/
lemma frobNorm_tangentProj_samplingBasis_sq_le {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hNp : 1 ≤ N_p)
    {c_s : ℝ} (hcs_pos : 0 < c_s) (hcs_le : c_s ≤ 1)
    (hcs_n : c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2)
    (hcs_Np : c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2) (ω : Pixel N) :
    frobNorm (tangentProj S (samplingBasis φ ω)) ^ 2 ≤
      8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν * ((totalRank r_k : ℝ) / (N : ℝ) ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNp_pos : (0 : ℝ) < (N_p : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases Nat.eq_zero_or_pos (totalRank r_k) with hr0 | hr_pos
  · have hzero : tangentProj S (samplingBasis φ ω) = 0 := by
      ext p q
      have hempty : IsEmpty (Σ k : Fin K, Fin (r_k k)) := by
        refine ⟨fun s ↦ ?_⟩
        have hle : r_k s.1 ≤ totalRank r_k := by
          rw [totalRank_def]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s.1)
        have hs2 := s.2.isLt
        omega
      simp [tangentProj_def, Matrix.mul_apply]
    rw [hzero, frobNorm_def, frobInner_zero_left, Real.sqrt_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have := hA.M_pos.le; have := hA.ν_pos.le; positivity
  · have hc_pos : (0 : ℝ) < (pixelOccurrence φ ω : ℝ) := Nat.cast_pos.mpr (hA.occurrence_pos ω)
    have hM_ge_one : 1 ≤ M := by
      have hrr := hA.occurrence_ratio ω ω
      nlinarith
    have hcs_inv_ge_one : 1 ≤ c_s⁻¹ := one_le_inv₀ hcs_pos |>.mpr hcs_le
    have hcs_inv_le : c_s⁻¹ ≤ M * c_s ^ (-2 : ℤ) := by
      have hsq : c_s⁻¹ * c_s⁻¹ = c_s ^ (-2 : ℤ) := by
        rw [_root_.zpow_neg, zpow_two, ← mul_inv]
      calc c_s⁻¹ = 1 * c_s⁻¹ * 1 := by ring
        _ ≤ M * c_s⁻¹ * c_s⁻¹ := by gcongr
        _ = M * c_s ^ (-2 : ℤ) := by rw [mul_assoc, hsq]
    have hinv_n : (N : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ c_s⁻¹ := by
      calc (N : ℝ) ^ 2 / (n : ℝ) ^ 2 = ((n : ℝ) ^ 2 / (N : ℝ) ^ 2)⁻¹ := (inv_div _ _).symm
        _ ≤ c_s⁻¹ := inv_anti₀ hcs_pos hcs_n
    have hinv_Np : (N : ℝ) ^ 2 / (N_p : ℝ) ≤ c_s⁻¹ := by
      calc (N : ℝ) ^ 2 / (N_p : ℝ) = ((N_p : ℝ) / (N : ℝ) ^ 2)⁻¹ := (inv_div _ _).symm
        _ ≤ c_s⁻¹ := inv_anti₀ hcs_pos hcs_Np
    have hcoeff_nonneg : 0 ≤ 4 * (K : ℝ)⁻¹ * ν * ((totalRank r_k : ℝ) / (N : ℝ) ^ 2) := by
      have := hA.ν_pos.le; positivity
    have hU' : frobNorm (S.Uᵀ * samplingBasis φ ω) ^ 2 ≤
        4 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν * ((totalRank r_k : ℝ) / (N : ℝ) ^ 2) := by
      calc frobNorm (S.Uᵀ * samplingBasis φ ω) ^ 2
          ≤ 4 * (ν * (totalRank r_k : ℝ) / (K * n ^ 2 : ℝ)) :=
            frobNorm_U_transpose_mul_samplingBasis_sq_le hA hK hn hr_pos ω
        _ = ((N : ℝ) ^ 2 / (n : ℝ) ^ 2) *
              (4 * (K : ℝ)⁻¹ * ν * ((totalRank r_k : ℝ) / (N : ℝ) ^ 2)) := by
            field_simp [hN_pos.ne', hK_pos.ne', hn_pos.ne']
        _ ≤ c_s⁻¹ * (4 * (K : ℝ)⁻¹ * ν * ((totalRank r_k : ℝ) / (N : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hinv_n hcoeff_nonneg
        _ ≤ (M * c_s ^ (-2 : ℤ)) *
              (4 * (K : ℝ)⁻¹ * ν * ((totalRank r_k : ℝ) / (N : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hcs_inv_le hcoeff_nonneg
        _ = 4 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν *
              ((totalRank r_k : ℝ) / (N : ℝ) ^ 2) := by ring
    have hV' : frobNorm (samplingBasis φ ω * S.V) ^ 2 ≤
        4 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν * ((totalRank r_k : ℝ) / (N : ℝ) ^ 2) := by
      calc frobNorm (samplingBasis φ ω * S.V) ^ 2
          ≤ 4 * (ν * (totalRank r_k : ℝ) / (K * N_p : ℝ)) :=
            frobNorm_samplingBasis_mul_V_sq_le hA hK hNp hr_pos ω
        _ = ((N : ℝ) ^ 2 / (N_p : ℝ)) *
              (4 * (K : ℝ)⁻¹ * ν * ((totalRank r_k : ℝ) / (N : ℝ) ^ 2)) := by
            field_simp [hN_pos.ne', hK_pos.ne', hNp_pos.ne']
        _ ≤ c_s⁻¹ * (4 * (K : ℝ)⁻¹ * ν * ((totalRank r_k : ℝ) / (N : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hinv_Np hcoeff_nonneg
        _ ≤ (M * c_s ^ (-2 : ℤ)) *
              (4 * (K : ℝ)⁻¹ * ν * ((totalRank r_k : ℝ) / (N : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hcs_inv_le hcoeff_nonneg
        _ = 4 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν *
              ((totalRank r_k : ℝ) / (N : ℝ) ^ 2) := by ring
    linarith [frobNorm_tangentProj_sq_le S (samplingBasis φ ω)]

/-- Lemma 3.3(2): weighted `‖P_T(b_ω^{-1} B_ω)‖_B^2 ≤ 128 c_s^{-2} M^2 K^{-1} ν r / N^2`. -/
lemma bTwoNorm_tangentProj_inv_mul_samplingBasis_sq_le {N K n N_p : ℕ}
    {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hNp : 1 ≤ N_p)
    {c_s : ℝ} (hcs_pos : 0 < c_s) (hcs_le : c_s ≤ 1)
    (hcs_n : c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2)
    (hcs_Np : c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2) (ω : Pixel N) :
    bTwoNorm φ (tangentProj S ((basisOpNorm φ ω)⁻¹ • samplingBasis φ ω)) ^ 2 ≤
      128 * c_s ^ (-2 : ℤ) * M ^ 2 * (K : ℝ)⁻¹ * ν * ((totalRank r_k : ℝ) / (N : ℝ) ^ 2) := by
  have hb_pos : 0 < basisOpNorm φ ω := basisOpNorm_pos hA ω
  have hsum :
      bTwoNorm φ (tangentProj S ((basisOpNorm φ ω)⁻¹ • samplingBasis φ ω)) ^ 2 =
      ∑ α : Pixel N, (basisOpNorm φ α / basisOpNorm φ ω) ^ 2 *
        (frobInner (tangentProj S (samplingBasis φ ω)) (samplingBasis φ α)) ^ 2 := by
    rw [bTwoNorm_sq]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [tangentProj_smul, frobInner_smul_left, mul_pow, div_eq_mul_inv, mul_pow]
    ring
  have hratio_sq : ∀ α : Pixel N, (basisOpNorm φ α / basisOpNorm φ ω) ^ 2 ≤ 16 * M := by
    intro α
    have hnonneg : 0 ≤ basisOpNorm φ α / basisOpNorm φ ω :=
      div_nonneg (basisOpNorm_nonneg φ α) hb_pos.le
    calc (basisOpNorm φ α / basisOpNorm φ ω) ^ 2
        ≤ (4 * Real.sqrt M) ^ 2 := pow_le_pow_left₀ hnonneg (basisOpNorm_div_le hA α ω) 2
      _ = 16 * (Real.sqrt M) ^ 2 := by ring
      _ = 16 * M := by rw [Real.sq_sqrt hA.M_pos.le]
  calc bTwoNorm φ (tangentProj S ((basisOpNorm φ ω)⁻¹ • samplingBasis φ ω)) ^ 2
      = ∑ α : Pixel N, (basisOpNorm φ α / basisOpNorm φ ω) ^ 2 *
          (frobInner (tangentProj S (samplingBasis φ ω)) (samplingBasis φ α)) ^ 2 := hsum
    _ ≤ ∑ α : Pixel N, (16 * M) *
          (frobInner (tangentProj S (samplingBasis φ ω)) (samplingBasis φ α)) ^ 2 :=
        Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_right (hratio_sq α) (sq_nonneg _)
    _ = (16 * M) * ∑ α : Pixel N,
          (frobInner (tangentProj S (samplingBasis φ ω)) (samplingBasis φ α)) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ (16 * M) * frobNorm (tangentProj S (samplingBasis φ ω)) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (sum_frobInner_samplingBasis_sq_le φ (tangentProj S (samplingBasis φ ω)))
          (by have := hA.M_pos.le; positivity)
    _ ≤ (16 * M) *
          (8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν * ((totalRank r_k : ℝ) / (N : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (frobNorm_tangentProj_samplingBasis_sq_le hA hN hK hn hNp hcs_pos hcs_le hcs_n hcs_Np ω)
          (by have := hA.M_pos.le; positivity)
    _ = 128 * c_s ^ (-2 : ℤ) * M ^ 2 * (K : ℝ)⁻¹ * ν * ((totalRank r_k : ℝ) / (N : ℝ) ^ 2) := by
        ring

end

end

end Papers.arxiv_2309_01328
