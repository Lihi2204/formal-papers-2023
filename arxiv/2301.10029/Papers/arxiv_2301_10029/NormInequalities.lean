module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davood Afraz, Ramatollah Lashkaripour,
   Mojtaba Bakherad, "Further norm and numerical radius inequalities for sum of Hilbert space
   operators", arXiv:2301.10029, https://arxiv.org/abs/2301.10029. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10029.Preliminaries

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Operator Norm Inequalities for Sums of Bounded Hilbert-Space Operators

Formalization of Section 2 of Afraz, Lashkaripour, and Bakherad (`arXiv:2301.10029`): operator
norm upper bounds for sums `S + T` of normal, invertible normal, and arbitrary bounded linear
operators on a complete complex Hilbert space `H`, via functional calculus and `2 × 2` Hermitian
block dilations.

## Main declarations

* `Papers.«arxiv-2301.10029».norm_add_le_of_isStarNormal_of_pos`,
  `Papers.«arxiv-2301.10029».norm_add_le_sInf_of_isStarNormal`,
  `Papers.«arxiv-2301.10029».exists_not_min_attained_norm_add`: parametric and infimum norm
  bounds for sums of normal operators, plus a `EuclideanSpace ℂ (Fin 2)` counterexample showing
  the infimum over `t > 0` need not be attained as a minimum.
* `Papers.«arxiv-2301.10029».norm_add_le_sqrt_of_isStarNormal`: `t`-eliminated square-root bound
  for normal sums.
* `Papers.«arxiv-2301.10029».norm_add_le_ringInverse_of_isStarNormal_of_pos`,
  `Papers.«arxiv-2301.10029».exists_isMinOn_norm_add_of_isUnit_of_isStarNormal`,
  `Papers.«arxiv-2301.10029».norm_add_le_rpow_of_isUnit_of_isStarNormal_of_pos`,
  `Papers.«arxiv-2301.10029».exists_isMinOn_rpow_norm_add_of_isUnit_of_isStarNormal`: invertible
  normal specializations (where the minimum over `t > 0` is attained) and real-power forms.
* `Papers.«arxiv-2301.10029».norm_add_le_max_norm_ringInverse_of_isStarNormal`,
  `Papers.«arxiv-2301.10029».norm_add_le_max_norm_rpow_of_isUnit_of_isStarNormal`,
  `Papers.«arxiv-2301.10029».norm_add_le_max_norm_rpow_of_isStarNormal`,
  `Papers.«arxiv-2301.10029».norm_add_le_max_norm_half_rpow_of_isStarNormal`: `max ‖S‖ ‖T‖` norm
  bounds for invertible normal and general normal operators.
* `Papers.«arxiv-2301.10029».norm_add_le_of_pos`,
  `Papers.«arxiv-2301.10029».norm_add_le_max_norm_rpow`,
  `Papers.«arxiv-2301.10029».norm_add_le_max_norm_sqrt`,
  `Papers.«arxiv-2301.10029».exists_norm_add_strict_ineq_finTwo`: general bounded-operator sum
  inequalities and concrete `EuclideanSpace ℂ (Fin 2)` non-vacuity witnesses.

## Source correspondence

* Section 2 of `arXiv:2301.10029`:
  - Theorem 2.3 (`\label{the1}`): `norm_add_le_of_isStarNormal_of_pos`,
    `norm_add_le_sInf_of_isStarNormal`, `exists_not_min_attained_norm_add`.
  - Corollary 2.4 (`\label{cor1}`): `norm_add_le_sqrt_of_isStarNormal`.
  - Corollary 2.5 (first `\label{cor2}`): `norm_add_le_ringInverse_of_isStarNormal_of_pos`,
    `exists_isMinOn_norm_add_of_isUnit_of_isStarNormal`,
    `norm_add_le_rpow_of_isUnit_of_isStarNormal_of_pos`,
    `exists_isMinOn_rpow_norm_add_of_isUnit_of_isStarNormal`.
  - Corollary 2.6 (second `\label{cor2}`):
    `norm_add_le_max_norm_ringInverse_of_isStarNormal`,
    `norm_add_le_max_norm_rpow_of_isUnit_of_isStarNormal`.
  - Remark 2.7: `norm_add_le_max_norm_rpow_of_isStarNormal`,
    `norm_add_le_max_norm_half_rpow_of_isStarNormal`.
  - Theorem 2.8 (`\label{the2}`): `norm_add_le_of_pos`.
  - Corollary 2.9: `norm_add_le_max_norm_rpow`, `norm_add_le_max_norm_sqrt`.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace ComplexStarModule Matrix.Norms.L2Operator

namespace Papers.arxiv_2301_10029

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isUnit_modulus_of_isUnit {S : H →L[ℂ] H} (hS : IsUnit S) :
    IsUnit S.modulus := by
  obtain ⟨u, hu⟩ := hS
  have hadj : IsUnit (S†) := by
    refine ⟨⟨S†, (↑u⁻¹ : H →L[ℂ] H)†, ?_, ?_⟩, rfl⟩
    · rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
        ← ContinuousLinearMap.mul_def, ← hu, Units.inv_mul, ContinuousLinearMap.adjoint_one]
    · rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
        ← ContinuousLinearMap.mul_def, ← hu, Units.mul_inv, ContinuousLinearMap.adjoint_one]
  have hsq : IsUnit (S.modulus * S.modulus) := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus]
    exact hadj.mul ⟨u, hu⟩
  exact isUnit_mul_self_iff.mp hsq

private lemma exists_pos_le_spectrum_modulus {S : H →L[ℂ] H} (hS : IsUnit S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ spectrum ℝ S.modulus, δ ≤ r := by
  have hsp : IsStrictlyPositive S.modulus :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨S.modulus_nonneg, isUnit_modulus_of_isUnit hS⟩
  by_cases hne : (spectrum ℝ S.modulus).Nonempty
  · obtain ⟨δ, hδ_mem, hδ_min⟩ :=
      (spectrum.isCompact (𝕜 := ℝ) S.modulus).exists_isMinOn hne continuousOn_id
    exact ⟨δ, hsp.spectrum_pos hδ_mem, fun r hr ↦ hδ_min hr⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun r hr ↦ by simp [hne] at hr⟩

private lemma cfc_inv_eq_ringInverse {A : H →L[ℂ] H} (hA : 0 ≤ A) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < f x) :
    IsUnit (cfc f A) ∧
      Ring.inverse (cfc f A) = cfc (fun x ↦ (f x)⁻¹) A ∧
      A ∘L Ring.inverse (cfc f A) = cfc (fun x ↦ x / f x) A := by
  have hspec : spectrum ℝ A ⊆ Set.Ici 0 := fun _ hr ↦ spectrum_nonneg_of_nonneg hA hr
  have hf_ne : ∀ x ∈ spectrum ℝ A, f x ≠ 0 := fun x hx ↦ (hf_pos x (hspec hx)).ne'
  have hinv_cont : ContinuousOn (fun x ↦ (f x)⁻¹) (spectrum ℝ A) :=
    (hf_cont.mono hspec).inv₀ hf_ne
  have hmul1 : cfc f A * cfc (fun x ↦ (f x)⁻¹) A = 1 := by
    rw [← cfc_mul f (fun x ↦ (f x)⁻¹) A (hf_cont.mono hspec) hinv_cont]
    calc cfc (fun x ↦ f x * (f x)⁻¹) A
        = cfc (fun _ : ℝ ↦ (1 : ℝ)) A :=
          cfc_congr fun x hx ↦ mul_inv_cancel₀ (hf_ne x hx)
      _ = 1 := cfc_one ℝ A
  have hmul2 : cfc (fun x ↦ (f x)⁻¹) A * cfc f A = 1 := by
    rw [← cfc_mul (fun x ↦ (f x)⁻¹) f A hinv_cont (hf_cont.mono hspec)]
    calc cfc (fun x ↦ (f x)⁻¹ * f x) A
        = cfc (fun _ : ℝ ↦ (1 : ℝ)) A :=
          cfc_congr fun x hx ↦ inv_mul_cancel₀ (hf_ne x hx)
      _ = 1 := cfc_one ℝ A
  have hunit : IsUnit (cfc f A) := isUnit_iff_exists.mpr ⟨cfc (fun x ↦ (f x)⁻¹) A, hmul1, hmul2⟩
  have hring : Ring.inverse (cfc f A) = cfc (fun x ↦ (f x)⁻¹) A := by
    obtain ⟨u, hu⟩ := hunit
    rw [← hu, Ring.inverse_unit]
    exact (u.eq_inv_of_mul_eq_one_right (by simpa [hu] using hmul2)).symm
  have hcomp : A ∘L Ring.inverse (cfc f A) = cfc (fun x ↦ x / f x) A := by
    rw [hring, ← ContinuousLinearMap.mul_def]
    nth_rw 1 [← cfc_id' ℝ A hA.isSelfAdjoint]
    rw [← cfc_mul (fun x : ℝ ↦ x) (fun x ↦ (f x)⁻¹) A continuousOn_id hinv_cont]
    exact cfc_congr fun x _ ↦ (div_eq_mul_inv x (f x)).symm
  exact ⟨hunit, hring, hcomp⟩

private lemma norm_add_le_of_nonneg_of_pos {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Set.Ici 0)) (hf₂ : ContinuousOn f₂ (Set.Ici 0))
    (hg₁ : ContinuousOn g₁ (Set.Ici 0)) (hg₂ : ContinuousOn g₂ (Set.Ici 0))
    (hf : ∀ x ≥ 0, f₁ x * f₂ x = x) (hg : ∀ x ≥ 0, g₁ x * g₂ x = x)
    {t : ℝ} (ht : 0 < t) :
    ‖A + B‖ ≤ (1 / 2 : ℝ) * (‖A‖ + ‖B‖) +
      (1 / 2 : ℝ) * √((‖A‖ - ‖B‖) ^ 2 +
        ‖t⁻¹ • (cfc f₁ A ∘L cfc g₁ B) + t • (cfc f₂ A ∘L cfc g₂ B)‖ ^ 2) := by
  have hspecA : spectrum ℝ A ⊆ Set.Ici 0 := fun _ hr ↦ spectrum_nonneg_of_nonneg hA hr
  have hspecB : spectrum ℝ B ⊆ Set.Ici 0 := fun _ hr ↦ spectrum_nonneg_of_nonneg hB hr
  set F₁ : H →L[ℂ] H := cfc f₁ A
  set F₂ : H →L[ℂ] H := cfc f₂ A
  set G₁ : H →L[ℂ] H := cfc g₁ B
  set G₂ : H →L[ℂ] H := cfc g₂ B
  have hF₁_sa : IsSelfAdjoint F₁ := cfc_predicate f₁ A
  have hF₂_sa : IsSelfAdjoint F₂ := cfc_predicate f₂ A
  have hG₁_sa : IsSelfAdjoint G₁ := cfc_predicate g₁ B
  have hG₂_sa : IsSelfAdjoint G₂ := cfc_predicate g₂ B
  have hF₁₂ : F₁ ∘L F₂ = A := by
    rw [← ContinuousLinearMap.mul_def, ← cfc_mul f₁ f₂ A (hf₁.mono hspecA) (hf₂.mono hspecA)]
    calc cfc (fun r ↦ f₁ r * f₂ r) A
        = cfc (fun r : ℝ ↦ r) A := cfc_congr fun r hr ↦ hf r (hspecA hr)
      _ = A := cfc_id' ℝ A hA.isSelfAdjoint
  have hF₂₁ : F₂ ∘L F₁ = A := by
    rw [← ContinuousLinearMap.mul_def, ← cfc_mul f₂ f₁ A (hf₂.mono hspecA) (hf₁.mono hspecA)]
    calc cfc (fun r ↦ f₂ r * f₁ r) A
        = cfc (fun r : ℝ ↦ r) A := cfc_congr fun r hr ↦ by rw [mul_comm]; exact hf r (hspecA hr)
      _ = A := cfc_id' ℝ A hA.isSelfAdjoint
  have hG₁₂ : G₁ ∘L G₂ = B := by
    rw [← ContinuousLinearMap.mul_def, ← cfc_mul g₁ g₂ B (hg₁.mono hspecB) (hg₂.mono hspecB)]
    calc cfc (fun r ↦ g₁ r * g₂ r) B
        = cfc (fun r : ℝ ↦ r) B := cfc_congr fun r hr ↦ hg r (hspecB hr)
      _ = B := cfc_id' ℝ B hB.isSelfAdjoint
  have hG₂₁ : G₂ ∘L G₁ = B := by
    rw [← ContinuousLinearMap.mul_def, ← cfc_mul g₂ g₁ B (hg₂.mono hspecB) (hg₁.mono hspecB)]
    calc cfc (fun r ↦ g₂ r * g₁ r) B
        = cfc (fun r : ℝ ↦ r) B := cfc_congr fun r hr ↦ by rw [mul_comm]; exact hg r (hspecB hr)
      _ = B := cfc_id' ℝ B hB.isSelfAdjoint
  let X : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    ContinuousLinearMap.blockOp (t • F₂) G₁ 0 0
  let Y : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    ContinuousLinearMap.blockOp (t⁻¹ • F₁) 0 G₂ 0
  have hXY : X ∘L Y = ContinuousLinearMap.blockOp (A + B) 0 0 0 := by
    rw [show X = ContinuousLinearMap.blockOp (t • F₂) G₁ 0 0 from rfl,
      show Y = ContinuousLinearMap.blockOp (t⁻¹ • F₁) 0 G₂ 0 from rfl,
      ContinuousLinearMap.blockOp_comp_blockOp]
    have h11 : (t • F₂) ∘L (t⁻¹ • F₁) + G₁ ∘L G₂ = A + B := by
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
        mul_inv_cancel₀ ht.ne', one_smul, hF₂₁, hG₁₂]
    simp only [h11, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero]
  have hXY_sa : IsSelfAdjoint (X ∘L Y) := by
    rw [hXY, ContinuousLinearMap.isSelfAdjoint_blockOp_iff]
    exact ⟨hA.isSelfAdjoint.add hB.isSelfAdjoint, _root_.IsSelfAdjoint.zero _, by simp⟩
  set C : H →L[ℂ] H := t⁻¹ • (F₁ ∘L G₁) + t • (F₂ ∘L G₂)
  have hYX : Y ∘L X =
      ContinuousLinearMap.blockOp A (t⁻¹ • (F₁ ∘L G₁)) (t • (G₂ ∘L F₂)) B := by
    rw [show Y = ContinuousLinearMap.blockOp (t⁻¹ • F₁) 0 G₂ 0 from rfl,
      show X = ContinuousLinearMap.blockOp (t • F₂) G₁ 0 0 from rfl,
      ContinuousLinearMap.blockOp_comp_blockOp]
    have h11 : (t⁻¹ • F₁) ∘L (t • F₂) + (0 : H →L[ℂ] H) ∘L 0 = A := by
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
        inv_mul_cancel₀ ht.ne', one_smul, hF₁₂, ContinuousLinearMap.zero_comp, add_zero]
    have h12 : (t⁻¹ • F₁) ∘L G₁ + (0 : H →L[ℂ] H) ∘L 0 = t⁻¹ • (F₁ ∘L G₁) := by
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.zero_comp, add_zero]
    have h21 : G₂ ∘L (t • F₂) + (0 : H →L[ℂ] H) ∘L 0 = t • (G₂ ∘L F₂) := by
      rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.zero_comp, add_zero]
    have h22 : G₂ ∘L G₁ + (0 : H →L[ℂ] H) ∘L 0 = B := by
      rw [hG₂₁, ContinuousLinearMap.zero_comp, add_zero]
    rw [h11, h12, h21, h22]
  have hadj_real_smul : ∀ (r : ℝ) (M : H →L[ℂ] H), (r • M)† = r • (M†) := fun r M ↦ by
    rw [← Complex.coe_smul, LinearIsometryEquiv.map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]
  have hre_YX : (ℜ (Y ∘L X) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) =
      ContinuousLinearMap.blockOp A ((1 / 2 : ℝ) • C) ((1 / 2 : ℝ) • C†) B := by
    have hCadj : C† = t⁻¹ • (G₁ ∘L F₁) + t • (G₂ ∘L F₂) := by
      rw [show C = t⁻¹ • (F₁ ∘L G₁) + t • (F₂ ∘L G₂) from rfl, map_add,
        hadj_real_smul, hadj_real_smul, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_comp, hF₁_sa.adjoint_eq, hF₂_sa.adjoint_eq,
        hG₁_sa.adjoint_eq, hG₂_sa.adjoint_eq]
    have hYX_adj : (Y ∘L X)† =
        ContinuousLinearMap.blockOp A (t • (F₂ ∘L G₂)) (t⁻¹ • (G₁ ∘L F₁)) B := by
      rw [hYX, ContinuousLinearMap.adjoint_blockOp, hA.isSelfAdjoint.adjoint_eq,
        hB.isSelfAdjoint.adjoint_eq, hadj_real_smul, hadj_real_smul,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        hF₁_sa.adjoint_eq, hF₂_sa.adjoint_eq, hG₁_sa.adjoint_eq, hG₂_sa.adjoint_eq]
    rw [realPart_apply_coe, ContinuousLinearMap.star_eq_adjoint, hYX_adj, hYX,
      ← ContinuousLinearMap.blockOp_add, ← Complex.coe_smul, ← ContinuousLinearMap.blockOp_smul]
    congr 1
    · rw [← two_smul ℂ A, smul_smul]; norm_num
    · rw [Complex.coe_smul]; norm_num [C]
    · rw [Complex.coe_smul, hCadj, add_comm (t • (G₂ ∘L F₂)), one_div]
    · rw [← two_smul ℂ B, smul_smul]; norm_num
  have h1 : ‖A + B‖ ≤ ‖(ℜ (Y ∘L X) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))‖ := by
    have htop : ‖ContinuousLinearMap.blockOp (A + B) 0 0 (0 : H →L[ℂ] H)‖ = ‖A + B‖ := by
      rw [norm_blockOp_diag (A + B) 0, norm_zero, max_eq_left (norm_nonneg _)]
    rw [← htop, ← hXY]
    exact norm_comp_le_norm_realPart_comp_swap hXY_sa
  have h2 : ‖(ℜ (Y ∘L X) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))‖ ≤
      ‖Matrix.of (α := ℝ) fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => ‖A‖
        | 0, 1 => (1 / 2 : ℝ) * ‖C‖
        | 1, 0 => (1 / 2 : ℝ) * ‖C‖
        | 1, 1 => ‖B‖‖ := by
    rw [hre_YX]
    have hnorm12 : ‖(1 / 2 : ℝ) • C‖ = (1 / 2 : ℝ) * ‖C‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hnorm21 : ‖(1 / 2 : ℝ) • C†‖ = (1 / 2 : ℝ) * ‖C‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), LinearIsometryEquiv.norm_map]
    have hblk := blockOp_opNorm_le_matrixNorm A ((1 / 2 : ℝ) • C) ((1 / 2 : ℝ) • C†) B
    rwa [hnorm12, hnorm21] at hblk
  have h3 := symmTwoByTwoMatrix_l2_opNorm (norm_nonneg A) (norm_nonneg B)
    (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖C‖)
  rw [show 4 * ((1 / 2 : ℝ) * ‖C‖) ^ 2 = ‖C‖ ^ 2 by ring] at h3
  calc ‖A + B‖
      ≤ ‖(ℜ (Y ∘L X) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))‖ := h1
    _ ≤ (1 / 2 : ℝ) * (‖A‖ + ‖B‖ + √((‖A‖ - ‖B‖) ^ 2 + ‖C‖ ^ 2)) := h2.trans_eq h3
    _ = (1 / 2 : ℝ) * (‖A‖ + ‖B‖) + (1 / 2 : ℝ) * √((‖A‖ - ‖B‖) ^ 2 + ‖C‖ ^ 2) := by ring

private lemma norm_add_le_max_norm_sqrt_of_nonneg {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Set.Ici 0)) (hf₂ : ContinuousOn f₂ (Set.Ici 0))
    (hg₁ : ContinuousOn g₁ (Set.Ici 0)) (hg₂ : ContinuousOn g₂ (Set.Ici 0))
    (hf : ∀ x ≥ 0, f₁ x * f₂ x = x) (hg : ∀ x ≥ 0, g₁ x * g₂ x = x) :
    ‖A + B‖ ≤ max ‖A‖ ‖B‖ +
      ‖cfc f₁ A ∘L cfc g₁ B‖ ^ (1 / 2 : ℝ) * ‖cfc f₂ A ∘L cfc g₂ B‖ ^ (1 / 2 : ℝ) := by
  set a : ℝ := ‖cfc f₁ A ∘L cfc g₁ B‖
  set b : ℝ := ‖cfc f₂ A ∘L cfc g₂ B‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hle_t : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖A + B‖ ≤ max ‖A‖ ‖B‖ + (1 / 2 : ℝ) * (t⁻¹ * a + t * b) := fun t ht ↦ by
    have ht_pos : 0 < t := ht
    have hpt := norm_add_le_of_nonneg_of_pos hA hB hf₁ hf₂ hg₁ hg₂ hf hg ht_pos
    have hC_le : ‖t⁻¹ • (cfc f₁ A ∘L cfc g₁ B) + t • (cfc f₂ A ∘L cfc g₂ B)‖ ≤
        t⁻¹ * a + t * b := by
      calc ‖t⁻¹ • (cfc f₁ A ∘L cfc g₁ B) + t • (cfc f₂ A ∘L cfc g₂ B)‖
          ≤ ‖t⁻¹ • (cfc f₁ A ∘L cfc g₁ B)‖ + ‖t • (cfc f₂ A ∘L cfc g₂ B)‖ := norm_add_le _ _
        _ = t⁻¹ * a + t * b := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le),
              Real.norm_of_nonneg ht_pos.le]
    have hsqrt_le : √((‖A‖ - ‖B‖) ^ 2 +
          ‖t⁻¹ • (cfc f₁ A ∘L cfc g₁ B) + t • (cfc f₂ A ∘L cfc g₂ B)‖ ^ 2) ≤
        |‖A‖ - ‖B‖| + (t⁻¹ * a + t * b) := by
      have h1 : (‖A‖ - ‖B‖) ^ 2 +
            ‖t⁻¹ • (cfc f₁ A ∘L cfc g₁ B) + t • (cfc f₂ A ∘L cfc g₂ B)‖ ^ 2 ≤
          (|‖A‖ - ‖B‖| + (t⁻¹ * a + t * b)) ^ 2 := by
        have hsq : ‖t⁻¹ • (cfc f₁ A ∘L cfc g₁ B) + t • (cfc f₂ A ∘L cfc g₂ B)‖ ^ 2 ≤
            (t⁻¹ * a + t * b) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hC_le 2
        rw [add_sq, sq_abs]
        nlinarith [abs_nonneg (‖A‖ - ‖B‖), show 0 ≤ t⁻¹ * a + t * b by positivity]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
    have hmax : (1 / 2 : ℝ) * (‖A‖ + ‖B‖) + (1 / 2 : ℝ) * |‖A‖ - ‖B‖| = max ‖A‖ ‖B‖ := by
      rcases le_total ‖A‖ ‖B‖ with hab | hba
      · rw [abs_of_nonpos (sub_nonpos.mpr hab), max_eq_right hab]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hba), max_eq_left hba]; ring
    nlinarith
  have hle_sInf : ‖A + B‖ - max ‖A‖ ‖B‖ ≤
      (1 / 2 : ℝ) * sInf ((fun t : ℝ ↦ t⁻¹ * a + t * b) '' Set.Ioi 0) := by
    have hne : ((fun t : ℝ ↦ t⁻¹ * a + t * b) '' Set.Ioi 0).Nonempty :=
      ⟨1⁻¹ * a + 1 * b, 1, zero_lt_one, rfl⟩
    have hle_each : 2 * (‖A + B‖ - max ‖A‖ ‖B‖) ≤
        sInf ((fun t : ℝ ↦ t⁻¹ * a + t * b) '' Set.Ioi 0) := by
      refine le_csInf hne ?_
      rintro _ ⟨t, ht, rfl⟩
      linarith [hle_t t ht]
    linarith
  rw [sInf_inv_mul_add_mul_Ioi ha hb, Real.sqrt_mul ha, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow] at hle_sInf
  linarith

private lemma cfc_rpow_eq_rpow_max {A : H →L[ℂ] H} (hA : 0 ≤ A) {δ : ℝ}
    (hspec_δ : ∀ r ∈ spectrum ℝ A, δ ≤ r) (p : ℝ) :
    cfc (fun x : ℝ ↦ (max δ x) ^ p) A = A ^ p := by
  rw [CFC.rpow_eq_cfc_real hA]
  exact cfc_congr fun r hr ↦ by rw [max_eq_right (hspec_δ r hr)]

private lemma continuousOn_rpow_max {δ : ℝ} (hδ : 0 < δ) (p : ℝ) :
    ContinuousOn (fun x : ℝ ↦ (max δ x) ^ p) (Set.Ici 0) :=
  (continuous_const.max continuous_id).continuousOn.rpow_const fun x _ ↦
    Or.inl (lt_of_lt_of_le hδ (le_max_left δ x)).ne'

private lemma rpow_max_pos {δ : ℝ} (hδ : 0 < δ) (p : ℝ) :
    ∀ x ∈ Set.Ici (0 : ℝ), 0 < (max δ x) ^ p := fun x _ ↦
  Real.rpow_pos_of_pos (lt_of_lt_of_le hδ (le_max_left δ x)) p

private lemma cfc_div_rpow_max_eq_rpow {A : H →L[ℂ] H} (hA : 0 ≤ A) {δ : ℝ} (hδ : 0 < δ)
    (hspec_δ : ∀ r ∈ spectrum ℝ A, δ ≤ r) (p : ℝ) :
    cfc (fun x : ℝ ↦ x / (max δ x) ^ p) A = A ^ (1 - p) := by
  rw [CFC.rpow_eq_cfc_real hA]
  refine cfc_congr fun r hr ↦ ?_
  have hr_pos : 0 < r := lt_of_lt_of_le hδ (hspec_δ r hr)
  rw [max_eq_right (hspec_δ r hr), div_eq_mul_inv, ← Real.rpow_neg hr_pos.le]
  nth_rw 1 [← Real.rpow_one r]
  rw [← Real.rpow_add hr_pos]
  ring_nf

private lemma continuousOn_rpow_Ici {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Ici 0) :=
  continuousOn_id.rpow_const fun x hx ↦ by
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
    · exact Or.inr hp
    · exact Or.inl hx_pos.ne'

end Helpers

section NormalOperatorInequalities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Pointwise parametric norm inequality for the sum of two normal operators `S, T : H →L[ℂ] H`:
for all continuous `f₁, f₂, g₁, g₂` on `[0, ∞)` with `f₁(x) f₂(x) = x` and `g₁(x) g₂(x) = x`,
and every `t > 0`, `‖S + T‖` is bounded by `(1/2)*(‖S‖+‖T‖) +`
`(1/2)*√((‖S‖-‖T‖)^2 + ‖t⁻¹ • cfc f₁ |S| ∘L cfc g₁ |T| + t • cfc f₂ |S| ∘L cfc g₂ |T|‖^2)`.
Omits the paper's redundant nonnegativity assumptions on `f₁, f₂, g₁, g₂`, strictly generalizing
the result. -/
theorem norm_add_le_of_isStarNormal_of_pos (S T : H →L[ℂ] H)
    [IsStarNormal S] [IsStarNormal T] {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Set.Ici 0)) (hf₂ : ContinuousOn f₂ (Set.Ici 0))
    (hg₁ : ContinuousOn g₁ (Set.Ici 0)) (hg₂ : ContinuousOn g₂ (Set.Ici 0))
    (hf : ∀ x ≥ 0, f₁ x * f₂ x = x) (hg : ∀ x ≥ 0, g₁ x * g₂ x = x)
    {t : ℝ} (ht : 0 < t) :
    ‖S + T‖ ≤ (1 / 2 : ℝ) * (‖S‖ + ‖T‖) +
      (1 / 2 : ℝ) * √((‖S‖ - ‖T‖) ^ 2 +
        ‖t⁻¹ • (cfc f₁ S.modulus ∘L cfc g₁ T.modulus) +
          t • (cfc f₂ S.modulus ∘L cfc g₂ T.modulus)‖ ^ 2) := by
  have h1 := norm_add_le_norm_modulus_add S T
  have h2 := norm_add_le_of_nonneg_of_pos S.modulus_nonneg T.modulus_nonneg hf₁ hf₂ hg₁ hg₂ hf hg ht
  rw [S.norm_modulus, T.norm_modulus] at h2
  exact h1.trans h2

/-- Infimum norm inequality for the sum of two normal operators `S, T : H →L[ℂ] H` over
`t ∈ (0, ∞)`. Replaces the paper's `\min_{t>0}` by `\inf_{t>0}` (`sInf` over `Set.Ioi 0`), since
the minimum need not be attained when one product vanishes while the other does not. -/
theorem norm_add_le_sInf_of_isStarNormal (S T : H →L[ℂ] H)
    [IsStarNormal S] [IsStarNormal T] {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Set.Ici 0)) (hf₂ : ContinuousOn f₂ (Set.Ici 0))
    (hg₁ : ContinuousOn g₁ (Set.Ici 0)) (hg₂ : ContinuousOn g₂ (Set.Ici 0))
    (hf : ∀ x ≥ 0, f₁ x * f₂ x = x) (hg : ∀ x ≥ 0, g₁ x * g₂ x = x) :
    ‖S + T‖ ≤ (1 / 2 : ℝ) * (‖S‖ + ‖T‖) +
      (1 / 2 : ℝ) * sInf ((fun t : ℝ ↦ √((‖S‖ - ‖T‖) ^ 2 +
        ‖t⁻¹ • (cfc f₁ S.modulus ∘L cfc g₁ T.modulus) +
          t • (cfc f₂ S.modulus ∘L cfc g₂ T.modulus)‖ ^ 2)) '' Set.Ioi 0) := by
  have hne : ((fun t : ℝ ↦ √((‖S‖ - ‖T‖) ^ 2 +
      ‖t⁻¹ • (cfc f₁ S.modulus ∘L cfc g₁ T.modulus) +
        t • (cfc f₂ S.modulus ∘L cfc g₂ T.modulus)‖ ^ 2)) '' Set.Ioi 0).Nonempty :=
    ⟨_, 1, zero_lt_one, rfl⟩
  have hle : 2 * ‖S + T‖ - (‖S‖ + ‖T‖) ≤
      sInf ((fun t : ℝ ↦ √((‖S‖ - ‖T‖) ^ 2 +
        ‖t⁻¹ • (cfc f₁ S.modulus ∘L cfc g₁ T.modulus) +
          t • (cfc f₂ S.modulus ∘L cfc g₂ T.modulus)‖ ^ 2)) '' Set.Ioi 0) := by
    refine le_csInf hne ?_
    rintro _ ⟨t, ht, rfl⟩
    linarith [norm_add_le_of_isStarNormal_of_pos S T hf₁ hf₂ hg₁ hg₂ hf hg ht]
  linarith

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` showing that the infimum over `t > 0` in the
normal-sum inequality need not be attained as a minimum, even for nonnegative `f₁, f₂, g₁, g₂`:
taking `S = 1`, `T = 0`, `f₁(x) = 1`, `f₂(x) = x`, `g₁(x) = x`, `g₂(x) = 1` gives `sInf = 1`, while
the objective equals `√(1 + t ^ 2) > 1` for every `t > 0`. -/
theorem exists_not_min_attained_norm_add :
    ∃ (S T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (_ : IsStarNormal S) (_ : IsStarNormal T) (f₁ f₂ g₁ g₂ : ℝ → ℝ),
      ContinuousOn f₁ (Set.Ici 0) ∧ ContinuousOn f₂ (Set.Ici 0) ∧
      ContinuousOn g₁ (Set.Ici 0) ∧ ContinuousOn g₂ (Set.Ici 0) ∧
      (∀ x ≥ 0, 0 ≤ f₁ x ∧ 0 ≤ f₂ x ∧ 0 ≤ g₁ x ∧ 0 ≤ g₂ x) ∧
      (∀ x ≥ 0, f₁ x * f₂ x = x) ∧ (∀ x ≥ 0, g₁ x * g₂ x = x) ∧
      ¬ ∃ t₀ ∈ Set.Ioi (0 : ℝ), IsMinOn (fun t : ℝ ↦ √((‖S‖ - ‖T‖) ^ 2 +
        ‖t⁻¹ • (cfc f₁ S.modulus ∘L cfc g₁ T.modulus) +
          t • (cfc f₂ S.modulus ∘L cfc g₂ T.modulus)‖ ^ 2)) (Set.Ioi 0) t₀ := by
  refine ⟨1, 0, inferInstance, inferInstance,
    (fun _ ↦ 1), id, id, (fun _ ↦ 1),
    continuousOn_const, continuousOn_id, continuousOn_id, continuousOn_const,
    fun x hx ↦ ⟨zero_le_one, hx, hx, zero_le_one⟩,
    fun x _ ↦ one_mul x, fun x _ ↦ mul_one x, ?_⟩
  rintro ⟨t₀, ht₀, hmin⟩
  have hS_mod : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus = 1 :=
    ContinuousLinearMap.modulus_one
  have hT_mod : (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus = 0 :=
    ContinuousLinearMap.isPositive_zero.modulus_eq
  have hf₂_eq : cfc (id : ℝ → ℝ) (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      1 :=
    cfc_id' ℝ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (IsSelfAdjoint.one _)
  have hg₁_eq : cfc (id : ℝ → ℝ) (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      0 :=
    cfc_id' ℝ (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (IsSelfAdjoint.zero _)
  have hg₂_eq : cfc (fun _ : ℝ ↦ (1 : ℝ))
      (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 1 := cfc_one ℝ _
  have hobj : ∀ t > (0 : ℝ),
      √((‖(1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ -
          ‖(0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖) ^ 2 +
        ‖t⁻¹ • (cfc (fun _ : ℝ ↦ (1 : ℝ))
              (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus ∘L
            cfc (id : ℝ → ℝ)
              (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus) +
          t • (cfc (id : ℝ → ℝ)
              (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus ∘L
            cfc (fun _ : ℝ ↦ (1 : ℝ))
              (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus)‖ ^ 2) =
      √(1 + t ^ 2) := fun t ht ↦ by
    rw [hS_mod, hT_mod, hf₂_eq, hg₁_eq, hg₂_eq, ContinuousLinearMap.comp_zero, smul_zero,
      zero_add, ← ContinuousLinearMap.mul_def, one_mul, norm_one, norm_zero, sub_zero, one_pow,
      norm_smul, Real.norm_of_nonneg ht.le, norm_one, mul_one]
  have ht₀_pos : 0 < t₀ := ht₀
  have hhalf : t₀ / 2 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by positivity)
  have hle : _ ≤ _ := hmin hhalf
  dsimp only at hle
  rw [hobj t₀ ht₀_pos, hobj (t₀ / 2) (by positivity)] at hle
  have hsq : 1 + t₀ ^ 2 ≤ 1 + (t₀ / 2) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h1
  nlinarith

/-- Square-root bound for the sum of two normal operators `S, T : H →L[ℂ] H` obtained by
eliminating the scaling parameter `t > 0`: `‖S + T‖ ≤ (1 / 2) * (‖S‖ + ‖T‖) +`
`(1 / 2) * √((‖S‖ - ‖T‖) ^ 2 + 4 * ‖cfc f₁ |S| ∘L cfc g₁ |T|‖ * ‖cfc f₂ |S| ∘L cfc g₂ |T|‖)`. -/
theorem norm_add_le_sqrt_of_isStarNormal (S T : H →L[ℂ] H)
    [IsStarNormal S] [IsStarNormal T] {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Set.Ici 0)) (hf₂ : ContinuousOn f₂ (Set.Ici 0))
    (hg₁ : ContinuousOn g₁ (Set.Ici 0)) (hg₂ : ContinuousOn g₂ (Set.Ici 0))
    (hf : ∀ x ≥ 0, f₁ x * f₂ x = x) (hg : ∀ x ≥ 0, g₁ x * g₂ x = x) :
    ‖S + T‖ ≤ (1 / 2 : ℝ) * (‖S‖ + ‖T‖) +
      (1 / 2 : ℝ) * √((‖S‖ - ‖T‖) ^ 2 +
        4 * ‖cfc f₁ S.modulus ∘L cfc g₁ T.modulus‖ *
          ‖cfc f₂ S.modulus ∘L cfc g₂ T.modulus‖) := by
  set a : ℝ := ‖cfc f₁ S.modulus ∘L cfc g₁ T.modulus‖
  set b : ℝ := ‖cfc f₂ S.modulus ∘L cfc g₂ T.modulus‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hbound : ∀ t ∈ Set.Ioi (0 : ℝ),
      2 * ‖S + T‖ - (‖S‖ + ‖T‖) ≤ √((‖S‖ - ‖T‖) ^ 2 + (t⁻¹ * a + t * b) ^ 2) := fun t ht ↦ by
    have ht_pos : 0 < t := ht
    have hpt := norm_add_le_of_isStarNormal_of_pos S T hf₁ hf₂ hg₁ hg₂ hf hg ht_pos
    have hC_le : ‖t⁻¹ • (cfc f₁ S.modulus ∘L cfc g₁ T.modulus) +
          t • (cfc f₂ S.modulus ∘L cfc g₂ T.modulus)‖ ≤ t⁻¹ * a + t * b := by
      calc ‖t⁻¹ • (cfc f₁ S.modulus ∘L cfc g₁ T.modulus) +
              t • (cfc f₂ S.modulus ∘L cfc g₂ T.modulus)‖
          ≤ ‖t⁻¹ • (cfc f₁ S.modulus ∘L cfc g₁ T.modulus)‖ +
              ‖t • (cfc f₂ S.modulus ∘L cfc g₂ T.modulus)‖ := norm_add_le _ _
        _ = t⁻¹ * a + t * b := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le),
              Real.norm_of_nonneg ht_pos.le]
    have hsqrt_le : √((‖S‖ - ‖T‖) ^ 2 +
          ‖t⁻¹ • (cfc f₁ S.modulus ∘L cfc g₁ T.modulus) +
            t • (cfc f₂ S.modulus ∘L cfc g₂ T.modulus)‖ ^ 2) ≤
        √((‖S‖ - ‖T‖) ^ 2 + (t⁻¹ * a + t * b) ^ 2) :=
      Real.sqrt_le_sqrt (by gcongr)
    linarith
  have hne : ((fun t : ℝ ↦ √((‖S‖ - ‖T‖) ^ 2 + (t⁻¹ * a + t * b) ^ 2)) '' Set.Ioi 0).Nonempty :=
    ⟨_, 1, zero_lt_one, rfl⟩
  have hcs := le_csInf hne (by rintro _ ⟨t, ht, rfl⟩; exact hbound t ht)
  rw [sInf_sqrt_sq_add_sq_Ioi (‖S‖ - ‖T‖) ha hb] at hcs
  linarith

end NormalOperatorInequalities

section InvertibleNormalAndRemarks

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Pointwise parametric norm inequality for the sum of two normal operators
`S, T : H →L[ℂ] H` and strictly positive continuous functions `f, g` on `[0, ∞)`, strictly
generalizing the invertible case by omitting unused invertibility assumptions on `S` and `T`. -/
theorem norm_add_le_ringInverse_of_isStarNormal_of_pos (S T : H →L[ℂ] H)
    [IsStarNormal S] [IsStarNormal T] {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < f x)
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < g x)
    {t : ℝ} (ht : 0 < t) :
    ‖S + T‖ ≤ (1 / 2 : ℝ) * (‖S‖ + ‖T‖) +
      (1 / 2 : ℝ) * √((‖S‖ - ‖T‖) ^ 2 +
        ‖t⁻¹ • (cfc f S.modulus ∘L cfc g T.modulus) +
          t • ((S.modulus ∘L Ring.inverse (cfc f S.modulus)) ∘L
            (T.modulus ∘L Ring.inverse (cfc g T.modulus)))‖ ^ 2) := by
  have hf_inv := cfc_inv_eq_ringInverse S.modulus_nonneg hf_cont hf_pos
  have hg_inv := cfc_inv_eq_ringInverse T.modulus_nonneg hg_cont hg_pos
  have hf₂_cont : ContinuousOn (fun x : ℝ ↦ x / f x) (Set.Ici 0) :=
    continuousOn_id.div hf_cont fun x hx ↦ (hf_pos x hx).ne'
  have hg₂_cont : ContinuousOn (fun x : ℝ ↦ x / g x) (Set.Ici 0) :=
    continuousOn_id.div hg_cont fun x hx ↦ (hg_pos x hx).ne'
  have hf_mul : ∀ x ≥ 0, f x * (x / f x) = x := fun x hx ↦
    mul_div_cancel₀ x (hf_pos x hx).ne'
  have hg_mul : ∀ x ≥ 0, g x * (x / g x) = x := fun x hx ↦
    mul_div_cancel₀ x (hg_pos x hx).ne'
  have hmain := norm_add_le_of_isStarNormal_of_pos S T hf_cont hf₂_cont hg_cont hg₂_cont
    hf_mul hg_mul ht
  rwa [← hf_inv.2.2, ← hg_inv.2.2] at hmain

/-- For invertible normal operators `S, T : H →L[ℂ] H` and strictly positive continuous functions
`f, g` on `[0, ∞)`, the minimum over `t > 0` is attained and bounds `‖S + T‖`. -/
theorem exists_isMinOn_norm_add_of_isUnit_of_isStarNormal {S T : H →L[ℂ] H}
    (hS : IsUnit S) (hT : IsUnit T) [IsStarNormal S] [IsStarNormal T] {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < f x)
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < g x) :
    ∃ t₀ ∈ Set.Ioi (0 : ℝ),
      IsMinOn (fun t : ℝ ↦ √((‖S‖ - ‖T‖) ^ 2 +
        ‖t⁻¹ • (cfc f S.modulus ∘L cfc g T.modulus) +
          t • ((S.modulus ∘L Ring.inverse (cfc f S.modulus)) ∘L
            (T.modulus ∘L Ring.inverse (cfc g T.modulus)))‖ ^ 2)) (Set.Ioi 0) t₀ ∧
      ‖S + T‖ ≤ (1 / 2 : ℝ) * (‖S‖ + ‖T‖) +
        (1 / 2 : ℝ) * √((‖S‖ - ‖T‖) ^ 2 +
          ‖t₀⁻¹ • (cfc f S.modulus ∘L cfc g T.modulus) +
            t₀ • ((S.modulus ∘L Ring.inverse (cfc f S.modulus)) ∘L
              (T.modulus ∘L Ring.inverse (cfc g T.modulus)))‖ ^ 2) := by
  set A : H →L[ℂ] H := cfc f S.modulus ∘L cfc g T.modulus
  set B : H →L[ℂ] H :=
    (S.modulus ∘L Ring.inverse (cfc f S.modulus)) ∘L (T.modulus ∘L Ring.inverse (cfc g T.modulus))
  set φ : ℝ → ℝ := fun t ↦ √((‖S‖ - ‖T‖) ^ 2 + ‖t⁻¹ • A + t • B‖ ^ 2)
  by_cases hH : Subsingleton H
  · refine ⟨1, zero_lt_one, fun t _ ↦ ?_,
      norm_add_le_ringInverse_of_isStarNormal_of_pos S T hf_cont hf_pos hg_cont hg_pos
        zero_lt_one⟩
    have hS0 : S = 0 := Subsingleton.elim _ _
    have hT0 : T = 0 := Subsingleton.elim _ _
    have hA0 : A = 0 := Subsingleton.elim _ _
    have hB0 : B = 0 := Subsingleton.elim _ _
    simp [φ, hS0, hT0, hA0, hB0]
  rw [not_subsingleton_iff_nontrivial] at hH
  have hf_inv := cfc_inv_eq_ringInverse S.modulus_nonneg hf_cont hf_pos
  have hg_inv := cfc_inv_eq_ringInverse T.modulus_nonneg hg_cont hg_pos
  have hA_unit : IsUnit A := by
    rw [show A = cfc f S.modulus * cfc g T.modulus from rfl]
    exact hf_inv.1.mul hg_inv.1
  have hB_unit : IsUnit B := by
    have hS_inv_u : IsUnit (Ring.inverse (cfc f S.modulus)) := by
      obtain ⟨u, hu⟩ := hf_inv.1
      exact ⟨u⁻¹, by rw [← hu, Ring.inverse_unit]⟩
    have hT_inv_u : IsUnit (Ring.inverse (cfc g T.modulus)) := by
      obtain ⟨u, hu⟩ := hg_inv.1
      exact ⟨u⁻¹, by rw [← hu, Ring.inverse_unit]⟩
    rw [show B = (S.modulus * Ring.inverse (cfc f S.modulus)) *
        (T.modulus * Ring.inverse (cfc g T.modulus)) from rfl]
    exact ((isUnit_modulus_of_isUnit hS).mul hS_inv_u).mul
      ((isUnit_modulus_of_isUnit hT).mul hT_inv_u)
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA_unit.ne_zero
  have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB_unit.ne_zero
  set M : ℝ := ‖(1 : ℝ)⁻¹ • A + (1 : ℝ) • B‖
  set a : ℝ := min (1 / 2 : ℝ) (‖A‖ / (M + ‖B‖ + 1))
  set b : ℝ := max 2 ((M + ‖A‖ + 1) / ‖B‖)
  have ha_pos : 0 < a := lt_min (by norm_num) (div_pos hA_pos (by positivity))
  have ha_le1 : a ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hb_ge1 : 1 ≤ b := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  have hφ_cont : ContinuousOn φ (Set.Ioi 0) := by
    refine ContinuousOn.sqrt (continuousOn_const.add ?_)
    refine (ContinuousOn.norm ?_).pow 2
    exact ((continuousOn_id.inv₀ fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht)).smul
      continuousOn_const).add (continuousOn_id.smul continuousOn_const)
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1, ha_le1, hb_ge1⟩
      (hφ_cont.mono fun t ht ↦ lt_of_lt_of_le ha_pos ht.1)
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le ha_pos ht₀_mem.1
  have ht₀_le1 : φ t₀ ≤ φ 1 := ht₀_min ⟨ha_le1, hb_ge1⟩
  refine ⟨t₀, ht₀_pos, fun t ht ↦ ?_,
    norm_add_le_ringInverse_of_isStarNormal_of_pos S T hf_cont hf_pos hg_cont hg_pos ht₀_pos⟩
  have ht_pos : 0 < t := ht
  by_cases ht_icc : t ∈ Set.Icc a b
  · exact ht₀_min ht_icc
  have hge_M : M ≤ ‖t⁻¹ • A + t • B‖ := by
    rcases not_and_or.mp ht_icc with hlt | hgt
    · have hta : t < a := lt_of_not_ge hlt
      have ht1 : t < 1 := hta.trans_le ha_le1
      have ha_bd : a ≤ ‖A‖ / (M + ‖B‖ + 1) := min_le_right _ _
      have ht_bd : t * (M + ‖B‖ + 1) < ‖A‖ := by
        have h1 : t < ‖A‖ / (M + ‖B‖ + 1) := hta.trans_le ha_bd
        rwa [lt_div_iff₀ (by positivity)] at h1
      have hlow : t⁻¹ * ‖A‖ - t * ‖B‖ ≤ ‖t⁻¹ • A + t • B‖ := by
        have htri := norm_sub_norm_le (t⁻¹ • A) (-(t • B))
        rw [sub_neg_eq_add, norm_neg, norm_smul, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le),
          Real.norm_of_nonneg ht_pos.le] at htri
        exact htri
      have hM_lt : M < t⁻¹ * ‖A‖ - t * ‖B‖ := by
        have hdiv : M + ‖B‖ + 1 < t⁻¹ * ‖A‖ := by
          rw [inv_mul_eq_div, lt_div_iff₀ ht_pos]
          linarith
        have htb : t * ‖B‖ ≤ ‖B‖ := mul_le_of_le_one_left (norm_nonneg B) ht1.le
        linarith
      linarith
    · have htb : b < t := lt_of_not_ge hgt
      have ht1 : 1 < t := hb_ge1.trans_lt htb
      have htinverse : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht1
      have hb_bd : (M + ‖A‖ + 1) / ‖B‖ ≤ b := le_max_right _ _
      have ht_bd : M + ‖A‖ + 1 < t * ‖B‖ := by
        have h1 : (M + ‖A‖ + 1) / ‖B‖ < t := hb_bd.trans_lt htb
        rwa [div_lt_iff₀ hB_pos] at h1
      have hlow : t * ‖B‖ - t⁻¹ * ‖A‖ ≤ ‖t⁻¹ • A + t • B‖ := by
        have htri := norm_sub_norm_le (t • B) (-(t⁻¹ • A))
        rw [sub_neg_eq_add, add_comm (t • B), norm_neg, norm_smul, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le),
          Real.norm_of_nonneg ht_pos.le] at htri
        exact htri
      have hM_lt : M < t * ‖B‖ - t⁻¹ * ‖A‖ := by
        have hta : t⁻¹ * ‖A‖ ≤ ‖A‖ := mul_le_of_le_one_left (norm_nonneg A) htinverse.le
        linarith
      linarith
  have hφ1_le : φ 1 ≤ φ t := by
    refine Real.sqrt_le_sqrt ?_
    gcongr
  exact ht₀_le1.trans hφ1_le

/-- Pointwise real-power norm inequality for the sum of two invertible normal operators
`S, T : H →L[ℂ] H` and arbitrary exponents `r, s : ℝ`. -/
theorem norm_add_le_rpow_of_isUnit_of_isStarNormal_of_pos {S T : H →L[ℂ] H}
    (hS : IsUnit S) (hT : IsUnit T) [IsStarNormal S] [IsStarNormal T]
    (r s : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖S + T‖ ≤ (1 / 2 : ℝ) * (‖S‖ + ‖T‖) +
      (1 / 2 : ℝ) * √((‖S‖ - ‖T‖) ^ 2 +
        ‖t⁻¹ • ((S.modulus ^ r) ∘L (T.modulus ^ s)) +
          t • ((S.modulus ^ (1 - r)) ∘L (T.modulus ^ (1 - s)))‖ ^ 2) := by
  obtain ⟨δS, hδS, hspecS⟩ := exists_pos_le_spectrum_modulus hS
  obtain ⟨δT, hδT, hspecT⟩ := exists_pos_le_spectrum_modulus hT
  let f : ℝ → ℝ := fun x ↦ (max δS x) ^ r
  let g : ℝ → ℝ := fun x ↦ (max δT x) ^ s
  have hf_inv := cfc_inv_eq_ringInverse S.modulus_nonneg
    (continuousOn_rpow_max hδS r) (rpow_max_pos hδS r)
  have hg_inv := cfc_inv_eq_ringInverse T.modulus_nonneg
    (continuousOn_rpow_max hδT s) (rpow_max_pos hδT s)
  have hf_eq : cfc f S.modulus = S.modulus ^ r :=
    cfc_rpow_eq_rpow_max S.modulus_nonneg hspecS r
  have hg_eq : cfc g T.modulus = T.modulus ^ s :=
    cfc_rpow_eq_rpow_max T.modulus_nonneg hspecT s
  have hf_comp : S.modulus ∘L Ring.inverse (cfc f S.modulus) = S.modulus ^ (1 - r) := by
    rw [hf_inv.2.2]
    exact cfc_div_rpow_max_eq_rpow S.modulus_nonneg hδS hspecS r
  have hg_comp : T.modulus ∘L Ring.inverse (cfc g T.modulus) = T.modulus ^ (1 - s) := by
    rw [hg_inv.2.2]
    exact cfc_div_rpow_max_eq_rpow T.modulus_nonneg hδT hspecT s
  have hmain := norm_add_le_ringInverse_of_isStarNormal_of_pos S T
    (continuousOn_rpow_max hδS r) (rpow_max_pos hδS r)
    (continuousOn_rpow_max hδT s) (rpow_max_pos hδT s) ht
  rwa [hf_comp, hg_comp, hf_eq, hg_eq] at hmain

/-- For invertible normal operators `S, T : H →L[ℂ] H` and arbitrary real exponents `r, s : ℝ`,
the minimum over `t > 0` in the `CFC.rpow` norm bound is attained and bounds `‖S + T‖`. -/
theorem exists_isMinOn_rpow_norm_add_of_isUnit_of_isStarNormal {S T : H →L[ℂ] H}
    (hS : IsUnit S) (hT : IsUnit T) [IsStarNormal S] [IsStarNormal T] (r s : ℝ) :
    ∃ t₀ ∈ Set.Ioi (0 : ℝ),
      IsMinOn (fun t : ℝ ↦ √((‖S‖ - ‖T‖) ^ 2 +
        ‖t⁻¹ • ((S.modulus ^ r) ∘L (T.modulus ^ s)) +
          t • ((S.modulus ^ (1 - r)) ∘L (T.modulus ^ (1 - s)))‖ ^ 2)) (Set.Ioi 0) t₀ ∧
      ‖S + T‖ ≤ (1 / 2 : ℝ) * (‖S‖ + ‖T‖) +
        (1 / 2 : ℝ) * √((‖S‖ - ‖T‖) ^ 2 +
          ‖t₀⁻¹ • ((S.modulus ^ r) ∘L (T.modulus ^ s)) +
            t₀ • ((S.modulus ^ (1 - r)) ∘L (T.modulus ^ (1 - s)))‖ ^ 2) := by
  obtain ⟨δS, hδS, hspecS⟩ := exists_pos_le_spectrum_modulus hS
  obtain ⟨δT, hδT, hspecT⟩ := exists_pos_le_spectrum_modulus hT
  let f : ℝ → ℝ := fun x ↦ (max δS x) ^ r
  let g : ℝ → ℝ := fun x ↦ (max δT x) ^ s
  have hf_inv := cfc_inv_eq_ringInverse S.modulus_nonneg
    (continuousOn_rpow_max hδS r) (rpow_max_pos hδS r)
  have hg_inv := cfc_inv_eq_ringInverse T.modulus_nonneg
    (continuousOn_rpow_max hδT s) (rpow_max_pos hδT s)
  have hf_eq : cfc f S.modulus = S.modulus ^ r :=
    cfc_rpow_eq_rpow_max S.modulus_nonneg hspecS r
  have hg_eq : cfc g T.modulus = T.modulus ^ s :=
    cfc_rpow_eq_rpow_max T.modulus_nonneg hspecT s
  have hf_comp : S.modulus ∘L Ring.inverse (cfc f S.modulus) = S.modulus ^ (1 - r) := by
    rw [hf_inv.2.2]
    exact cfc_div_rpow_max_eq_rpow S.modulus_nonneg hδS hspecS r
  have hg_comp : T.modulus ∘L Ring.inverse (cfc g T.modulus) = T.modulus ^ (1 - s) := by
    rw [hg_inv.2.2]
    exact cfc_div_rpow_max_eq_rpow T.modulus_nonneg hδT hspecT s
  have hmain := exists_isMinOn_norm_add_of_isUnit_of_isStarNormal hS hT
    (continuousOn_rpow_max hδS r) (rpow_max_pos hδS r)
    (continuousOn_rpow_max hδT s) (rpow_max_pos hδT s)
  rwa [hf_comp, hg_comp, hf_eq, hg_eq] at hmain

/-- `max ‖S‖ ‖T‖` norm bound for normal operators `S, T : H →L[ℂ] H` and strictly positive
continuous functions `f, g` on `[0, ∞)`, strictly generalizing the invertible case by omitting
unused invertibility assumptions on `S` and `T`. -/
theorem norm_add_le_max_norm_ringInverse_of_isStarNormal (S T : H →L[ℂ] H)
    [IsStarNormal S] [IsStarNormal T] {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < f x)
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < g x) :
    ‖S + T‖ ≤ max ‖S‖ ‖T‖ +
      ‖cfc f S.modulus ∘L cfc g T.modulus‖ ^ (1 / 2 : ℝ) *
        ‖(S.modulus ∘L Ring.inverse (cfc f S.modulus)) ∘L
          (T.modulus ∘L Ring.inverse (cfc g T.modulus))‖ ^ (1 / 2 : ℝ) := by
  have hf_inv := cfc_inv_eq_ringInverse S.modulus_nonneg hf_cont hf_pos
  have hg_inv := cfc_inv_eq_ringInverse T.modulus_nonneg hg_cont hg_pos
  have hf₂_cont : ContinuousOn (fun x : ℝ ↦ x / f x) (Set.Ici 0) :=
    continuousOn_id.div hf_cont fun x hx ↦ (hf_pos x hx).ne'
  have hg₂_cont : ContinuousOn (fun x : ℝ ↦ x / g x) (Set.Ici 0) :=
    continuousOn_id.div hg_cont fun x hx ↦ (hg_pos x hx).ne'
  have hf_mul : ∀ x ≥ 0, f x * (x / f x) = x := fun x hx ↦
    mul_div_cancel₀ x (hf_pos x hx).ne'
  have hg_mul : ∀ x ≥ 0, g x * (x / g x) = x := fun x hx ↦
    mul_div_cancel₀ x (hg_pos x hx).ne'
  have hmain := (norm_add_le_norm_modulus_add S T).trans
    (norm_add_le_max_norm_sqrt_of_nonneg S.modulus_nonneg T.modulus_nonneg
      hf_cont hf₂_cont hg_cont hg₂_cont hf_mul hg_mul)
  rwa [S.norm_modulus, T.norm_modulus, ← hf_inv.2.2, ← hg_inv.2.2] at hmain

/-- Real-power `max ‖S‖ ‖T‖` norm bound for invertible normal operators `S, T : H →L[ℂ] H` and
arbitrary `r, s : ℝ`. -/
theorem norm_add_le_max_norm_rpow_of_isUnit_of_isStarNormal {S T : H →L[ℂ] H}
    (hS : IsUnit S) (hT : IsUnit T) [IsStarNormal S] [IsStarNormal T] (r s : ℝ) :
    ‖S + T‖ ≤ max ‖S‖ ‖T‖ +
      ‖(S.modulus ^ r) ∘L (T.modulus ^ (1 - s))‖ ^ (1 / 2 : ℝ) *
        ‖(S.modulus ^ (1 - r)) ∘L (T.modulus ^ s)‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨δS, hδS, hspecS⟩ := exists_pos_le_spectrum_modulus hS
  obtain ⟨δT, hδT, hspecT⟩ := exists_pos_le_spectrum_modulus hT
  let f : ℝ → ℝ := fun x ↦ (max δS x) ^ r
  let g : ℝ → ℝ := fun x ↦ (max δT x) ^ (1 - s)
  have hf_inv := cfc_inv_eq_ringInverse S.modulus_nonneg
    (continuousOn_rpow_max hδS r) (rpow_max_pos hδS r)
  have hg_inv := cfc_inv_eq_ringInverse T.modulus_nonneg
    (continuousOn_rpow_max hδT (1 - s)) (rpow_max_pos hδT (1 - s))
  have hf_eq : cfc f S.modulus = S.modulus ^ r :=
    cfc_rpow_eq_rpow_max S.modulus_nonneg hspecS r
  have hg_eq : cfc g T.modulus = T.modulus ^ (1 - s) :=
    cfc_rpow_eq_rpow_max T.modulus_nonneg hspecT (1 - s)
  have hf_comp : S.modulus ∘L Ring.inverse (cfc f S.modulus) = S.modulus ^ (1 - r) := by
    rw [hf_inv.2.2]
    exact cfc_div_rpow_max_eq_rpow S.modulus_nonneg hδS hspecS r
  have hg_comp : T.modulus ∘L Ring.inverse (cfc g T.modulus) = T.modulus ^ s := by
    rw [hg_inv.2.2]
    have h1 := cfc_div_rpow_max_eq_rpow T.modulus_nonneg hδT hspecT (1 - s)
    rwa [show 1 - (1 - s) = s by ring] at h1
  have hmain := norm_add_le_max_norm_ringInverse_of_isStarNormal S T
    (continuousOn_rpow_max hδS r) (rpow_max_pos hδS r)
    (continuousOn_rpow_max hδT (1 - s)) (rpow_max_pos hδT (1 - s))
  rwa [hf_comp, hg_comp, hf_eq, hg_eq] at hmain

/-- Real-power `max ‖S‖ ‖T‖` norm bound for normal operators `S, T : H →L[ℂ] H` (without
invertibility) and `r, s ∈ [0, 1]`. -/
theorem norm_add_le_max_norm_rpow_of_isStarNormal {S T : H →L[ℂ] H}
    [IsStarNormal S] [IsStarNormal T] {r s : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖S + T‖ ≤ max ‖S‖ ‖T‖ +
      ‖(S.modulus ^ r) ∘L (T.modulus ^ (1 - s))‖ ^ (1 / 2 : ℝ) *
        ‖(S.modulus ^ (1 - r)) ∘L (T.modulus ^ s)‖ ^ (1 / 2 : ℝ) := by
  have hr1 : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have hf_mul : ∀ x ≥ (0 : ℝ), x ^ r * x ^ (1 - r) = x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · by_cases hr0 : r = 0
      · subst hr0; simp
      · rw [Real.zero_rpow hr0, zero_mul]
    · rw [← Real.rpow_add hx_pos, add_sub_cancel, Real.rpow_one]
  have hg_mul : ∀ x ≥ (0 : ℝ), x ^ (1 - s) * x ^ s = x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · by_cases hs0 : s = 0
      · subst hs0; simp
      · rw [Real.zero_rpow hs0, mul_zero]
    · rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]
  have hmain := (norm_add_le_norm_modulus_add S T).trans
    (norm_add_le_max_norm_sqrt_of_nonneg S.modulus_nonneg T.modulus_nonneg
      (continuousOn_rpow_Ici hr.1)
      (continuousOn_rpow_Ici hr1)
      (continuousOn_rpow_Ici hs1)
      (continuousOn_rpow_Ici hs.1)
      hf_mul hg_mul)
  rwa [S.norm_modulus, T.norm_modulus,
    ← CFC.rpow_eq_cfc_real S.modulus_nonneg,
    ← CFC.rpow_eq_cfc_real S.modulus_nonneg,
    ← CFC.rpow_eq_cfc_real T.modulus_nonneg,
    ← CFC.rpow_eq_cfc_real T.modulus_nonneg] at hmain

/-- Arithmetic-geometric relaxation of `norm_add_le_max_norm_rpow_of_isStarNormal` for normal
operators `S, T : H →L[ℂ] H` and `r, s ∈ [0, 1]`. -/
theorem norm_add_le_max_norm_half_rpow_of_isStarNormal {S T : H →L[ℂ] H}
    [IsStarNormal S] [IsStarNormal T] {r s : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖S + T‖ ≤ max ‖S‖ ‖T‖ +
      (1 / 2 : ℝ) * (‖(S.modulus ^ r) ∘L (T.modulus ^ (1 - s))‖ +
        ‖(S.modulus ^ (1 - r)) ∘L (T.modulus ^ s)‖) := by
  have h1 := norm_add_le_max_norm_rpow_of_isStarNormal (S := S) (T := T) hr hs
  set a : ℝ := ‖(S.modulus ^ r) ∘L (T.modulus ^ (1 - s))‖
  set b : ℝ := ‖(S.modulus ^ (1 - r)) ∘L (T.modulus ^ s)‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have ham : a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (a + b) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    nlinarith [sq_nonneg (√a - √b), Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith

end InvertibleNormalAndRemarks

section GeneralOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- General parametric norm inequality for the sum of two arbitrary bounded operators
`S, T : H →L[ℂ] H` and continuous functions `f₁, f₂, g₁, g₂` on `[0, ∞)` satisfying
`f₁(x) f₂(x) = x` and `g₁(x) g₂(x) = x`. -/
theorem norm_add_le_of_pos (S T : H →L[ℂ] H) {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Set.Ici 0)) (hf₂ : ContinuousOn f₂ (Set.Ici 0))
    (hg₁ : ContinuousOn g₁ (Set.Ici 0)) (hg₂ : ContinuousOn g₂ (Set.Ici 0))
    (hf : ∀ x ≥ 0, f₁ x * f₂ x = x) (hg : ∀ x ≥ 0, g₁ x * g₂ x = x)
    {t : ℝ} (ht : 0 < t) :
    ‖S + T‖ ≤ (1 / 2 : ℝ) * (‖S‖ + ‖T‖) +
      (1 / 2 : ℝ) * √((‖S‖ - ‖T‖) ^ 2 +
        max
          (‖t⁻¹ • (cfc f₁ (S†).modulus ∘L cfc g₁ (T†).modulus) +
              t • (cfc f₂ (S†).modulus ∘L cfc g₂ (T†).modulus)‖ ^ 2)
          (‖t⁻¹ • (cfc f₁ S.modulus ∘L cfc g₁ T.modulus) +
              t • (cfc f₂ S.modulus ∘L cfc g₂ T.modulus)‖ ^ 2)) := by
  let St : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    ContinuousLinearMap.blockOp 0 S (S†) 0
  let Tt : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    ContinuousLinearMap.blockOp 0 T (T†) 0
  have hSt_sa : IsSelfAdjoint St := isSelfAdjoint_blockOp_offDiag_adjoint S
  have hTt_sa : IsSelfAdjoint Tt := isSelfAdjoint_blockOp_offDiag_adjoint T
  have hSt_norm : ‖St‖ = ‖S‖ := norm_blockOp_offDiag_adjoint S
  have hTt_norm : ‖Tt‖ = ‖T‖ := norm_blockOp_offDiag_adjoint T
  have hsum_norm : ‖St + Tt‖ = ‖S + T‖ := by
    have hadd : St + Tt = ContinuousLinearMap.blockOp 0 (S + T) ((S + T)†) 0 := by
      rw [show St = ContinuousLinearMap.blockOp 0 S (S†) 0 from rfl,
        show Tt = ContinuousLinearMap.blockOp 0 T (T†) 0 from rfl,
        ← ContinuousLinearMap.blockOp_add, add_zero, map_add]
    rw [hadd, norm_blockOp_offDiag_adjoint]
  have hSt_mod : St.modulus = ContinuousLinearMap.blockOp (S†).modulus 0 0 S.modulus :=
    modulus_blockOp_offDiag_adjoint S
  have hTt_mod : Tt.modulus = ContinuousLinearMap.blockOp (T†).modulus 0 0 T.modulus :=
    modulus_blockOp_offDiag_adjoint T
  have hspecS : spectrum ℝ (S†).modulus ∪ spectrum ℝ S.modulus ⊆ Set.Ici 0 := by
    rintro x (hx | hx)
    · exact spectrum_nonneg_of_nonneg (S†).modulus_nonneg hx
    · exact spectrum_nonneg_of_nonneg S.modulus_nonneg hx
  have hspecT : spectrum ℝ (T†).modulus ∪ spectrum ℝ T.modulus ⊆ Set.Ici 0 := by
    rintro x (hx | hx)
    · exact spectrum_nonneg_of_nonneg (T†).modulus_nonneg hx
    · exact spectrum_nonneg_of_nonneg T.modulus_nonneg hx
  have hcfcS₁ : cfc f₁ St.modulus =
      ContinuousLinearMap.blockOp (cfc f₁ (S†).modulus) 0 0 (cfc f₁ S.modulus) := by
    rw [hSt_mod]
    exact cfc_blockOp_diag (S†).isSelfAdjoint_modulus S.isSelfAdjoint_modulus (hf₁.mono hspecS)
  have hcfcS₂ : cfc f₂ St.modulus =
      ContinuousLinearMap.blockOp (cfc f₂ (S†).modulus) 0 0 (cfc f₂ S.modulus) := by
    rw [hSt_mod]
    exact cfc_blockOp_diag (S†).isSelfAdjoint_modulus S.isSelfAdjoint_modulus (hf₂.mono hspecS)
  have hcfcT₁ : cfc g₁ Tt.modulus =
      ContinuousLinearMap.blockOp (cfc g₁ (T†).modulus) 0 0 (cfc g₁ T.modulus) := by
    rw [hTt_mod]
    exact cfc_blockOp_diag (T†).isSelfAdjoint_modulus T.isSelfAdjoint_modulus (hg₁.mono hspecT)
  have hcfcT₂ : cfc g₂ Tt.modulus =
      ContinuousLinearMap.blockOp (cfc g₂ (T†).modulus) 0 0 (cfc g₂ T.modulus) := by
    rw [hTt_mod]
    exact cfc_blockOp_diag (T†).isSelfAdjoint_modulus T.isSelfAdjoint_modulus (hg₂.mono hspecT)
  have hblock_norm :
      ‖t⁻¹ • (cfc f₁ St.modulus ∘L cfc g₁ Tt.modulus) +
          t • (cfc f₂ St.modulus ∘L cfc g₂ Tt.modulus)‖ ^ 2 =
        max
          (‖t⁻¹ • (cfc f₁ (S†).modulus ∘L cfc g₁ (T†).modulus) +
              t • (cfc f₂ (S†).modulus ∘L cfc g₂ (T†).modulus)‖ ^ 2)
          (‖t⁻¹ • (cfc f₁ S.modulus ∘L cfc g₁ T.modulus) +
              t • (cfc f₂ S.modulus ∘L cfc g₂ T.modulus)‖ ^ 2) := by
    rw [hcfcS₁, hcfcS₂, hcfcT₁, hcfcT₂,
      ContinuousLinearMap.blockOp_comp_blockOp, ContinuousLinearMap.blockOp_comp_blockOp]
    simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero, zero_add]
    rw [← Complex.coe_smul, ← Complex.coe_smul, ← ContinuousLinearMap.blockOp_smul,
      ← ContinuousLinearMap.blockOp_smul, ← ContinuousLinearMap.blockOp_add]
    simp only [smul_zero, add_zero, Complex.coe_smul]
    rw [norm_blockOp_diag]
    rcases le_total
        ‖t⁻¹ • (cfc f₁ (S†).modulus ∘L cfc g₁ (T†).modulus) +
          t • (cfc f₂ (S†).modulus ∘L cfc g₂ (T†).modulus)‖
        ‖t⁻¹ • (cfc f₁ S.modulus ∘L cfc g₁ T.modulus) +
          t • (cfc f₂ S.modulus ∘L cfc g₂ T.modulus)‖ with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]
  have hnormal :=
    @norm_add_le_of_isStarNormal_of_pos (WithLp 2 (H × H)) _ _ _ St Tt
      hSt_sa.isStarNormal hTt_sa.isStarNormal f₁ f₂ g₁ g₂ hf₁ hf₂ hg₁ hg₂ hf hg t ht
  rwa [hsum_norm, hSt_norm, hTt_norm, hblock_norm] at hnormal

/-- Real-power `max ‖S‖ ‖T‖` norm inequality for arbitrary bounded operators `S, T : H →L[ℂ] H`
and `r, s ∈ [0, 1]`. -/
theorem norm_add_le_max_norm_rpow (S T : H →L[ℂ] H) {r s : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖S + T‖ ≤ max ‖S‖ ‖T‖ +
      max
        (‖((S†).modulus ^ r) ∘L ((T†).modulus ^ (1 - s))‖ ^ (1 / 2 : ℝ) *
          ‖((S†).modulus ^ (1 - r)) ∘L ((T†).modulus ^ s)‖ ^ (1 / 2 : ℝ))
        (‖(S.modulus ^ r) ∘L (T.modulus ^ (1 - s))‖ ^ (1 / 2 : ℝ) *
          ‖(S.modulus ^ (1 - r)) ∘L (T.modulus ^ s)‖ ^ (1 / 2 : ℝ)) := by
  let St : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    ContinuousLinearMap.blockOp 0 S (S†) 0
  let Tt : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    ContinuousLinearMap.blockOp 0 T (T†) 0
  have hSt_sa : IsSelfAdjoint St := isSelfAdjoint_blockOp_offDiag_adjoint S
  have hTt_sa : IsSelfAdjoint Tt := isSelfAdjoint_blockOp_offDiag_adjoint T
  have hsum_norm : ‖S + T‖ = ‖St + Tt‖ := by
    have hadd : St + Tt = ContinuousLinearMap.blockOp 0 (S + T) ((S + T)†) 0 := by
      rw [show St = ContinuousLinearMap.blockOp 0 S (S†) 0 from rfl,
        show Tt = ContinuousLinearMap.blockOp 0 T (T†) 0 from rfl,
        ← ContinuousLinearMap.blockOp_add, add_zero, map_add]
    rw [hadd, norm_blockOp_offDiag_adjoint]
  have hhorn : ‖St + Tt‖ ≤ ‖St.modulus + Tt.modulus‖ :=
    @norm_add_le_norm_modulus_add (WithLp 2 (H × H)) _ _ _ St Tt
      hSt_sa.isStarNormal hTt_sa.isStarNormal
  have hdiag : ‖St.modulus + Tt.modulus‖ =
      max ‖(S†).modulus + (T†).modulus‖ ‖S.modulus + T.modulus‖ := by
    rw [modulus_blockOp_offDiag_adjoint S, modulus_blockOp_offDiag_adjoint T,
      ← ContinuousLinearMap.blockOp_add, add_zero, norm_blockOp_diag]
  have : IsStarNormal (S†).modulus := (S†).isSelfAdjoint_modulus.isStarNormal
  have : IsStarNormal (T†).modulus := (T†).isSelfAdjoint_modulus.isStarNormal
  have : IsStarNormal S.modulus := S.isSelfAdjoint_modulus.isStarNormal
  have : IsStarNormal T.modulus := T.isSelfAdjoint_modulus.isStarNormal
  have h1 := norm_add_le_max_norm_rpow_of_isStarNormal
    (S := (S†).modulus) (T := (T†).modulus) hr hs
  rw [(S†).isPositive_modulus.modulus_eq, (T†).isPositive_modulus.modulus_eq,
    (S†).norm_modulus, (T†).norm_modulus,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h1
  have h2 := norm_add_le_max_norm_rpow_of_isStarNormal (S := S.modulus) (T := T.modulus) hr hs
  rw [S.isPositive_modulus.modulus_eq, T.isPositive_modulus.modulus_eq,
    S.norm_modulus, T.norm_modulus] at h2
  have hmax : max ‖(S†).modulus + (T†).modulus‖ ‖S.modulus + T.modulus‖ ≤
      max ‖S‖ ‖T‖ +
        max
          (‖((S†).modulus ^ r) ∘L ((T†).modulus ^ (1 - s))‖ ^ (1 / 2 : ℝ) *
            ‖((S†).modulus ^ (1 - r)) ∘L ((T†).modulus ^ s)‖ ^ (1 / 2 : ℝ))
          (‖(S.modulus ^ r) ∘L (T.modulus ^ (1 - s))‖ ^ (1 / 2 : ℝ) *
            ‖(S.modulus ^ (1 - r)) ∘L (T.modulus ^ s)‖ ^ (1 / 2 : ℝ)) := by
    refine max_le ?_ ?_
    · exact h1.trans (add_le_add le_rfl (le_max_left _ _))
    · exact h2.trans (add_le_add le_rfl (le_max_right _ _))
  exact hsum_norm ▸ hhorn.trans (hdiag ▸ hmax)

/-- Symmetric `r = s = 1 / 2` norm inequality for arbitrary bounded operators `S, T : H →L[ℂ] H`:
`‖S + T‖ ≤ max ‖S‖ ‖T‖ + max ‖|S†|^(1/2) ∘L |T†|^(1/2)‖ ‖|S|^(1/2) ∘L |T|^(1/2)‖`. -/
theorem norm_add_le_max_norm_sqrt (S T : H →L[ℂ] H) :
    ‖S + T‖ ≤ max ‖S‖ ‖T‖ +
      max
        ‖((S†).modulus ^ (1 / 2 : ℝ)) ∘L ((T†).modulus ^ (1 / 2 : ℝ))‖
        ‖(S.modulus ^ (1 / 2 : ℝ)) ∘L (T.modulus ^ (1 / 2 : ℝ))‖ := by
  have h := norm_add_le_max_norm_rpow S T (r := (1 / 2 : ℝ)) (s := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  norm_num only at h
  have hrpow_sq : ∀ x : ℝ, 0 ≤ x → x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := fun x hx ↦ by
    rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hx]
  rwa [hrpow_sq _ (norm_nonneg _), hrpow_sq _ (norm_nonneg _)] at h

end GeneralOperators

section Witnesses

/-- Non-vacuity and sharpness witnesses on `EuclideanSpace ℂ (Fin 2)` for the sum norm bounds:
1. Orthogonal rank-one projections `P₀, P₁` satisfy `P₀ ≠ 0`, `P₁ ≠ 0`, `‖P₀ + P₁‖ = 1`, and
   saturation of `norm_add_le_max_norm_sqrt` (`1 = max 1 1 + 0`).
2. `S = 1` and `T = (1 / 2) • 1` strictly satisfy the invertible normal bound of
   `exists_isMinOn_norm_add_of_isUnit_of_isStarNormal` with nontrivial norms `‖S‖ = 1`,
   `‖T‖ = 1 / 2`. -/
theorem exists_norm_add_strict_ineq_finTwo :
    (∃ P₀ P₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      P₀ ≠ 0 ∧ P₁ ≠ 0 ∧
      ‖P₀ + P₁‖ = max ‖P₀‖ ‖P₁‖ +
        max
          ‖((P₀†).modulus ^ (1 / 2 : ℝ)) ∘L ((P₁†).modulus ^ (1 / 2 : ℝ))‖
          ‖(P₀.modulus ^ (1 / 2 : ℝ)) ∘L (P₁.modulus ^ (1 / 2 : ℝ))‖) ∧
    (∃ S T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsUnit S ∧ IsUnit T ∧ IsStarNormal S ∧ IsStarNormal T ∧
      ‖S + T‖ = (1 / 2 : ℝ) * (‖S‖ + ‖T‖) +
        (1 / 2 : ℝ) * √((‖S‖ - ‖T‖) ^ 2 +
          ‖(1 : ℝ)⁻¹ • ((S.modulus ^ (1 / 2 : ℝ)) ∘L (T.modulus ^ (1 / 2 : ℝ))) +
            (1 : ℝ) • ((S.modulus ^ (1 - 1 / 2 : ℝ)) ∘L (T.modulus ^ (1 - 1 / 2 : ℝ)))‖ ^ 2)) := by
  constructor
  · let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    let P₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      InnerProductSpace.rankOne ℂ e₀ e₀
    let P₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      InnerProductSpace.rankOne ℂ e₁ e₁
    have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
    have he0 : ‖e₀‖ = 1 := horth.1 0
    have he1 : ‖e₁‖ = 1 := horth.1 1
    have he01 : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
    have hP₀_pos : 0 ≤ P₀ :=
      ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀)
    have hP₁_pos : 0 ≤ P₁ :=
      ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₁)
    have hP₀_sa : IsSelfAdjoint P₀ :=
      (InnerProductSpace.isPositive_rankOne_self e₀).isSelfAdjoint
    have hP₁_sa : IsSelfAdjoint P₁ :=
      (InnerProductSpace.isPositive_rankOne_self e₁).isSelfAdjoint
    have hP₀_mod : P₀.modulus = P₀ := (InnerProductSpace.isPositive_rankOne_self e₀).modulus_eq
    have hP₁_mod : P₁.modulus = P₁ := (InnerProductSpace.isPositive_rankOne_self e₁).modulus_eq
    have hP₀_sq : P₀ ∘L P₀ = P₀ := by
      ext x
      simp [P₀, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, he0]
    have hP₁_sq : P₁ ∘L P₁ = P₁ := by
      ext x
      simp [P₁, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, he1]
    have hP₀P₁ : P₀ ∘L P₁ = 0 := by
      ext x
      simp [P₀, P₁, InnerProductSpace.rankOne_apply, he01]
    have hP₀_rpow : P₀ ^ (1 / 2 : ℝ) = P₀ := by
      rw [← CFC.sqrt_eq_rpow]
      exact CFC.sqrt_unique (by rw [ContinuousLinearMap.mul_def, hP₀_sq]) hP₀_pos
    have hP₁_rpow : P₁ ^ (1 / 2 : ℝ) = P₁ := by
      rw [← CFC.sqrt_eq_rpow]
      exact CFC.sqrt_unique (by rw [ContinuousLinearMap.mul_def, hP₁_sq]) hP₁_pos
    have hP₀_norm : ‖P₀‖ = 1 := by
      rw [InnerProductSpace.norm_rankOne, he0, mul_one]
    have hP₁_norm : ‖P₁‖ = 1 := by
      rw [InnerProductSpace.norm_rankOne, he1, mul_one]
    have hP₀_ne : P₀ ≠ 0 := fun h ↦ by
      have := congrArg norm h; rw [hP₀_norm, norm_zero] at this; norm_num at this
    have hP₁_ne : P₁ ≠ 0 := fun h ↦ by
      have := congrArg norm h; rw [hP₁_norm, norm_zero] at this; norm_num at this
    have hsum_one : P₀ + P₁ = 1 := by
      ext x i
      fin_cases i
      · change (⟪e₀, x⟫_ℂ • e₀ + ⟪e₁, x⟫_ℂ • e₁).ofLp 0 = x.ofLp 0
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [e₀, e₁]
      · change (⟪e₀, x⟫_ℂ • e₀ + ⟪e₁, x⟫_ℂ • e₁).ofLp 1 = x.ofLp 1
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [e₀, e₁]
    refine ⟨P₀, P₁, hP₀_ne, hP₁_ne, ?_⟩
    rw [hsum_one, norm_one, hP₀_norm, hP₁_norm, hP₀_sa.adjoint_eq, hP₁_sa.adjoint_eq,
      hP₀_mod, hP₁_mod, hP₀_rpow, hP₁_rpow, hP₀P₁, norm_zero, max_self, max_self, add_zero]
  · set T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (1 / 2 : ℝ) • 1
    have hT_isPos : T.IsPositive := by
      rw [show T = ((1 / 2 : ℝ) : ℂ) • 1 from (Complex.coe_smul (1 / 2 : ℝ) 1).symm]
      exact ContinuousLinearMap.isPositive_one.smul_of_nonneg
        (Complex.le_def.mpr ⟨by simp, by simp⟩)
    have hT_pos : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT_isPos
    refine ⟨1, T, isUnit_one, ?_, inferInstance, hT_pos.isSelfAdjoint.isStarNormal, ?_⟩
    · refine isUnit_iff_exists.mpr ⟨(2 : ℝ) • 1, ?_, ?_⟩
      · rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.smul_comp, ← ContinuousLinearMap.mul_def, mul_one, smul_smul]
        norm_num
      · rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.smul_comp, ← ContinuousLinearMap.mul_def, mul_one, smul_smul]
        norm_num
    · have hT_mod : T.modulus = T := hT_isPos.modulus_eq
      have hT_norm : ‖T‖ = 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_one, mul_one]
      have hsum_norm : ‖(1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) + T‖ =
          3 / 2 := by
        have hsum : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) + T =
            (3 / 2 : ℝ) • 1 := by
          conv_lhs =>
            lhs
            rw [← one_smul ℝ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))]
          rw [show T = (1 / 2 : ℝ) • 1 from rfl, ← add_smul]
          norm_num
        rw [hsum, norm_smul, Real.norm_of_nonneg (by norm_num), norm_one, mul_one]
      have hT_rpow : T ^ (1 / 2 : ℝ) = Real.sqrt (1 / 2) •
          (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
        have hT_alg : T = algebraMap ℝ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
            (1 / 2) := by
          rw [Algebra.algebraMap_eq_smul_one]
        rw [hT_alg, CFC.rpow_eq_cfc_real (by rw [← hT_alg]; exact hT_pos),
          cfc_algebraMap (R := ℝ) (f := fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (1 / 2),
          ← Real.sqrt_eq_rpow, Algebra.algebraMap_eq_smul_one]
      have h1_rpow : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ^ (1 / 2 : ℝ) =
          1 := by
        rw [← CFC.sqrt_eq_rpow]
        exact CFC.sqrt_unique (by simp) zero_le_one
      have hadd_rpow :
          (1 : ℝ)⁻¹ • (Real.sqrt (1 / 2) •
              (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) +
            (1 : ℝ) • (Real.sqrt (1 / 2) •
              (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) =
          (2 * Real.sqrt (1 / 2)) • 1 := by
        rw [inv_one, one_smul, ← two_smul ℝ, smul_smul]
      rw [ContinuousLinearMap.modulus_one, hT_mod, show (1 - 1 / 2 : ℝ) = 1 / 2 by ring,
        h1_rpow, hT_rpow, ← ContinuousLinearMap.mul_def, one_mul, norm_one, hT_norm, hadd_rpow,
        norm_smul, Real.norm_of_nonneg (by positivity), norm_one, mul_one, hsum_norm, mul_pow,
        show (2 : ℝ) ^ 2 * Real.sqrt (1 / 2) ^ 2 = 2 by
          rw [Real.sq_sqrt (by norm_num)]; norm_num]
      have hsqrt_id : √((1 - 1 / 2 : ℝ) ^ 2 + 2) = 3 / 2 := by
        rw [show (1 - 1 / 2 : ℝ) ^ 2 + 2 = (3 / 2 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [hsqrt_id]
      norm_num

end Witnesses

end Papers.arxiv_2301_10029
