module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. M Rashid, Feras Bani-Ahmad, "An
   estimate for the numerical radius of the Hilbert space operators and a numerical radius
   inequality", arXiv:2307.11135 (v1), https://arxiv.org/abs/2307.11135. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.ConjExponents
public import Papers.arxiv_2307_11135.Defs

/-!
# Genuine-Carrier Errata Counterexamples for `arXiv:2307.11135v1`

This module formalizes thirteen genuine-carrier counterexamples on `EuclideanSpace ℂ (Fin 2)`
witnessing each mathematical discrepancy catalogued in `README.md#formalization-notes` for
M. H. M. Rashid and Feras Bani-Ahmad, *An estimate for the numerical radius of the Hilbert space
operators and a numerical radius inequality* (`arXiv:2307.11135v1`, `MOHD-1.tex`), under standard
Lean axioms. Every witness satisfies 100% of the standing and local hypotheses of the
corresponding printed statement and strictly refutes the printed inequality.

## Main declarations

* `Papers.«arxiv-2307.11135».counterexample_lemma_in_prod`: refutes the printed inner-product
  bound `\label{in-prod}` (`MOHD-1.tex:228-233`), which omits a `‖η‖ ^ 2` factor on `‖⟪ξ, ζ⟫‖`.
* `Papers.«arxiv-2307.11135».counterexample_thmA1_transposed_order`: refutes `\label{thmA1}`
  (`MOHD-1.tex:235-242`), where `C ∘L D† ∘L A† ∘L B` appears in place of `D ∘L C† ∘L A† ∘L B`.
* `Papers.«arxiv-2307.11135».counterexample_thm_Prof1_nonzero_at_zero`: refutes `\label{Prof1}`
  (`MOHD-1.tex:378-388`) when `ψ 0 ≠ 0`.
* `Papers.«arxiv-2307.11135».counterexample_cor_Prof1_nonzero_at_zero`: refutes `\label{S1}`
  (`MOHD-1.tex:417-427`) when `ψ 0 ≠ 0`.
* `Papers.«arxiv-2307.11135».counterexample_thm_Boshra22_outer_sandwich`: refutes the printed
  outer-sandwich hypothesis of `\label{Boshra22}` (`MOHD-1.tex:457-465`) even for `ψ = id`.
* `Papers.«arxiv-2307.11135».counterexample_thm_Boshra22_nonzero_at_zero`: refutes the
  separated form of `\label{Boshra22}` (`MOHD-1.tex:457-465`) when `ψ 0 ≠ 0`.
* `Papers.«arxiv-2307.11135».counterexample_cor_Boshra33_swapped_arithMean`: refutes
  `\label{Boshra33}` (`MOHD-1.tex:453-456, 468-474`) under the paper's `ν • T + (1 - ν) • S`
  convention.
* `Papers.«arxiv-2307.11135».counterexample_cor_Boshra33_swapped_ratios`: refutes both the
  lower-bound `M / m` ratio and the upper-bound `M' / m'` ratio in `\label{Boshra33}`
  (`MOHD-1.tex:472-473`) at the symmetric weight `ν = 1 / 2`.
* `Papers.«arxiv-2307.11135».counterexample_cor_maka3_unbound_S`: refutes `\label{maka3}`
  (`MOHD-1.tex:578-585`) via the unbound operator parameter `S`.
* `Papers.«arxiv-2307.11135».counterexample_thm_supqad_opNorm`: refutes `\label{supqad}`
  (`MOHD-1.tex:607-612`), where the unit-vector argument was dropped inside the infimum norm.
* `Papers.«arxiv-2307.11135».counterexample_cor_supqad_rpow_opNorm`: refutes both printed
  power-law formulas in the corollary to `\label{supqad}` (`MOHD-1.tex:635-640`).
* `Papers.«arxiv-2307.11135».counterexample_thm_3_8_half_prefactor`: refutes the `1 / (2 * m)`
  prefactor of `MOHD-1.tex:736-744`.
* `Papers.«arxiv-2307.11135».counterexample_thm_N1_missing_n_and_sq`: refutes both the missing
  `n` prefactor and the missing modulus square in `\label{N1}` (`MOHD-1.tex:766-776`).
-/

public section

namespace Papers.arxiv_2307_11135

open scoped InnerProductSpace InnerProduct

/-! ### Private Scalar-Operator and `EuclideanSpace ℂ (Fin 2)` Helpers -/

section Helpers

private abbrev H₂ : Type := EuclideanSpace ℂ (Fin 2)

private lemma e0_norm : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℂ))‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0

private lemma e1_norm : ‖(EuclideanSpace.single (1 : Fin 2) (1 : ℂ))‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 1

private lemma e0_inner_e0 :
    ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
      EuclideanSpace.single (0 : Fin 2) (1 : ℂ)⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, e0_norm]; norm_num

private lemma e1_inner_e1 :
    ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℂ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℂ)⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, e1_norm]; norm_num

private lemma e0_inner_e1 :
    ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℂ)⟫_ℂ = 0 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide)

private lemma e1_inner_e0 :
    ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℂ),
      EuclideanSpace.single (0 : Fin 2) (1 : ℂ)⟫_ℂ = 0 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide)

private lemma nontrivial_H₂ : Nontrivial H₂ :=
  ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by
    have hn := congrArg norm h
    rw [e0_norm, norm_zero] at hn
    norm_num at hn⟩⟩

private lemma one_comp_op (T : H₂ →L[ℂ] H₂) : (1 : H₂ →L[ℂ] H₂) ∘L T = T := by
  rw [← ContinuousLinearMap.mul_def, one_mul]

private lemma op_comp_one (T : H₂ →L[ℂ] H₂) : T ∘L (1 : H₂ →L[ℂ] H₂) = T := by
  rw [← ContinuousLinearMap.mul_def, mul_one]

private lemma norm_one_H₂ : ‖(1 : H₂ →L[ℂ] H₂)‖ = 1 := by
  have := nontrivial_H₂
  exact norm_one

private lemma real_smul_one_eq_algebraMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (c : ℝ) :
    c • (1 : H →L[ℂ] H) = algebraMap ℝ (H →L[ℂ] H) c :=
  (Algebra.algebraMap_eq_smul_one c).symm

private lemma complex_smul_one_eq_real {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (c : ℝ) :
    (c : ℂ) • (1 : H →L[ℂ] H) = c • (1 : H →L[ℂ] H) := by
  rw [← algebraMap_smul ℂ c (1 : H →L[ℂ] H)]
  rfl

private lemma norm_real_smul_one (c : ℝ) :
    ‖c • (1 : H₂ →L[ℂ] H₂)‖ = |c| := by
  have := nontrivial_H₂
  rw [real_smul_one_eq_algebraMap, norm_algebraMap', Real.norm_eq_abs]

private lemma numericalRadius_complex_smul_one (c : ℂ) :
    (c • (1 : H₂ →L[ℂ] H₂)).numericalRadius = ‖c‖ := by
  have := nontrivial_H₂
  rw [ContinuousLinearMap.numericalRadius_smul, ContinuousLinearMap.numericalRadius_one, mul_one]

private lemma adjoint_complex_smul_one (c : ℝ) :
    ((c : ℂ) • (1 : H₂ →L[ℂ] H₂))† = (c : ℂ) • (1 : H₂ →L[ℂ] H₂) := by
  rw [complex_smul_one_eq_real, ← ContinuousLinearMap.star_eq_adjoint, star_smul, star_trivial,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_one]

private lemma modulus_real_smul_one {c : ℝ} (hc : 0 ≤ c) :
    (c • (1 : H₂ →L[ℂ] H₂)).modulus = c • (1 : H₂ →L[ℂ] H₂) := by
  have hnn : 0 ≤ c • (1 : H₂ →L[ℂ] H₂) := smul_nonneg hc zero_le_one
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hnn).modulus_eq

private lemma modulus_complex_smul_one {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • (1 : H₂ →L[ℂ] H₂)).modulus = c • (1 : H₂ →L[ℂ] H₂) := by
  rw [complex_smul_one_eq_real, modulus_real_smul_one hc]

private lemma cfc_real_smul_one (ψ : ℝ → ℝ) (c : ℝ) :
    cfc ψ (c • (1 : H₂ →L[ℂ] H₂)) = ψ c • (1 : H₂ →L[ℂ] H₂) := by
  rw [real_smul_one_eq_algebraMap, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]

private lemma real_smul_one_rpow {c : ℝ} (hc : 0 ≤ c) (y : ℝ) :
    (c • (1 : H₂ →L[ℂ] H₂)) ^ y = (c ^ y) • (1 : H₂ →L[ℂ] H₂) := by
  rw [CFC.rpow_eq_cfc_real (smul_nonneg hc zero_le_one), cfc_real_smul_one]

private lemma isStrictlyPositive_real_smul_one {c : ℝ} (hc : 0 < c) :
    IsStrictlyPositive (c • (1 : H₂ →L[ℂ] H₂)) := by
  rw [real_smul_one_eq_algebraMap]
  exact isStrictlyPositive_algebraMap hc

private lemma real_smul_one_le_real_smul_one {a b : ℝ} (hab : a ≤ b) :
    a • (1 : H₂ →L[ℂ] H₂) ≤ b • (1 : H₂ →L[ℂ] H₂) :=
  smul_le_smul_of_nonneg_right hab zero_le_one

private lemma le_of_real_smul_one_le {a b : ℝ}
    (hle : a • (1 : H₂ →L[ℂ] H₂) ≤ b • (1 : H₂ →L[ℂ] H₂)) : a ≤ b := by
  have hsub : 0 ≤ (b - a) • (1 : H₂ →L[ℂ] H₂) := by
    rw [sub_smul, sub_nonneg]
    exact hle
  have hinner := (ContinuousLinearMap.le_def.mp hsub).re_inner_nonneg_right
    (EuclideanSpace.single 0 1)
  have he : RCLike.re ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
      ((b - a) • (1 : H₂ →L[ℂ] H₂)) (EuclideanSpace.single 0 1)⟫_ℂ = b - a :=
    re_inner_real_smul_one (b - a) e0_norm
  rw [sub_zero, he] at hinner
  linarith

private lemma affine_convexOn (c : ℝ) :
    ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t + c) := by
  refine ⟨convex_Ici 0, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hcomb : a * (x + c) + b * (y + c) = a * x + b * y + (a + b) * c := by ring
  rw [hcomb, hab, one_mul]

private lemma affine_strictMonoOn (c : ℝ) :
    StrictMonoOn (fun t : ℝ ↦ t + c) (Set.Ici 0) :=
  fun _ _ _ _ hxy ↦ by dsimp only; linarith

private lemma sInf_image_const_sphere (c : ℝ) :
    sInf ((fun _ : H₂ ↦ c) '' Metric.sphere (0 : H₂) 1) = c := by
  have hne : (Metric.sphere (0 : H₂) 1).Nonempty :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  rw [hne.image_const, csInf_singleton]

private noncomputable def projE0 : H₂ →L[ℂ] H₂ :=
  InnerProductSpace.rankOne ℂ
    (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
    (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))

private lemma projE0_def :
    projE0 = InnerProductSpace.rankOne ℂ
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) := rfl

private lemma projE0_nonneg : 0 ≤ projE0 :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (InnerProductSpace.isPositive_rankOne_self _)

private lemma norm_projE0 : ‖projE0‖ = 1 := by
  rw [projE0_def, InnerProductSpace.norm_rankOne, e0_norm, mul_one]

private lemma projE0_le_one : projE0 ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg projE0 projE0_nonneg).mp norm_projE0.le

private lemma projE0_sq : projE0 ^ 2 = projE0 := by
  rw [sq, ContinuousLinearMap.mul_def]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change projE0 (projE0 v) = projE0 v
  simp only [projE0_def, InnerProductSpace.rankOne_apply, inner_smul_right, e0_inner_e0, mul_one]

private lemma numericalRadius_projE0 : projE0.numericalRadius = 1 := by
  rw [projE0_def, ContinuousLinearMap.numericalRadius_rankOne, e0_norm, e0_inner_e0]
  norm_num

private lemma projE0_modulus : projE0.modulus = projE0 :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp projE0_nonneg).modulus_eq

private lemma cfc_sq_projE0 : cfc (fun t : ℝ ↦ t ^ 2) projE0 = projE0 := by
  have hsa : IsSelfAdjoint projE0 :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp projE0_nonneg).isSelfAdjoint
  rw [cfc_pow_id projE0 2 hsa, projE0_sq]

private lemma cfc_abs_projE0_sub_one :
    CFC.abs (projE0 - (1 : H₂ →L[ℂ] H₂)) = 1 - projE0 := by
  have hle : projE0 - (1 : H₂ →L[ℂ] H₂) ≤ 0 := sub_nonpos.mpr projE0_le_one
  rw [CFC.abs_of_nonpos _ hle, neg_sub]

private lemma norm_one_sub_projE0 : ‖(1 : H₂ →L[ℂ] H₂) - projE0‖ = 1 := by
  have hnn : 0 ≤ (1 : H₂ →L[ℂ] H₂) - projE0 := sub_nonneg.mpr projE0_le_one
  have hle : (1 : H₂ →L[ℂ] H₂) - projE0 ≤ 1 := sub_le_self 1 projE0_nonneg
  have hupper : ‖(1 : H₂ →L[ℂ] H₂) - projE0‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ hnn).mpr hle
  have happly : ((1 : H₂ →L[ℂ] H₂) - projE0) (EuclideanSpace.single 1 1) =
      EuclideanSpace.single 1 1 := by
    simp only [sub_apply, one_apply_eq_self, projE0_def, InnerProductSpace.rankOne_apply,
      e0_inner_e1, zero_smul, sub_zero]
  have hlower : 1 ≤ ‖(1 : H₂ →L[ℂ] H₂) - projE0‖ := by
    have hb := ((1 : H₂ →L[ℂ] H₂) - projE0).le_opNorm (EuclideanSpace.single 1 1)
    rw [happly, e1_norm, mul_one] at hb
    exact hb
  exact le_antisymm hupper hlower

private lemma jordanShift_comp_adjoint :
    ContinuousLinearMap.jordanShiftFinTwo ∘L
      ContinuousLinearMap.jordanShiftFinTwo† = projE0 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.jordanShiftFinTwo_def, projE0_def]
  have hadj : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℂ),
      ((InnerProductSpace.rankOne ℂ
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)))†) v⟫_ℂ =
      ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ), v⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_right, InnerProductSpace.rankOne_apply,
      inner_smul_left, e1_inner_e1, map_one, one_mul]
  simp only [InnerProductSpace.rankOne_apply, hadj]

private lemma adjoint_jordanShift_comp_self :
    ContinuousLinearMap.jordanShiftFinTwo† ∘L
      ContinuousLinearMap.jordanShiftFinTwo† = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, zero_apply]
  refine ext_inner_left ℂ fun w ↦ ?_
  rw [inner_zero_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply,
    inner_smul_left, ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.rankOne_apply, inner_smul_left, e1_inner_e0, map_zero, zero_mul, mul_zero]

private lemma adjoint_jordanShift_modulus_sq :
    (ContinuousLinearMap.jordanShiftFinTwo†).modulus ^ 2 = projE0 := by
  rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus,
    ContinuousLinearMap.adjoint_adjoint, jordanShift_comp_adjoint]

end Helpers

/-! ### Thirteen Genuine-Carrier Counterexamples -/

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` refuting the printed inner-product inequality
where `‖η‖ ^ 2` was omitted before `‖⟪ξ, ζ⟫_ℂ‖`. -/
theorem counterexample_lemma_in_prod :
    ∃ ξ ζ η : EuclideanSpace ℂ (Fin 2),
      ((⟪η, ξ⟫_ℂ).im = 0 ∧ (⟪η, ζ⟫_ℂ).im = 0) ∧
        ‖η‖ ^ 2 * max (‖ξ‖ ^ 2) (‖ζ‖ ^ 2) + ‖⟪ξ, ζ⟫_ℂ‖ <
          (RCLike.re ⟪η, ξ⟫_ℂ) ^ 2 + (RCLike.re ⟪η, ζ⟫_ℂ) ^ 2 := by
  refine ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 0 1,
    (2 : ℂ) • EuclideanSpace.single 0 1, ?_, ?_⟩
  · simp [inner_smul_left]
  · simp only [inner_smul_left, e0_inner_e0, norm_smul, Complex.norm_ofNat, e0_norm, mul_one,
      max_self, norm_one, RCLike.re_to_complex]
    norm_num

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` refuting the printed operator norm-square bound
when `C ∘L D† ∘L A† ∘L B` appears in place of `D ∘L C† ∘L A† ∘L B`. -/
theorem counterexample_thmA1_transposed_order :
    ∃ A B C D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      (1 / 2 : ℝ) *
          (‖(A† ∘L B).modulus ^ 2 + (C ∘L D†).modulus ^ 2‖ +
            ‖(A† ∘L B).modulus ^ 2 - (C ∘L D†).modulus ^ 2‖) +
        (C ∘L D† ∘L A† ∘L B).numericalRadius +
        2 * ‖B† ∘L A‖ * ‖D ∘L C†‖ <
      ‖B† ∘L A + D ∘L C†‖ ^ 2 := by
  let J := ContinuousLinearMap.jordanShiftFinTwo
  refine ⟨J, 1, J†, 1, ?_⟩
  have hABmod : (J† ∘L (1 : H₂ →L[ℂ] H₂)).modulus ^ 2 = projE0 := by
    rw [op_comp_one, adjoint_jordanShift_modulus_sq]
  have hCDmod : (J† ∘L (1 : H₂ →L[ℂ] H₂)†).modulus ^ 2 = projE0 := by
    rw [ContinuousLinearMap.adjoint_one, op_comp_one, adjoint_jordanShift_modulus_sq]
  have hprod : J† ∘L (1 : H₂ →L[ℂ] H₂)† ∘L J† ∘L (1 : H₂ →L[ℂ] H₂) = 0 := by
    rw [ContinuousLinearMap.adjoint_one, one_comp_op, op_comp_one,
      adjoint_jordanShift_comp_self]
  have hadd_norm : ‖(1 : H₂ →L[ℂ] H₂)† ∘L J + (1 : H₂ →L[ℂ] H₂) ∘L (J†)†‖ = 2 := by
    rw [ContinuousLinearMap.adjoint_one, one_comp_op, one_comp_op,
      ContinuousLinearMap.adjoint_adjoint, ← two_smul ℝ J, norm_smul,
      Real.norm_of_nonneg zero_le_two, ContinuousLinearMap.norm_jordanShiftFinTwo, mul_one]
  have hBA : ‖(1 : H₂ →L[ℂ] H₂)† ∘L J‖ = 1 := by
    rw [ContinuousLinearMap.adjoint_one, one_comp_op,
      ContinuousLinearMap.norm_jordanShiftFinTwo]
  have hDC : ‖(1 : H₂ →L[ℂ] H₂) ∘L (J†)†‖ = 1 := by
    rw [one_comp_op, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.norm_jordanShiftFinTwo]
  have hsum_proj : ‖projE0 + projE0‖ = 2 := by
    rw [← two_smul ℝ projE0, norm_smul, Real.norm_of_nonneg zero_le_two, norm_projE0, mul_one]
  rw [hABmod, hCDmod, sub_self, norm_zero, add_zero, hsum_proj, hprod,
    ContinuousLinearMap.numericalRadius_zero, hBA, hDC, hadd_norm]
  norm_num

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` refuting the printed separated-spectrum
numerical-radius bound when `ψ 0 ≠ 0`. -/
theorem counterexample_thm_Prof1_nonzero_at_zero :
    ∃ (A B C D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (δ Δ : ℝ) (ψ : ℝ → ℝ),
      0 < δ ∧ δ < Δ ∧
        ConvexOn ℝ (Set.Ici 0) ψ ∧ StrictMonoOn ψ (Set.Ici 0) ∧
        (∀ t ∈ Set.Ici 0, 0 ≤ ψ t) ∧
        IsStrictlyPositive ((B ∘L A).modulus ^ 2) ∧
        (B ∘L A).modulus ^ 2 ≤
          δ • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
        Δ • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤
          ((D ∘L C)†).modulus ^ 2 ∧
        √(δ * Δ) / (δ + Δ) *
            ‖cfc ψ ((B ∘L A).modulus ^ 2) + cfc ψ (((D ∘L C)†).modulus ^ 2)‖ <
          ψ (D ∘L C ∘L B ∘L A).numericalRadius := by
  let ψ : ℝ → ℝ := fun t ↦ t + 100
  have hBA : ((1 : H₂ →L[ℂ] H₂) ∘L (1 : H₂ →L[ℂ] H₂)).modulus ^ 2 =
      (1 : ℝ) • (1 : H₂ →L[ℂ] H₂) := by
    rw [op_comp_one, ContinuousLinearMap.modulus_one, one_pow, one_smul]
  have hDC : ((((2 : ℂ) • (1 : H₂ →L[ℂ] H₂)) ∘L (1 : H₂ →L[ℂ] H₂))†).modulus ^ 2 =
      (4 : ℝ) • (1 : H₂ →L[ℂ] H₂) := by
    rw [op_comp_one, show (2 : ℂ) • (1 : H₂ →L[ℂ] H₂) = ((2 : ℝ) : ℂ) • (1 : H₂ →L[ℂ] H₂) by
        norm_num,
      adjoint_complex_smul_one, modulus_complex_smul_one zero_le_two, sq, smul_mul_smul, mul_one]
    norm_num
  refine ⟨1, 1, 1, (2 : ℂ) • 1, 1, 4, ψ, by norm_num, by norm_num,
    affine_convexOn 100, affine_strictMonoOn 100, fun t ht ↦ by dsimp [ψ]; linarith [ht.out],
    ?_, ?_, ?_, ?_⟩
  · rw [hBA, one_smul]
    exact isStrictlyPositive_one
  · rw [hBA]
  · rw [hDC]
  · have hcomp : ((2 : ℂ) • (1 : H₂ →L[ℂ] H₂)) ∘L (1 : H₂ →L[ℂ] H₂) ∘L (1 : H₂ →L[ℂ] H₂) ∘L 1 =
        (2 : ℂ) • (1 : H₂ →L[ℂ] H₂) := by
      rw [op_comp_one, op_comp_one, op_comp_one]
    have hsqrt4 : √((1 : ℝ) * 4) = 2 := by
      rw [one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [hBA, hDC, cfc_real_smul_one, cfc_real_smul_one, ← add_smul, norm_real_smul_one, hcomp,
      numericalRadius_complex_smul_one]
    dsimp [ψ]
    rw [hsqrt4]
    norm_num

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` refuting the printed power-separated
numerical-radius corollary when `ψ 0 ≠ 0`. -/
theorem counterexample_cor_Prof1_nonzero_at_zero :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (α β δ Δ : ℝ) (ψ : ℝ → ℝ),
      IsUnit T ∧ 0 ≤ α ∧ 0 ≤ β ∧ 1 ≤ α + β ∧ 0 < δ ∧ δ < Δ ∧
        ConvexOn ℝ (Set.Ici 0) ψ ∧ StrictMonoOn ψ (Set.Ici 0) ∧
        (∀ t ∈ Set.Ici 0, 0 ≤ ψ t) ∧
        IsStrictlyPositive (T.modulus ^ (2 * β)) ∧
        T.modulus ^ (2 * β) ≤
          δ • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
        Δ • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤
          (T†).modulus ^ (2 * α) ∧
        √(δ * Δ) / (δ + Δ) *
            ‖cfc ψ (T.modulus ^ (2 * β)) + cfc ψ ((T†).modulus ^ (2 * α))‖ <
          ψ (T ∘L (T.modulus ^ (β - 1)) ∘L T ∘L (T.modulus ^ (α - 1))).numericalRadius := by
  let T : H₂ →L[ℂ] H₂ := (2 : ℂ) • 1
  let ψ : ℝ → ℝ := fun t ↦ t + 100
  have hT_eq : T = ((2 : ℝ) : ℂ) • (1 : H₂ →L[ℂ] H₂) := by
    dsimp only [T]
    norm_num
  have hTunit : IsUnit T := isUnit_iff_exists.mpr ⟨(1 / 2 : ℂ) • 1, by
    rw [smul_mul_smul, one_mul]
    norm_num, by
    rw [smul_mul_smul, one_mul]
    norm_num⟩
  have hTmod : T.modulus = (2 : ℝ) • (1 : H₂ →L[ℂ] H₂) := by
    rw [hT_eq, modulus_complex_smul_one zero_le_two]
  have hTadj_mod : (T†).modulus = (2 : ℝ) • (1 : H₂ →L[ℂ] H₂) := by
    rw [hT_eq, adjoint_complex_smul_one, modulus_complex_smul_one zero_le_two]
  have hpow_beta : T.modulus ^ (2 * (1 : ℝ)) = (4 : ℝ) • (1 : H₂ →L[ℂ] H₂) := by
    rw [hTmod, real_smul_one_rpow zero_le_two]; norm_num
  have hpow_alpha : (T†).modulus ^ (2 * (2 : ℝ)) = (16 : ℝ) • (1 : H₂ →L[ℂ] H₂) := by
    rw [hTadj_mod, real_smul_one_rpow zero_le_two]; norm_num
  refine ⟨T, 2, 1, 4, 16, ψ, hTunit, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, affine_convexOn 100, affine_strictMonoOn 100,
    fun t ht ↦ by dsimp [ψ]; linarith [ht.out], ?_, ?_, ?_, ?_⟩
  · rw [hpow_beta]
    exact isStrictlyPositive_real_smul_one (by norm_num)
  · rw [hpow_beta]
  · rw [hpow_alpha]
  · have hbm1 : T.modulus ^ ((1 : ℝ) - 1) = (1 : H₂ →L[ℂ] H₂) := by
      rw [sub_self, hTmod, real_smul_one_rpow zero_le_two, Real.rpow_zero, one_smul]
    have ham1 : T.modulus ^ ((2 : ℝ) - 1) = (2 : ℝ) • (1 : H₂ →L[ℂ] H₂) := by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, hTmod, real_smul_one_rpow zero_le_two, Real.rpow_one]
    have hcomp : T ∘L (T.modulus ^ ((1 : ℝ) - 1)) ∘L T ∘L (T.modulus ^ ((2 : ℝ) - 1)) =
        (8 : ℂ) • (1 : H₂ →L[ℂ] H₂) := by
      rw [hbm1, ham1, ← complex_smul_one_eq_real]
      dsimp only [T]
      ext x
      simp [ContinuousLinearMap.comp_apply, smul_smul]
      norm_num
    have hsqrt64 : √((4 : ℝ) * 16) = 8 := by
      rw [show (4 : ℝ) * 16 = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hpow_beta, hpow_alpha, cfc_real_smul_one, cfc_real_smul_one, ← add_smul,
      norm_real_smul_one, hcomp, numericalRadius_complex_smul_one]
    dsimp [ψ]
    rw [hsqrt64]
    norm_num

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` refuting the printed outer-sandwich form of
the Furuichi midpoint refinement even when `ψ = id` (`ψ 0 = 0`). -/
theorem counterexample_thm_Boshra22_outer_sandwich :
    ∃ (A B C D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (m' M' : ℝ) (ψ : ℝ → ℝ),
      0 < m' ∧ m' < M' ∧ ψ 0 = 0 ∧
        ConvexOn ℝ (Set.Ici 0) ψ ∧ StrictMonoOn ψ (Set.Ici 0) ∧
        (∀ t ∈ Set.Ici 0, 0 ≤ ψ t) ∧
        IsStrictlyPositive ((B ∘L A).modulus ^ 2) ∧
        m' • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤
          (B ∘L A).modulus ^ 2 ∧
        (B ∘L A).modulus ^ 2 ≤ ((D ∘L C)†).modulus ^ 2 ∧
        ((D ∘L C)†).modulus ^ 2 ≤
          M' • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
        (1 / (2 * furuichiGamma m' M')) *
            ‖cfc ψ ((B ∘L A).modulus ^ 2) + cfc ψ (((D ∘L C)†).modulus ^ 2)‖ <
          ψ (D ∘L C ∘L B ∘L A).numericalRadius := by
  have h1 : ((1 : H₂ →L[ℂ] H₂) ∘L (1 : H₂ →L[ℂ] H₂)).modulus ^ 2 =
      (1 : ℝ) • (1 : H₂ →L[ℂ] H₂) := by
    rw [op_comp_one, ContinuousLinearMap.modulus_one, one_pow, one_smul]
  have h2 : (((1 : H₂ →L[ℂ] H₂) ∘L (1 : H₂ →L[ℂ] H₂))†).modulus ^ 2 =
      (1 : ℝ) • (1 : H₂ →L[ℂ] H₂) := by
    rw [op_comp_one, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.modulus_one,
      one_pow, one_smul]
  refine ⟨1, 1, 1, 1, 1, 2, id, by norm_num, by norm_num, rfl,
    convexOn_id (convex_Ici 0), strictMonoOn_id, fun _ ht ↦ ht, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, one_smul]
    exact isStrictlyPositive_one
  · rw [h1]
  · rw [h1, h2]
  · rw [h2]
    exact real_smul_one_le_real_smul_one (by norm_num : (1 : ℝ) ≤ 2)
  · have hfg : furuichiGamma 1 2 = 32 / 31 := by
      rw [furuichiGamma_apply]
      norm_num
    have hcomp :
        (1 : H₂ →L[ℂ] H₂) ∘L (1 : H₂ →L[ℂ] H₂) ∘L (1 : H₂ →L[ℂ] H₂) ∘L (1 : H₂ →L[ℂ] H₂) =
          1 := by
      rw [op_comp_one, op_comp_one, op_comp_one]
    have hnorm : ‖cfc (id : ℝ → ℝ) ((1 : ℝ) • (1 : H₂ →L[ℂ] H₂)) +
        cfc (id : ℝ → ℝ) ((1 : ℝ) • (1 : H₂ →L[ℂ] H₂))‖ = 2 := by
      rw [cfc_real_smul_one, ← add_smul, norm_real_smul_one]
      norm_num
    have := nontrivial_H₂
    rw [h1, h2, hnorm, hcomp, ContinuousLinearMap.numericalRadius_one, id_eq, hfg]
    norm_num

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` refuting the separated-spectrum Furuichi
midpoint refinement when `ψ 0 ≠ 0`. -/
theorem counterexample_thm_Boshra22_nonzero_at_zero :
    ∃ (A B C D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (m' M' : ℝ) (ψ : ℝ → ℝ),
      0 < m' ∧ m' < M' ∧
        ConvexOn ℝ (Set.Ici 0) ψ ∧ StrictMonoOn ψ (Set.Ici 0) ∧
        (∀ t ∈ Set.Ici 0, 0 ≤ ψ t) ∧
        IsStrictlyPositive ((B ∘L A).modulus ^ 2) ∧
        (B ∘L A).modulus ^ 2 ≤
          m' • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
        M' • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤
          ((D ∘L C)†).modulus ^ 2 ∧
        (1 / (2 * furuichiGamma m' M')) *
            ‖cfc ψ ((B ∘L A).modulus ^ 2) + cfc ψ (((D ∘L C)†).modulus ^ 2)‖ <
          ψ (D ∘L C ∘L B ∘L A).numericalRadius := by
  let ψ : ℝ → ℝ := fun t ↦ t + 100
  have hBA : ((1 : H₂ →L[ℂ] H₂) ∘L (1 : H₂ →L[ℂ] H₂)).modulus ^ 2 =
      (1 : ℝ) • (1 : H₂ →L[ℂ] H₂) := by
    rw [op_comp_one, ContinuousLinearMap.modulus_one, one_pow, one_smul]
  have hDC : ((((2 : ℂ) • (1 : H₂ →L[ℂ] H₂)) ∘L (1 : H₂ →L[ℂ] H₂))†).modulus ^ 2 =
      (4 : ℝ) • (1 : H₂ →L[ℂ] H₂) := by
    rw [op_comp_one, show (2 : ℂ) • (1 : H₂ →L[ℂ] H₂) = ((2 : ℝ) : ℂ) • (1 : H₂ →L[ℂ] H₂) by
        norm_num,
      adjoint_complex_smul_one, modulus_complex_smul_one zero_le_two, sq, smul_mul_smul, mul_one]
    norm_num
  refine ⟨1, 1, 1, (2 : ℂ) • 1, 1, 4, ψ, by norm_num, by norm_num,
    affine_convexOn 100, affine_strictMonoOn 100, fun t ht ↦ by dsimp [ψ]; linarith [ht.out],
    ?_, ?_, ?_, ?_⟩
  · rw [hBA, one_smul]
    exact isStrictlyPositive_one
  · rw [hBA]
  · rw [hDC]
  · have hcomp : ((2 : ℂ) • (1 : H₂ →L[ℂ] H₂)) ∘L (1 : H₂ →L[ℂ] H₂) ∘L (1 : H₂ →L[ℂ] H₂) ∘L 1 =
        (2 : ℂ) • (1 : H₂ →L[ℂ] H₂) := by
      rw [op_comp_one, op_comp_one, op_comp_one]
    have hfg : furuichiGamma 1 4 = 128 / 119 := by
      rw [furuichiGamma_apply]
      norm_num
    rw [hBA, hDC, cfc_real_smul_one, cfc_real_smul_one, ← add_smul, norm_real_smul_one, hcomp,
      numericalRadius_complex_smul_one, hfg]
    dsimp [ψ]
    norm_num

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` refuting the printed Furuichi operator
mean inequality under the paper's swapped `ν • T + (1 - ν) • S` convention. -/
theorem counterexample_cor_Boshra33_swapped_arithMean :
    ∃ (T S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (m m' M' M ν r₁ : ℝ),
      0 < m ∧ m ≤ m' ∧ m' < M' ∧ M' ≤ M ∧
        ν ∈ Set.Icc (0 : ℝ) 1 ∧ r₁ ∈ Set.Ico (-1 : ℝ) 0 ∧
        IsStrictlyPositive T ∧ IsStrictlyPositive S ∧
        m • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤ T ∧
        T ≤ m' • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
        M' • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤ S ∧
        S ≤ M • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
        ¬ (CStarAlgebra.expR r₁ (ν * (1 - ν) / 2 * ((M / m - 1) / (M / m)) ^ 2) •
            CStarAlgebra.weightedGeomMean ν T S ≤ ν • T + (1 - ν) • S) := by
  let T : H₂ →L[ℂ] H₂ := 1
  let S : H₂ →L[ℂ] H₂ := (4 : ℝ) • 1
  refine ⟨T, S, 1, 1, 4, 4, 3 / 4, -1 / 2, by norm_num, le_rfl, by norm_num, le_rfl,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    isStrictlyPositive_one, isStrictlyPositive_real_smul_one (by norm_num),
    by simp [T], by simp [T], by simp [S], by simp [S], ?_⟩
  intro hle
  have hsqrt1 : CFC.sqrt (1 : H₂ →L[ℂ] H₂) = 1 :=
    CFC.sqrt_unique (mul_one 1) zero_le_one
  have hgeom : CStarAlgebra.weightedGeomMean (3 / 4 : ℝ) T S =
      ((4 : ℝ) ^ (3 / 4 : ℝ)) • (1 : H₂ →L[ℂ] H₂) := by
    rw [CStarAlgebra.weightedGeomMean_def]
    dsimp only [T, S]
    rw [Ring.inverse_one, CFC.conjSqrt_apply, CFC.conjSqrt_apply, hsqrt1, one_mul, mul_one,
      one_mul, mul_one, real_smul_one_rpow (by norm_num)]
  have harith : (3 / 4 : ℝ) • T + (1 - 3 / 4 : ℝ) • S = (7 / 4 : ℝ) • (1 : H₂ →L[ℂ] H₂) := by
    dsimp only [T, S]
    rw [smul_smul, ← add_smul]
    norm_num
  have hexp_ge : 1 ≤ CStarAlgebra.expR (-1 / 2 : ℝ)
      ((3 / 4 : ℝ) * (1 - 3 / 4) / 2 * ((4 / 1 - 1) / (4 / 1)) ^ 2) := by
    rw [CStarAlgebra.expR_def]
    have hval : 1 + (-1 / 2 : ℝ) * ((3 / 4 : ℝ) * (1 - 3 / 4) / 2 * ((4 / 1 - 1) / (4 / 1)) ^ 2) =
        997 / 1024 := by norm_num
    have hexp : (-1 / 2 : ℝ)⁻¹ = -2 := by norm_num
    rw [hval, hexp, Real.rpow_neg (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  rw [hgeom, harith, smul_smul] at hle
  have hscalar := le_of_real_smul_one_le hle
  have hfour_gt : (7 / 4 : ℝ) < (4 : ℝ) ^ (3 / 4 : ℝ) := by
    have hpow : ((7 / 4 : ℝ) ^ 4) < ((4 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 := by
      rw [← Real.rpow_natCast ((4 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 4 (Real.rpow_nonneg (by norm_num) _) hpow
  have hmul : (4 : ℝ) ^ (3 / 4 : ℝ) ≤
      CStarAlgebra.expR (-1 / 2 : ℝ)
        ((3 / 4 : ℝ) * (1 - 3 / 4) / 2 * ((4 / 1 - 1) / (4 / 1)) ^ 2) * (4 : ℝ) ^ (3 / 4 : ℝ) :=
    le_mul_of_one_le_left (Real.rpow_nonneg (by norm_num) _) hexp_ge
  linarith

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` at the symmetric midpoint `ν = 1 / 2`
refuting both swapped condition-number ratios `M / m` (lower bound) and `M' / m'` (upper bound)
in the printed Furuichi operator-mean display. -/
theorem counterexample_cor_Boshra33_swapped_ratios :
    (∃ (T S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (m m' M' M r₁ : ℝ),
        0 < m ∧ m ≤ m' ∧ m' < M' ∧ M' ≤ M ∧ r₁ ∈ Set.Ico (-1 : ℝ) 0 ∧
          IsStrictlyPositive T ∧ IsStrictlyPositive S ∧
          m • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤ T ∧
          T ≤ m' • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
          M' • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤ S ∧
          S ≤ M • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
          ¬ (CStarAlgebra.expR r₁
                ((1 / 2 : ℝ) * (1 - 1 / 2) / 2 * ((M / m - 1) / (M / m)) ^ 2) •
              CStarAlgebra.weightedGeomMean (1 / 2) T S ≤
            CStarAlgebra.weightedArithMean (1 / 2) T S)) ∧
      (∃ (T S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (m m' M' M r₂ : ℝ),
        0 < m ∧ m ≤ m' ∧ m' < M' ∧ M' ≤ M ∧ r₂ ∈ Set.Ioc (0 : ℝ) 1 ∧
          IsStrictlyPositive T ∧ IsStrictlyPositive S ∧
          m • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤ T ∧
          T ≤ m' • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
          M' • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤ S ∧
          S ≤ M • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
          ¬ (CStarAlgebra.weightedArithMean (1 / 2) T S ≤
            CStarAlgebra.expR r₂
                ((1 / 2 : ℝ) * (1 - 1 / 2) / 2 * (M' / m' - 1) ^ 2) •
              CStarAlgebra.weightedGeomMean (1 / 2) T S)) := by
  have hsqrt1 : CFC.sqrt (1 : H₂ →L[ℂ] H₂) = 1 :=
    CFC.sqrt_unique (mul_one 1) zero_le_one
  constructor
  · let T : H₂ →L[ℂ] H₂ := 1
    let S : H₂ →L[ℂ] H₂ := (9 / 4 : ℝ) • 1
    refine ⟨T, S, 1, 1, 9 / 4, 100, -1 / 2, by norm_num, le_rfl, by norm_num, by norm_num,
      ⟨by norm_num, by norm_num⟩,
      isStrictlyPositive_one,
      isStrictlyPositive_real_smul_one (by norm_num),
      by simp [T],
      by simp [T],
      by simp [S],
      by dsimp [S]; exact real_smul_one_le_real_smul_one (by norm_num), ?_⟩
    intro hle
    have hgeom : CStarAlgebra.weightedGeomMean (1 / 2 : ℝ) T S =
        (3 / 2 : ℝ) • (1 : H₂ →L[ℂ] H₂) := by
      rw [CStarAlgebra.weightedGeomMean_def]
      dsimp only [T, S]
      rw [Ring.inverse_one, CFC.conjSqrt_apply, CFC.conjSqrt_apply, hsqrt1, one_mul, mul_one,
        one_mul, mul_one, real_smul_one_rpow (by norm_num)]
      have hrpow : ((9 / 4 : ℝ) ^ (1 / 2 : ℝ)) = 3 / 2 := by
        rw [← Real.sqrt_eq_rpow, show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [hrpow]
    have harith : CStarAlgebra.weightedArithMean (1 / 2 : ℝ) T S =
        (13 / 8 : ℝ) • (1 : H₂ →L[ℂ] H₂) := by
      rw [CStarAlgebra.weightedArithMean_def]
      dsimp only [T, S]
      rw [smul_smul, ← add_smul]
      norm_num
    have hexp : CStarAlgebra.expR (-1 / 2 : ℝ)
        ((1 / 2 : ℝ) * (1 - 1 / 2) / 2 * ((100 / 1 - 1) / (100 / 1)) ^ 2) =
        (160000 / 150199) ^ 2 := by
      rw [CStarAlgebra.expR_def]
      have hval : 1 + (-1 / 2 : ℝ) *
          ((1 / 2 : ℝ) * (1 - 1 / 2) / 2 * ((100 / 1 - 1) / (100 / 1)) ^ 2) =
          150199 / 160000 := by norm_num
      have hexp' : (-1 / 2 : ℝ)⁻¹ = -2 := by norm_num
      rw [hval, hexp', Real.rpow_neg (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      norm_num
    rw [hgeom, harith, hexp, smul_smul] at hle
    have hscalar := le_of_real_smul_one_le hle
    norm_num at hscalar
  · let T : H₂ →L[ℂ] H₂ := 1
    let S : H₂ →L[ℂ] H₂ := (100 : ℝ) • 1
    refine ⟨T, S, 1, 1, 9 / 4, 100, 1, by norm_num, le_rfl, by norm_num, by norm_num,
      ⟨by norm_num, le_rfl⟩,
      isStrictlyPositive_one,
      isStrictlyPositive_real_smul_one (by norm_num),
      by simp [T],
      by simp [T],
      by dsimp [S]; exact real_smul_one_le_real_smul_one (by norm_num),
      by simp [S], ?_⟩
    intro hle
    have hgeom : CStarAlgebra.weightedGeomMean (1 / 2 : ℝ) T S =
        (10 : ℝ) • (1 : H₂ →L[ℂ] H₂) := by
      rw [CStarAlgebra.weightedGeomMean_def]
      dsimp only [T, S]
      rw [Ring.inverse_one, CFC.conjSqrt_apply, CFC.conjSqrt_apply, hsqrt1, one_mul, mul_one,
        one_mul, mul_one, real_smul_one_rpow (by norm_num)]
      have hrpow : ((100 : ℝ) ^ (1 / 2 : ℝ)) = 10 := by
        rw [← Real.sqrt_eq_rpow, show (100 : ℝ) = 10 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [hrpow]
    have harith : CStarAlgebra.weightedArithMean (1 / 2 : ℝ) T S =
        (101 / 2 : ℝ) • (1 : H₂ →L[ℂ] H₂) := by
      rw [CStarAlgebra.weightedArithMean_def]
      dsimp only [T, S]
      rw [smul_smul, ← add_smul]
      norm_num
    have hexp : CStarAlgebra.expR (1 : ℝ)
        ((1 / 2 : ℝ) * (1 - 1 / 2) / 2 * ((9 / 4) / 1 - 1) ^ 2) = 153 / 128 := by
      rw [CStarAlgebra.expR_def, inv_one, Real.rpow_one]
      norm_num
    rw [hgeom, harith, hexp, smul_smul] at hle
    have hscalar := le_of_real_smul_one_le hle
    norm_num at hscalar

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` refuting the corollary with unbound operator
`S` in the left-hand numerical radius. -/
theorem counterexample_cor_maka3_unbound_S :
    ∃ (T S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (α β ν : ℝ) (ψ : ℝ → ℝ),
      0 ≤ α ∧ 0 ≤ β ∧ 0 < ν ∧ ν < 1 ∧ ψ 0 = 0 ∧
        ConvexOn ℝ (Set.Ici 0) ψ ∧ StrictMonoOn ψ (Set.Ici 0) ∧
        (∀ t ∈ Set.Ici 0, 0 ≤ ψ t) ∧
        ‖(1 - ν) • cfc ψ (T.modulus ^ ((2 * β + 2) / (1 - ν))) +
            ν • cfc ψ (((T† ∘L (T.modulus ^ α)).modulus) ^ (2 / ν))‖ -
          min ν (1 - ν) *
            midpointConvexityGapInf ψ
              (T.modulus ^ ((2 * β + 2) / (1 - ν)))
              (((T† ∘L (T.modulus ^ α)).modulus) ^ (2 / ν)) <
        ψ (((T.modulus ^ α) ∘L (T ^ 2) ∘L (S.modulus ^ β)).numericalRadius ^ 2) := by
  let T : H₂ →L[ℂ] H₂ := 1
  let S : H₂ →L[ℂ] H₂ := (2 : ℂ) • 1
  refine ⟨T, S, 1, 1, 1 / 2, id, zero_le_one, zero_le_one, by norm_num, by norm_num, rfl,
    convexOn_id (convex_Ici 0), strictMonoOn_id, fun _ ht ↦ ht, ?_⟩
  have hT1 : T.modulus ^ ((2 * (1 : ℝ) + 2) / (1 - 1 / 2)) = (1 : H₂ →L[ℂ] H₂) := by
    simp [T, ContinuousLinearMap.modulus_one, CFC.one_rpow]
  have hT2 : ((T† ∘L (T.modulus ^ (1 : ℝ))).modulus) ^ (2 / (1 / 2 : ℝ)) =
      (1 : H₂ →L[ℂ] H₂) := by
    dsimp only [T]
    rw [ContinuousLinearMap.adjoint_one, ContinuousLinearMap.modulus_one, CFC.one_rpow,
      one_comp_op, ContinuousLinearMap.modulus_one, CFC.one_rpow]
  have hgap : midpointConvexityGapInf (id : ℝ → ℝ) (1 : H₂ →L[ℂ] H₂) 1 = 0 := by
    have hpt : ∀ ξ : H₂, midpointConvexityGap (id : ℝ → ℝ) (1 : H₂ →L[ℂ] H₂) 1 ξ = 0 := by
      intro ξ
      rw [midpointConvexityGap_apply]
      dsimp only [id_eq]
      ring
    simp only [midpointConvexityGapInf_def, hpt]
    exact sInf_image_const_sphere 0
  have hS : (T.modulus ^ (1 : ℝ)) ∘L (T ^ 2) ∘L (S.modulus ^ (1 : ℝ)) =
      (2 : ℂ) • (1 : H₂ →L[ℂ] H₂) := by
    have hSmod : S.modulus = (2 : ℝ) • (1 : H₂ →L[ℂ] H₂) := by
      rw [show S = ((2 : ℝ) : ℂ) • (1 : H₂ →L[ℂ] H₂) by dsimp only [S]; norm_num,
        modulus_complex_smul_one zero_le_two]
    dsimp only [T]
    rw [ContinuousLinearMap.modulus_one, CFC.one_rpow, one_pow, one_comp_op, one_comp_op,
      hSmod, CFC.rpow_one _ (smul_nonneg zero_le_two zero_le_one), ← complex_smul_one_eq_real]
    norm_num
  have hcfc1 : cfc (id : ℝ → ℝ) (1 : H₂ →L[ℂ] H₂) = 1 := by
    rw [← one_smul ℝ (1 : H₂ →L[ℂ] H₂), cfc_real_smul_one, id_eq, one_smul]
  rw [hT1, hT2, hgap, mul_zero, sub_zero, hcfc1,
    show (1 - 1 / 2 : ℝ) • (1 : H₂ →L[ℂ] H₂) + (1 / 2 : ℝ) • 1 = 1 by
      rw [← add_smul]; norm_num,
    norm_one_H₂, hS, numericalRadius_complex_smul_one]
  norm_num

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` refuting the printed superquadratic bound
where the unit-vector argument was dropped inside the infimum operator norm. -/
theorem counterexample_thm_supqad_opNorm :
    ∃ (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (ψ : ℝ → ℝ),
      Real.IsSuperquadratic ψ ∧ (∀ t ≥ 0, 0 ≤ ψ t) ∧
        ‖cfc ψ A.modulus‖ -
          sInf ((fun _ : EuclideanSpace ℂ (Fin 2) ↦
            ‖cfc (fun t ↦ √(ψ t))
              (CFC.abs (A.modulus - ‖A‖ • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
                EuclideanSpace ℂ (Fin 2))))‖ ^ 2) ''
            Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) <
          ψ A.numericalRadius := by
  refine ⟨projE0, fun t ↦ t ^ 2, Real.isSuperquadratic_sq, fun _ _ ↦ sq_nonneg _, ?_⟩
  have hsqrt_sq : cfc (fun t : ℝ ↦ √(t ^ 2)) (1 - projE0) = 1 - projE0 := by
    have hnn : 0 ≤ (1 : H₂ →L[ℂ] H₂) - projE0 := sub_nonneg.mpr projE0_le_one
    have hsa : IsSelfAdjoint ((1 : H₂ →L[ℂ] H₂) - projE0) :=
      IsSelfAdjoint.sub (ContinuousLinearMap.nonneg_iff_isPositive.mp zero_le_one).isSelfAdjoint
        (ContinuousLinearMap.nonneg_iff_isPositive.mp projE0_nonneg).isSelfAdjoint
    have hcongr : cfc (fun t : ℝ ↦ √(t ^ 2)) (1 - projE0) =
        cfc (fun t : ℝ ↦ t) (1 - projE0) := by
      refine cfc_congr fun t ht ↦ ?_
      exact Real.sqrt_sq (spectrum_nonneg_of_nonneg hnn ht)
    rw [hcongr, cfc_id' ℝ ((1 : H₂ →L[ℂ] H₂) - projE0) hsa]
  rw [projE0_modulus, norm_projE0, one_smul, cfc_sq_projE0, norm_projE0, cfc_abs_projE0_sub_one,
    hsqrt_sq, norm_one_sub_projE0, one_pow, sInf_image_const_sphere, numericalRadius_projE0]
  norm_num

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` refuting both printed operator-norm
formulas in the power-law corollary to the superquadratic numerical-radius theorem. -/
theorem counterexample_cor_supqad_rpow_opNorm :
    ∃ (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (r : ℝ),
      2 ≤ r ∧
        (‖A‖ ^ r -
          sInf ((fun _ : EuclideanSpace ℂ (Fin 2) ↦
            ‖CFC.abs (A.modulus - ‖A‖ • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
              EuclideanSpace ℂ (Fin 2))) ^ (r / 2)‖ ^ 2) ''
            Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) <
          A.numericalRadius ^ r) ∧
        (√(‖A‖ ^ 2 -
          sInf ((fun _ : EuclideanSpace ℂ (Fin 2) ↦
            ‖CFC.abs (A.modulus - ‖A‖ • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
              EuclideanSpace ℂ (Fin 2)))‖ ^ 2) ''
            Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) <
          A.numericalRadius) := by
  refine ⟨projE0, 2, le_rfl, ?_, ?_⟩
  · have hnn : 0 ≤ (1 : H₂ →L[ℂ] H₂) - projE0 := sub_nonneg.mpr projE0_le_one
    rw [projE0_modulus, norm_projE0, one_smul, cfc_abs_projE0_sub_one,
      show (2 : ℝ) / 2 = 1 by norm_num, CFC.rpow_one _ hnn, norm_one_sub_projE0, one_pow,
      sInf_image_const_sphere, numericalRadius_projE0]
    norm_num
  · rw [projE0_modulus, norm_projE0, one_smul, cfc_abs_projE0_sub_one, norm_one_sub_projE0,
      one_pow, sInf_image_const_sphere, numericalRadius_projE0]
    norm_num

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` refuting the printed `1 / (2 * m)` prefactor
in the unweighted Hölder numerical-radius bound. -/
theorem counterexample_thm_3_8_half_prefactor :
    ∃ (n m : ℕ)
      (A C D : Fin n → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (α r : ℝ),
      1 ≤ n ∧ 1 ≤ m ∧ 0 < α ∧ α < 1 ∧ 1 ≤ r ∧
        (1 / (2 * (m : ℝ))) * ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
          ‖α • (((C i ^ j) ∘L A i).modulus ^ (2 * r / α)) +
            (1 - α) • (((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * r / (1 - α)))‖ ^
              (1 / (2 * r)) <
          (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i).numericalRadius := by
  let ones : Fin 1 → H₂ →L[ℂ] H₂ := fun _ ↦ 1
  have := nontrivial_H₂
  refine ⟨1, 1, ones, ones, ones, 1 / 2, 1, le_rfl, le_rfl, by norm_num, by norm_num, le_rfl, ?_⟩
  have hterm :
      ‖(1 / 2 : ℝ) • (((1 : H₂ →L[ℂ] H₂) ∘L (1 : H₂ →L[ℂ] H₂)).modulus ^
          ((2 : ℝ) / (1 / 2))) +
        (1 - 1 / 2 : ℝ) • ((((1 : H₂ →L[ℂ] H₂) ∘L (1 : H₂ →L[ℂ] H₂))†).modulus ^
          ((2 : ℝ) / (1 - 1 / 2)))‖ = 1 := by
    rw [op_comp_one, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.modulus_one,
      CFC.one_rpow, CFC.one_rpow, ← add_smul, show (1 / 2 : ℝ) + (1 - 1 / 2 : ℝ) = 1 by norm_num,
      one_smul, norm_one_H₂]
  have hrhs : ((1 : H₂ →L[ℂ] H₂) ∘L (1 : H₂ →L[ℂ] H₂) ∘L (1 : H₂ →L[ℂ] H₂)).numericalRadius =
      1 := by
    rw [op_comp_one, op_comp_one, ContinuousLinearMap.numericalRadius_one]
  dsimp only [ones]
  simp only [Nat.cast_one, mul_one, Nat.sub_self, pow_zero, pow_one, Finset.Icc_self,
    Finset.sum_singleton, Finset.univ_unique]
  rw [hterm, hrhs]
  norm_num

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` refuting both discrepancies of the printed
Kittaneh–Manasrah Young-refinement bound: (a) the omitted factor `n` on the norm sum, and
(b) the omitted square on `((D i ∘L (C i ^ (m - j)))†).modulus` inside the gap functional even
when `n = 1`. -/
theorem counterexample_thm_N1_missing_n_and_sq :
    (∃ (n m : ℕ) (p q : ℝ)
        (A C D : Fin n → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      1 ≤ n ∧ 1 ≤ m ∧ 1 < p ∧ 1 < q ∧ p.HolderConjugate q ∧
        (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m,
          ‖∑ i : Fin n,
            ((1 / p) • (((C i ^ j) ∘L A i).modulus ^ (2 * p)) +
              (1 / q) • (((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * q)))‖ -
          min (1 / p) (1 / q) * sInf ((fun ξ : EuclideanSpace ℂ (Fin 2) ↦
            ((n : ℝ) / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
              ((RCLike.re ⟪ξ, (((C i ^ j) ∘L A i).modulus ^ 2) ξ⟫_ℂ) ^ (p / 2) -
                (RCLike.re ⟪ξ, (((D i ∘L (C i ^ (m - j)))†).modulus) ξ⟫_ℂ) ^ (q / 2)) ^ 2) ''
            Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) <
          (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i).numericalRadius ^ 2) ∧
    (∃ (n m : ℕ) (p q : ℝ)
        (A C D : Fin n → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      n = 1 ∧ 1 ≤ m ∧ 1 < p ∧ 1 < q ∧ p.HolderConjugate q ∧
        (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m,
          ‖∑ i : Fin n,
            ((1 / p) • (((C i ^ j) ∘L A i).modulus ^ (2 * p)) +
              (1 / q) • (((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * q)))‖ -
          min (1 / p) (1 / q) * sInf ((fun ξ : EuclideanSpace ℂ (Fin 2) ↦
            ((n : ℝ) / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
              ((RCLike.re ⟪ξ, (((C i ^ j) ∘L A i).modulus ^ 2) ξ⟫_ℂ) ^ (p / 2) -
                (RCLike.re ⟪ξ, (((D i ∘L (C i ^ (m - j)))†).modulus) ξ⟫_ℂ) ^ (q / 2)) ^ 2) ''
            Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) <
          (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i).numericalRadius ^ 2) := by
  refine ⟨?_, ?_⟩
  · let ones : Fin 2 → H₂ →L[ℂ] H₂ := fun _ ↦ 1
    refine ⟨2, 1, 2, 2, ones, ones, ones, by norm_num, le_rfl, by norm_num, by norm_num,
      Real.HolderConjugate.two_two, ?_⟩
    have hnorm_sum :
        ‖∑ _i : Fin 2,
          ((1 / 2 : ℝ) • (((1 : H₂ →L[ℂ] H₂) ∘L (1 : H₂ →L[ℂ] H₂)).modulus ^ (2 * (2 : ℝ))) +
          (1 / 2 : ℝ) • ((((1 : H₂ →L[ℂ] H₂) ∘L (1 : H₂ →L[ℂ] H₂))†).modulus ^
            (2 * (2 : ℝ))))‖ = 2 := by
      simp only [op_comp_one, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.modulus_one,
        CFC.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← add_smul, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, one_smul,
        show (2 : ℕ) • (1 : H₂ →L[ℂ] H₂) = (2 : ℝ) • 1 by rw [two_smul, two_smul],
        norm_real_smul_one]
      norm_num
    have hgap :
        sInf ((fun ξ : H₂ ↦
          ((2 : ℝ) / (1 : ℝ)) * ∑ _j ∈ Finset.Icc 1 1, ∑ _i : Fin 2,
            ((RCLike.re ⟪ξ, (((1 : H₂ →L[ℂ] H₂) ∘L (1 : H₂ →L[ℂ] H₂)).modulus ^ 2) ξ⟫_ℂ) ^
                ((2 : ℝ) / 2) -
              (RCLike.re ⟪ξ, ((((1 : H₂ →L[ℂ] H₂) ∘L (1 : H₂ →L[ℂ] H₂))†).modulus) ξ⟫_ℂ) ^
                ((2 : ℝ) / 2)) ^ 2) ''
          Metric.sphere (0 : H₂) 1) = 0 := by
      have hzero : (fun ξ : H₂ ↦
          ((2 : ℝ) / (1 : ℝ)) * ∑ _j ∈ Finset.Icc 1 1, ∑ _i : Fin 2,
            ((RCLike.re ⟪ξ, (((1 : H₂ →L[ℂ] H₂) ∘L (1 : H₂ →L[ℂ] H₂)).modulus ^ 2) ξ⟫_ℂ) ^
                ((2 : ℝ) / 2) -
              (RCLike.re ⟪ξ, ((((1 : H₂ →L[ℂ] H₂) ∘L (1 : H₂ →L[ℂ] H₂))†).modulus) ξ⟫_ℂ) ^
                ((2 : ℝ) / 2)) ^ 2) =
          fun _ ↦ (0 : ℝ) := by
        ext ξ
        simp [op_comp_one, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.modulus_one]
      rw [hzero]
      exact sInf_image_const_sphere 0
    have hlhs :
        (∑ _i : Fin 2, ((1 : H₂ →L[ℂ] H₂) ∘L (1 : H₂ →L[ℂ] H₂) ∘L
          (1 : H₂ →L[ℂ] H₂))).numericalRadius ^ 2 = 4 := by
      simp only [op_comp_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have htwo : (2 : ℕ) • (1 : H₂ →L[ℂ] H₂) = (2 : ℂ) • (1 : H₂ →L[ℂ] H₂) := by
        rw [two_smul, two_smul]
      rw [htwo, numericalRadius_complex_smul_one]
      norm_num
    dsimp only [ones]
    have hgap' :
        sInf ((fun ξ : H₂ ↦
          ((2 : ℝ) / (1 : ℝ)) * ∑ _i : Fin 2,
            ((RCLike.re ⟪ξ, (((1 : H₂ →L[ℂ] H₂) ∘L (1 : H₂ →L[ℂ] H₂)).modulus ^ 2) ξ⟫_ℂ) ^
                ((2 : ℝ) / 2) -
              (RCLike.re ⟪ξ, ((((1 : H₂ →L[ℂ] H₂) ∘L (1 : H₂ →L[ℂ] H₂))†).modulus) ξ⟫_ℂ) ^
                ((2 : ℝ) / 2)) ^ 2) ''
          Metric.sphere (0 : H₂) 1) = 0 := by
      simpa [Finset.Icc_self, Finset.sum_singleton] using hgap
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, pow_one,
      Nat.cast_ofNat, Nat.cast_one]
    rw [hnorm_sum, hgap', mul_zero, sub_zero, hlhs]
    norm_num
  · let A : Fin 1 → H₂ →L[ℂ] H₂ := fun _ ↦ (2 : ℂ) • 1
    let C : Fin 1 → H₂ →L[ℂ] H₂ := fun _ ↦ 1
    refine ⟨1, 1, 2, 2, A, C, A, rfl, le_rfl, by norm_num, by norm_num,
      Real.HolderConjugate.two_two, ?_⟩
    have h2mod : ((2 : ℂ) • (1 : H₂ →L[ℂ] H₂)).modulus = (2 : ℝ) • (1 : H₂ →L[ℂ] H₂) := by
      rw [show (2 : ℂ) • (1 : H₂ →L[ℂ] H₂) = ((2 : ℝ) : ℂ) • (1 : H₂ →L[ℂ] H₂) by norm_num,
        modulus_complex_smul_one zero_le_two]
    have h2adj_mod : (((2 : ℂ) • (1 : H₂ →L[ℂ] H₂))†).modulus =
        (2 : ℝ) • (1 : H₂ →L[ℂ] H₂) := by
      rw [show (2 : ℂ) • (1 : H₂ →L[ℂ] H₂) = ((2 : ℝ) : ℂ) • (1 : H₂ →L[ℂ] H₂) by norm_num,
        adjoint_complex_smul_one, modulus_complex_smul_one zero_le_two]
    have hpow4 : ((2 : ℝ) • (1 : H₂ →L[ℂ] H₂)) ^ (2 * (2 : ℝ)) =
        (16 : ℝ) • (1 : H₂ →L[ℂ] H₂) := by
      rw [real_smul_one_rpow zero_le_two]; norm_num
    have hsq4 : ((2 : ℝ) • (1 : H₂ →L[ℂ] H₂)) ^ 2 = (4 : ℝ) • (1 : H₂ →L[ℂ] H₂) := by
      rw [sq, smul_mul_smul, mul_one]; norm_num
    have hnorm_sum :
        ‖∑ _i : Fin 1,
          ((1 / 2 : ℝ) • (((1 : H₂ →L[ℂ] H₂) ∘L ((2 : ℂ) • (1 : H₂ →L[ℂ] H₂))).modulus ^
              (2 * (2 : ℝ))) +
          (1 / 2 : ℝ) • (((((2 : ℂ) • (1 : H₂ →L[ℂ] H₂)) ∘L (1 : H₂ →L[ℂ] H₂))†).modulus ^
            (2 * (2 : ℝ))))‖ = 16 := by
      simp only [Finset.univ_unique, Finset.sum_singleton, one_comp_op, op_comp_one]
      rw [h2mod, h2adj_mod, hpow4, smul_smul, ← add_smul,
        show (1 / 2 : ℝ) * 16 + (1 / 2 : ℝ) * 16 = 16 by norm_num, norm_real_smul_one]
      norm_num
    have hgap :
        sInf ((fun ξ : H₂ ↦
          ((1 : ℝ) / (1 : ℝ)) * ∑ _j ∈ Finset.Icc 1 1, ∑ _i : Fin 1,
            ((RCLike.re ⟪ξ, (((1 : H₂ →L[ℂ] H₂) ∘L ((2 : ℂ) • (1 : H₂ →L[ℂ] H₂))).modulus ^ 2)
                ξ⟫_ℂ) ^ ((2 : ℝ) / 2) -
              (RCLike.re ⟪ξ, (((((2 : ℂ) • (1 : H₂ →L[ℂ] H₂)) ∘L
                (1 : H₂ →L[ℂ] H₂))†).modulus) ξ⟫_ℂ) ^ ((2 : ℝ) / 2)) ^ 2) ''
          Metric.sphere (0 : H₂) 1) = 4 := by
      have hcon :
          (fun ξ : H₂ ↦
            ((1 : ℝ) / (1 : ℝ)) * ∑ _j ∈ Finset.Icc 1 1, ∑ _i : Fin 1,
              ((RCLike.re ⟪ξ, (((1 : H₂ →L[ℂ] H₂) ∘L ((2 : ℂ) • (1 : H₂ →L[ℂ] H₂))).modulus ^ 2)
                  ξ⟫_ℂ) ^ ((2 : ℝ) / 2) -
                (RCLike.re ⟪ξ, (((((2 : ℂ) • (1 : H₂ →L[ℂ] H₂)) ∘L
                  (1 : H₂ →L[ℂ] H₂))†).modulus) ξ⟫_ℂ) ^ ((2 : ℝ) / 2)) ^ 2) ''
            Metric.sphere (0 : H₂) 1 = {4} := by
        ext y
        simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right, Set.mem_singleton_iff]
        constructor
        · rintro ⟨ξ, hξ, rfl⟩
          simp only [Finset.Icc_self, Finset.sum_singleton, Finset.univ_unique, one_comp_op,
            op_comp_one]
          rw [div_one, one_mul, div_self two_ne_zero, Real.rpow_one, h2mod, h2adj_mod, hsq4,
            re_inner_real_smul_one 4 hξ, re_inner_real_smul_one 2 hξ]
          norm_num
        · rintro rfl
          refine ⟨EuclideanSpace.single 0 1, e0_norm, ?_⟩
          simp only [Finset.Icc_self, Finset.sum_singleton, Finset.univ_unique, one_comp_op,
            op_comp_one]
          rw [div_one, one_mul, div_self two_ne_zero, Real.rpow_one, h2mod, h2adj_mod, hsq4,
            re_inner_real_smul_one 4 e0_norm, re_inner_real_smul_one 2 e0_norm]
          norm_num
      rw [hcon, csInf_singleton]
    have hgap' :
        sInf ((fun ξ : H₂ ↦
          ∑ _i : Fin 1,
            ((RCLike.re ⟪ξ, (((1 : H₂ →L[ℂ] H₂) ∘L ((2 : ℂ) • (1 : H₂ →L[ℂ] H₂))).modulus ^ 2)
                ξ⟫_ℂ) ^ ((2 : ℝ) / 2) -
              (RCLike.re ⟪ξ, (((((2 : ℂ) • (1 : H₂ →L[ℂ] H₂)) ∘L
                (1 : H₂ →L[ℂ] H₂))†).modulus) ξ⟫_ℂ) ^ ((2 : ℝ) / 2)) ^ 2) ''
          Metric.sphere (0 : H₂) 1) = 4 := by
      simpa [Finset.Icc_self, Finset.sum_singleton] using hgap
    have hlhs :
        (∑ _i : Fin 1, (((2 : ℂ) • (1 : H₂ →L[ℂ] H₂)) ∘L (1 : H₂ →L[ℂ] H₂) ∘L
          ((2 : ℂ) • (1 : H₂ →L[ℂ] H₂)))).numericalRadius ^ 2 = 16 := by
      simp only [Finset.univ_unique, Finset.sum_singleton, one_comp_op]
      have h4 : ((2 : ℂ) • (1 : H₂ →L[ℂ] H₂)) ∘L ((2 : ℂ) • (1 : H₂ →L[ℂ] H₂)) =
          (4 : ℂ) • (1 : H₂ →L[ℂ] H₂) := by
        ext x
        simp [ContinuousLinearMap.comp_apply, smul_smul]
        norm_num
      rw [h4, numericalRadius_complex_smul_one]
      norm_num
    dsimp only [A, C]
    simp only [Nat.cast_one, div_one, one_mul, Nat.sub_self, pow_zero, pow_one, Finset.Icc_self,
      Finset.sum_singleton]
    rw [hnorm_sum, hgap', hlhs]
    norm_num

end Papers.arxiv_2307_11135
