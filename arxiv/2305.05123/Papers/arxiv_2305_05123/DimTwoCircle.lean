module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiya Mori, Peter Å emrl, "Nonexpansive
   and noncontractive mappings on the set of quantum pure states", arXiv:2305.05123,
   https://arxiv.org/abs/2305.05123, DOI: https://doi.org/10.1017/prm.2023.133. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05123.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import PaperLib.Topology.MetricSpace.QuasiMetric.Plasticity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# 2×2 Rank-One Projections and Nonexpansive Maps on the Unit Circle

Formalization of the `2 × 2` rank-one projection matrix parametrization (Lemma 2.1) and the
classification of nonexpansive maps and homomorphisms on `Circle` (Lemma 2.5 and
Corollary 2.6) from Section 2 of Michiya Mori and Peter Šemrl, *"Nonexpansive and
noncontractive mappings on the set of quantum pure states"* (`arXiv:2305.05123v1`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_05123.rankOneTwoMatrix`,
  `Papers.arxiv_2305_05123.rankOneTwoProj`,
  `Papers.arxiv_2305_05123.exists_rankOneTwoMatrix_of_pureState`,
  `Papers.arxiv_2305_05123.re_operatorTrace_rankOneTwoProj`:
  `2 × 2` rank-one projection parametrization and trace formula (Lemma 2.1).
- `Papers.arxiv_2305_05123.isNonexpansive_circle_iff_re`,
  `Papers.arxiv_2305_05123.closedHalfCircle_eq_exp_image`,
  `Papers.arxiv_2305_05123.isNonexpansive_circle_cases`,
  `Papers.arxiv_2305_05123.isNonexpansive_circle_hom_cases`,
  `Papers.arxiv_2305_05123.isNonexpansive_circle_monoidHom_cases`:
  classification of nonexpansive maps and homomorphisms on `Circle` (Lemma 2.5,
  Corollary 2.6).

## Source correspondence

- `main.tex` (`arXiv:2305.05123v1`): Lemma 2.1,
  equation `\eqref{condit2}`, Lemma 2.5, and Corollary 2.6.

## Formalization Notes

None.
-/

public section

open scoped ComplexConjugate InnerProductSpace
open ContinuousLinearMap PaperLib.ContinuousLinearMap

namespace Papers.arxiv_2305_05123

/-! ### 2×2 Rank-One Projections (Lemma 2.1) -/

section RankOneTwo

theorem pureStateMatrix_injective {n : ℕ} : Function.Injective (pureStateMatrix (n := n)) :=
  fun P Q hPQ ↦ Subtype.ext (by
    rw [← toEuclideanCLM_pureStateMatrix P, ← toEuclideanCLM_pureStateMatrix Q, hPQ])

/-- The canonical `2 × 2` rank-one projection matrix with diagonal `(p, 1 - p)` and `(0, 1)`
entry `z * √(p * (1 - p))`. -/
noncomputable def rankOneTwoMatrix (p : ℝ) (z : Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(p : ℂ), (z : ℂ) * (√(p * (1 - p)) : ℂ);
    conj (z : ℂ) * (√(p * (1 - p)) : ℂ), ((1 - p : ℝ) : ℂ)]

theorem rankOneTwoMatrix_def (p : ℝ) (z : Circle) :
    rankOneTwoMatrix p z =
      !![(p : ℂ), (z : ℂ) * (√(p * (1 - p)) : ℂ);
        conj (z : ℂ) * (√(p * (1 - p)) : ℂ), ((1 - p : ℝ) : ℂ)] := by rfl

@[simp]
theorem rankOneTwoMatrix_apply_zero_zero (p : ℝ) (z : Circle) :
    rankOneTwoMatrix p z 0 0 = (p : ℂ) := by rfl

@[simp]
theorem rankOneTwoMatrix_apply_zero_one (p : ℝ) (z : Circle) :
    rankOneTwoMatrix p z 0 1 = (z : ℂ) * (√(p * (1 - p)) : ℂ) := by rfl

@[simp]
theorem rankOneTwoMatrix_apply_one_zero (p : ℝ) (z : Circle) :
    rankOneTwoMatrix p z 1 0 = conj (z : ℂ) * (√(p * (1 - p)) : ℂ) := by rfl

@[simp]
theorem rankOneTwoMatrix_apply_one_one (p : ℝ) (z : Circle) :
    rankOneTwoMatrix p z 1 1 = ((1 - p : ℝ) : ℂ) := by rfl

theorem rankOneTwoMatrix_zero (z : Circle) :
    rankOneTwoMatrix 0 z = pureStateMatrix (stdProj 2 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pureStateMatrix_stdProj]

theorem rankOneTwoMatrix_one (z : Circle) :
    rankOneTwoMatrix 1 z = pureStateMatrix (stdProj 2 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pureStateMatrix_stdProj]

private lemma circle_mul_conj (c : Circle) : (c : ℂ) * conj (c : ℂ) = 1 := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]

theorem norm_rankOneTwoVec {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : Circle) :
    ‖(WithLp.toLp 2 ![(z : ℂ) * (√p : ℂ), (√(1 - p) : ℂ)] :
      EuclideanSpace ℂ (Fin 2))‖ = 1 := by
  set v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(z : ℂ) * (√p : ℂ), (√(1 - p) : ℂ)]
  have hsq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [v, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp0,
      Real.sq_sqrt (sub_nonneg.mpr hp1), Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  nlinarith [norm_nonneg v]

/-- The pure state on `EuclideanSpace ℂ (Fin 2)` corresponding to `rankOneTwoMatrix p z` for
`0 ≤ p ≤ 1` and `z : Circle`. -/
noncomputable def rankOneTwoProj (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : Circle) :
    PureState (EuclideanSpace ℂ (Fin 2)) :=
  pureStateVec (WithLp.toLp 2 ![(z : ℂ) * (√p : ℂ), (√(1 - p) : ℂ)])
    (norm_rankOneTwoVec hp0 hp1 z)

theorem rankOneTwoProj_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : Circle) :
    rankOneTwoProj p hp0 hp1 z =
      pureStateVec (WithLp.toLp 2 ![(z : ℂ) * (√p : ℂ), (√(1 - p) : ℂ)])
        (norm_rankOneTwoVec hp0 hp1 z) := by rfl

@[simp]
theorem pureStateMatrix_rankOneTwoProj {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : Circle) :
    pureStateMatrix (rankOneTwoProj p hp0 hp1 z) = rankOneTwoMatrix p z := by
  ext i j
  rw [rankOneTwoProj_def, pureStateMatrix_pureStateVec]
  fin_cases i <;> fin_cases j
  · change ((z : ℂ) * (√p : ℂ)) * conj ((z : ℂ) * (√p : ℂ)) = (p : ℂ)
    rw [map_mul, Complex.conj_ofReal,
      show (z : ℂ) * (√p : ℂ) * (conj (z : ℂ) * (√p : ℂ)) =
        ((z : ℂ) * conj (z : ℂ)) * ((√p * √p : ℝ) : ℂ) by push_cast; ring,
      circle_mul_conj, one_mul, Real.mul_self_sqrt hp0]
  · change ((z : ℂ) * (√p : ℂ)) * conj (√(1 - p) : ℂ) = (z : ℂ) * (√(p * (1 - p)) : ℂ)
    rw [Complex.conj_ofReal, mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul hp0]
  · change (√(1 - p) : ℂ) * conj ((z : ℂ) * (√p : ℂ)) = conj (z : ℂ) * (√(p * (1 - p)) : ℂ)
    rw [map_mul, Complex.conj_ofReal, mul_left_comm, ← Complex.ofReal_mul,
      ← Real.sqrt_mul (sub_nonneg.mpr hp1), mul_comm (1 - p) p]
  · change (√(1 - p) : ℂ) * conj (√(1 - p) : ℂ) = ((1 - p : ℝ) : ℂ)
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hp1)]

theorem rankOneTwoProj_zero (z : Circle) :
    rankOneTwoProj 0 le_rfl zero_le_one z = stdProj 2 1 :=
  pureStateMatrix_injective (by rw [pureStateMatrix_rankOneTwoProj, rankOneTwoMatrix_zero])

theorem rankOneTwoProj_one (z : Circle) :
    rankOneTwoProj 1 zero_le_one le_rfl z = stdProj 2 0 :=
  pureStateMatrix_injective (by rw [pureStateMatrix_rankOneTwoProj, rankOneTwoMatrix_one])

theorem rankOneTwoMatrix_eq_iff {p₁ p₂ : ℝ} (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1) (z₁ z₂ : Circle) :
    rankOneTwoMatrix p₁ z₁ = rankOneTwoMatrix p₂ z₂ ↔ p₁ = p₂ ∧ z₁ = z₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  simp only [rankOneTwoMatrix_apply_zero_zero, Complex.ofReal_inj] at h00
  subst h00
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
  simp only [rankOneTwoMatrix_apply_zero_one] at h01
  have hs : √(p₁ * (1 - p₁)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hp₁0 (sub_pos.mpr hp₁1))).ne'
  exact ⟨rfl, Circle.coe_injective (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hs) h01)⟩

private lemma exists_unitPhase (c : ℂ) : ∃ u : Circle, (u : ℂ) * (‖c‖ : ℂ) = c := by
  by_cases h : c = 0
  · exact ⟨1, by simp [h]⟩
  · exact ⟨⟨c / ‖c‖, mem_sphere_zero_iff_norm.mpr (by simp [h])⟩,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))⟩

/-- Every `2 × 2` rank-one projection matrix has the form `rankOneTwoMatrix p z` for some
`p ∈ [0, 1]` and `z : Circle`. -/
theorem exists_rankOneTwoMatrix_of_pureState (P : PureState (EuclideanSpace ℂ (Fin 2))) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∃ z : Circle, pureStateMatrix P = rankOneTwoMatrix p z := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  let p : ℝ := ‖v.ofLp 0‖ ^ 2
  have hp0 : 0 ≤ p := sq_nonneg _
  have hv_sq : ‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow, Fin.sum_univ_two] at h1
    exact h1.symm
  have h1p : ‖v.ofLp 1‖ ^ 2 = 1 - p := by dsimp [p]; linarith
  have hp1 : p ≤ 1 := by nlinarith [sq_nonneg ‖v.ofLp 1‖]
  rcases exists_unitPhase (v.ofLp 0) with ⟨u₀, hu₀⟩
  rcases exists_unitPhase (v.ofLp 1) with ⟨u₁, hu₁⟩
  refine ⟨p, hp0, hp1, u₀ * u₁⁻¹, ?_⟩
  have hr0 : √p = ‖v.ofLp 0‖ := Real.sqrt_sq (norm_nonneg _)
  have hr1 : √(1 - p) = ‖v.ofLp 1‖ := by rw [← h1p]; exact Real.sqrt_sq (norm_nonneg _)
  have hv0 : v.ofLp 0 = (u₀ : ℂ) * (√p : ℂ) := by rw [hr0, hu₀]
  have hv1 : v.ofLp 1 = (u₁ : ℂ) * (√(1 - p) : ℂ) := by rw [hr1, hu₁]
  ext i j
  rw [pureStateMatrix_pureStateVec]
  fin_cases i <;> fin_cases j
  · change v.ofLp 0 * conj (v.ofLp 0) = (p : ℂ)
    rw [Complex.mul_conj', ← Complex.ofReal_pow]
  · change v.ofLp 0 * conj (v.ofLp 1) = ((u₀ * u₁⁻¹ : Circle) : ℂ) * (√(p * (1 - p)) : ℂ)
    rw [hv0, hv1, Circle.coe_mul, Circle.coe_inv_eq_conj, map_mul, Complex.conj_ofReal,
      show (u₀ : ℂ) * (√p : ℂ) * (conj (u₁ : ℂ) * (√(1 - p) : ℂ)) =
        ((u₀ : ℂ) * conj (u₁ : ℂ)) * ((√p * √(1 - p) : ℝ) : ℂ) by push_cast; ring,
      ← Real.sqrt_mul hp0]
  · change v.ofLp 1 * conj (v.ofLp 0) = conj ((u₀ * u₁⁻¹ : Circle) : ℂ) * (√(p * (1 - p)) : ℂ)
    dsimp only
    rw [hv0, hv1, Circle.coe_mul, Circle.coe_inv_eq_conj, map_mul, map_mul, Complex.conj_ofReal,
      Complex.conj_conj,
      show (u₁ : ℂ) * (√(1 - p) : ℂ) * (conj (u₀ : ℂ) * (√p : ℂ)) =
        (conj (u₀ : ℂ) * (u₁ : ℂ)) * ((√(1 - p) * √p : ℝ) : ℂ) by push_cast; ring,
      ← Real.sqrt_mul (sub_nonneg.mpr hp1), mul_comm (1 - p) p]
  · change v.ofLp 1 * conj (v.ofLp 1) = ((1 - p : ℝ) : ℂ)
    rw [Complex.mul_conj', ← Complex.ofReal_pow, h1p]

theorem exists_rankOneTwoProj_of_pureState (P : PureState (EuclideanSpace ℂ (Fin 2))) :
    ∃ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : Circle), P = rankOneTwoProj p hp0 hp1 z := by
  rcases exists_rankOneTwoMatrix_of_pureState P with ⟨p, hp0, hp1, z, hM⟩
  exact ⟨p, hp0, hp1, z,
    pureStateMatrix_injective (hM.trans (pureStateMatrix_rankOneTwoProj hp0 hp1 z).symm)⟩

theorem exists_strict_rankOneTwoProj_of_pureState_ne
    {P : PureState (EuclideanSpace ℂ (Fin 2))} (h0 : P ≠ stdProj 2 0) (h1 : P ≠ stdProj 2 1) :
    ∃ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (z : Circle),
      P = rankOneTwoProj p hp0.le hp1.le z := by
  rcases exists_rankOneTwoProj_of_pureState P with ⟨p, hp0, hp1, z, rfl⟩
  have hne0 : p ≠ 0 := by rintro rfl; exact h1 (rankOneTwoProj_zero z)
  have hne1 : p ≠ 1 := by rintro rfl; exact h0 (rankOneTwoProj_one z)
  exact ⟨p, lt_of_le_of_ne hp0 hne0.symm, lt_of_le_of_ne hp1 hne1, z, rfl⟩

theorem re_operatorTrace_rankOneTwoProj {p₁ p₂ : ℝ} (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (z₁ z₂ : Circle) :
    ((rankOneTwoProj p₁ hp₁0 hp₁1 z₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2)) *
      (rankOneTwoProj p₂ hp₂0 hp₂1 z₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))).operatorTrace.re =
      p₁ * p₂ + (1 - p₁) * (1 - p₂) +
        2 * √(p₁ * (1 - p₁)) * √(p₂ * (1 - p₂)) * ((z₁ : ℂ) * conj (z₂ : ℂ)).re := by
  rw [rankOneTwoProj_def, rankOneTwoProj_def, coe_pureStateVec, coe_pureStateVec,
    operatorTrace_rankOne_mul_rankOne, ← RCLike.re_to_complex, RCLike.ofReal_re]
  set v₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(z₁ : ℂ) * (√p₁ : ℂ), (√(1 - p₁) : ℂ)]
  set v₂ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(z₂ : ℂ) * (√p₂ : ℂ), (√(1 - p₂) : ℂ)]
  set u : ℂ := conj (z₁ : ℂ) * (z₂ : ℂ)
  have hu_norm : ‖u‖ = 1 := by simp [u]
  have hu_re : u.re = ((z₁ : ℂ) * conj (z₂ : ℂ)).re := by
    rw [← Complex.conj_re u]; simp [u, mul_comm]
  have hin : ⟪v₁, v₂⟫_ℂ = u * (√(p₁ * p₂) : ℂ) + (√((1 - p₁) * (1 - p₂)) : ℂ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [v₁, v₂, RCLike.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    change ((z₂ : ℂ) * (√p₂ : ℂ)) * conj ((z₁ : ℂ) * (√p₁ : ℂ)) +
      (√(1 - p₂) : ℂ) * conj (√(1 - p₁) : ℂ) = _
    rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      show (z₂ : ℂ) * (√p₂ : ℂ) * (conj (z₁ : ℂ) * (√p₁ : ℂ)) =
        u * ((√p₁ * √p₂ : ℝ) : ℂ) by push_cast [u]; ring,
      ← Real.sqrt_mul hp₁0, ← Complex.ofReal_mul, ← Real.sqrt_mul (sub_nonneg.mpr hp₂1),
      mul_comm (1 - p₂) (1 - p₁)]
  rw [hin, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
  have hsq1 : Complex.normSq (u * (√(p₁ * p₂) : ℂ)) = p₁ * p₂ := by
    rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq, hu_norm, one_pow, one_mul,
      Complex.normSq_ofReal, ← sq, Real.sq_sqrt (mul_nonneg hp₁0 hp₂0)]
  have hsq2 : Complex.normSq (√((1 - p₁) * (1 - p₂)) : ℂ) = (1 - p₁) * (1 - p₂) := by
    rw [Complex.normSq_ofReal, ← sq,
      Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hp₁1) (sub_nonneg.mpr hp₂1))]
  have hcross : (u * (√(p₁ * p₂) : ℂ) * conj (√((1 - p₁) * (1 - p₂)) : ℂ)).re =
      √(p₁ * (1 - p₁)) * √(p₂ * (1 - p₂)) * ((z₁ : ℂ) * conj (z₂ : ℂ)).re := by
    rw [Complex.conj_ofReal, show u * (√(p₁ * p₂) : ℂ) * (√((1 - p₁) * (1 - p₂)) : ℂ) =
      u * ((√(p₁ * p₂) * √((1 - p₁) * (1 - p₂)) : ℝ) : ℂ) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hu_re,
      ← Real.sqrt_mul (mul_nonneg hp₁0 hp₂0),
      show p₁ * p₂ * ((1 - p₁) * (1 - p₂)) = p₁ * (1 - p₁) * (p₂ * (1 - p₂)) by ring,
      Real.sqrt_mul (mul_nonneg hp₁0 (sub_nonneg.mpr hp₁1))]
    ring
  rw [hsq1, hsq2, hcross]; ring

theorem re_operatorTrace_rankOneTwoProj_stdProj_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (z : Circle) :
    ((rankOneTwoProj p hp0 hp1 z : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2)) *
      (stdProj 2 0 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))).operatorTrace.re = p := by
  rw [← rankOneTwoProj_one z, re_operatorTrace_rankOneTwoProj]; simp

theorem re_operatorTrace_rankOneTwoProj_stdProj_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (z : Circle) :
    ((rankOneTwoProj p hp0 hp1 z : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2)) *
      (stdProj 2 1 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))).operatorTrace.re = 1 - p := by
  rw [← rankOneTwoProj_zero z, re_operatorTrace_rankOneTwoProj]; simp

end RankOneTwo

/-! ### Nonexpansive Maps and Homomorphisms on `Circle` (Lemma 2.5 & Corollary 2.6) -/

section CircleNonexpansive

private lemma circle_dist_eq (x y : Circle) : dist x y = ‖(x : ℂ) - (y : ℂ)‖ :=
  dist_eq_norm (x : ℂ) y

private def circleI : Circle :=
  ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

private lemma dist_circle_sq (z₁ z₂ : Circle) :
    dist z₁ z₂ ^ 2 = 2 - 2 * ((z₁ : ℂ) * conj (z₂ : ℂ)).re := by
  rw [circle_dist_eq z₁ z₂, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    z₁.normSq_coe, z₂.normSq_coe]
  ring

private lemma re_mul_conj_le_one (z₁ z₂ : Circle) : ((z₁ : ℂ) * conj (z₂ : ℂ)).re ≤ 1 := by
  nlinarith [sq_nonneg (dist z₁ z₂), dist_circle_sq z₁ z₂]

theorem one_le_re_mul_conj_iff (z₁ z₂ : Circle) :
    1 ≤ ((z₁ : ℂ) * conj (z₂ : ℂ)).re ↔ z₁ = z₂ := by
  constructor
  · intro h
    have hsq : dist z₁ z₂ ^ 2 ≤ 0 := by rw [dist_circle_sq]; linarith
    exact dist_le_zero.mp (by nlinarith [dist_nonneg (x := z₁) (y := z₂)])
  · rintro rfl
    rw [circle_mul_conj, Complex.one_re]

/-- A map `g : Circle → Circle` is nonexpansive if and only if it is nondecreasing in
`Re (z₁ * conj z₂)` pointwise. -/
theorem isNonexpansive_circle_iff_re (g : Circle → Circle) :
    IsNonexpansive g ↔
      ∀ z₁ z₂ : Circle, ((z₁ : ℂ) * conj (z₂ : ℂ)).re ≤ ((g z₁ : ℂ) * conj (g z₂ : ℂ)).re := by
  rw [isNonexpansive_iff]
  refine forall₂_congr fun z₁ z₂ ↦ ?_
  have h1 := dist_circle_sq z₁ z₂
  have h2 := dist_circle_sq (g z₁) (g z₂)
  constructor
  · intro h
    have hsq : dist (g z₁) (g z₂) ^ 2 ≤ dist z₁ z₂ ^ 2 := pow_le_pow_left₀ dist_nonneg h 2
    linarith
  · intro h
    have hsq : dist (g z₁) (g z₂) ^ 2 ≤ dist z₁ z₂ ^ 2 := by linarith
    nlinarith [dist_nonneg (x := g z₁) (y := g z₂), dist_nonneg (x := z₁) (y := z₂)]

private lemma dist_circle_mul_left (u a b : Circle) : dist (u * a) (u * b) = dist a b := by
  rw [circle_dist_eq (u * a) (u * b), circle_dist_eq a b,
    Circle.coe_mul, Circle.coe_mul, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]

private lemma isometry_circle_mul_left (u : Circle) : Isometry fun z : Circle ↦ u * z :=
  isometry_iff_dist_eq.mpr fun a b ↦ dist_circle_mul_left u a b

private lemma isNonexpansive_circle_comp_mul {g : Circle → Circle} (hg : IsNonexpansive g)
    (u v : Circle) : IsNonexpansive fun z : Circle ↦ u * g (v * z) :=
  (isNonexpansive_iff _).mpr fun x y ↦ by
    rw [dist_circle_mul_left]
    exact ((isNonexpansive_iff g).mp hg (v * x) (v * y)).trans_eq (dist_circle_mul_left v x y)

private lemma circle_exp_re_im (t : ℝ) :
    (Circle.exp t : ℂ).re = Real.cos t ∧ (Circle.exp t : ℂ).im = Real.sin t := by
  rw [Circle.coe_exp, Complex.exp_mul_I]
  exact ⟨by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im],
    by simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]⟩

theorem circle_ne_neg_one_mem_slitPlane {w : Circle} (hw : w ≠ -1) :
    (w : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun hpi ↦ hw ?_, w.coe_ne_zero⟩
  apply Circle.coe_injective
  have h := Complex.arg_eq_pi_iff.mp hpi
  have hnorm : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using w.normSq_coe
  rw [h.2, zero_pow two_ne_zero, add_zero] at hnorm
  exact Complex.ext (by simp; nlinarith [h.1]) (by simp [h.2])

private lemma circle_im_zero_cases {w : Circle} (hw : (w : ℂ).im = 0) : w = 1 ∨ w = -1 := by
  have hn := w.normSq_coe
  rw [Complex.normSq_apply, hw] at hn
  rcases mul_eq_zero.mp (show ((w : ℂ).re - 1) * ((w : ℂ).re + 1) = 0 by linarith) with h | h
  · exact Or.inl (Circle.ext (Complex.ext (by simp; linarith) (by simp [hw])))
  · exact Or.inr (Circle.ext (Complex.ext (by simp; linarith) (by simp [hw])))

private lemma circle_im_pos_iff_mem_exp_Ioo (z : Circle) :
    0 < (z : ℂ).im ↔ z ∈ Circle.exp '' Set.Ioo 0 Real.pi := by
  constructor
  · intro him
    have hnonneg : 0 ≤ (z : ℂ).arg := Complex.arg_nonneg_iff.mpr him.le
    have hne0 : (z : ℂ).arg ≠ 0 := fun h0 ↦ him.ne' (Complex.arg_eq_zero_iff.mp h0).2
    have hnepi : (z : ℂ).arg ≠ Real.pi := fun hpi ↦ him.ne' (Complex.arg_eq_pi_iff.mp hpi).2
    exact ⟨(z : ℂ).arg, ⟨lt_of_le_of_ne hnonneg hne0.symm,
      lt_of_le_of_ne (Complex.arg_le_pi _) hnepi⟩, Circle.exp_arg z⟩
  · rintro ⟨t, ⟨ht0, htpi⟩, rfl⟩
    rw [(circle_exp_re_im t).2]
    exact Real.sin_pos_of_pos_of_lt_pi ht0 htpi

private lemma circle_im_neg_iff_mem_exp_Ioo (z : Circle) :
    (z : ℂ).im < 0 ↔ z ∈ Circle.exp '' Set.Ioo (-Real.pi) 0 := by
  constructor
  · intro him
    exact ⟨(z : ℂ).arg, ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.mpr him⟩, Circle.exp_arg z⟩
  · rintro ⟨t, ⟨htpi, ht0⟩, rfl⟩
    rw [(circle_exp_re_im t).2]
    have hsin : 0 < Real.sin (-t) := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr ht0) (by linarith)
    rw [Real.sin_neg] at hsin
    linarith

private lemma circle_cases_surjective {g : Circle → Circle} (hg : IsNonexpansive g)
    (hsurj : Function.Surjective g) :
    (∃ c : Circle, ∀ z : Circle, g z = c * z) ∨
      (∃ c : Circle, ∀ z : Circle, g z = c * z⁻¹) := by
  have hbi := PaperLib.Metric.bijective_isometry_of_surjective_nonexpansive_of_totallyBounded
    (CompactSpace.isCompact_univ.totallyBounded) hsurj ((isNonexpansive_iff g).mp hg)
  let h : Circle → Circle := fun z ↦ (g 1)⁻¹ * g z
  have h_isom : Isometry h := (isometry_circle_mul_left (g 1)⁻¹).comp hbi.2
  have h1 : h 1 = 1 := by simp [h]
  have h_re : ∀ z : Circle, (h z : ℂ).re = (z : ℂ).re := fun z ↦ by
    have hsq := congrArg (· ^ 2) (h_isom.dist_eq z 1)
    rw [h1, dist_circle_sq, dist_circle_sq] at hsq
    simp only [Circle.coe_one, map_one, mul_one] at hsq
    linarith
  have hic_re : (h circleI : ℂ).re = 0 := by rw [h_re]; rfl
  have hic_im_sq : (h circleI : ℂ).im ^ 2 = 1 := by
    have hn := (h circleI).normSq_coe
    rw [Complex.normSq_apply, hic_re] at hn
    linarith
  have hic_cases : h circleI = circleI ∨ h circleI = -circleI := by
    rcases mul_eq_zero.mp (show ((h circleI : ℂ).im - 1) * ((h circleI : ℂ).im + 1) = 0 by
        linarith) with hpos | hneg
    · exact Or.inl (Circle.ext (Complex.ext (by rw [hic_re]; rfl)
        (by change (h circleI : ℂ).im = 1; linarith)))
    · exact Or.inr (Circle.ext (Complex.ext
        (by rw [Circle.coe_neg, hic_re]; change (0 : ℝ) = -(circleI : ℂ).re; simp [circleI])
        (by rw [Circle.coe_neg]; change (h circleI : ℂ).im = -1; linarith)))
  rcases hic_cases with hic | hic
  · refine Or.inl ⟨g 1, fun z ↦ ?_⟩
    have hsq := congrArg (· ^ 2) (h_isom.dist_eq z circleI)
    rw [hic, dist_circle_sq, dist_circle_sq] at hsq
    have hmul : ∀ w : Circle, ((w : ℂ) * conj (circleI : ℂ)).re = (w : ℂ).im := fun w ↦ by
      simp [circleI, Complex.mul_re]
    rw [hmul, hmul] at hsq
    have hhz : h z = z := Circle.ext (Complex.ext (h_re z) (by linarith))
    calc g z = g 1 * h z := by simp [h]
      _ = g 1 * z := by rw [hhz]
  · refine Or.inr ⟨g 1, fun z ↦ ?_⟩
    have hsq := congrArg (· ^ 2) (h_isom.dist_eq z circleI)
    rw [hic, dist_circle_sq, dist_circle_sq] at hsq
    have hmul1 : ((h z : ℂ) * conj ((-circleI : Circle) : ℂ)).re = -(h z : ℂ).im := by
      rw [Circle.coe_neg]; simp [circleI, Complex.mul_re]
    have hmul2 : ((z : ℂ) * conj (circleI : ℂ)).re = (z : ℂ).im := by
      simp [circleI, Complex.mul_re]
    rw [hmul1, hmul2] at hsq
    have hhz : h z = z⁻¹ := Circle.ext (by
      rw [Circle.coe_inv_eq_conj]; exact Complex.ext (h_re z) (by simp; linarith))
    calc g z = g 1 * h z := by simp [h]
      _ = g 1 * z⁻¹ := by rw [hhz]

private lemma preconnected_split_eq_or_inv {k : Circle → Circle} (hk_cont : Continuous k)
    {U : Set Circle} (hU_conn : IsPreconnected U) (hU_im : ∀ w ∈ U, (w : ℂ).im ≠ 0)
    (hk_cases : ∀ w : Circle, k w = w ∨ k w = w⁻¹) :
    U ⊆ {w : Circle | k w = w} ∨ U ⊆ {w : Circle | k w = w⁻¹} := by
  refine isPreconnected_iff_subset_of_disjoint_closed.mp hU_conn
    {w : Circle | k w = w} {w : Circle | k w = w⁻¹}
    (isClosed_eq hk_cont continuous_id) (isClosed_eq hk_cont continuous_inv)
    (fun w _ ↦ hk_cases w) ?_
  ext w
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hwU h1 h2
  have him := congrArg Complex.im (show (w : ℂ) = conj (w : ℂ) by
    rw [← Circle.coe_inv_eq_conj, ← h2, h1])
  simp only [Complex.conj_im] at him
  exact hU_im w hwU (by linarith)

/-- Characterization of the closed half-circle centered at `c : Circle`. -/
theorem closedHalfCircle_eq_exp_image (c : Circle) :
    {w : Circle | 0 ≤ ((w : ℂ) * conj (c : ℂ)).re} =
      Circle.exp '' Set.Icc ((c : ℂ).arg - Real.pi / 2) ((c : ℂ).arg + Real.pi / 2) := by
  ext w
  constructor
  · intro hw
    let u : Circle := w * c⁻¹
    have hu_re : 0 ≤ (u : ℂ).re := by
      simpa [u, Circle.coe_mul, Circle.coe_inv_eq_conj] using hw
    have harg := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hu_re)
    refine ⟨(c : ℂ).arg + (u : ℂ).arg, ⟨by linarith, by linarith⟩, ?_⟩
    rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg]
    simp [u]
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have hdiff : Circle.exp t * c⁻¹ = Circle.exp (t - (c : ℂ).arg) := by
      conv_lhs => rw [← Circle.exp_arg c, ← Circle.exp_neg, ← Circle.exp_add]
      ring_nf
    have hre : ((Circle.exp t : ℂ) * conj (c : ℂ)).re = Real.cos (t - (c : ℂ).arg) := by
      rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, hdiff, (circle_exp_re_im _).1]
    change 0 ≤ ((Circle.exp t : ℂ) * conj (c : ℂ)).re
    rw [hre]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩

private lemma circle_cases_not_surj {g : Circle → Circle} (hg : IsNonexpansive g)
    (hsurj : ¬ Function.Surjective g) :
    ∃ c : Circle, ∀ z : Circle, 0 ≤ ((g z : ℂ) * conj (c : ℂ)).re := by
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Circle, w₀ ∉ Set.range g := by
    by_contra h; push Not at h; exact hsurj h
  let h : Circle → Circle := fun z ↦ (-w₀)⁻¹ * g z
  have hh_ne : IsNonexpansive h := isNonexpansive_circle_comp_mul hg (-w₀)⁻¹ 1 |> fun hh ↦
    (isNonexpansive_iff h).mpr fun x y ↦ by simpa [h] using (isNonexpansive_iff _).mp hh x y
  have hh_not_neg1 : ∀ z : Circle, h z ≠ -1 := fun z hz ↦ hw₀ ⟨z, by
    calc g z = (-w₀) * h z := by simp [h]
      _ = (-w₀) * (-1) := by rw [hz]
      _ = w₀ := by simp⟩
  let θ : Circle → ℝ := fun z ↦ Complex.arg (h z : ℂ)
  have hcoe : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val
  have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun z ↦
    ((Complex.continuousAt_arg (circle_ne_neg_one_mem_slitPlane (hh_not_neg1 z))).comp
      (hcoe.continuousAt (x := h z))).comp (hh_ne.continuous.continuousAt (x := z))
  have hrange_comp : IsCompact (Set.range θ) := isCompact_range hθ_cont
  have hrange_conn : IsConnected (Set.range θ) := isConnected_range hθ_cont
  let a : ℝ := sInf (Set.range θ)
  let b : ℝ := sSup (Set.range θ)
  have ha_mem : a ∈ Set.range θ := hrange_comp.sInf_mem (Set.range_nonempty θ)
  have hb_mem : b ∈ Set.range θ := hrange_comp.sSup_mem (Set.range_nonempty θ)
  have hrange_eq : Set.range θ = Set.Icc a b := Set.Subset.antisymm
    (fun _ hy ↦ ⟨csInf_le hrange_comp.bddBelow hy, le_csSup hrange_comp.bddAbove hy⟩)
    (hrange_conn.isPreconnected.Icc_subset ha_mem hb_mem)
  by_cases hlen : b - a ≤ Real.pi
  · let c₀ : Circle := Circle.exp ((a + b) / 2)
    refine ⟨(-w₀) * c₀, fun z ↦ ?_⟩
    have hz_mem : θ z ∈ Set.Icc a b := hrange_eq ▸ ⟨z, rfl⟩
    have hre_cos : ((h z : ℂ) * conj (c₀ : ℂ)).re = Real.cos (θ z - (a + b) / 2) := by
      have hexp : h z * c₀⁻¹ = Circle.exp (θ z - (a + b) / 2) := by
        dsimp only [c₀]
        rw [← Circle.exp_arg (h z), ← Circle.exp_neg, ← Circle.exp_add, sub_eq_add_neg]
      rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, hexp, (circle_exp_re_im _).1]
    have hgz : ((g z : ℂ) * conj (((-w₀) * c₀ : Circle) : ℂ)).re =
        ((h z : ℂ) * conj (c₀ : ℂ)).re := by
      have h1 : g z * ((-w₀) * c₀)⁻¹ = h z * c₀⁻¹ := by simp [h, mul_comm, mul_assoc]
      simpa only [← Circle.coe_inv_eq_conj, ← Circle.coe_mul] using
        congrArg (fun u : Circle ↦ (u : ℂ).re) h1
    rw [hgz, hre_cos]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hz_mem.1], by linarith [hz_mem.2]⟩
  · push Not at hlen
    rcases ha_mem with ⟨z₁, hz₁⟩
    rcases (show a + Real.pi ∈ Set.range θ from
      hrange_eq ▸ ⟨by linarith [Real.pi_pos], by linarith⟩) with ⟨z₃, hz₃⟩
    have hhz₃ : h z₃ = -h z₁ := by
      rw [← Circle.exp_arg (h z₃), ← Circle.exp_arg (h z₁)]
      change Circle.exp (θ z₃) = -Circle.exp (θ z₁)
      rw [hz₃, hz₁, Circle.exp_add]
      exact Circle.ext (by
        rw [Circle.coe_mul, Circle.coe_neg, Circle.coe_exp, Circle.coe_exp, Complex.exp_pi_mul_I]
        ring)
    have hz₃_eq : z₃ = -z₁ := by
      have hle := (isNonexpansive_circle_iff_re h).mp hh_ne z₃ z₁
      rw [hhz₃, Circle.coe_neg, neg_mul, Complex.neg_re, circle_mul_conj, Complex.one_re] at hle
      have h1 : 1 ≤ (((-z₃ : Circle) : ℂ) * conj (z₁ : ℂ)).re := by
        rw [Circle.coe_neg, neg_mul, Complex.neg_re]; linarith
      exact neg_eq_iff_eq_neg.mp ((one_le_re_mul_conj_iff (-z₃) z₁).mp h1)
    let k : Circle → Circle := fun z ↦ (h z₁)⁻¹ * h (z₁ * z)
    have hk_ne : IsNonexpansive k := isNonexpansive_circle_comp_mul hh_ne (h z₁)⁻¹ z₁
    have hk1 : k 1 = 1 := by simp [k]
    have hkm1 : k (-1) = -1 := by
      have h1 : z₁ * (-1) = z₃ := by rw [hz₃_eq]; simp
      simp [k, h1, hhz₃]
    have hk_re : ∀ z : Circle, (k z : ℂ).re = (z : ℂ).re := fun z ↦ by
      have h1 := (isNonexpansive_circle_iff_re k).mp hk_ne z 1
      have h2 := (isNonexpansive_circle_iff_re k).mp hk_ne z (-1)
      simp only [hk1, hkm1, Circle.coe_one, Circle.coe_neg, map_one, map_neg, mul_one, mul_neg,
        Complex.neg_re] at h1 h2
      linarith
    have hk_cases : ∀ z : Circle, k z = z ∨ k z = z⁻¹ := fun z ↦ by
      have hn1 := (k z).normSq_coe; have hn2 := z.normSq_coe
      rw [Complex.normSq_apply, hk_re z] at hn1; rw [Complex.normSq_apply] at hn2
      rcases mul_eq_zero.mp (show ((k z : ℂ).im - (z : ℂ).im) *
          ((k z : ℂ).im + (z : ℂ).im) = 0 by linarith) with hp | hm
      · exact Or.inl (Circle.ext (Complex.ext (hk_re z) (by linarith)))
      · exact Or.inr (Circle.ext (by
          rw [Circle.coe_inv_eq_conj]; exact Complex.ext (hk_re z) (by simp; linarith)))
    have hUpos_split := preconnected_split_eq_or_inv (U := {w : Circle | 0 < (w : ℂ).im})
      hk_ne.continuous
      (by rw [show {w : Circle | 0 < (w : ℂ).im} = Circle.exp '' Set.Ioo 0 Real.pi from
        Set.ext circle_im_pos_iff_mem_exp_Ioo]
          exact isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn)
      (fun _ hw ↦ ne_of_gt hw) hk_cases
    have hUneg_split := preconnected_split_eq_or_inv (U := {w : Circle | (w : ℂ).im < 0})
      hk_ne.continuous
      (by rw [show {w : Circle | (w : ℂ).im < 0} = Circle.exp '' Set.Ioo (-Real.pi) 0 from
        Set.ext circle_im_neg_iff_mem_exp_Ioo]
          exact isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn)
      (fun _ hw ↦ ne_of_lt hw) hk_cases
    have hk_surj_contra : (∀ w : Circle, k w = w) ∨ (∀ w : Circle, k w = w⁻¹) → False := by
      intro hk_all; apply hsurj; intro y
      let target : Circle := (h z₁)⁻¹ * ((-w₀)⁻¹ * y)
      rcases hk_all with hkid | hkinv
      · refine ⟨z₁ * target, ?_⟩
        have hk_val := congrArg (fun u ↦ h z₁ * u) (hkid target)
        simp only [k, mul_inv_cancel_left] at hk_val
        calc g (z₁ * target) = (-w₀) * h (z₁ * target) := by simp [h]
          _ = (-w₀) * (h z₁ * target) := by rw [hk_val]
          _ = y := by simp [target]
      · refine ⟨z₁ * target⁻¹, ?_⟩
        have hk_val := congrArg (fun u ↦ h z₁ * u) (hkinv target⁻¹)
        simp only [k, mul_inv_cancel_left, inv_inv] at hk_val
        calc g (z₁ * target⁻¹) = (-w₀) * h (z₁ * target⁻¹) := by simp [h]
          _ = (-w₀) * (h z₁ * target) := by rw [hk_val]
          _ = y := by simp [target]
    have him_re : ∀ (s z : Circle),
        ((g z : ℂ) * conj (((-w₀) * (h z₁ * s) : Circle) : ℂ)).re =
          (k (z₁⁻¹ * z) : ℂ).re * (s : ℂ).re + (k (z₁⁻¹ * z) : ℂ).im * (s : ℂ).im := by
      intro s z
      have hp : g z * ((-w₀) * (h z₁ * s))⁻¹ = k (z₁⁻¹ * z) * s⁻¹ := by
        dsimp only [k, h]; group; simp only [mul_comm, mul_left_comm, mul_assoc]
      rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, hp, Circle.coe_mul,
        Circle.coe_inv_eq_conj, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rcases hUpos_split with hpos_id | hpos_inv <;> rcases hUneg_split with hneg_id | hneg_inv
    · exfalso; apply hk_surj_contra; refine Or.inl fun w ↦ ?_
      rcases lt_trichotomy (w : ℂ).im 0 with hlt | heq | hgt
      · exact hneg_id hlt
      · rcases circle_im_zero_cases heq with rfl | rfl <;> [exact hk1; exact hkm1]
      · exact hpos_id hgt
    · refine ⟨(-w₀) * (h z₁ * circleI), fun z ↦ ?_⟩
      rw [him_re]; simp only [circleI, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add]
      rcases lt_trichotomy (z₁⁻¹ * z : Circle).val.im 0 with hlt | heq | hgt
      · rw [hneg_inv hlt, Circle.coe_inv_eq_conj, Complex.conj_im]; linarith
      · rcases circle_im_zero_cases heq with he | he <;> [rw [he, hk1]; rw [he, hkm1]] <;> simp
      · rw [hpos_id hgt]; exact hgt.le
    · refine ⟨(-w₀) * (h z₁ * (-circleI)), fun z ↦ ?_⟩
      rw [him_re, Circle.coe_neg]
      simp only [circleI, Complex.neg_re, Complex.I_re, neg_zero, mul_zero, Complex.neg_im,
        Complex.I_im, mul_neg, mul_one, zero_add]
      rcases lt_trichotomy (z₁⁻¹ * z : Circle).val.im 0 with hlt | heq | hgt
      · rw [hneg_id hlt]; linarith
      · rcases circle_im_zero_cases heq with he | he <;> [rw [he, hk1]; rw [he, hkm1]] <;> simp
      · rw [hpos_inv hgt, Circle.coe_inv_eq_conj, Complex.conj_im]; linarith
    · exfalso; apply hk_surj_contra; refine Or.inr fun w ↦ ?_
      rcases lt_trichotomy (w : ℂ).im 0 with hlt | heq | hgt
      · exact hneg_inv hlt
      · rcases circle_im_zero_cases heq with rfl | rfl <;> simp [hk1, hkm1]
      · exact hpos_inv hgt

/-- Every nonexpansive map `g : Circle → Circle` is either multiplication `z ↦ c * z`,
conjugate-multiplication `z ↦ c * z⁻¹`, or maps into a compact connected subset of a closed
half-circle. -/
theorem isNonexpansive_circle_cases {g : Circle → Circle} (hg : IsNonexpansive g) :
    (∃ c : Circle, ∀ z : Circle, g z = c * z) ∨
      (∃ c : Circle, ∀ z : Circle, g z = c * z⁻¹) ∨
      (IsCompact (Set.range g) ∧ IsConnected (Set.range g) ∧
        ∃ c : Circle, ∀ z : Circle, 0 ≤ ((g z : ℂ) * conj (c : ℂ)).re) := by
  by_cases hsurj : Function.Surjective g
  · rcases circle_cases_surjective hg hsurj with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨isCompact_range hg.continuous, isConnected_range hg.continuous,
      circle_cases_not_surj hg hsurj⟩)

/-- A nonexpansive multiplicative map `g : Circle → Circle` is either `id`, `Inv.inv`
(`z ↦ z⁻¹`), or constantly `1`. -/
theorem isNonexpansive_circle_hom_cases {g : Circle → Circle} (hg : IsNonexpansive g)
    (hmul : ∀ z w : Circle, g (z * w) = g z * g w) :
    (∀ z : Circle, g z = z) ∨ (∀ z : Circle, g z = z⁻¹) ∨ (∀ z : Circle, g z = 1) := by
  classical
  have hg1 : g 1 = 1 := by
    have h := hmul 1 1; rw [one_mul] at h
    exact mul_left_cancel (a := g 1) (by simpa using h.symm)
  have hg_pow : ∀ (u : Circle) (m : ℕ), g (u ^ m) = g u ^ m := fun u m ↦ by
    induction m with
    | zero => simp [hg1]
    | succ m ih => rw [pow_succ, hmul, ih, pow_succ]
  have hg_inv : ∀ u : Circle, g u⁻¹ = (g u)⁻¹ := fun u ↦
    eq_inv_of_mul_eq_one_right (by rw [← hmul, mul_inv_cancel, hg1])
  rcases isNonexpansive_circle_cases hg with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨_, hconn, c, hc⟩
  · have hc1 : c = 1 := by simpa [hg1] using (hc 1).symm
    exact Or.inl fun z ↦ by rw [hc z, hc1, one_mul]
  · have hc1 : c = 1 := by simpa [hg1] using (hc 1).symm
    exact Or.inr (Or.inl fun z ↦ by rw [hc z, hc1, one_mul])
  · refine Or.inr (Or.inr fun z ↦ ?_)
    by_contra hne
    have h_u : ∃ u ∈ Set.range g, (1 / 2 : ℝ) ≤ (u : ℂ).re ∧ (u : ℂ).re < 1 := by
      have hz_lt : (g z : ℂ).re < 1 := by
        have hle : (g z : ℂ).re ≤ 1 := by
          simpa [Circle.coe_one] using re_mul_conj_le_one (g z) 1
        refine lt_of_le_of_ne hle fun heq ↦ hne ?_
        exact (one_le_re_mul_conj_iff (g z) 1).mp (by simp [Circle.coe_one, heq])
      by_cases hhalf : (1 / 2 : ℝ) ≤ (g z : ℂ).re
      · exact ⟨g z, ⟨z, rfl⟩, hhalf, hz_lt⟩
      · push Not at hhalf
        let reFun : Circle → ℝ := fun w ↦ (w : ℂ).re
        have hre_cont : Continuous reFun :=
          Complex.continuous_re.comp (continuous_subtype_val : Continuous ((↑) : Circle → ℂ))
        have hre_conn := hconn.isPreconnected.image reFun hre_cont.continuousOn
        have h1_mem : (1 : ℝ) ∈ reFun '' Set.range g :=
          ⟨1, ⟨1, hg1⟩, by simp [reFun, Circle.coe_one]⟩
        have hsub := hre_conn.Icc_subset ⟨g z, ⟨z, rfl⟩, rfl⟩ h1_mem
        obtain ⟨u, hu_mem, hu_re⟩ := hsub ⟨hhalf.le, by norm_num⟩
        exact ⟨u, hu_mem, by simp [reFun, hu_re], by norm_num [reFun, hu_re]⟩
    rcases h_u with ⟨u, ⟨w, rfl⟩, hu_half, hu_lt⟩
    have hu_ne1 : g w ≠ 1 := fun h1 ↦ by simp [h1] at hu_lt
    have harg_abs : |(g w : ℂ).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
    have harg_ne0 : (g w : ℂ).arg ≠ 0 := fun h0 ↦ hu_ne1 (Circle.arg_eq_zero.mp h0)
    have hnepi : (g w : ℂ).arg ≠ Real.pi := fun hpi ↦ by
      rw [hpi, abs_of_pos Real.pi_pos] at harg_abs; linarith [Real.pi_pos]
    let v : Circle := if 0 < (g w : ℂ).arg then g w else (g w)⁻¹
    let w' : Circle := if 0 < (g w : ℂ).arg then w else w⁻¹
    have hv_eq : g w' = v := by
      dsimp only [v, w']; split_ifs <;> [rfl; exact hg_inv w]
    have hv_pos : 0 < (v : ℂ).arg := by
      dsimp only [v]; split_ifs with hpos
      · exact hpos
      · rw [Circle.coe_inv_eq_conj, Complex.arg_conj, ite_eq_right_iff.mpr (fun h ↦ absurd h hnepi)]
        exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) harg_ne0)
    have hv_lt : (v : ℂ).arg < Real.pi / 2 := by
      dsimp only [v]; split_ifs with hpos
      · exact (abs_lt.mp harg_abs).2
      · rw [Circle.coe_inv_eq_conj, Complex.arg_conj, ite_eq_right_iff.mpr (fun h ↦ absurd h hnepi)]
        linarith [(abs_lt.mp harg_abs).1]
    set θ : ℝ := (v : ℂ).arg
    set t : ℝ := ((-c : Circle) : ℂ).arg + 2 * Real.pi
    have hnum_pos : 0 < (t - Real.pi / 2) / θ :=
      div_pos (by linarith [Complex.neg_pi_lt_arg ((-c : Circle) : ℂ), Real.pi_pos]) hv_pos
    let m : ℕ := Nat.floor ((t - Real.pi / 2) / θ) + 1
    have hmθ_gt : t - Real.pi / 2 < (m : ℝ) * θ := (div_lt_iff₀ hv_pos).mp (by
      simp only [m, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _)
    have hmθ_le : (m : ℝ) * θ ≤ t - Real.pi / 2 + θ := by
      have hm_le : (m : ℝ) ≤ (t - Real.pi / 2) / θ + 1 := by
        simp only [m, Nat.cast_add, Nat.cast_one]; linarith [Nat.floor_le hnum_pos.le]
      have h1 := mul_le_mul_of_nonneg_right hm_le hv_pos.le
      rwa [add_mul, div_mul_cancel₀ _ hv_pos.ne', one_mul] at h1
    have hre_neg : ((v ^ m : ℂ) * conj (c : ℂ)).re < 0 := by
      have hexp_vm : Circle.exp ((m : ℝ) * θ - t) = -(v ^ m * c⁻¹) := by
        rw [Circle.exp_sub, Circle.exp_natCast_mul, Circle.exp_arg,
          show Circle.exp t = -c by dsimp only [t]; rw [Circle.exp_add_two_pi, Circle.exp_arg]]
        apply Circle.ext; simp [div_eq_mul_inv]
      have hcos := Real.cos_pos_of_mem_Ioo
        (⟨by linarith, by linarith⟩ : (m : ℝ) * θ - t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
      have h1 : (Circle.exp ((m : ℝ) * θ - t) : ℂ).re = Real.cos ((m : ℝ) * θ - t) :=
        (circle_exp_re_im _).1
      have h2 : (Circle.exp ((m : ℝ) * θ - t) : ℂ).re = -((v ^ m : ℂ) * conj (c : ℂ)).re := by
        rw [hexp_vm, Circle.coe_neg, Circle.coe_mul, Circle.coe_pow, Circle.coe_inv_eq_conj,
          Complex.neg_re]
      linarith
    have hle := hc (w' ^ m)
    rw [hg_pow, hv_eq] at hle
    exact not_le_of_gt hre_neg hle

/-- A nonexpansive monoid homomorphism `g : Circle →* Circle` is either `id`, `Inv.inv`
(`z ↦ z⁻¹`), or constantly `1`. -/
theorem isNonexpansive_circle_monoidHom_cases (g : Circle →* Circle) (hg : IsNonexpansive g) :
    (∀ z : Circle, g z = z) ∨ (∀ z : Circle, g z = z⁻¹) ∨ (∀ z : Circle, g z = 1) :=
  isNonexpansive_circle_hom_cases hg (fun z w ↦ g.map_mul z w)

end CircleNonexpansive

end Papers.arxiv_2305_05123
