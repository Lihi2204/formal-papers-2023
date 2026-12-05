module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangmin Jiao, "Optimal Solutions of
   Well-Posed Linear Systems via Low-Precision Right-Preconditioned GMRES with Forward and
   Backward Stabilization", arXiv:2303.04251, https://arxiv.org/abs/2303.04251. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04251.WellPosednessAndICN
public import Papers.arxiv_2303_04251.PollutionNeumann

import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Pollution Condition Numbers and Correlation Regimes

Formalization of Section 2.3 (`def:ecn`, `eq:intemediate-cond`, `thm:cond-num-relation`, and
`def:correlation`) of Xiangmin Jiao, *Optimal Solutions of Well-Posed Linear Systems via
Low-Precision Right-Preconditioned GMRES with Forward and Backward Stabilization*
(`arXiv:2303.04251v1`) over `RCLike` scalar fields (`ℝ` and `ℂ`) under standard Lean axioms:

1. **Pollution condition numbers (`thm:cond-num-relation`)**: pointwise upper bounds on
   `intermediatePollutionRatio` and `pollutionRatio`, rank-one attainment lower bounds via the
   top right singular vector of `A⁻¹`, and equality of `pollutionCondNumber A b`,
   `intermediatePollutionCondNumber A b`, and `linearIntrinsicCondRhs A b` for nonsingular `A`
   and `b ≠ 0`.
2. **Correlation regimes hierarchy (`def:correlation`)**: strong correlation implies weak
   correlation when `1 =o κ(A)` (or `κ(A) → ∞`), weak correlation and uncorrelation are disjoint
   whenever `κ(A) * εw` is frequently nonzero, and explicit `2 × 2` sequences separate all three
   regimes.

## Main declarations

- `Papers.«arxiv-2303.04251».intermediatePollutionRatio_le_of_norm_lt_one`,
  `Papers.«arxiv-2303.04251».pollutionRatio_le_of_norm_lt_one`
- `Papers.«arxiv-2303.04251».hasIntermediatePollutionCondNumber_of_isUnit`,
  `Papers.«arxiv-2303.04251».hasPollutionCondNumber_of_isUnit`,
  `Papers.«arxiv-2303.04251».condNumRelation`
- `Papers.«arxiv-2303.04251».isWeaklyCorrelated_of_isStronglyCorrelated`,
  `Papers.«arxiv-2303.04251».isWeaklyCorrelated_of_isStronglyCorrelated_of_tendsto`,
  `Papers.«arxiv-2303.04251».not_isWeaklyCorrelated_and_isUncorrelated`,
  `Papers.«arxiv-2303.04251».not_isWeaklyCorrelated_and_isUncorrelated_of_pos`,
  `Papers.«arxiv-2303.04251».correlationRegimes_separation_twoByTwo`

## Source correspondence

- `fbsmr.tex` (`arXiv:2303.04251v1`):
  - `\label{def:ecn}`, `\label{eq:intemediate-cond}`, `\label{thm:cond-num-relation}`
    (lines 749–792): `intermediatePollutionRatio_le_of_norm_lt_one`,
    `pollutionRatio_le_of_norm_lt_one`, `hasIntermediatePollutionCondNumber_of_isUnit`,
    `hasPollutionCondNumber_of_isUnit`, `condNumRelation`.
  - `\label{def:correlation}` (lines 795–800):
    `isWeaklyCorrelated_of_isStronglyCorrelated`,
    `isWeaklyCorrelated_of_isStronglyCorrelated_of_tendsto`,
    `not_isWeaklyCorrelated_and_isUncorrelated`,
    `not_isWeaklyCorrelated_and_isUncorrelated_of_pos`,
    `correlationRegimes_separation_twoByTwo`.
-/

public section

namespace Papers.arxiv_2303_04251

open Matrix Filter
open scoped Matrix.Norms.L2Operator InnerProductSpace Asymptotics Topology

/-! ### Section 2.3b: Pollution condition numbers and `thm:cond-num-relation` -/

section PollutionConditionNumbers

private lemma toEuclideanLin_mul_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A B : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) :=
  WithLp.ofLp_injective 2
    (by change (A * B) *ᵥ v.ofLp = A *ᵥ (B *ᵥ v.ofLp); rw [mulVec_mulVec])

private lemma toEuclideanLin_one_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (v : EuclideanSpace 𝕜 (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) 𝕜).toEuclideanLin v = v :=
  WithLp.ofLp_injective 2
    (by change (1 : Matrix (Fin n) (Fin n) 𝕜) *ᵥ v.ofLp = v.ofLp; simp)

private lemma norm_toEuclideanLin_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) :
    ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
  have h := A.l2_opNorm_mulVec v
  have heq : (EuclideanSpace.equiv (Fin n) 𝕜).symm (A *ᵥ v.ofLp) = A.toEuclideanLin v := rfl
  rwa [heq] at h

private lemma toEuclideanLin_inv_self {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) (v : EuclideanSpace 𝕜 (Fin n)) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply,
    mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), toEuclideanLin_one_apply]

private lemma l2_opNorm_pos_of_isUnit {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) : 0 < ‖A‖ ∧ 0 < ‖A⁻¹‖ := by
  have h1le : 1 ≤ ‖A‖ * ‖A⁻¹‖ := A.l2CondNumber_def ▸ one_le_l2CondNumber hA
  refine ⟨?_, ?_⟩ <;> by_contra hle
  · rw [le_antisymm (not_lt.mp hle) (norm_nonneg A), zero_mul] at h1le; linarith
  · rw [le_antisymm (not_lt.mp hle) (norm_nonneg A⁻¹), mul_zero] at h1le; linarith

private lemma isUnit_one_add_and_inv_norm_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : ‖M‖ < 1) :
    IsUnit (1 + M) ∧ ‖(1 + M)⁻¹‖ ≤ 1 / (1 - ‖M‖) := by
  have hone : ‖(1 : Matrix (Fin n) (Fin n) 𝕜)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  have hle1 : ‖(1 : Matrix (Fin n) (Fin n) 𝕜)‖ * ‖M‖ ≤ ‖M‖ :=
    mul_le_of_le_one_left (norm_nonneg M) hone
  have h1 : ‖(1 : Matrix (Fin n) (Fin n) 𝕜)⁻¹‖ * ‖M‖ < 1 := by
    rw [inv_one]; exact hle1.trans_lt hM
  obtain ⟨hu, hle⟩ := Matrix.isUnit_add_and_l2_opNorm_inv_le isUnit_one h1
  refine ⟨hu, hle.trans ?_⟩
  rw [inv_one]
  exact div_le_div₀ zero_le_one hone (sub_pos.mpr hM) (by linarith)

private lemma inv_toEuclideanLin_b_ne_zero {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {b : EuclideanSpace 𝕜 (Fin n)}
    (hb : b ≠ 0) : A⁻¹.toEuclideanLin b ≠ 0 := fun h0 ↦ hb (by
  have := congr_arg A.toEuclideanLin h0
  rwa [toEuclideanLin_inv_self hA, map_zero] at this)

private lemma exists_unit_outerProd_matrix {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (u v : EuclideanSpace 𝕜 (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ E : Matrix (Fin n) (Fin n) 𝕜,
      ‖E‖ = 1 ∧ ∀ w, E.toEuclideanLin w = ⟪v, w⟫_𝕜 • u := by
  let E : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i j ↦ u.ofLp i * star (v.ofLp j)
  have hact : ∀ w : EuclideanSpace 𝕜 (Fin n), E.toEuclideanLin w = ⟪v, w⟫_𝕜 • u := fun w ↦ by
    apply WithLp.ofLp_injective 2; ext i
    change (E *ᵥ w.ofLp) i = (⟪v, w⟫_𝕜 • u).ofLp i
    rw [Matrix.mulVec, dotProduct]
    simp only [E, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hle : ‖E‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    rw [Matrix.toEuclideanCLM_apply, hact w, norm_smul, hu, mul_one, one_mul]
    simpa [hv] using norm_inner_le_norm v w
  have hge : 1 ≤ ‖E‖ := by
    have hnorm_v : ‖E.toEuclideanLin v‖ = 1 := by
      simp [hact v, inner_self_eq_norm_sq_to_K, hv, hu]
    have h1 := norm_toEuclideanLin_le E v
    rwa [hnorm_v, hv, mul_one] at h1
  exact ⟨E, le_antisymm hle hge, hact⟩

private lemma inv_one_add_apply_sub_eq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A δA : Matrix (Fin n) (Fin n) 𝕜} (hnorm : ‖δA * A⁻¹‖ < 1)
    (b : EuclideanSpace 𝕜 (Fin n)) :
    (1 + δA * A⁻¹)⁻¹.toEuclideanLin b - b =
      -(1 + δA * A⁻¹)⁻¹.toEuclideanLin (δA.toEuclideanLin (A⁻¹.toEuclideanLin b)) := by
  rw [inv_one_add_apply_sub_eq_neg_tsum hnorm b,
    (boundPerturb_neumann_of_norm_le A δA hnorm le_rfl
      (δA.toEuclideanLin (A⁻¹.toEuclideanLin b))).2.1]

private lemma inv_add_apply_sub_eq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A δA : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) (hnorm : ‖δA * A⁻¹‖ < 1)
    (b : EuclideanSpace 𝕜 (Fin n)) :
    (A + δA)⁻¹.toEuclideanLin b - A⁻¹.toEuclideanLin b =
      A⁻¹.toEuclideanLin ((1 + δA * A⁻¹)⁻¹.toEuclideanLin b - b) := by
  have hu1 := (isUnit_one_add_and_inv_norm_le hnorm).1
  have hfac : (1 + δA * A⁻¹) * A = A + δA := by
    rw [add_mul, one_mul, Matrix.mul_assoc,
      nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA), Matrix.mul_one]
  have hinv_fac : (A + δA)⁻¹ = A⁻¹ * (1 + δA * A⁻¹)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← hfac, Matrix.mul_assoc (1 + δA * A⁻¹) A, ← Matrix.mul_assoc A,
      mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), Matrix.one_mul,
      mul_nonsing_inv (1 + δA * A⁻¹) ((1 + δA * A⁻¹).isUnit_iff_isUnit_det.mp hu1)]
  rw [hinv_fac, toEuclideanLin_mul_apply, ← map_sub]

/-- Pointwise upper bound on `intermediatePollutionRatio A b δA` when `‖A⁻¹‖ * ‖δA‖ < 1`. -/
theorem intermediatePollutionRatio_le_of_norm_lt_one {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A δA : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) (hδA : ‖A⁻¹‖ * ‖δA‖ < 1)
    {b : EuclideanSpace 𝕜 (Fin n)} (hb : b ≠ 0) :
    intermediatePollutionRatio A b δA ≤ ‖A⁻¹‖ * ‖b‖ / ‖A⁻¹.toEuclideanLin b‖ := by
  let x := A⁻¹.toEuclideanLin b
  let δb := (1 + δA * A⁻¹)⁻¹.toEuclideanLin b - b
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (inv_toEuclideanLin_b_ne_zero hA hb)
  have hnorm : ‖δA * A⁻¹‖ < 1 := (norm_mul_le δA A⁻¹).trans_lt (by rwa [mul_comm])
  rw [intermediatePollutionRatio_apply]
  change (‖(A + δA)⁻¹.toEuclideanLin b - x‖ / ‖x‖) / (‖δb‖ / ‖b‖) ≤ ‖A⁻¹‖ * ‖b‖ / ‖x‖
  rw [inv_add_apply_sub_eq hA hnorm b]
  change (‖A⁻¹.toEuclideanLin δb‖ / ‖x‖) / (‖δb‖ / ‖b‖) ≤ ‖A⁻¹‖ * ‖b‖ / ‖x‖
  by_cases hδb0 : δb = 0
  · rw [hδb0, map_zero, norm_zero, zero_div, zero_div]; positivity
  · have hδb_pos : 0 < ‖δb‖ := norm_pos_iff.mpr hδb0
    have h1 := div_le_div_of_nonneg_right (norm_toEuclideanLin_le A⁻¹ δb) hx_pos.le
    refine (div_le_div_of_nonneg_right h1 (div_pos hδb_pos hb_pos).le).trans_eq ?_
    have hδb0' : ‖δb‖ ≠ 0 := hδb_pos.ne'; have hb0 : ‖b‖ ≠ 0 := hb_pos.ne'
    have hx0 : ‖x‖ ≠ 0 := hx_pos.ne'; field_simp

/-- Pointwise upper bound on `pollutionRatio A b δA` when `‖A⁻¹‖ * ‖δA‖ < 1`. -/
theorem pollutionRatio_le_of_norm_lt_one {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A δA : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) (hδA : ‖A⁻¹‖ * ‖δA‖ < 1)
    {b : EuclideanSpace 𝕜 (Fin n)} (hb : b ≠ 0) :
    pollutionRatio A b δA ≤
      (‖A⁻¹‖ * ‖b‖ / ‖A⁻¹.toEuclideanLin b‖) / (1 - ‖A⁻¹‖ * ‖δA‖) := by
  let x := A⁻¹.toEuclideanLin b
  let δb := (1 + δA * A⁻¹)⁻¹.toEuclideanLin b - b
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (inv_toEuclideanLin_b_ne_zero hA hb)
  have h1c_pos : 0 < 1 - ‖A⁻¹‖ * ‖δA‖ := sub_pos.mpr hδA
  have hnorm : ‖δA * A⁻¹‖ ≤ ‖A⁻¹‖ * ‖δA‖ := (norm_mul_le δA A⁻¹).trans_eq (mul_comm _ _)
  have hδb_le : ‖δb‖ ≤ (1 / (1 - ‖A⁻¹‖ * ‖δA‖)) * ‖δA.toEuclideanLin x‖ :=
    norm_inv_one_add_apply_sub_le A δA hδA hnorm b
  rw [pollutionRatio_apply]
  change (‖(A + δA)⁻¹.toEuclideanLin b - x‖ / ‖x‖) / (‖δA.toEuclideanLin x‖ / ‖b‖) ≤
    (‖A⁻¹‖ * ‖b‖ / ‖x‖) / (1 - ‖A⁻¹‖ * ‖δA‖)
  rw [inv_add_apply_sub_eq hA (hnorm.trans_lt hδA) b]
  change (‖A⁻¹.toEuclideanLin δb‖ / ‖x‖) / (‖δA.toEuclideanLin x‖ / ‖b‖) ≤ _
  by_cases hy0 : δA.toEuclideanLin x = 0
  · rw [hy0, norm_zero, zero_div, div_zero]
    exact div_nonneg (div_nonneg (mul_nonneg (norm_nonneg _) hb_pos.le) hx_pos.le) h1c_pos.le
  · have hy_pos : 0 < ‖δA.toEuclideanLin x‖ := norm_pos_iff.mpr hy0
    have hnum := div_le_div_of_nonneg_right
      ((norm_toEuclideanLin_le A⁻¹ δb).trans (mul_le_mul_of_nonneg_left hδb_le (norm_nonneg _)))
      hx_pos.le
    refine (div_le_div_of_nonneg_right hnum (div_pos hy_pos hb_pos).le).trans_eq ?_
    have hy0' : ‖δA.toEuclideanLin x‖ ≠ 0 := hy_pos.ne'; have hb0 : ‖b‖ ≠ 0 := hb_pos.ne'
    have hx0 : ‖x‖ ≠ 0 := hx_pos.ne'; have h1c0 : 1 - ‖A⁻¹‖ * ‖δA‖ ≠ 0 := h1c_pos.ne'
    field_simp

private lemma pollution_rankOne_bounds {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {b : EuclideanSpace 𝕜 (Fin n)} (hb : b ≠ 0) :
    let κ := ‖A⁻¹‖ * ‖b‖ / ‖A⁻¹.toEuclideanLin b‖
    ∀ ε ∈ Set.Ioo (0 : ℝ) (2 * ‖A⁻¹‖)⁻¹,
      BddAbove (pollutionAmpSet A b ε) ∧ BddAbove (intermediatePollutionAmpSet A b ε) ∧
      κ * (1 - (‖A⁻¹‖ * ε / (1 - ‖A⁻¹‖ * ε))) ≤ pollutionAmpSup A b ε ∧
      pollutionAmpSup A b ε ≤ κ / (1 - ‖A⁻¹‖ * ε) ∧
      κ * (1 - (‖A⁻¹‖ * ε / (1 - ‖A⁻¹‖ * ε))) * (1 - ‖A⁻¹‖ * ε) ≤
        intermediatePollutionAmpSup A b ε ∧
      intermediatePollutionAmpSup A b ε ≤ κ := by
  dsimp only
  let x := A⁻¹.toEuclideanLin b
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (inv_toEuclideanLin_b_ne_zero hA hb)
  have hAinv_pos : 0 < ‖A⁻¹‖ := (l2_opNorm_pos_of_isUnit hA).2
  let κ : ℝ := ‖A⁻¹‖ * ‖b‖ / ‖x‖
  obtain ⟨u, hu_norm, -, hu_att⟩ := exists_unit_eigenvector_conjTranspose_mul_self A⁻¹
  let v : EuclideanSpace 𝕜 (Fin n) := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hx_pos),
      inv_mul_cancel₀ hx_pos.ne']
  obtain ⟨E₀, hE₀_norm, hE₀_act⟩ := exists_unit_outerProd_matrix u v hu_norm hv_norm
  intro ε hε
  have hε_pos : 0 < ε := hε.1
  have h2ε_lt : 2 * ‖A⁻¹‖ * ε < 1 :=
    (mul_lt_mul_of_pos_left hε.2 (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
  have hAε_lt : ‖A⁻¹‖ * ε < 1 := by linarith
  have h1m_pos : 0 < 1 - ‖A⁻¹‖ * ε := sub_pos.mpr hAε_lt
  let δA₀ : Matrix (Fin n) (Fin n) 𝕜 := (ε : 𝕜) • E₀
  have hδA₀_norm : ‖δA₀‖ = ε := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hε_pos, hE₀_norm, mul_one]
  have hδA₀_x : δA₀.toEuclideanLin x = ((ε * ‖x‖ : ℝ) : 𝕜) • u := by
    rw [map_smul, LinearMap.smul_apply, hE₀_act x]
    have hinn : ⟪v, x⟫_𝕜 = (‖x‖ : 𝕜) := by
      rw [show v = ((‖x‖⁻¹ : ℝ) : 𝕜) • x from rfl, inner_smul_left, RCLike.conj_ofReal,
        inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
      have hx0 : ‖x‖ ≠ 0 := hx_pos.ne'; congr 1; field_simp
    rw [hinn, smul_smul, ← RCLike.ofReal_mul]
  let y₀ := δA₀.toEuclideanLin x
  have hy₀_norm : ‖y₀‖ = ε * ‖x‖ := by
    change ‖δA₀.toEuclideanLin x‖ = ε * ‖x‖
    rw [hδA₀_x, norm_smul, RCLike.norm_ofReal, abs_of_pos (mul_pos hε_pos hx_pos),
      hu_norm, mul_one]
  have hAinv_y₀_norm : ‖A⁻¹.toEuclideanLin y₀‖ = ε * ‖x‖ * ‖A⁻¹‖ := by
    change ‖A⁻¹.toEuclideanLin (δA₀.toEuclideanLin x)‖ = ε * ‖x‖ * ‖A⁻¹‖
    rw [hδA₀_x, map_smul, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (mul_pos hε_pos hx_pos), hu_att]
  let M := δA₀ * A⁻¹
  have hM_le : ‖M‖ ≤ ‖A⁻¹‖ * ε := (norm_mul_le _ _).trans_eq (by rw [hδA₀_norm, mul_comm])
  have hM_lt : ‖M‖ < 1 := hM_le.trans_lt hAε_lt
  obtain ⟨hu1, h1M_le⟩ := isUnit_one_add_and_inv_norm_le hM_lt
  have h1M_inv : ‖(1 + M)⁻¹‖ ≤ 1 / (1 - ‖A⁻¹‖ * ε) :=
    h1M_le.trans (one_div_le_one_div_of_le h1m_pos (sub_le_sub_left hM_le 1))
  let η : ℝ := ‖A⁻¹‖ * ε / (1 - ‖A⁻¹‖ * ε)
  have hη_lt_one : η < 1 := by rw [div_lt_one h1m_pos]; linarith
  have hrem_norm :
      ∀ w : EuclideanSpace 𝕜 (Fin n), ‖(1 + M)⁻¹.toEuclideanLin w - w‖ ≤ η * ‖w‖ := fun w ↦ by
    have heq : (1 + M)⁻¹ - 1 = -((1 + M)⁻¹ * M) := by
      have hfac : (1 + M) * ((1 + M)⁻¹ - 1) = -M := by
        rw [mul_sub, mul_one, mul_nonsing_inv (1 + M) ((1 + M).isUnit_iff_isUnit_det.mp hu1)]
        abel
      have h1 := congr_arg ((1 + M)⁻¹ * ·) hfac
      rwa [← Matrix.mul_assoc, nonsing_inv_mul (1 + M) ((1 + M).isUnit_iff_isUnit_det.mp hu1),
        Matrix.one_mul, mul_neg] at h1
    have hw : (1 + M)⁻¹.toEuclideanLin w - w = -((1 + M)⁻¹ * M).toEuclideanLin w := by
      rw [← show ((1 + M)⁻¹ - 1).toEuclideanLin w = (1 + M)⁻¹.toEuclideanLin w - w by
        rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply], heq, map_neg,
        LinearMap.neg_apply]
    rw [hw, norm_neg]
    exact ((norm_toEuclideanLin_le ((1 + M)⁻¹ * M) w).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg w))).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul h1M_inv hM_le (norm_nonneg M)
        (div_nonneg zero_le_one h1m_pos.le)) (norm_nonneg w)).trans_eq (by dsimp [η]; ring))
  let δb₀ := (1 + M)⁻¹.toEuclideanLin b - b
  have hδb₀_eq : δb₀ = -(1 + M)⁻¹.toEuclideanLin y₀ := inv_one_add_apply_sub_eq hM_lt b
  have hdiff_eq : (A + δA₀)⁻¹.toEuclideanLin b - x = A⁻¹.toEuclideanLin δb₀ :=
    inv_add_apply_sub_eq hA hM_lt b
  have hsol_lower : ε * ‖x‖ * ‖A⁻¹‖ * (1 - η) ≤ ‖(A + δA₀)⁻¹.toEuclideanLin b - x‖ := by
    have hnorm_eq : ‖(A + δA₀)⁻¹.toEuclideanLin b - x‖ =
        ‖A⁻¹.toEuclideanLin y₀ + A⁻¹.toEuclideanLin ((1 + M)⁻¹.toEuclideanLin y₀ - y₀)‖ := by
      rw [hdiff_eq, hδb₀_eq, map_neg, norm_neg, ← map_add, add_sub_cancel]
    have hrem : ‖A⁻¹.toEuclideanLin ((1 + M)⁻¹.toEuclideanLin y₀ - y₀)‖ ≤
        ‖A⁻¹‖ * (η * (ε * ‖x‖)) := (norm_toEuclideanLin_le A⁻¹ _).trans
      (mul_le_mul_of_nonneg_left (hy₀_norm ▸ hrem_norm y₀) hAinv_pos.le)
    have htri := norm_add_le
      (A⁻¹.toEuclideanLin y₀ + A⁻¹.toEuclideanLin ((1 + M)⁻¹.toEuclideanLin y₀ - y₀))
      (-(A⁻¹.toEuclideanLin ((1 + M)⁻¹.toEuclideanLin y₀ - y₀)))
    simp only [add_neg_cancel_right, norm_neg] at htri
    rw [hnorm_eq]; linarith [hAinv_y₀_norm, hrem]
  have hδb₀_lower : (1 - η) * (ε * ‖x‖) ≤ ‖δb₀‖ := by
    have hnorm_δb₀ : ‖δb₀‖ = ‖y₀ + ((1 + M)⁻¹.toEuclideanLin y₀ - y₀)‖ := by
      rw [hδb₀_eq, norm_neg, add_sub_cancel]
    have htri := norm_add_le (y₀ + ((1 + M)⁻¹.toEuclideanLin y₀ - y₀))
      (-((1 + M)⁻¹.toEuclideanLin y₀ - y₀))
    simp only [add_neg_cancel_right, norm_neg] at htri
    have hrem := hrem_norm y₀; rw [hy₀_norm] at htri hrem
    rw [hnorm_δb₀]; linarith
  have hδb₀_upper : ‖δb₀‖ ≤ (ε * ‖x‖) / (1 - ‖A⁻¹‖ * ε) := by
    rw [hδb₀_eq, norm_neg]
    exact (norm_toEuclideanLin_le _ y₀).trans (by
      rw [hy₀_norm]; exact (mul_le_mul_of_nonneg_right h1M_inv
        (mul_nonneg hε_pos.le hx_pos.le)).trans_eq (by ring))
  have hub_poll : ∀ r ∈ pollutionAmpSet A b ε, r ≤ κ / (1 - ‖A⁻¹‖ * ε) := by
    rintro r hr; obtain ⟨δA, hδA, rfl⟩ := mem_pollutionAmpSet_iff.mp hr
    exact (pollutionRatio_le_of_norm_lt_one hA (hδA ▸ hAε_lt) hb).trans_eq (by rw [hδA])
  have hub_int : ∀ r ∈ intermediatePollutionAmpSet A b ε, r ≤ κ := by
    rintro r hr; obtain ⟨δA, hδA, rfl⟩ := mem_intermediatePollutionAmpSet_iff.mp hr
    exact intermediatePollutionRatio_le_of_norm_lt_one hA (hδA ▸ hAε_lt) hb
  have hbdd_poll : BddAbove (pollutionAmpSet A b ε) := ⟨κ / (1 - ‖A⁻¹‖ * ε), hub_poll⟩
  have hbdd_int : BddAbove (intermediatePollutionAmpSet A b ε) := ⟨κ, hub_int⟩
  have hmem_poll : pollutionRatio A b δA₀ ∈ pollutionAmpSet A b ε :=
    mem_pollutionAmpSet_iff.mpr ⟨δA₀, hδA₀_norm, rfl⟩
  have hmem_int : intermediatePollutionRatio A b δA₀ ∈ intermediatePollutionAmpSet A b ε :=
    mem_intermediatePollutionAmpSet_iff.mpr ⟨δA₀, hδA₀_norm, rfl⟩
  have hlow_poll : κ * (1 - η) ≤ pollutionRatio A b δA₀ := by
    rw [pollutionRatio_apply]
    change κ * (1 - η) ≤ (‖(A + δA₀)⁻¹.toEuclideanLin b - x‖ / ‖x‖) / (‖y₀‖ / ‖b‖)
    rw [hy₀_norm]
    have h1 := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsol_lower hx_pos.le)
      (div_pos (mul_pos hε_pos hx_pos) hb_pos).le
    refine le_trans (le_of_eq ?_) h1
    have hε0 : ε ≠ 0 := hε_pos.ne'; have hb0 : ‖b‖ ≠ 0 := hb_pos.ne'
    have hx0 : ‖x‖ ≠ 0 := hx_pos.ne'; dsimp [κ]; field_simp
  have hlow_int : κ * (1 - η) * (1 - ‖A⁻¹‖ * ε) ≤ intermediatePollutionRatio A b δA₀ := by
    rw [intermediatePollutionRatio_apply]
    change κ * (1 - η) * (1 - ‖A⁻¹‖ * ε) ≤
      (‖(A + δA₀)⁻¹.toEuclideanLin b - x‖ / ‖x‖) / (‖δb₀‖ / ‖b‖)
    have hδb₀_pos : 0 < ‖δb₀‖ :=
      lt_of_lt_of_le (mul_pos (sub_pos.mpr hη_lt_one) (mul_pos hε_pos hx_pos)) hδb₀_lower
    have hstep_num := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hsol_lower hx_pos.le) (div_pos hδb₀_pos hb_pos).le
    have hstep_den := div_le_div_of_nonneg_left
      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hε_pos.le hx_pos.le) hAinv_pos.le)
        (sub_pos.mpr hη_lt_one).le) hx_pos.le)
      (div_pos hδb₀_pos hb_pos) (div_le_div_of_nonneg_right hδb₀_upper hb_pos.le)
    refine le_trans (le_of_eq ?_) (hstep_den.trans hstep_num)
    have hε0 : ε ≠ 0 := hε_pos.ne'; have hb0 : ‖b‖ ≠ 0 := hb_pos.ne'
    have hx0 : ‖x‖ ≠ 0 := hx_pos.ne'; have h1m0 : 1 - ‖A⁻¹‖ * ε ≠ 0 := h1m_pos.ne'
    dsimp [κ]; field_simp
  rw [pollutionAmpSup_apply, intermediatePollutionAmpSup_apply]
  exact ⟨hbdd_poll, hbdd_int, hlow_poll.trans (le_csSup hbdd_poll hmem_poll),
    csSup_le ⟨_, hmem_poll⟩ hub_poll, hlow_int.trans (le_csSup hbdd_int hmem_int),
    csSup_le ⟨_, hmem_int⟩ hub_int⟩

/-- **Intermediate pollution condition number (`eq:intemediate-cond`)**: for `[NeZero n]`,
`IsUnit A`, and `b ≠ 0`, `HasIntermediatePollutionCondNumber A b (linearIntrinsicCondRhs A b)`. -/
theorem hasIntermediatePollutionCondNumber_of_isUnit {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {b : EuclideanSpace 𝕜 (Fin n)} (hb : b ≠ 0) :
    HasIntermediatePollutionCondNumber A b (linearIntrinsicCondRhs A b) := by
  rw [linearIntrinsicCondRhs_eq hA hb, hasIntermediatePollutionCondNumber_iff]
  have hmem := Ioo_mem_nhdsGT (inv_pos.mpr (mul_pos zero_lt_two (l2_opNorm_pos_of_isUnit hA).2))
  have hbounds := pollution_rankOne_bounds hA hb
  let κ := ‖A⁻¹‖ * ‖b‖ / ‖A⁻¹.toEuclideanLin b‖
  let lb : ℝ → ℝ := fun ε ↦ κ * (1 - (‖A⁻¹‖ * ε / (1 - ‖A⁻¹‖ * ε))) * (1 - ‖A⁻¹‖ * ε)
  have hlb_tend : Tendsto lb (𝓝[>] (0 : ℝ)) (𝓝 κ) := by
    have hcont : ContinuousAt lb 0 := by dsimp [lb]; fun_prop (disch := norm_num)
    simpa [lb] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨eventually_of_mem hmem fun ε hε ↦ (hbounds ε hε).2.1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tend tendsto_const_nhds
      (eventually_of_mem hmem fun ε hε ↦ (hbounds ε hε).2.2.2.2.1)
      (eventually_of_mem hmem fun ε hε ↦ (hbounds ε hε).2.2.2.2.2)⟩

/-- **Pollution condition number (`def:ecn`)**: for `[NeZero n]`, `IsUnit A`, and `b ≠ 0`,
`HasPollutionCondNumber A b (linearIntrinsicCondRhs A b)`. -/
theorem hasPollutionCondNumber_of_isUnit {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {b : EuclideanSpace 𝕜 (Fin n)} (hb : b ≠ 0) :
    HasPollutionCondNumber A b (linearIntrinsicCondRhs A b) := by
  rw [linearIntrinsicCondRhs_eq hA hb, hasPollutionCondNumber_iff]
  have hmem := Ioo_mem_nhdsGT (inv_pos.mpr (mul_pos zero_lt_two (l2_opNorm_pos_of_isUnit hA).2))
  have hbounds := pollution_rankOne_bounds hA hb
  let κ := ‖A⁻¹‖ * ‖b‖ / ‖A⁻¹.toEuclideanLin b‖
  let lb : ℝ → ℝ := fun ε ↦ κ * (1 - (‖A⁻¹‖ * ε / (1 - ‖A⁻¹‖ * ε)))
  let ub : ℝ → ℝ := fun ε ↦ κ / (1 - ‖A⁻¹‖ * ε)
  have hlb_tend : Tendsto lb (𝓝[>] (0 : ℝ)) (𝓝 κ) := by
    have hcont : ContinuousAt lb 0 := by dsimp [lb]; fun_prop (disch := norm_num)
    simpa [lb] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hub_tend : Tendsto ub (𝓝[>] (0 : ℝ)) (𝓝 κ) := by
    have hcont : ContinuousAt ub 0 := by dsimp [ub]; fun_prop (disch := norm_num)
    simpa [ub] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨eventually_of_mem hmem fun ε hε ↦ (hbounds ε hε).1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tend hub_tend
      (eventually_of_mem hmem fun ε hε ↦ (hbounds ε hε).2.2.1)
      (eventually_of_mem hmem fun ε hε ↦ (hbounds ε hε).2.2.2.1)⟩

/-- **Theorem (`thm:cond-num-relation`, lines 765–792)**: for `[NeZero n]`, `IsUnit A`, and
`b ≠ 0`, both `HasPollutionCondNumber` and `HasIntermediatePollutionCondNumber` hold with limit
`linearIntrinsicCondRhs A b`, yielding equality of all three condition numbers. -/
theorem condNumRelation {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {b : EuclideanSpace 𝕜 (Fin n)} (hb : b ≠ 0) :
    HasPollutionCondNumber A b (linearIntrinsicCondRhs A b) ∧
      HasIntermediatePollutionCondNumber A b (linearIntrinsicCondRhs A b) ∧
      pollutionCondNumber A b ≤ intermediatePollutionCondNumber A b ∧
      intermediatePollutionCondNumber A b ≤ linearIntrinsicCondRhs A b ∧
      pollutionCondNumber A b ≤ linearIntrinsicCondRhs A b ∧
      pollutionCondNumber A b = linearIntrinsicCondRhs A b ∧
      intermediatePollutionCondNumber A b = linearIntrinsicCondRhs A b := by
  have hp := hasPollutionCondNumber_of_isUnit hA hb
  have hi := hasIntermediatePollutionCondNumber_of_isUnit hA hb
  have hp_eq : pollutionCondNumber A b = linearIntrinsicCondRhs A b := by
    rw [pollutionCondNumber_def]; exact (hasPollutionCondNumber_iff.mp hp).2.limUnder_eq
  have hi_eq : intermediatePollutionCondNumber A b = linearIntrinsicCondRhs A b := by
    rw [intermediatePollutionCondNumber_def]
    exact (hasIntermediatePollutionCondNumber_iff.mp hi).2.limUnder_eq
  exact ⟨hp, hi, hp_eq.trans_le hi_eq.ge, hi_eq.le, hp_eq.le, hp_eq, hi_eq⟩

end PollutionConditionNumbers

/-! ### Section 2.3c: Correlation regimes hierarchy and `2 × 2` separation -/

section CorrelationHierarchy

private lemma diagonal_fin2_l2_opNorm {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : ‖(Matrix.diagonal ![(a : 𝕜), (b : 𝕜)])‖ = max a b := by
  rw [l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left ha)).mpr fun i ↦ ?_) ?_
  · fin_cases i
    · change ‖(a : 𝕜)‖ ≤ max a b
      rw [RCLike.norm_ofReal, abs_of_nonneg ha]; exact le_max_left a b
    · change ‖(b : 𝕜)‖ ≤ max a b
      rw [RCLike.norm_ofReal, abs_of_nonneg hb]; exact le_max_right a b
  · rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      have h1 : ‖(b : 𝕜)‖ ≤ ‖![(a : 𝕜), (b : 𝕜)]‖ := norm_le_pi_norm ![(a : 𝕜), (b : 𝕜)] 1
      rwa [RCLike.norm_ofReal, abs_of_nonneg hb] at h1
    · rw [max_eq_left hba]
      have h0 : ‖(a : 𝕜)‖ ≤ ‖![(a : 𝕜), (b : 𝕜)]‖ := norm_le_pi_norm ![(a : 𝕜), (b : 𝕜)] 0
      rwa [RCLike.norm_ofReal, abs_of_nonneg ha] at h0

/-- Strong correlation implies weak correlation whenever `1 =o[l] κ(A)` (`def:correlation`). -/
theorem isWeaklyCorrelated_of_isStronglyCorrelated {ι : Type*} {n : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] {l : Filter ι} {A : ι → Matrix (Fin n) (Fin n) 𝕜}
    {b : ι → EuclideanSpace 𝕜 (Fin n)} {δA : ι → Matrix (Fin n) (Fin n) 𝕜} {εw : ι → ℝ}
    (hstrong : IsStronglyCorrelated l A b δA εw)
    (hcond : (fun _ : ι ↦ (1 : ℝ)) =o[l] fun i ↦ (A i).l2CondNumber) :
    IsWeaklyCorrelated l A b δA εw := by
  rw [isStronglyCorrelated_iff] at hstrong; rw [isWeaklyCorrelated_iff]
  exact hstrong.trans_isLittleO
    (by simpa using hcond.mul_isBigO (Asymptotics.isBigO_refl εw l))

/-- Strong correlation implies weak correlation whenever `κ(A) → ∞` along `l`. -/
theorem isWeaklyCorrelated_of_isStronglyCorrelated_of_tendsto {ι : Type*} {n : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] {l : Filter ι} {A : ι → Matrix (Fin n) (Fin n) 𝕜}
    {b : ι → EuclideanSpace 𝕜 (Fin n)} {δA : ι → Matrix (Fin n) (Fin n) 𝕜} {εw : ι → ℝ}
    (hstrong : IsStronglyCorrelated l A b δA εw)
    (htend : Tendsto (fun i ↦ (A i).l2CondNumber) l atTop) :
    IsWeaklyCorrelated l A b δA εw :=
  isWeaklyCorrelated_of_isStronglyCorrelated hstrong <|
    Asymptotics.isLittleO_const_left.mpr (Or.inr
      (htend.congr fun i ↦ (Real.norm_of_nonneg (Matrix.l2CondNumber_nonneg (A i))).symm))

/-- Weakly correlated and uncorrelated regimes are disjoint whenever `κ(A) * εw` is frequently
nonzero along `l`. -/
theorem not_isWeaklyCorrelated_and_isUncorrelated {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {l : Filter ι} {A : ι → Matrix (Fin n) (Fin n) 𝕜} {b : ι → EuclideanSpace 𝕜 (Fin n)}
    {δA : ι → Matrix (Fin n) (Fin n) 𝕜} {εw : ι → ℝ}
    (hfreq : ∃ᶠ i in l, (A i).l2CondNumber * εw i ≠ 0) :
    ¬ (IsWeaklyCorrelated l A b δA εw ∧ IsUncorrelated l A b δA εw) := by
  rintro ⟨hweak, huncorr⟩
  rw [isWeaklyCorrelated_iff] at hweak; rw [isUncorrelated_iff] at huncorr
  have hev := (huncorr.trans_isLittleO hweak).bound (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨i, hi_ne, hi_le⟩ := (hfreq.and_eventually hev).exists
  exact hi_ne (norm_eq_zero.mp (by linarith [norm_nonneg ((A i).l2CondNumber * εw i)]))

/-- `[l.NeBot]` variant of `not_isWeaklyCorrelated_and_isUncorrelated` when `0 < κ(A) * εw`
eventually along `l`. -/
theorem not_isWeaklyCorrelated_and_isUncorrelated_of_pos {ι : Type*} {n : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] {l : Filter ι} [l.NeBot] {A : ι → Matrix (Fin n) (Fin n) 𝕜}
    {b : ι → EuclideanSpace 𝕜 (Fin n)} {δA : ι → Matrix (Fin n) (Fin n) 𝕜} {εw : ι → ℝ}
    (hpos : ∀ᶠ i in l, 0 < (A i).l2CondNumber * εw i) :
    ¬ (IsWeaklyCorrelated l A b δA εw ∧ IsUncorrelated l A b δA εw) :=
  not_isWeaklyCorrelated_and_isUncorrelated (hpos.mono fun _ h ↦ h.ne').frequently

/-- Concrete `2 × 2` sequences along `atTop : Filter ℕ` separating strongly correlated,
weakly-but-not-strongly correlated, and uncorrelated perturbations (`def:correlation`). -/
theorem correlationRegimes_separation_twoByTwo {𝕜 : Type*} [RCLike 𝕜] :
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) + 2
    let A : ℕ → Matrix (Fin 2) (Fin 2) 𝕜 :=
      fun k ↦ Matrix.diagonal ![(t k : 𝕜), ((1 : ℝ) : 𝕜)]
    let b : ℕ → EuclideanSpace 𝕜 (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 1]
    let εw : ℕ → ℝ := fun k ↦ (t k)⁻¹ ^ 2
    let δA₁ : ℕ → Matrix (Fin 2) (Fin 2) 𝕜 := fun k ↦ (εw k : 𝕜) • A k
    let δA₂ : ℕ → Matrix (Fin 2) (Fin 2) 𝕜 :=
      fun k ↦ Matrix.diagonal ![((0 : ℝ) : 𝕜), ((Real.sqrt (t k) * εw k : ℝ) : 𝕜)]
    let δA₃ : ℕ → Matrix (Fin 2) (Fin 2) 𝕜 :=
      fun k ↦ Matrix.of ![![0, ((t k * εw k : ℝ) : 𝕜)], ![0, 0]]
    (∀ k, IsUnit (A k) ∧ (A k).l2CondNumber = t k ∧
      ‖δA₁ k‖ ≤ ‖A k‖ * εw k ∧ ‖δA₂ k‖ ≤ ‖A k‖ * εw k ∧ ‖δA₃ k‖ ≤ ‖A k‖ * εw k) ∧
      (IsStronglyCorrelated atTop A b δA₁ εw ∧ IsWeaklyCorrelated atTop A b δA₁ εw ∧
        ¬ IsUncorrelated atTop A b δA₁ εw) ∧
      (¬ IsStronglyCorrelated atTop A b δA₂ εw ∧ IsWeaklyCorrelated atTop A b δA₂ εw ∧
        ¬ IsUncorrelated atTop A b δA₂ εw) ∧
      (¬ IsStronglyCorrelated atTop A b δA₃ εw ∧ ¬ IsWeaklyCorrelated atTop A b δA₃ εw ∧
        IsUncorrelated atTop A b δA₃ εw) := by
  dsimp only
  let t : ℕ → ℝ := fun k ↦ (k : ℝ) + 2
  let A : ℕ → Matrix (Fin 2) (Fin 2) 𝕜 :=
    fun k ↦ Matrix.diagonal ![(t k : 𝕜), ((1 : ℝ) : 𝕜)]
  let b : ℕ → EuclideanSpace 𝕜 (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 1]
  let εw : ℕ → ℝ := fun k ↦ (t k)⁻¹ ^ 2
  let δA₁ : ℕ → Matrix (Fin 2) (Fin 2) 𝕜 := fun k ↦ (εw k : 𝕜) • A k
  let δA₂ : ℕ → Matrix (Fin 2) (Fin 2) 𝕜 :=
    fun k ↦ Matrix.diagonal ![((0 : ℝ) : 𝕜), ((Real.sqrt (t k) * εw k : ℝ) : 𝕜)]
  let δA₃ : ℕ → Matrix (Fin 2) (Fin 2) 𝕜 :=
    fun k ↦ Matrix.of ![![0, ((t k * εw k : ℝ) : 𝕜)], ![0, 0]]
  have ht_ge2 : ∀ k, (2 : ℝ) ≤ t k :=
    fun k ↦ by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by linarith [ht_ge2 k]
  have hεw_pos : ∀ k, 0 < εw k := fun k ↦ pow_pos (inv_pos.mpr (ht_pos k)) 2
  have hb_norm : ∀ k, ‖b k‖ = 1 := fun k ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [b]
  have hAinv : ∀ k, (A k)⁻¹ = Matrix.diagonal ![(((t k)⁻¹ : ℝ) : 𝕜), ((1 : ℝ) : 𝕜)] :=
    fun k ↦ by
      refine Matrix.inv_eq_right_inv ?_
      rw [show A k = Matrix.diagonal ![(t k : 𝕜), ((1 : ℝ) : 𝕜)] from rfl, diagonal_mul_diagonal]
      have hmul : (fun i : Fin 2 ↦ (![(t k : 𝕜), ((1 : ℝ) : 𝕜)] i) *
          (![(((t k)⁻¹ : ℝ) : 𝕜), ((1 : ℝ) : 𝕜)] i)) = 1 := by
        funext i; fin_cases i
        · change (t k : 𝕜) * (((t k)⁻¹ : ℝ) : 𝕜) = 1
          rw [← RCLike.ofReal_mul, mul_inv_cancel₀ (ht_pos k).ne', RCLike.ofReal_one]
        · simp
      rw [hmul]; rfl
  have hunitA : ∀ k, IsUnit (A k) := fun k ↦ by
    refine (A k).isUnit_iff_isUnit_det.mpr ?_
    have hdet : (A k).det = (t k : 𝕜) := by simp [A, det_diagonal, Fin.prod_univ_two]
    rw [hdet]; exact IsUnit.mk0 _ (by exact_mod_cast (ht_pos k).ne')
  have hnormA : ∀ k, ‖A k‖ = t k := fun k ↦ by
    change ‖Matrix.diagonal ![(t k : 𝕜), ((1 : ℝ) : 𝕜)]‖ = t k
    rw [diagonal_fin2_l2_opNorm (ht_pos k).le zero_le_one, max_eq_left (by linarith [ht_ge2 k])]
  have hnormAinv : ∀ k, ‖(A k)⁻¹‖ = 1 := fun k ↦ by
    rw [hAinv k, diagonal_fin2_l2_opNorm (inv_pos.mpr (ht_pos k)).le zero_le_one,
      max_eq_right (inv_le_one_of_one_le₀ (by linarith [ht_ge2 k]))]
  have hcond : ∀ k, (A k).l2CondNumber = t k := fun k ↦ by
    rw [Matrix.l2CondNumber_def, hnormA k, hnormAinv k, mul_one]
  have hx_eq : ∀ k, (A k)⁻¹.toEuclideanLin (b k) = b k := fun k ↦ by
    apply WithLp.ofLp_injective 2; ext i
    change ((A k)⁻¹ *ᵥ (b k).ofLp) i = (b k).ofLp i
    rw [hAinv k, mulVec_diagonal]; fin_cases i <;> simp [b]
  have hAb_eq : ∀ k, (A k).toEuclideanLin (b k) = b k := fun k ↦ by
    apply WithLp.ofLp_injective 2; ext i
    change (A k *ᵥ (b k).ofLp) i = (b k).ofLp i
    rw [show A k = Matrix.diagonal ![(t k : 𝕜), ((1 : ℝ) : 𝕜)] from rfl, mulVec_diagonal]
    fin_cases i <;> simp [b]
  have hnorm_δA₁ : ∀ k, ‖δA₁ k‖ ≤ ‖A k‖ * εw k := fun k ↦ by
    dsimp [δA₁]; rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (hεw_pos k), mul_comm]
  have hnorm_δA₂ : ∀ k, ‖δA₂ k‖ ≤ ‖A k‖ * εw k := fun k ↦ by
    change ‖Matrix.diagonal ![((0 : ℝ) : 𝕜), ((Real.sqrt (t k) * εw k : ℝ) : 𝕜)]‖ ≤
      ‖A k‖ * εw k
    rw [diagonal_fin2_l2_opNorm le_rfl (by positivity), max_eq_right (by positivity), hnormA k]
    refine mul_le_mul_of_nonneg_right ?_ (hεw_pos k).le
    have h1 : 1 ≤ Real.sqrt (t k) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [ht_ge2 k])
    exact (le_mul_of_one_le_right (Real.sqrt_nonneg _) h1).trans_eq
      (Real.mul_self_sqrt (ht_pos k).le)
  have hnorm_δA₃ : ∀ k, ‖δA₃ k‖ ≤ ‖A k‖ * εw k := fun k ↦ by
    rw [hnormA k, ← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    rw [Matrix.toEuclideanCLM_apply]
    have hvec : (δA₃ k).toEuclideanLin w =
        WithLp.toLp 2 ![((t k * εw k : ℝ) : 𝕜) * w.ofLp 1, 0] := by
      apply WithLp.ofLp_injective 2; ext i
      change (δA₃ k *ᵥ w.ofLp) i = _
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fin_cases i <;> simp [δA₃]
    have hact : ‖(δA₃ k).toEuclideanLin w‖ = t k * εw k * ‖w.ofLp 1‖ := by
      rw [hvec, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, norm_mul,
        RCLike.norm_ofReal]
      rw [abs_of_pos (mul_pos (ht_pos k) (hεw_pos k))]
      exact Real.sqrt_sq
        (mul_nonneg (mul_pos (ht_pos k) (hεw_pos k)).le (norm_nonneg _))
    rw [hact]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos (ht_pos k) (hεw_pos k)).le
    have hcomp : ‖w.ofLp 1‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; linarith [sq_nonneg ‖w.ofLp 0‖]
    nlinarith [norm_nonneg (w.ofLp 1), norm_nonneg w]
  have hr₁ : ∀ k, ‖(δA₁ k).toEuclideanLin ((A k)⁻¹.toEuclideanLin (b k))‖ / ‖b k‖ = εw k :=
    fun k ↦ by
      rw [hx_eq k, hb_norm k, div_one]; dsimp [δA₁]
      rw [map_smul, LinearMap.smul_apply, hAb_eq k, norm_smul, hb_norm k, mul_one,
        RCLike.norm_ofReal, abs_of_pos (hεw_pos k)]
  have hr₂ : ∀ k, ‖(δA₂ k).toEuclideanLin ((A k)⁻¹.toEuclideanLin (b k))‖ / ‖b k‖ =
      Real.sqrt (t k) * εw k := fun k ↦ by
    rw [hx_eq k, hb_norm k, div_one]
    have hvec : (δA₂ k).toEuclideanLin (b k) =
        WithLp.toLp 2 ![0, ((Real.sqrt (t k) * εw k : ℝ) : 𝕜)] := by
      apply WithLp.ofLp_injective 2; ext i
      change (δA₂ k *ᵥ (b k).ofLp) i = _; rw [mulVec_diagonal]; fin_cases i <;> simp [b]
    rw [hvec, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Matrix.cons_val_one, zero_add, RCLike.norm_ofReal]
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hεw_pos k).le)]
    exact Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (hεw_pos k).le)
  have hr₃ : ∀ k, ‖(δA₃ k).toEuclideanLin ((A k)⁻¹.toEuclideanLin (b k))‖ / ‖b k‖ =
      t k * εw k := fun k ↦ by
    rw [hx_eq k, hb_norm k, div_one]
    have hvec : (δA₃ k).toEuclideanLin (b k) =
        WithLp.toLp 2 ![((t k * εw k : ℝ) : 𝕜), 0] := by
      apply WithLp.ofLp_injective 2; ext i
      change (δA₃ k *ᵥ (b k).ofLp) i = _
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fin_cases i <;> simp [δA₃, b]
    rw [hvec, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, RCLike.norm_ofReal, Matrix.cons_val_one,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [abs_of_pos (mul_pos (ht_pos k) (hεw_pos k))]
    exact Real.sqrt_sq (mul_pos (ht_pos k) (hεw_pos k)).le
  have htend_t : Tendsto t atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have htend_cond : Tendsto (fun k : ℕ ↦ (A k).l2CondNumber) atTop atTop := by
    simp_rw [hcond]; exact htend_t
  have hfreq_pos : ∀ δA : ℕ → Matrix (Fin 2) (Fin 2) 𝕜,
      IsWeaklyCorrelated atTop A b δA εw → ¬ IsUncorrelated atTop A b δA εw := fun δA hw hu ↦
    not_isWeaklyCorrelated_and_isUncorrelated_of_pos
      (Eventually.of_forall fun k ↦ hcond k ▸ mul_pos (ht_pos k) (hεw_pos k)) ⟨hw, hu⟩
  have hs₁ : IsStronglyCorrelated atTop A b δA₁ εw := by
    rw [isStronglyCorrelated_iff]; simp_rw [hr₁]; exact Asymptotics.isBigO_refl εw atTop
  have hw₁ := isWeaklyCorrelated_of_isStronglyCorrelated_of_tendsto hs₁ htend_cond
  have hw₂ : IsWeaklyCorrelated atTop A b δA₂ εw := by
    rw [isWeaklyCorrelated_iff]; simp_rw [hr₂, hcond]
    refine (Asymptotics.isLittleO_iff_tendsto' (Eventually.of_forall fun k h0 ↦
      False.elim ((mul_pos (ht_pos k) (hεw_pos k)).ne' h0))).mpr ?_
    have hsimp : (fun k : ℕ ↦ Real.sqrt (t k) * εw k / (t k * εw k)) =
        fun k : ℕ ↦ (Real.sqrt (t k))⁻¹ := by
      ext k; have hε0 := (hεw_pos k).ne'
      have hs0 := (Real.sqrt_pos.mpr (ht_pos k)).ne'
      have hsq := Real.mul_self_sqrt (ht_pos k).le
      have h1 : Real.sqrt (t k) / (Real.sqrt (t k) * Real.sqrt (t k)) = (Real.sqrt (t k))⁻¹ :=
        by field_simp
      rw [← h1, hsq]; field_simp
    rw [hsimp]; exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp htend_t)
  have hns₂ : ¬ IsStronglyCorrelated atTop A b δA₂ εw := fun hs ↦ by
    rw [isStronglyCorrelated_iff] at hs; simp_rw [hr₂] at hs
    obtain ⟨C, hC⟩ := hs.bound; rw [Filter.eventually_atTop] at hC; obtain ⟨N, hN⟩ := hC
    obtain ⟨N', hN'⟩ := (Real.tendsto_sqrt_atTop.comp htend_t).eventually_gt_atTop C
      |>.exists_forall_of_atTop
    let k := max N N'; have hle := hN k (le_max_left _ _)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hεw_pos k).le),
      Real.norm_of_nonneg (hεw_pos k).le] at hle
    have hle' := (mul_le_mul_iff_left₀ (hεw_pos k)).mp hle
    have hgt := hN' k (le_max_right _ _); dsimp at hgt; linarith
  have hu₃ : IsUncorrelated atTop A b δA₃ εw := by
    rw [isUncorrelated_iff]; simp_rw [hr₃, hcond]; exact Asymptotics.isBigO_refl _ atTop
  have hnw₃ : ¬ IsWeaklyCorrelated atTop A b δA₃ εw := fun hw ↦ hfreq_pos δA₃ hw hu₃
  have hns₃ : ¬ IsStronglyCorrelated atTop A b δA₃ εw := fun hs ↦
    hnw₃ (isWeaklyCorrelated_of_isStronglyCorrelated_of_tendsto hs htend_cond)
  exact ⟨fun k ↦ ⟨hunitA k, hcond k, hnorm_δA₁ k, hnorm_δA₂ k, hnorm_δA₃ k⟩,
    ⟨hs₁, hw₁, hfreq_pos δA₁ hw₁⟩, ⟨hns₂, hw₂, hfreq_pos δA₂ hw₂⟩, ⟨hns₃, hnw₃, hu₃⟩⟩

end CorrelationHierarchy

end Papers.arxiv_2303_04251
