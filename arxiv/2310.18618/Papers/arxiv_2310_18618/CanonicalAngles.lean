module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Subspace projection
   regularization for large-scale Bayesian linear inverse problems", arXiv:2310.18618 (v1),
   https://arxiv.org/abs/2310.18618. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SubspaceAngle
public import Papers.arxiv_2310_18618.BayesianGSVD

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Weighted Canonical Angles, Orthogonal-Complement Distance Formula, and Graph-Subspace Geometry

This module formalizes the `N⁻¹`-weighted canonical angle and subspace-distance theory of
Haibo Li, *Subspace projection regularization for large-scale Bayesian linear inverse problems*
(`arXiv:2310.18618v1`) under standard Lean axioms:

1. **Weighted cosine similarity, maximum canonical angle, and subspace distance**: coordinate-space
   `N⁻¹`-weighted cosine similarity `weightedCosSim`, minimax maximum canonical angle
   `weightedMaxAngle`, and subspace distance `weightedSubspaceDist`, together with sharp range
   bounds (`[0, 1]`, `[0, π / 2]`, `[0, 1]`), genuine `IsLeast` / `IsGreatest` attainment on
   nonzero vectors when `F ≠ ⊥` and `G ≠ ⊥`, and exact precision-whitening bridges to
   `Submodule.maxPrincipalAngle`, `Submodule.directedProjectionGap`, and
   `Submodule.projectionGap`.
2. **Spectral `2`-norm expression via `N⁻¹`-orthonormal bases**: horizontal block-column
   concatenation `blockCols`, extension of any `N⁻¹`-orthonormal `n × k` basis to a full `n × n`
   `N⁻¹`-orthogonal matrix, and the exact identity
   `weightedSubspaceDist N (range F₁) (range G₁) = ‖F₂ᵀ * N⁻¹ * G₁‖` both when `(F₁, F₂)` and
   `(G₁, G₂)` are `N⁻¹`-orthogonal and when only `(F₁, F₂)` and `G₁` are assumed
   `N⁻¹`-orthonormal.
3. **Graph-subspace Gram identity and exact `‖Δ‖ / √(1 + ‖Δ‖²)` distance formula**: stacked graph
   matrix `graphLiftMat` representing `(I_k; Δ)`, the `N⁻¹`-weighted Gram identity
   `(firstCols hr_n Z * graphLiftMat hk Δ)ᵀ * N⁻¹ * (firstCols hr_n Z * graphLiftMat hk Δ) =
   1 + Δᵀ * Δ` with `(1 + Δᵀ * Δ).PosDef`, subspace dimension identities (`finrank = k`), and the
   exact distance formula `‖Δ‖ / √(1 + ‖Δ‖²)` between `range (Z_r * (I_k; Δ))` and `range Z_k`.
4. **Non-degenerate concrete witnesses**: explicit `Fin 2` and `Fin 3` witnesses with anisotropic
   positive-definite covariance matrices `N = diag(1, 4)` and `N = diag(1, 4, 9)` attaining zero,
   acute (`π / 4`), and orthogonal (`π / 2`) weighted canonical angles and nontrivial
   `‖Δ‖ / √(1 + ‖Δ‖²)` graph distances.

## Main declarations

* `Papers.«arxiv-2310.18618».weightedCosSim`, `Papers.«arxiv-2310.18618».weightedMaxAngle`,
  `Papers.«arxiv-2310.18618».weightedSubspaceDist`: `N⁻¹`-weighted cosine similarity, maximum
  canonical angle, and subspace distance.
* `Papers.«arxiv-2310.18618».isLeast_arccos_weightedCosSim`,
  `Papers.«arxiv-2310.18618».isGreatest_weightedMaxAngle`: genuine `min`–`max` attainment on
  nonzero vectors of `F` and `G`.
* `Papers.«arxiv-2310.18618».sin_sInf_arccos_weightedCosSim`,
  `Papers.«arxiv-2310.18618».weightedMaxAngle_eq_maxPrincipalAngle`,
  `Papers.«arxiv-2310.18618».weightedSubspaceDist_eq_projectionGap`: precision-whitening bridges
  to Euclidean orthogonal projections, `Submodule.maxPrincipalAngle`, and
  `Submodule.projectionGap`, yielding equal-dimension symmetry and definiteness.
* `Papers.«arxiv-2310.18618».blockCols`,
  `Papers.«arxiv-2310.18618».exists_isWeightedOrthonormal_blockCols`,
  `Papers.«arxiv-2310.18618».weightedSubspaceDist_of_orthonormal_compl`,
  `Papers.«arxiv-2310.18618».weightedSubspaceDist_eq_opNorm`: `N⁻¹`-orthogonal block
  completion and spectral `2`-norm representation `‖F₂ᵀ * N⁻¹ * G₁‖`.
* `Papers.«arxiv-2310.18618».graphLiftMat`,
  `Papers.«arxiv-2310.18618».posDef_one_add_transpose_mul_self`,
  `Papers.«arxiv-2310.18618».gram_firstCols_mul_graphLiftMat`,
  `Papers.«arxiv-2310.18618».finrank_range_firstCols_mul_graphLiftMat`,
  `Papers.«arxiv-2310.18618».finrank_range_firstCols`,
  `Papers.«arxiv-2310.18618».weightedSubspaceDist_firstCols_mul_graphLiftMat`: graph-basis Gram
  matrix, dimension formulas, and exact `‖Δ‖ / √(1 + ‖Δ‖²)` subspace distance.

## Source correspondence

Corresponds to `manuscript.tex` (lines 660–687 and 734–758):
* Definition `\label{car_angle}` (lines 662–671): `weightedCosSim`, `weightedMaxAngle`,
  `weightedSubspaceDist`, `isLeast_arccos_weightedCosSim`, `isGreatest_weightedMaxAngle`,
  `sin_sInf_arccos_weightedCosSim`, `weightedMaxAngle_eq_maxPrincipalAngle`,
  `weightedSubspaceDist_eq_projectionGap`, `weightedMaxAngle_comm`, `weightedSubspaceDist_comm`,
  `weightedSubspaceDist_eq_zero_iff`.
* Lemma `\label{angle_expres}` (lines 673–686): `blockCols`,
  `exists_isWeightedOrthonormal_blockCols`, `weightedSubspaceDist_of_orthonormal_compl`,
  `weightedSubspaceDist_eq_opNorm`, `opNorm_compl_comm_of_isWeightedOrthonormal`.
* Proof of Theorem `\label{thm4.1}` and `\label{dist_VZ}` (lines 734–758): `graphLiftMat`,
  `range_mulVecLin_mul_of_isUnit`, `posDef_one_add_transpose_mul_self`,
  `gram_firstCols_mul_graphLiftMat`, `finrank_range_firstCols_mul_graphLiftMat`,
  `finrank_range_firstCols`, `weightedSubspaceDist_firstCols_mul_graphLiftMat`,
  `tan_weightedMaxAngle_firstCols_mul_graphLiftMat`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2310_18618

/-! ### 1. Weighted Cosine Similarity, Maximum Canonical Angle, and Whitening Bridge
(`\label{car_angle}`) -/

private lemma isSymm_inv_of_posDef {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) :
    (N⁻¹).IsSymm := by
  change (N⁻¹)ᵀ = N⁻¹
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hN.inv.isHermitian

private lemma projectionGap_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {U₁ U₂ V₁ V₂ : Submodule ℝ E} (hU : U₁ = U₂) (hV : V₁ = V₂) :
    U₁.projectionGap V₁ = U₂.projectionGap V₂ := by
  subst hU; subst hV; rfl

/-- Absolute `N⁻¹`-weighted cosine similarity `|⟨u, v⟩_{N⁻¹}| / (‖u‖_{N⁻¹} * ‖v‖_{N⁻¹})`
between coordinate vectors `u, v : Fin n → ℝ`. -/
noncomputable def weightedCosSim {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) : ℝ :=
  |weightedInner N⁻¹ u v| / (weightedVecNorm N⁻¹ u * weightedVecNorm N⁻¹ v)

/-- Definitional unfolding of `weightedCosSim`. -/
theorem weightedCosSim_def {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    weightedCosSim N u v =
      |weightedInner N⁻¹ u v| / (weightedVecNorm N⁻¹ u * weightedVecNorm N⁻¹ v) := rfl

@[simp, grind =] theorem weightedCosSim_zero_left {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) : weightedCosSim N 0 v = 0 := by
  rw [weightedCosSim_def, weightedInner_zero_left, abs_zero, zero_div]

@[simp, grind =] theorem weightedCosSim_zero_right {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) : weightedCosSim N u 0 = 0 := by
  rw [weightedCosSim_def, weightedInner_zero_right, abs_zero, zero_div]

@[simp, grind =] theorem weightedCosSim_neg_left {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) : weightedCosSim N (-u) v = weightedCosSim N u v := by
  rw [weightedCosSim_def, weightedInner_neg_left, abs_neg, weightedVecNorm_neg, weightedCosSim_def]

@[simp, grind =] theorem weightedCosSim_neg_right {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) : weightedCosSim N u (-v) = weightedCosSim N u v := by
  rw [weightedCosSim_def, weightedInner_neg_right, abs_neg, weightedVecNorm_neg, weightedCosSim_def]

/-- Scaling invariance of `weightedCosSim` in its first argument for nonzero scalars. -/
theorem weightedCosSim_smul_left {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : c ≠ 0)
    (u v : Fin n → ℝ) : weightedCosSim N (c • u) v = weightedCosSim N u v := by
  rw [weightedCosSim_def, weightedInner_smul_left, abs_mul, weightedVecNorm_smul, mul_assoc,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc), weightedCosSim_def]

/-- Scaling invariance of `weightedCosSim` in its second argument for nonzero scalars. -/
theorem weightedCosSim_smul_right {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : c ≠ 0)
    (u v : Fin n → ℝ) : weightedCosSim N u (c • v) = weightedCosSim N u v := by
  rw [weightedCosSim_def, weightedInner_smul_right, abs_mul, weightedVecNorm_smul,
    mul_left_comm (weightedVecNorm N⁻¹ u) |c| (weightedVecNorm N⁻¹ v),
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc), weightedCosSim_def]

/-- Symmetry of `weightedCosSim N` when `N` is positive definite. -/
theorem weightedCosSim_comm {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef)
    (u v : Fin n → ℝ) : weightedCosSim N u v = weightedCosSim N v u := by
  rw [weightedCosSim_def, weightedCosSim_def, weightedInner_comm (isSymm_inv_of_posDef hN),
    mul_comm]

/-- Self cosine similarity equals `1` for any nonzero vector when `N.PosDef`. -/
theorem weightedCosSim_self {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef)
    {u : Fin n → ℝ} (hu : u ≠ 0) : weightedCosSim N u u = 1 := by
  have hpos : 0 < weightedInner N⁻¹ u u := weightedInner_self_pos hN.inv hu
  rw [weightedCosSim_def, abs_of_pos hpos, ← sq, weightedVecNorm_sq hN.inv.posSemidef,
    div_self hpos.ne']

/-- Nonnegativity of `weightedCosSim`. -/
theorem weightedCosSim_nonneg {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    0 ≤ weightedCosSim N u v :=
  div_nonneg (abs_nonneg _) (mul_nonneg (weightedVecNorm_nonneg _ _) (weightedVecNorm_nonneg _ _))

/-- Weighted Cauchy–Schwarz upper bound `weightedCosSim N u v ≤ 1` for `N.PosDef`. -/
theorem weightedCosSim_le_one {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef)
    (u v : Fin n → ℝ) : weightedCosSim N u v ≤ 1 := by
  rw [weightedCosSim_def]
  rcases eq_or_lt_of_le
      (mul_nonneg (weightedVecNorm_nonneg N⁻¹ u) (weightedVecNorm_nonneg N⁻¹ v)) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (abs_weightedInner_le hN.inv.posSemidef u v)

/-- Membership `weightedCosSim N u v ∈ [0, 1]` for `N.PosDef`. -/
theorem weightedCosSim_mem_Icc {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef)
    (u v : Fin n → ℝ) : weightedCosSim N u v ∈ Set.Icc 0 1 :=
  ⟨weightedCosSim_nonneg N u v, weightedCosSim_le_one hN u v⟩

/-- Precision-whitened Euclidean representation of `weightedCosSim` under `N⁻¹ = L_Nᵀ * L_N`. -/
theorem weightedCosSim_eq_whitened {n : ℕ} {N L_N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N.PosDef) (hLN : N⁻¹ = L_Nᵀ * L_N) (u v : Fin n → ℝ) :
    let hL_unit := isUnit_of_inv_eq_transpose_mul_self hN hLN
    weightedCosSim N u v =
      |⟪whitenEquiv L_N hL_unit u, whitenEquiv L_N hL_unit v⟫_ℝ| /
        (‖whitenEquiv L_N hL_unit u‖ * ‖whitenEquiv L_N hL_unit v‖) := by
  intro hL_unit
  rw [weightedCosSim_def, hLN, inner_whitenEquiv, norm_whitenEquiv, norm_whitenEquiv]

/-- Maximum canonical angle `Θ(F, G) ∈ [0, π / 2]` between subspaces `F, G ≤ ℝⁿ` with respect
to the `N⁻¹`-weighted inner product. -/
noncomputable def weightedMaxAngle {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (F G : Submodule ℝ (Fin n → ℝ)) : ℝ :=
  if F = ⊥ ∨ G = ⊥ then 0
  else sSup ((fun u : Fin n → ℝ ↦
    sInf ((fun v : Fin n → ℝ ↦ Real.arccos (weightedCosSim N u v)) ''
      {v ∈ (G : Set (Fin n → ℝ)) | v ≠ 0})) ''
    {u ∈ (F : Set (Fin n → ℝ)) | u ≠ 0})

/-- Definitional unfolding of `weightedMaxAngle`. -/
theorem weightedMaxAngle_def {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (F G : Submodule ℝ (Fin n → ℝ)) :
    weightedMaxAngle N F G =
      if F = ⊥ ∨ G = ⊥ then 0
      else sSup ((fun u : Fin n → ℝ ↦
        sInf ((fun v : Fin n → ℝ ↦ Real.arccos (weightedCosSim N u v)) ''
          {v ∈ (G : Set (Fin n → ℝ)) | v ≠ 0})) ''
        {u ∈ (F : Set (Fin n → ℝ)) | u ≠ 0}) := rfl

/-- Subspace distance `dist(F, G) = sin Θ(F, G)` between subspaces `F, G ≤ ℝⁿ` with respect to
the `N⁻¹`-weighted inner product. -/
noncomputable def weightedSubspaceDist {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (F G : Submodule ℝ (Fin n → ℝ)) : ℝ :=
  Real.sin (weightedMaxAngle N F G)

/-- Definitional unfolding of `weightedSubspaceDist`. -/
theorem weightedSubspaceDist_def {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (F G : Submodule ℝ (Fin n → ℝ)) :
    weightedSubspaceDist N F G = Real.sin (weightedMaxAngle N F G) := rfl

@[simp, grind =] theorem weightedMaxAngle_bot_left {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (G : Submodule ℝ (Fin n → ℝ)) : weightedMaxAngle N ⊥ G = 0 := by
  rw [weightedMaxAngle_def, ite_eq_left (Or.inl rfl)]

@[simp, grind =] theorem weightedMaxAngle_bot_right {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (F : Submodule ℝ (Fin n → ℝ)) : weightedMaxAngle N F ⊥ = 0 := by
  rw [weightedMaxAngle_def, ite_eq_left (Or.inr rfl)]

@[simp, grind =] theorem weightedSubspaceDist_bot_left {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (G : Submodule ℝ (Fin n → ℝ)) : weightedSubspaceDist N ⊥ G = 0 := by
  rw [weightedSubspaceDist_def, weightedMaxAngle_bot_left, Real.sin_zero]

@[simp, grind =] theorem weightedSubspaceDist_bot_right {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (F : Submodule ℝ (Fin n → ℝ)) : weightedSubspaceDist N F ⊥ = 0 := by
  rw [weightedSubspaceDist_def, weightedMaxAngle_bot_right, Real.sin_zero]

private lemma map_ne_bot_iff {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (e : E₁ ≃ₗ[ℝ] E₂) (S : Submodule ℝ E₁) :
    S.map e.toLinearMap ≠ ⊥ ↔ S ≠ ⊥ := by
  rw [ne_eq, ne_eq, ← (Submodule.map_injective_of_injective e.injective).eq_iff, Submodule.map_bot]

private lemma isGreatest_euclideanCosSim {n : ℕ}
    {G' : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hG' : G' ≠ ⊥)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsGreatest ((fun y : EuclideanSpace ℝ (Fin n) ↦ |⟪x, y⟫_ℝ| / (‖x‖ * ‖y‖)) ''
      {y ∈ (G' : Set (EuclideanSpace ℝ (Fin n))) | y ≠ 0})
      (‖G'.starProjection x‖ / ‖x‖) := by
  let p : EuclideanSpace ℝ (Fin n) := G'.starProjection x
  have hinner_eq : ∀ y ∈ G', ⟪x, y⟫_ℝ = ⟪p, y⟫_ℝ := fun y hy ↦ by
    have horth : ⟪x - p, y⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal hy (Submodule.sub_starProjection_mem_orthogonal x)
    linarith [inner_sub_left (𝕜 := ℝ) x p y]
  refine ⟨?_, ?_⟩
  · by_cases hx0 : x = 0
    · obtain ⟨y₀, hy₀G, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hG'
      exact ⟨y₀, ⟨hy₀G, hy₀_ne⟩, by simp [hx0]⟩
    · by_cases hp0 : p = 0
      · obtain ⟨y₀, hy₀G, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hG'
        refine ⟨y₀, ⟨hy₀G, hy₀_ne⟩, ?_⟩
        dsimp only; rw [hinner_eq y₀ hy₀G, show G'.starProjection x = p from rfl, hp0]; simp
      · refine ⟨p, ⟨G'.starProjection_apply_mem x, hp0⟩, ?_⟩
        have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
        dsimp only
        rw [hinner_eq p (G'.starProjection_apply_mem x), real_inner_self_eq_norm_sq,
          abs_of_nonneg (sq_nonneg ‖p‖), sq, mul_div_mul_right _ _ hp_pos.ne']
  · rintro _ ⟨y, ⟨hyG, hy_ne⟩, rfl⟩; dsimp only
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      rw [hinner_eq y hyG, div_le_div_iff₀ (mul_pos hx_pos hy_pos) hx_pos]
      calc |⟪p, y⟫_ℝ| * ‖x‖ ≤ (‖p‖ * ‖y‖) * ‖x‖ := by gcongr; exact abs_real_inner_le_norm p y
        _ = ‖p‖ * (‖x‖ * ‖y‖) := by ring

/-- Explicit whitening formula and `IsLeast` attainment for the inner `arccos` minimum over
`{v ∈ G | v ≠ 0}`. -/
theorem isLeast_arccos_weightedCosSim_whitened {n : ℕ} {N L_N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N.PosDef) (hLN : N⁻¹ = L_Nᵀ * L_N) {G : Submodule ℝ (Fin n → ℝ)} (hG : G ≠ ⊥)
    (u : Fin n → ℝ) :
    let hL_unit := isUnit_of_inv_eq_transpose_mul_self hN hLN
    let G' := G.map (whitenEquiv L_N hL_unit).toLinearMap
    IsLeast ((fun v : Fin n → ℝ ↦ Real.arccos (weightedCosSim N u v)) ''
      {v ∈ (G : Set (Fin n → ℝ)) | v ≠ 0})
      (Real.arccos (‖G'.starProjection (whitenEquiv L_N hL_unit u)‖ /
        ‖whitenEquiv L_N hL_unit u‖)) := by
  intro hL_unit G'
  let e := whitenEquiv L_N hL_unit
  have hG' : G' ≠ ⊥ := (map_ne_bot_iff e G).mpr hG
  obtain ⟨⟨y₀, ⟨hy₀G', hy₀_ne⟩, hy₀_eq⟩, hy₀_max⟩ := isGreatest_euclideanCosSim hG' (e u)
  dsimp only at hy₀_eq
  obtain ⟨v₀, hv₀G, hv₀_eq⟩ := Submodule.mem_map.mp hy₀G'
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hy₀_ne (by rw [← hv₀_eq, h0, map_zero])
  refine ⟨⟨v₀, ⟨hv₀G, hv₀_ne⟩, ?_⟩, ?_⟩
  · dsimp only; rw [weightedCosSim_eq_whitened hN hLN u v₀]
    change Real.arccos (|⟪e u, e.toLinearMap v₀⟫_ℝ| / (‖e u‖ * ‖e.toLinearMap v₀‖)) = _
    rw [hv₀_eq, hy₀_eq]
  · rintro _ ⟨v, ⟨hvG, hv_ne⟩, rfl⟩; dsimp only
    have hevG' : e v ∈ G' := Submodule.mem_map.mpr ⟨v, hvG, rfl⟩
    have hev_ne : e v ≠ 0 := fun h0 ↦ hv_ne (e.injective (h0.trans (map_zero e).symm))
    have hle : |⟪e u, e v⟫_ℝ| / (‖e u‖ * ‖e v‖) ≤
        ‖G'.starProjection (e u)‖ / ‖e u‖ := hy₀_max ⟨e v, ⟨hevG', hev_ne⟩, rfl⟩
    rw [weightedCosSim_eq_whitened hN hLN u v]
    exact Real.arccos_le_arccos hle

/-- Genuine minimum attainment (`IsLeast`) for the inner `sInf` of `arccos (weightedCosSim N u v)`
over `{v ∈ G | v ≠ 0}` whenever `N.PosDef` and `G ≠ ⊥`. -/
theorem isLeast_arccos_weightedCosSim {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N.PosDef) {G : Submodule ℝ (Fin n → ℝ)} (hG : G ≠ ⊥) (u : Fin n → ℝ) :
    IsLeast ((fun v : Fin n → ℝ ↦ Real.arccos (weightedCosSim N u v)) ''
      {v ∈ (G : Set (Fin n → ℝ)) | v ≠ 0})
      (sInf ((fun v : Fin n → ℝ ↦ Real.arccos (weightedCosSim N u v)) ''
        {v ∈ (G : Set (Fin n → ℝ)) | v ≠ 0})) := by
  obtain ⟨L_N, -, -, hLN⟩ := exists_cholesky_inv hN
  have hleast := isLeast_arccos_weightedCosSim_whitened hN hLN hG u
  rwa [hleast.csInf_eq]

/-- Exact whitened orthogonal-projection residual formula for the sine of the inner minimum angle:
for `N.PosDef`, `N⁻¹ = L_Nᵀ * L_N`, `G ≠ ⊥`, and `u ≠ 0`,
`sin (inf_{v ∈ G \ {0}} arccos (weightedCosSim N u v))` equals
`‖whitenEquiv u - P_{G'} (whitenEquiv u)‖ / ‖whitenEquiv u‖`. -/
theorem sin_sInf_arccos_weightedCosSim {n : ℕ} {N L_N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N.PosDef) (hLN : N⁻¹ = L_Nᵀ * L_N) {G : Submodule ℝ (Fin n → ℝ)}
    (hG : G ≠ ⊥) {u : Fin n → ℝ} (hu : u ≠ 0) :
    let hL_unit := isUnit_of_inv_eq_transpose_mul_self hN hLN
    let G' := G.map (whitenEquiv L_N hL_unit).toLinearMap
    Real.sin (sInf ((fun v : Fin n → ℝ ↦ Real.arccos (weightedCosSim N u v)) ''
      {v ∈ (G : Set (Fin n → ℝ)) | v ≠ 0})) =
      ‖whitenEquiv L_N hL_unit u - G'.starProjection (whitenEquiv L_N hL_unit u)‖ /
        ‖whitenEquiv L_N hL_unit u‖ := by
  intro hL_unit G'
  let x : EuclideanSpace ℝ (Fin n) := whitenEquiv L_N hL_unit u
  have hx_ne : x ≠ 0 := fun h0 ↦
    hu ((whitenEquiv L_N hL_unit).injective (h0.trans (map_zero _).symm))
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hleast := isLeast_arccos_weightedCosSim_whitened hN hLN hG u
  rw [hleast.csInf_eq, Real.sin_arccos]
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection x G'
  rw [Submodule.starProjection_orthogonal_val] at hpyth
  have hdiff : 1 - (‖G'.starProjection x‖ / ‖x‖) ^ 2 =
      (‖x - G'.starProjection x‖ / ‖x‖) ^ 2 := by
    rw [div_pow, div_pow, one_sub_div (pow_pos hx_pos 2).ne']; congr 1; linarith
  rw [hdiff, Real.sqrt_sq (div_nonneg (norm_nonneg _) hx_pos.le)]

private lemma sInf_arccos_weightedCosSim_eq_arcsin {n : ℕ} {N L_N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N.PosDef) (hLN : N⁻¹ = L_Nᵀ * L_N) {G : Submodule ℝ (Fin n → ℝ)}
    (hG : G ≠ ⊥) {u : Fin n → ℝ} (hu : u ≠ 0) :
    let hL_unit := isUnit_of_inv_eq_transpose_mul_self hN hLN
    let G' := G.map (whitenEquiv L_N hL_unit).toLinearMap
    sInf ((fun v : Fin n → ℝ ↦ Real.arccos (weightedCosSim N u v)) ''
      {v ∈ (G : Set (Fin n → ℝ)) | v ≠ 0}) =
      Real.arcsin (‖G'ᗮ.starProjection (whitenEquiv L_N hL_unit u)‖ /
        ‖whitenEquiv L_N hL_unit u‖) := by
  intro hL_unit G'
  have hleast := isLeast_arccos_weightedCosSim_whitened hN hLN hG u
  let x : EuclideanSpace ℝ (Fin n) := whitenEquiv L_N hL_unit u
  have hx_ne : x ≠ 0 := fun h0 ↦
    hu ((whitenEquiv L_N hL_unit).injective (h0.trans (map_zero _).symm))
  have hc_nonneg : 0 ≤ ‖G'.starProjection x‖ / ‖x‖ :=
    div_nonneg (norm_nonneg _) (norm_pos_iff.mpr hx_ne).le
  have hθ_le : Real.arccos (‖G'.starProjection x‖ / ‖x‖) ≤ Real.pi / 2 :=
    Real.arccos_le_pi_div_two.mpr hc_nonneg
  have hsin := sin_sInf_arccos_weightedCosSim hN hLN hG hu
  dsimp only at hsin
  rw [← Submodule.starProjection_orthogonal_val] at hsin
  calc sInf ((fun v : Fin n → ℝ ↦ Real.arccos (weightedCosSim N u v)) ''
        {v ∈ (G : Set (Fin n → ℝ)) | v ≠ 0})
      = Real.arcsin (Real.sin (sInf ((fun v : Fin n → ℝ ↦ Real.arccos (weightedCosSim N u v)) ''
          {v ∈ (G : Set (Fin n → ℝ)) | v ≠ 0}))) := by
        rw [hleast.csInf_eq,
          Real.arcsin_sin (by linarith [Real.arccos_nonneg (‖G'.starProjection x‖ / ‖x‖),
            Real.pi_pos]) hθ_le]
    _ = Real.arcsin (‖G'ᗮ.starProjection x‖ / ‖x‖) := by rw [hsin]

private lemma isGreatest_directedProjectionGap_whitened {n : ℕ}
    {N L_N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) (hLN : N⁻¹ = L_Nᵀ * L_N)
    {F G : Submodule ℝ (Fin n → ℝ)} (hF : F ≠ ⊥) (hG : G ≠ ⊥) :
    let hL_unit := isUnit_of_inv_eq_transpose_mul_self hN hLN
    let F' := F.map (whitenEquiv L_N hL_unit).toLinearMap
    let G' := G.map (whitenEquiv L_N hL_unit).toLinearMap
    IsGreatest ((fun u : Fin n → ℝ ↦
      sInf ((fun v : Fin n → ℝ ↦ Real.arccos (weightedCosSim N u v)) ''
        {v ∈ (G : Set (Fin n → ℝ)) | v ≠ 0})) ''
      {u ∈ (F : Set (Fin n → ℝ)) | u ≠ 0})
      (Real.arcsin (F'.directedProjectionGap G')) := by
  intro hL_unit F' G'
  let e := whitenEquiv L_N hL_unit
  have hF' : F' ≠ ⊥ := (map_ne_bot_iff e F).mpr hF
  obtain ⟨x₁, hx₁F', hx₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF'
  have hx₁_pos : 0 < ‖x₁‖ := norm_pos_iff.mpr hx₁_ne
  let s₁ : F' := ⟨‖x₁‖⁻¹ • x₁, F'.smul_mem _ hx₁F'⟩
  have hs₁_sphere : s₁ ∈ Metric.sphere (0 : F') 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖(‖x₁‖⁻¹ • x₁ : EuclideanSpace ℝ (Fin n))‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx₁_pos.ne']
  let φ : F' → ℝ := fun w ↦ ‖G'ᗮ.starProjection (w : EuclideanSpace ℝ (Fin n))‖
  have hcont : Continuous φ :=
    Continuous.norm (G'ᗮ.starProjection.continuous.comp continuous_subtype_val)
  obtain ⟨w₀, hw₀_mem, hw₀_max⟩ :=
    (isCompact_sphere (0 : F') 1).exists_isMaxOn ⟨s₁, hs₁_sphere⟩ hcont.continuousOn
  have hw₀_norm : ‖(w₀ : EuclideanSpace ℝ (Fin n))‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hw₀_mem
  have hw₀_ne : (w₀ : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hw₀_norm; exact zero_ne_one hw₀_norm
  have hgap_eq : F'.directedProjectionGap G' = φ w₀ := by
    refine le_antisymm ?_ ?_
    · refine (Submodule.directedProjectionGap_le_iff F' G' (norm_nonneg _)).mpr fun x hx ↦ ?_
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let w : F' := ⟨‖x‖⁻¹ • x, F'.smul_mem _ hx⟩
        have hw_mem : w ∈ Metric.sphere (0 : F') 1 := by
          rw [Metric.mem_sphere, dist_zero_right]
          change ‖(‖x‖⁻¹ • x : EuclideanSpace ℝ (Fin n))‖ = 1
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx_pos.ne']
        have hle : φ w ≤ φ w₀ := hw₀_max hw_mem
        have hφw : φ w = ‖x‖⁻¹ * ‖G'ᗮ.starProjection x‖ := by
          change ‖G'ᗮ.starProjection (‖x‖⁻¹ • x)‖ = _
          rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
        rw [hφw, inv_mul_le_iff₀ hx_pos, mul_comm] at hle; exact hle
    · have h := (Submodule.directedProjectionGap_le_iff F' G'
        (Submodule.directedProjectionGap_nonneg F' G')).mp le_rfl w₀ w₀.2
      rwa [hw₀_norm, mul_one] at h
  obtain ⟨u₀, hu₀F, hu₀_eq⟩ := Submodule.mem_map.mp w₀.2
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hw₀_ne (by rw [← hu₀_eq, h0, map_zero])
  refine ⟨⟨u₀, ⟨hu₀F, hu₀_ne⟩, ?_⟩, ?_⟩
  · dsimp only; rw [sInf_arccos_weightedCosSim_eq_arcsin hN hLN hG hu₀_ne]
    change Real.arcsin (‖G'ᗮ.starProjection (e.toLinearMap u₀)‖ / ‖e.toLinearMap u₀‖) = _
    rw [hu₀_eq, hw₀_norm, div_one, hgap_eq]
  · rintro _ ⟨u, ⟨huF, hu_ne⟩, rfl⟩; dsimp only
    rw [sInf_arccos_weightedCosSim_eq_arcsin hN hLN hG hu_ne]
    apply Real.arcsin_le_arcsin
    change ‖G'ᗮ.starProjection (e u)‖ / ‖e u‖ ≤ _
    have heu_ne : e u ≠ 0 := fun h0 ↦ hu_ne (e.injective (h0.trans (map_zero e).symm))
    have heu_pos : 0 < ‖e u‖ := norm_pos_iff.mpr heu_ne
    rw [div_le_iff₀ heu_pos]
    exact (Submodule.directedProjectionGap_le_iff F' G'
      (Submodule.directedProjectionGap_nonneg F' G')).mp le_rfl (e u)
      (Submodule.mem_map.mpr ⟨u, huF, rfl⟩)

/-- For nontrivial subspaces `F ≠ ⊥` and `G ≠ ⊥`, `weightedMaxAngle N F G` equals
`arcsin (F'.directedProjectionGap G')` under any whitening `N⁻¹ = L_Nᵀ * L_N`. -/
theorem weightedMaxAngle_eq_arcsin_directedProjectionGap {n : ℕ}
    {N L_N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) (hLN : N⁻¹ = L_Nᵀ * L_N)
    {F G : Submodule ℝ (Fin n → ℝ)} (hF : F ≠ ⊥) (hG : G ≠ ⊥) :
    let hL_unit := isUnit_of_inv_eq_transpose_mul_self hN hLN
    weightedMaxAngle N F G =
      Real.arcsin
        ((F.map (whitenEquiv L_N hL_unit).toLinearMap).directedProjectionGap
          (G.map (whitenEquiv L_N hL_unit).toLinearMap)) := by
  intro hL_unit
  rw [weightedMaxAngle_def, ite_eq_right (not_or.mpr ⟨hF, hG⟩),
    (isGreatest_directedProjectionGap_whitened hN hLN hF hG).csSup_eq]

/-- Genuine maximum attainment (`IsGreatest`) for the outer `sSup` in `weightedMaxAngle N F G`
over `{u ∈ F | u ≠ 0}` whenever `N.PosDef`, `F ≠ ⊥`, and `G ≠ ⊥`. -/
theorem isGreatest_weightedMaxAngle {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N.PosDef) {F G : Submodule ℝ (Fin n → ℝ)} (hF : F ≠ ⊥) (hG : G ≠ ⊥) :
    IsGreatest ((fun u : Fin n → ℝ ↦
      sInf ((fun v : Fin n → ℝ ↦ Real.arccos (weightedCosSim N u v)) ''
        {v ∈ (G : Set (Fin n → ℝ)) | v ≠ 0})) ''
      {u ∈ (F : Set (Fin n → ℝ)) | u ≠ 0})
      (weightedMaxAngle N F G) := by
  obtain ⟨L_N, -, -, hLN⟩ := exists_cholesky_inv hN
  rw [weightedMaxAngle_eq_arcsin_directedProjectionGap hN hLN hF hG]
  exact isGreatest_directedProjectionGap_whitened hN hLN hF hG

/-- For nontrivial subspaces `F ≠ ⊥` and `G ≠ ⊥`, `weightedSubspaceDist N F G` equals the whitened
directed projection gap `F'.directedProjectionGap G'`. -/
theorem weightedSubspaceDist_eq_directedProjectionGap {n : ℕ}
    {N L_N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) (hLN : N⁻¹ = L_Nᵀ * L_N)
    {F G : Submodule ℝ (Fin n → ℝ)} (hF : F ≠ ⊥) (hG : G ≠ ⊥) :
    let hL_unit := isUnit_of_inv_eq_transpose_mul_self hN hLN
    weightedSubspaceDist N F G =
      (F.map (whitenEquiv L_N hL_unit).toLinearMap).directedProjectionGap
        (G.map (whitenEquiv L_N hL_unit).toLinearMap) := by
  intro hL_unit
  let F' := F.map (whitenEquiv L_N hL_unit).toLinearMap
  let G' := G.map (whitenEquiv L_N hL_unit).toLinearMap
  rw [weightedSubspaceDist_def, weightedMaxAngle_eq_arcsin_directedProjectionGap hN hLN hF hG]
  exact Real.sin_arcsin (by linarith [Submodule.directedProjectionGap_nonneg F' G'])
    (Submodule.directedProjectionGap_le_one F' G')

/-- Nonnegativity `0 ≤ weightedMaxAngle N F G` for `N.PosDef`. -/
theorem weightedMaxAngle_nonneg {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef)
    (F G : Submodule ℝ (Fin n → ℝ)) : 0 ≤ weightedMaxAngle N F G := by
  by_cases hFG : F = ⊥ ∨ G = ⊥
  · rw [weightedMaxAngle_def, ite_eq_left hFG]
  · obtain ⟨hF, hG⟩ := not_or.mp hFG
    obtain ⟨L_N, -, -, hLN⟩ := exists_cholesky_inv hN
    rw [weightedMaxAngle_eq_arcsin_directedProjectionGap hN hLN hF hG]
    exact Real.arcsin_nonneg.mpr (Submodule.directedProjectionGap_nonneg _ _)

/-- Upper bound `weightedMaxAngle N F G ≤ π / 2` for `N.PosDef`. -/
theorem weightedMaxAngle_le_pi_div_two {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef)
    (F G : Submodule ℝ (Fin n → ℝ)) : weightedMaxAngle N F G ≤ Real.pi / 2 := by
  by_cases hFG : F = ⊥ ∨ G = ⊥
  · rw [weightedMaxAngle_def, ite_eq_left hFG]; linarith [Real.pi_pos]
  · obtain ⟨hF, hG⟩ := not_or.mp hFG
    obtain ⟨L_N, -, -, hLN⟩ := exists_cholesky_inv hN
    rw [weightedMaxAngle_eq_arcsin_directedProjectionGap hN hLN hF hG]
    exact Real.arcsin_le_pi_div_two _

/-- Nonnegativity `0 ≤ weightedSubspaceDist N F G` for `N.PosDef`. -/
theorem weightedSubspaceDist_nonneg {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef)
    (F G : Submodule ℝ (Fin n → ℝ)) : 0 ≤ weightedSubspaceDist N F G := by
  rw [weightedSubspaceDist_def]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (weightedMaxAngle_nonneg hN F G)
    ((weightedMaxAngle_le_pi_div_two hN F G).trans (by linarith [Real.pi_pos]))

/-- Upper bound `weightedSubspaceDist N F G ≤ 1`. -/
theorem weightedSubspaceDist_le_one {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (F G : Submodule ℝ (Fin n → ℝ)) : weightedSubspaceDist N F G ≤ 1 := by
  rw [weightedSubspaceDist_def]; exact Real.sin_le_one _

/-- Membership `weightedSubspaceDist N F G ∈ [0, 1]` for `N.PosDef`. -/
theorem weightedSubspaceDist_mem_Icc {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef)
    (F G : Submodule ℝ (Fin n → ℝ)) : weightedSubspaceDist N F G ∈ Set.Icc 0 1 :=
  ⟨weightedSubspaceDist_nonneg hN F G, weightedSubspaceDist_le_one N F G⟩

/-- Inverse-sine recovery `arcsin (weightedSubspaceDist N F G) = weightedMaxAngle N F G`. -/
theorem arcsin_weightedSubspaceDist {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef)
    (F G : Submodule ℝ (Fin n → ℝ)) :
    Real.arcsin (weightedSubspaceDist N F G) = weightedMaxAngle N F G := by
  rw [weightedSubspaceDist_def]
  exact Real.arcsin_sin (by linarith [weightedMaxAngle_nonneg hN F G, Real.pi_pos])
    (weightedMaxAngle_le_pi_div_two hN F G)

/-- Equal-dimension whitening bridge for the maximum canonical angle: when
`Module.finrank ℝ F = Module.finrank ℝ G` (including dimension `0`), `weightedMaxAngle N F G`
coincides with `Submodule.maxPrincipalAngle` of the whitened subspaces. -/
theorem weightedMaxAngle_eq_maxPrincipalAngle {n : ℕ} {N L_N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N.PosDef) (hLN : N⁻¹ = L_Nᵀ * L_N) {F G : Submodule ℝ (Fin n → ℝ)}
    (hdim : Module.finrank ℝ F = Module.finrank ℝ G) :
    let hL_unit := isUnit_of_inv_eq_transpose_mul_self hN hLN
    weightedMaxAngle N F G =
      (F.map (whitenEquiv L_N hL_unit).toLinearMap).maxPrincipalAngle
        (G.map (whitenEquiv L_N hL_unit).toLinearMap) := by
  intro hL_unit
  let e := whitenEquiv L_N hL_unit
  by_cases hF : F = ⊥
  · have hG : G = ⊥ :=
      Submodule.finrank_eq_zero.mp (hdim.symm.trans (Submodule.finrank_eq_zero.mpr hF))
    subst hF; subst hG; rw [weightedMaxAngle_bot_left, Submodule.maxPrincipalAngle_self]
  · have hG : G ≠ ⊥ := fun hG0 ↦
      hF (Submodule.finrank_eq_zero.mp (hdim.trans (Submodule.finrank_eq_zero.mpr hG0)))
    have hdim_map : Module.finrank ℝ (F.map e.toLinearMap) =
        Module.finrank ℝ (G.map e.toLinearMap) := by
      rw [LinearEquiv.finrank_map_eq e F, LinearEquiv.finrank_map_eq e G, hdim]
    rw [weightedMaxAngle_eq_arcsin_directedProjectionGap hN hLN hF hG,
      Submodule.maxPrincipalAngle_eq_arcsin_directedProjectionGap _ _ hdim_map]

/-- Equal-dimension whitening bridge for subspace distance: when
`Module.finrank ℝ F = Module.finrank ℝ G` (including dimension `0`), `weightedSubspaceDist N F G`
coincides with `Submodule.projectionGap` of the whitened subspaces. -/
theorem weightedSubspaceDist_eq_projectionGap {n : ℕ} {N L_N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N.PosDef) (hLN : N⁻¹ = L_Nᵀ * L_N) {F G : Submodule ℝ (Fin n → ℝ)}
    (hdim : Module.finrank ℝ F = Module.finrank ℝ G) :
    let hL_unit := isUnit_of_inv_eq_transpose_mul_self hN hLN
    weightedSubspaceDist N F G =
      (F.map (whitenEquiv L_N hL_unit).toLinearMap).projectionGap
        (G.map (whitenEquiv L_N hL_unit).toLinearMap) := by
  intro hL_unit
  rw [weightedSubspaceDist_def, weightedMaxAngle_eq_maxPrincipalAngle hN hLN hdim,
    Submodule.sin_maxPrincipalAngle]

/-- Symmetry of `weightedMaxAngle` on equal-dimension subspaces. -/
theorem weightedMaxAngle_comm {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef)
    {F G : Submodule ℝ (Fin n → ℝ)} (hdim : Module.finrank ℝ F = Module.finrank ℝ G) :
    weightedMaxAngle N F G = weightedMaxAngle N G F := by
  obtain ⟨L_N, -, -, hLN⟩ := exists_cholesky_inv hN
  rw [weightedMaxAngle_eq_maxPrincipalAngle hN hLN hdim,
    weightedMaxAngle_eq_maxPrincipalAngle hN hLN hdim.symm, Submodule.maxPrincipalAngle_comm]

/-- Symmetry of `weightedSubspaceDist` on equal-dimension subspaces. -/
theorem weightedSubspaceDist_comm {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef)
    {F G : Submodule ℝ (Fin n → ℝ)} (hdim : Module.finrank ℝ F = Module.finrank ℝ G) :
    weightedSubspaceDist N F G = weightedSubspaceDist N G F := by
  rw [weightedSubspaceDist_def, weightedSubspaceDist_def, weightedMaxAngle_comm hN hdim]

/-- Vanishing of `weightedMaxAngle N F F` for any subspace `F` when `N.PosDef`. -/
theorem weightedMaxAngle_self {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef)
    (F : Submodule ℝ (Fin n → ℝ)) : weightedMaxAngle N F F = 0 := by
  obtain ⟨L_N, -, -, hLN⟩ := exists_cholesky_inv hN
  rw [weightedMaxAngle_eq_maxPrincipalAngle hN hLN rfl, Submodule.maxPrincipalAngle_self]

/-- Vanishing of `weightedSubspaceDist N F F` for any subspace `F` when `N.PosDef`. -/
theorem weightedSubspaceDist_self {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef)
    (F : Submodule ℝ (Fin n → ℝ)) : weightedSubspaceDist N F F = 0 := by
  rw [weightedSubspaceDist_def, weightedMaxAngle_self hN F, Real.sin_zero]

/-- Definiteness `weightedMaxAngle N F G = 0 ↔ F = G` for equal-dimension subspaces. -/
theorem weightedMaxAngle_eq_zero_iff {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef)
    {F G : Submodule ℝ (Fin n → ℝ)} (hdim : Module.finrank ℝ F = Module.finrank ℝ G) :
    weightedMaxAngle N F G = 0 ↔ F = G := by
  obtain ⟨L_N, -, -, hLN⟩ := exists_cholesky_inv hN
  let e := whitenEquiv L_N (isUnit_of_inv_eq_transpose_mul_self hN hLN)
  rw [weightedMaxAngle_eq_maxPrincipalAngle hN hLN hdim, Submodule.maxPrincipalAngle_eq_zero_iff]
  exact (Submodule.map_injective_of_injective e.injective).eq_iff

/-- Definiteness `weightedSubspaceDist N F G = 0 ↔ F = G` for equal-dimension subspaces. -/
theorem weightedSubspaceDist_eq_zero_iff {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef)
    {F G : Submodule ℝ (Fin n → ℝ)} (hdim : Module.finrank ℝ F = Module.finrank ℝ G) :
    weightedSubspaceDist N F G = 0 ↔ F = G := by
  obtain ⟨L_N, -, -, hLN⟩ := exists_cholesky_inv hN
  let e := whitenEquiv L_N (isUnit_of_inv_eq_transpose_mul_self hN hLN)
  rw [weightedSubspaceDist_eq_projectionGap hN hLN hdim, Submodule.projectionGap_eq_zero_iff]
  exact (Submodule.map_injective_of_injective e.injective).eq_iff

/-! ### 2. Block-Column Partitioning and Matrix-Norm Expression of Subspace Distance
(`\label{angle_expres}`) -/

private lemma finSumSplit {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℝ) :
    ∑ j : Fin n, f j =
      (∑ j : Fin k, f (Fin.castLE hk j)) + ∑ j : Fin (n - k), f ⟨k + j.1, by omega⟩ := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    { toFun := Sum.elim (Fin.castLE hk) (fun j ↦ ⟨k + j.1, by omega⟩)
      invFun := fun j ↦ if hj : j.1 < k then Sum.inl ⟨j.1, hj⟩ else Sum.inr ⟨j.1 - k, by omega⟩
      left_inv := by
        rintro (j | j)
        · simp [j.2]
        · simp [show ¬ (k + j.1 < k) by omega]
      right_inv := fun j ↦ by
        by_cases hj : j.1 < k
        · simp [hj]
        · simp only [hj, ↓reduceDIte, Sum.elim_inr]; ext; dsimp; omega }
  rw [← e.sum_comp, Fintype.sum_sum_type]; rfl

private lemma mul_transpose_eq_one_of_transpose_mul_eq_one {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) : U * Uᵀ = 1 := by
  have hd : Uᵀ.det * U.det = 1 := by rw [← Matrix.det_mul, hU, Matrix.det_one]
  have hdet : IsUnit U.det := ⟨⟨U.det, Uᵀ.det, mul_comm Uᵀ.det U.det ▸ hd, hd⟩, rfl⟩
  have hinv : Uᵀ = U⁻¹ := by
    calc Uᵀ = Uᵀ * (U * U⁻¹) := by rw [Matrix.mul_nonsing_inv U hdet, Matrix.mul_one]
      _ = (Uᵀ * U) * U⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = U⁻¹ := by rw [hU, Matrix.one_mul]
  rw [hinv, Matrix.mul_nonsing_inv U hdet]

/-- Horizontal concatenation `(F₁, F₂)` of `m × k` and `m × (n - k)` matrices into an `m × n`
matrix for `k ≤ n`. -/
def blockCols {m n k : ℕ} (hk : k ≤ n) (F₁ : Matrix (Fin m) (Fin k) ℝ)
    (F₂ : Matrix (Fin m) (Fin (n - k)) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if hj : j.1 < k then F₁ i ⟨j.1, hj⟩ else F₂ i ⟨j.1 - k, by omega⟩

/-- Definitional unfolding of `blockCols`. -/
theorem blockCols_def {m n k : ℕ} (hk : k ≤ n) (F₁ : Matrix (Fin m) (Fin k) ℝ)
    (F₂ : Matrix (Fin m) (Fin (n - k)) ℝ) :
    blockCols hk F₁ F₂ =
      Matrix.of fun i j ↦
        if hj : j.1 < k then F₁ i ⟨j.1, hj⟩ else F₂ i ⟨j.1 - k, by omega⟩ := rfl

@[simp, grind =] theorem blockCols_apply {m n k : ℕ} (hk : k ≤ n) (F₁ : Matrix (Fin m) (Fin k) ℝ)
    (F₂ : Matrix (Fin m) (Fin (n - k)) ℝ) (i : Fin m) (j : Fin n) :
    blockCols hk F₁ F₂ i j =
      if hj : j.1 < k then F₁ i ⟨j.1, hj⟩ else F₂ i ⟨j.1 - k, by omega⟩ := rfl

/-- Left-block entry access for `blockCols` at `Fin.castLE hk j`. -/
@[grind =] theorem blockCols_apply_castLE {m n k : ℕ} (hk : k ≤ n)
    (F₁ : Matrix (Fin m) (Fin k) ℝ) (F₂ : Matrix (Fin m) (Fin (n - k)) ℝ) (i : Fin m) (j : Fin k) :
    blockCols hk F₁ F₂ i (Fin.castLE hk j) = F₁ i j := by simp [blockCols_apply, j.2]

/-- Right-block entry access for `blockCols` at shifted column index `k + j`. -/
theorem blockCols_apply_shift {m n k : ℕ} (hk : k ≤ n) (F₁ : Matrix (Fin m) (Fin k) ℝ)
    (F₂ : Matrix (Fin m) (Fin (n - k)) ℝ) (i : Fin m) (j : Fin (n - k)) :
    blockCols hk F₁ F₂ i ⟨k + j.1, by omega⟩ = F₂ i j := by
  have hnot : ¬ ((⟨k + j.1, by omega⟩ : Fin n).1 < k) := by dsimp; omega
  rw [blockCols_apply, dite_eq_right hnot]; congr 1; ext; dsimp; omega

/-- Slicing the first `k` columns of `blockCols hk F₁ F₂` recovers `F₁`. -/
@[simp, grind =] theorem firstCols_blockCols {m n k : ℕ} (hk : k ≤ n)
    (F₁ : Matrix (Fin m) (Fin k) ℝ) (F₂ : Matrix (Fin m) (Fin (n - k)) ℝ) :
    firstCols hk (blockCols hk F₁ F₂) = F₁ := by ext i j; simp

/-- Left matrix multiplication distributes into `blockCols`. -/
theorem mul_blockCols {l m n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin l) (Fin m) ℝ)
    (F₁ : Matrix (Fin m) (Fin k) ℝ) (F₂ : Matrix (Fin m) (Fin (n - k)) ℝ) :
    A * blockCols hk F₁ F₂ = blockCols hk (A * F₁) (A * F₂) := by
  ext i j; rw [Matrix.mul_apply, blockCols_apply]; split_ifs with hj <;> simp [Matrix.mul_apply, hj]

/-- Slicing the leading `k` columns of a `W`-orthonormal matrix preserves `W`-orthonormality. -/
theorem IsWeightedOrthonormal.firstCols {n q k : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin q) ℝ} (hX : IsWeightedOrthonormal W X) (hk : k ≤ q) :
    IsWeightedOrthonormal W (firstCols hk X) := by
  rw [isWeightedOrthonormal_iff] at hX ⊢; ext i j
  have hentry := congrArg (fun M : Matrix (Fin q) (Fin q) ℝ ↦
    M (Fin.castLE hk i) (Fin.castLE hk j)) hX
  rw [Matrix.one_apply] at hentry ⊢
  simpa [firstCols_def, Matrix.mul_apply, (Fin.castLE_injective hk).eq_iff] using hentry

/-- The column space of any `W`-orthonormal `n × k` matrix has dimension `k`. -/
theorem IsWeightedOrthonormal.finrank_range_mulVecLin {n k : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin k) ℝ} (hV : IsWeightedOrthonormal W V) :
    Module.finrank ℝ (LinearMap.range V.mulVecLin) = k := by
  rw [LinearMap.finrank_range_of_inj hV.mulVec_injective, Module.finrank_fin_fun]

private lemma map_whitenEquiv_range_mulVecLin {n k : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : IsUnit L) (V : Matrix (Fin n) (Fin k) ℝ) :
    (LinearMap.range V.mulVecLin).map (whitenEquiv L hL).toLinearMap =
      LinearMap.range (L * V).toEuclideanLin := by
  ext z; constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨WithLp.toLp 2 y, by ext i; simp [whitenEquiv_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec_mulVec]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨V *ᵥ y.ofLp, ⟨y.ofLp, rfl⟩, by ext i; simp [whitenEquiv_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec_mulVec]⟩

private lemma l2_opNorm_mul_of_transpose_mul_self_eq_one {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} (hU : Uᵀ * U = 1) (M : Matrix (Fin p) (Fin q) ℝ) :
    ‖U * M‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hprod : (U * M)ᴴ * (U * M) = Mᴴ * M := by
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
    calc Mᵀ * Uᵀ * (U * M) = Mᵀ * (Uᵀ * U) * M := by simp only [Matrix.mul_assoc]
      _ = Mᵀ * M := by rw [hU, Matrix.mul_one]
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hprod,
    Matrix.l2_opNorm_conjTranspose_mul_self, sq]

private lemma starProjection_orthogonal_range_of_blockCols {n k : ℕ} (hk : k ≤ n)
    {U₁ : Matrix (Fin n) (Fin k) ℝ} {U₂ : Matrix (Fin n) (Fin (n - k)) ℝ}
    (hU : (blockCols hk U₁ U₂)ᵀ * blockCols hk U₁ U₂ = 1) :
    (LinearMap.range U₁.toEuclideanLin)ᗮ.starProjection =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (U₂ * U₂ᵀ) := by
  let U := blockCols hk U₁ U₂
  have hUU : U * Uᵀ = 1 := mul_transpose_eq_one_of_transpose_mul_eq_one hU
  have hU₁₂ : U₁ᵀ * U₂ = 0 := by
    ext i j
    have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦
      M (Fin.castLE hk i) ⟨k + j.1, by omega⟩) hU
    rw [Matrix.one_apply, ite_eq_right
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)] at hentry
    rw [Matrix.zero_apply, ← hentry, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.transpose_apply, blockCols_apply_castLE,
      blockCols_apply_shift]
  have hpart : U₁ * U₁ᵀ + U₂ * U₂ᵀ = 1 := by
    ext p q
    have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M p q) hUU
    rw [← hentry, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      finSumSplit hk]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.transpose_apply, Matrix.transpose_apply]
      change U₁ p j * U₁ q j = blockCols hk U₁ U₂ p (Fin.castLE hk j) *
        blockCols hk U₁ U₂ q (Fin.castLE hk j)
      rw [blockCols_apply_castLE, blockCols_apply_castLE]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.transpose_apply, Matrix.transpose_apply]
      change U₂ p j * U₂ q j = blockCols hk U₁ U₂ p ⟨k + j.1, by omega⟩ *
        blockCols hk U₁ U₂ q ⟨k + j.1, by omega⟩
      rw [blockCols_apply_shift, blockCols_apply_shift]
  ext1 z
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (K := (LinearMap.range U₁.toEuclideanLin)ᗮ) ?_ fun w hw ↦ ?_
  · rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
    have hdot : (U₁ *ᵥ v.ofLp) ⬝ᵥ ((U₂ * U₂ᵀ) *ᵥ z.ofLp) = 0 := by
      have hmv : (U₁ *ᵥ v.ofLp) ⬝ᵥ ((U₂ * U₂ᵀ) *ᵥ z.ofLp) =
          v.ofLp ⬝ᵥ ((U₁ᵀ * U₂ * U₂ᵀ) *ᵥ z.ofLp) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hmv, hU₁₂, Matrix.zero_mul, Matrix.zero_mulVec, dotProduct_zero]
    have hinner : ⟪U₁.toEuclideanLin v,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (U₂ * U₂ᵀ) z⟫_ℝ =
        (U₁ *ᵥ v.ofLp) ⬝ᵥ ((U₂ * U₂ᵀ) *ᵥ z.ofLp) := by
      simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, mul_comm]
    rw [hinner, hdot]
  · have hdiff : z - Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (U₂ * U₂ᵀ) z =
        U₁.toEuclideanLin (WithLp.toLp 2 (U₁ᵀ *ᵥ z.ofLp)) := by
      have h1 : (1 - U₂ * U₂ᵀ : Matrix (Fin n) (Fin n) ℝ) = U₁ * U₁ᵀ :=
        (eq_sub_iff_add_eq.mpr hpart).symm
      ext p
      change z.ofLp p - ((U₂ * U₂ᵀ) *ᵥ z.ofLp) p = (U₁ *ᵥ (U₁ᵀ *ᵥ z.ofLp)) p
      have hmv : z.ofLp - (U₂ * U₂ᵀ) *ᵥ z.ofLp = (U₁ * U₁ᵀ) *ᵥ z.ofLp := by
        rw [← h1, Matrix.sub_mulVec, Matrix.one_mulVec]
      simpa only [Pi.sub_apply, Matrix.mulVec_mulVec] using congrFun hmv p
    rw [hdiff]
    exact Submodule.inner_right_of_mem_orthogonal (K := LinearMap.range U₁.toEuclideanLin)
      ⟨WithLp.toLp 2 (U₁ᵀ *ᵥ z.ofLp), rfl⟩ hw

/-- Spectral `2`-norm formula for `weightedSubspaceDist` requiring an `N⁻¹`-orthogonal completion
`(F₁, F₂)` only on the first subspace and `N⁻¹`-orthonormality of `G₁` on the second. -/
theorem weightedSubspaceDist_of_orthonormal_compl {n k : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N.PosDef) (hk : k ≤ n) {F₁ G₁ : Matrix (Fin n) (Fin k) ℝ}
    {F₂ : Matrix (Fin n) (Fin (n - k)) ℝ}
    (hF : IsWeightedOrthonormal N⁻¹ (blockCols hk F₁ F₂))
    (hG₁ : IsWeightedOrthonormal N⁻¹ G₁) :
    weightedSubspaceDist N (LinearMap.range F₁.mulVecLin) (LinearMap.range G₁.mulVecLin) =
      ‖F₂ᵀ * N⁻¹ * G₁‖ := by
  obtain ⟨L_N, -, hL_unit, hLN⟩ := exists_cholesky_inv hN
  have hF₁ : IsWeightedOrthonormal N⁻¹ F₁ := by
    simpa only [firstCols_blockCols] using hF.firstCols hk
  have hdim : Module.finrank ℝ (LinearMap.range F₁.mulVecLin) =
      Module.finrank ℝ (LinearMap.range G₁.mulVecLin) := by
    rw [hF₁.finrank_range_mulVecLin, hG₁.finrank_range_mulVecLin]
  let U₁ := L_N * F₁
  let U₂ := L_N * F₂
  let V₁ := L_N * G₁
  have hU_orth : (blockCols hk U₁ U₂)ᵀ * blockCols hk U₁ U₂ = 1 := by
    rw [← mul_blockCols hk L_N F₁ F₂, Matrix.transpose_mul]
    calc (blockCols hk F₁ F₂)ᵀ * L_Nᵀ * (L_N * blockCols hk F₁ F₂)
        = (blockCols hk F₁ F₂)ᵀ * (L_Nᵀ * L_N) * blockCols hk F₁ F₂ := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [← hLN, isWeightedOrthonormal_iff.mp hF]
  have hU₂_orth : U₂ᵀ * U₂ = 1 := by
    ext i j
    have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦
      M ⟨k + i.1, by omega⟩ ⟨k + j.1, by omega⟩) hU_orth
    rw [Matrix.one_apply] at hentry ⊢
    have heq : (⟨k + i.1, by omega⟩ : Fin n) = ⟨k + j.1, by omega⟩ ↔ i = j := by
      constructor
      · intro h; ext; have := congrArg Fin.val h; dsimp at this; omega
      · rintro rfl; rfl
    simp only [heq] at hentry
    rw [← hentry, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.transpose_apply, blockCols_apply_shift,
      blockCols_apply_shift]
  have hV₁_orth : V₁ᵀ * V₁ = 1 := by
    calc (L_N * G₁)ᵀ * (L_N * G₁) = G₁ᵀ * (L_Nᵀ * L_N) * G₁ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [← hLN, isWeightedOrthonormal_iff.mp hG₁]
  let X_V : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    V₁.toEuclideanLin.toContinuousLinearMap
  have hXV_iso : Isometry X_V := AddMonoidHomClass.isometry_of_norm X_V fun y ↦ by
    change ‖WithLp.toLp 2 (V₁ *ᵥ y.ofLp)‖ = ‖y‖
    rw [← weightedVecNorm_transpose_mul_self V₁ y.ofLp, hV₁_orth, weightedVecNorm_one,
      WithLp.toLp_ofLp]
  have hdim_E : Module.finrank ℝ (LinearMap.range V₁.toEuclideanLin) =
      Module.finrank ℝ (LinearMap.range U₁.toEuclideanLin) := by
    let e := whitenEquiv L_N hL_unit
    rw [← map_whitenEquiv_range_mulVecLin L_N hL_unit G₁,
      ← map_whitenEquiv_range_mulVecLin L_N hL_unit F₁,
      LinearEquiv.finrank_map_eq e, LinearEquiv.finrank_map_eq e, hdim]
  have hgap := weightedSubspaceDist_eq_projectionGap hN hLN hdim
  dsimp only at hgap
  have hXV_gap : X_V.range.directedProjectionGap (LinearMap.range U₁.toEuclideanLin) =
      ‖(LinearMap.range U₁.toEuclideanLin)ᗮ.starProjection ∘L X_V‖ :=
    (Submodule.norm_starProjection_orthogonal_comp
      (LinearMap.range U₁.toEuclideanLin) hXV_iso).symm
  rw [hgap,
    projectionGap_congr (map_whitenEquiv_range_mulVecLin L_N hL_unit F₁)
      (map_whitenEquiv_range_mulVecLin L_N hL_unit G₁),
    Submodule.projectionGap_comm,
    Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq _ _ hdim_E]
  change X_V.range.directedProjectionGap (LinearMap.range U₁.toEuclideanLin) = _
  rw [hXV_gap, starProjection_orthogonal_range_of_blockCols hk hU_orth]
  have hcomp_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (U₂ * U₂ᵀ) ∘L X_V =
      ((U₂ * (U₂ᵀ * V₁)).toEuclideanLin.toContinuousLinearMap) := by
    ext y p
    simp [X_V, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hnorm_eq : ‖(U₂ * (U₂ᵀ * V₁)).toEuclideanLin.toContinuousLinearMap‖ =
      ‖U₂ * (U₂ᵀ * V₁)‖ := rfl
  have hcross : U₂ᵀ * V₁ = F₂ᵀ * N⁻¹ * G₁ := by
    dsimp only [U₂, V₁]; rw [Matrix.transpose_mul, hLN]; simp only [Matrix.mul_assoc]
  rw [hcomp_eq, hnorm_eq, l2_opNorm_mul_of_transpose_mul_self_eq_one hU₂_orth, hcross]

/-- Every `N⁻¹`-orthonormal `n × k` matrix `G₁` (`k ≤ n`) extends to an `n × n` `N⁻¹`-orthonormal
matrix `blockCols hk G₁ G₂`. -/
theorem exists_isWeightedOrthonormal_blockCols {n k : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N.PosDef) (hk : k ≤ n) {G₁ : Matrix (Fin n) (Fin k) ℝ}
    (hG₁ : IsWeightedOrthonormal N⁻¹ G₁) :
    ∃ G₂ : Matrix (Fin n) (Fin (n - k)) ℝ, IsWeightedOrthonormal N⁻¹ (blockCols hk G₁ G₂) := by
  obtain ⟨L_N, -, hL_unit, hLN⟩ := exists_cholesky_inv hN
  let e := whitenEquiv L_N hL_unit
  let G' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    (LinearMap.range G₁.mulVecLin).map e.toLinearMap
  have hdim_G' : Module.finrank ℝ G' = k := by
    rw [LinearEquiv.finrank_map_eq e, hG₁.finrank_range_mulVecLin]
  have hdim_orth : Module.finrank ℝ G'ᗮ = n - k := by
    have hsum := Submodule.finrank_add_finrank_orthogonal G'
    rw [hdim_G', finrank_euclideanSpace, Fintype.card_fin] at hsum; omega
  let b₂ : OrthonormalBasis (Fin (n - k)) ℝ G'ᗮ :=
    (stdOrthonormalBasis ℝ G'ᗮ).reindex (finCongr hdim_orth)
  let G₂ : Matrix (Fin n) (Fin (n - k)) ℝ :=
    Matrix.of fun p j ↦ e.symm (b₂ j : EuclideanSpace ℝ (Fin n)) p
  refine ⟨G₂, isWeightedOrthonormal_iff_weightedInner_col.mpr fun a b ↦ ?_⟩
  rw [hLN, weightedInner_transpose_mul_self]
  have hcol_left : ∀ j : Fin k,
      WithLp.toLp 2 (L_N *ᵥ (blockCols hk G₁ G₂).col (Fin.castLE hk j)) = e (G₁.col j) :=
    fun j ↦ by
      have hc : (blockCols hk G₁ G₂).col (Fin.castLE hk j) = G₁.col j := by ext p; simp
      rw [hc]; rfl
  have hcol_right : ∀ j : Fin (n - k),
      WithLp.toLp 2 (L_N *ᵥ (blockCols hk G₁ G₂).col ⟨k + j.1, by omega⟩) =
        (b₂ j : EuclideanSpace ℝ (Fin n)) := fun j ↦ by
    have hc : (blockCols hk G₁ G₂).col ⟨k + j.1, by omega⟩ =
        e.symm (b₂ j : EuclideanSpace ℝ (Fin n)) := by
      ext p; rw [Matrix.col_apply, blockCols_apply_shift]; rfl
    rw [hc, ← whitenEquiv_apply L_N hL_unit, e.apply_symm_apply]
  have hG₁_mem : ∀ j : Fin k, e (G₁.col j) ∈ G' := fun j ↦
    Submodule.mem_map.mpr ⟨G₁.col j, ⟨Pi.single j 1, by simp⟩, rfl⟩
  by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
  · let a' : Fin k := ⟨a.1, ha⟩
    let b' : Fin k := ⟨b.1, hb⟩
    have ha_eq : a = Fin.castLE hk a' := Fin.ext rfl
    have hb_eq : b = Fin.castLE hk b' := Fin.ext rfl
    rw [ha_eq, hb_eq, hcol_left a', hcol_left b', inner_whitenEquiv L_N hL_unit, ← hLN,
      hG₁.weightedInner_col]
    simp only [(Fin.castLE_injective hk).eq_iff]
  · let a' : Fin k := ⟨a.1, ha⟩
    let b' : Fin (n - k) := ⟨b.1 - k, by omega⟩
    have ha_eq : a = Fin.castLE hk a' := Fin.ext rfl
    have hb_eq : b = ⟨k + b'.1, by omega⟩ := by ext; dsimp [b']; omega
    rw [ite_eq_right (fun h : a = b ↦ hb (h ▸ ha)), ha_eq, hb_eq, hcol_left a', hcol_right b']
    exact Submodule.inner_right_of_mem_orthogonal (hG₁_mem a') (b₂ b').2
  · let a' : Fin (n - k) := ⟨a.1 - k, by omega⟩
    let b' : Fin k := ⟨b.1, hb⟩
    have ha_eq : a = ⟨k + a'.1, by omega⟩ := by ext; dsimp [a']; omega
    have hb_eq : b = Fin.castLE hk b' := Fin.ext rfl
    rw [ite_eq_right (fun h : a = b ↦ ha (h.symm ▸ hb)), ha_eq, hb_eq, hcol_right a', hcol_left b']
    exact Submodule.inner_left_of_mem_orthogonal (hG₁_mem b') (b₂ a').2
  · let a' : Fin (n - k) := ⟨a.1 - k, by omega⟩
    let b' : Fin (n - k) := ⟨b.1 - k, by omega⟩
    have ha_eq : a = ⟨k + a'.1, by omega⟩ := by ext; dsimp [a']; omega
    have hb_eq : b = ⟨k + b'.1, by omega⟩ := by ext; dsimp [b']; omega
    have heq : a = b ↔ a' = b' := by
      rw [ha_eq, hb_eq]; constructor
      · intro h; ext; have := congrArg Fin.val h; dsimp at this; omega
      · intro h; ext; dsimp; exact congrArg (k + ·) (congrArg Fin.val h)
    simp only [heq]
    rw [ha_eq, hb_eq, hcol_right a', hcol_right b', ← Submodule.coe_inner,
      orthonormal_iff_ite.mp b₂.orthonormal a' b']

/-- Matrix-norm representation of weighted subspace distance: for two `N⁻¹`-orthonormal `n × n`
partitioned matrices `(F₁, F₂)` and `(G₁, G₂)`,
`weightedSubspaceDist N (range F₁) (range G₁) = ‖F₂ᵀ * N⁻¹ * G₁‖`. -/
theorem weightedSubspaceDist_eq_opNorm {n k : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N.PosDef) (hk : k ≤ n) {F₁ G₁ : Matrix (Fin n) (Fin k) ℝ}
    {F₂ G₂ : Matrix (Fin n) (Fin (n - k)) ℝ}
    (hF : IsWeightedOrthonormal N⁻¹ (blockCols hk F₁ F₂))
    (hG : IsWeightedOrthonormal N⁻¹ (blockCols hk G₁ G₂)) :
    weightedSubspaceDist N (LinearMap.range F₁.mulVecLin) (LinearMap.range G₁.mulVecLin) =
      ‖F₂ᵀ * N⁻¹ * G₁‖ := by
  have hG₁ : IsWeightedOrthonormal N⁻¹ G₁ := by
    simpa only [firstCols_blockCols] using hG.firstCols hk
  exact weightedSubspaceDist_of_orthonormal_compl hN hk hF hG₁

/-- Cross-Gram norm symmetry `‖F₂ᵀ * N⁻¹ * G₁‖ = ‖G₂ᵀ * N⁻¹ * F₁‖` for `N⁻¹`-orthonormal
partitioned matrices `(F₁, F₂)` and `(G₁, G₂)`. -/
theorem opNorm_compl_comm_of_isWeightedOrthonormal {n k : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N.PosDef) (hk : k ≤ n) {F₁ G₁ : Matrix (Fin n) (Fin k) ℝ}
    {F₂ G₂ : Matrix (Fin n) (Fin (n - k)) ℝ}
    (hF : IsWeightedOrthonormal N⁻¹ (blockCols hk F₁ F₂))
    (hG : IsWeightedOrthonormal N⁻¹ (blockCols hk G₁ G₂)) :
    ‖F₂ᵀ * N⁻¹ * G₁‖ = ‖G₂ᵀ * N⁻¹ * F₁‖ := by
  have hF₁ : IsWeightedOrthonormal N⁻¹ F₁ := by
    simpa only [firstCols_blockCols] using hF.firstCols hk
  have hG₁ : IsWeightedOrthonormal N⁻¹ G₁ := by
    simpa only [firstCols_blockCols] using hG.firstCols hk
  have hdim : Module.finrank ℝ (LinearMap.range F₁.mulVecLin) =
      Module.finrank ℝ (LinearMap.range G₁.mulVecLin) := by
    rw [hF₁.finrank_range_mulVecLin, hG₁.finrank_range_mulVecLin]
  rw [← weightedSubspaceDist_eq_opNorm hN hk hF hG, weightedSubspaceDist_comm hN hdim,
    weightedSubspaceDist_eq_opNorm hN hk hG hF]

/-! ### 3. Graph-Basis Gram Identity and Exact `‖Δ‖ / √(1 + ‖Δ‖²)` Subspace Distance
(`\label{dist_VZ}`) -/

/-- Block graph matrix `(I_k; Δ) ∈ ℝ^{r × k}` stacking the `k × k` identity matrix above
`Δ : Matrix (Fin (r - k)) (Fin k) ℝ` for `k ≤ r`. -/
def graphLiftMat {r k : ℕ} (hk : k ≤ r) (Δ : Matrix (Fin (r - k)) (Fin k) ℝ) :
    Matrix (Fin r) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < k then (if (⟨i.1, hi⟩ : Fin k) = j then 1 else 0)
    else Δ ⟨i.1 - k, by omega⟩ j

/-- Definitional unfolding of `graphLiftMat`. -/
theorem graphLiftMat_def {r k : ℕ} (hk : k ≤ r) (Δ : Matrix (Fin (r - k)) (Fin k) ℝ) :
    graphLiftMat hk Δ =
      Matrix.of fun i j ↦
        if hi : i.1 < k then (if (⟨i.1, hi⟩ : Fin k) = j then 1 else 0)
        else Δ ⟨i.1 - k, by omega⟩ j := rfl

@[simp, grind =] theorem graphLiftMat_apply {r k : ℕ} (hk : k ≤ r)
    (Δ : Matrix (Fin (r - k)) (Fin k) ℝ) (i : Fin r) (j : Fin k) :
    graphLiftMat hk Δ i j =
      if hi : i.1 < k then (if (⟨i.1, hi⟩ : Fin k) = j then 1 else 0)
      else Δ ⟨i.1 - k, by omega⟩ j := rfl

/-- Upper-block entry formula for `graphLiftMat` on `Fin.castLE hk i`. -/
@[grind =] theorem graphLiftMat_apply_castLE {r k : ℕ} (hk : k ≤ r)
    (Δ : Matrix (Fin (r - k)) (Fin k) ℝ) (i j : Fin k) :
    graphLiftMat hk Δ (Fin.castLE hk i) j = if i = j then 1 else 0 := by
  simp [graphLiftMat_apply, i.2]

/-- Lower-block entry formula for `graphLiftMat` at shifted row index `k + i`. -/
theorem graphLiftMat_apply_shift {r k : ℕ} (hk : k ≤ r) (Δ : Matrix (Fin (r - k)) (Fin k) ℝ)
    (i : Fin (r - k)) (j : Fin k) :
    graphLiftMat hk Δ ⟨k + i.1, by omega⟩ j = Δ i j := by
  have hnot : ¬ ((⟨k + i.1, by omega⟩ : Fin r).1 < k) := by dsimp; omega
  rw [graphLiftMat_apply, dite_eq_right hnot]; congr 1; ext; dsimp; omega

/-- Multiplying `firstCols hr_n Z` by `graphLiftMat hk 0` recovers `firstCols (hk.trans hr_n) Z`. -/
@[simp, grind =] theorem firstCols_mul_graphLiftMat_zero {m n r k : ℕ} (hr_n : r ≤ n) (hk : k ≤ r)
    (Z : Matrix (Fin m) (Fin n) ℝ) :
    firstCols hr_n Z * graphLiftMat hk 0 = firstCols (hk.trans hr_n) Z := by
  ext p j; rw [Matrix.mul_apply, finSumSplit hk]
  have h2 : ∑ i : Fin (r - k),
      firstCols hr_n Z p ⟨k + i.1, by omega⟩ * graphLiftMat hk 0 ⟨k + i.1, by omega⟩ j = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [graphLiftMat_apply_shift, Matrix.zero_apply, mul_zero]
  rw [h2, add_zero, Finset.sum_eq_single j]
  · simp
  · intro i _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Right multiplication by an invertible `k × k` matrix preserves the column space `mulVecLin`. -/
theorem range_mulVecLin_mul_of_isUnit {m k : ℕ} (X : Matrix (Fin m) (Fin k) ℝ)
    {R : Matrix (Fin k) (Fin k) ℝ} (hR : IsUnit R) :
    LinearMap.range (X * R).mulVecLin = LinearMap.range X.mulVecLin := by
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩; exact ⟨R *ᵥ y, by simp [Matrix.mulVec_mulVec]⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨R⁻¹ *ᵥ y, by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hdet]⟩

/-- Euclidean Gram identity `(graphLiftMat hk Δ)ᵀ * graphLiftMat hk Δ = 1 + Δᵀ * Δ`. -/
theorem transpose_graphLiftMat_mul_self {r k : ℕ} (hk : k ≤ r)
    (Δ : Matrix (Fin (r - k)) (Fin k) ℝ) :
    (graphLiftMat hk Δ)ᵀ * graphLiftMat hk Δ = 1 + Δᵀ * Δ := by
  ext a b
  rw [Matrix.mul_apply, finSumSplit hk, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
  congr 1
  · rw [Finset.sum_eq_single a]
    · rw [Matrix.transpose_apply, graphLiftMat_apply_castLE, graphLiftMat_apply_castLE,
        ite_eq_left rfl, one_mul]
    · intro i _ hne
      rw [Matrix.transpose_apply, graphLiftMat_apply_castLE, ite_eq_right hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ a) h
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.transpose_apply, graphLiftMat_apply_shift,
      graphLiftMat_apply_shift]

/-- Positive definiteness of `1 + Δᵀ * Δ` for every rectangular real matrix `Δ`. -/
theorem posDef_one_add_transpose_mul_self {p k : ℕ} (Δ : Matrix (Fin p) (Fin k) ℝ) :
    (1 + Δᵀ * Δ).PosDef := by
  have hpsd : (Δᵀ * Δ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self Δ
  exact Matrix.PosDef.add_posSemidef Matrix.PosDef.one hpsd

/-- `N⁻¹`-weighted Gram identity for the graph basis `firstCols hr_n Z * graphLiftMat hk Δ`. -/
theorem gram_firstCols_mul_graphLiftMat {n r k : ℕ} {N Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : IsWeightedOrthonormal N⁻¹ Z) (hr_n : r ≤ n) (hk : k ≤ r)
    (Δ : Matrix (Fin (r - k)) (Fin k) ℝ) :
    (firstCols hr_n Z * graphLiftMat hk Δ)ᵀ * N⁻¹ *
      (firstCols hr_n Z * graphLiftMat hk Δ) = 1 + Δᵀ * Δ := by
  have hZr : (firstCols hr_n Z)ᵀ * N⁻¹ * firstCols hr_n Z = 1 :=
    isWeightedOrthonormal_iff.mp (hZ.firstCols hr_n)
  calc (firstCols hr_n Z * graphLiftMat hk Δ)ᵀ * N⁻¹ * (firstCols hr_n Z * graphLiftMat hk Δ)
      = (graphLiftMat hk Δ)ᵀ * ((firstCols hr_n Z)ᵀ * N⁻¹ * firstCols hr_n Z) *
          graphLiftMat hk Δ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = 1 + Δᵀ * Δ := by rw [hZr, Matrix.mul_one, transpose_graphLiftMat_mul_self]

/-- The column space of `firstCols hr_n Z * graphLiftMat hk Δ` has dimension `k`. -/
theorem finrank_range_firstCols_mul_graphLiftMat {n r k : ℕ} {N Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : IsWeightedOrthonormal N⁻¹ Z) (hr_n : r ≤ n) (hk : k ≤ r)
    (Δ : Matrix (Fin (r - k)) (Fin k) ℝ) :
    Module.finrank ℝ (LinearMap.range (firstCols hr_n Z * graphLiftMat hk Δ).mulVecLin) = k := by
  let M := firstCols hr_n Z * graphLiftMat hk Δ
  have hgram : Mᵀ * N⁻¹ * M = 1 + Δᵀ * Δ := gram_firstCols_mul_graphLiftMat hZ hr_n hk Δ
  have hdet : IsUnit (1 + Δᵀ * Δ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_one_add_transpose_mul_self Δ).isUnit
  have hinj : Function.Injective M.mulVecLin := fun x y hxy ↦ by
    have hmul : ((1 + Δᵀ * Δ)⁻¹ * (Mᵀ * N⁻¹ * M)) *ᵥ x =
        ((1 + Δᵀ * Δ)⁻¹ * (Mᵀ * N⁻¹ * M)) *ᵥ y := by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      change (1 + Δᵀ * Δ)⁻¹ *ᵥ (Mᵀ *ᵥ (N⁻¹ *ᵥ (M *ᵥ x))) =
        (1 + Δᵀ * Δ)⁻¹ *ᵥ (Mᵀ *ᵥ (N⁻¹ *ᵥ (M *ᵥ y)))
      rw [show M *ᵥ x = M *ᵥ y from hxy]
    rwa [hgram, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, Matrix.one_mulVec] at hmul
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- The column space of `firstCols hk Z` has dimension `k` for any `N⁻¹`-orthonormal `Z`. -/
theorem finrank_range_firstCols {n k : ℕ} {N Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : IsWeightedOrthonormal N⁻¹ Z) (hk : k ≤ n) :
    Module.finrank ℝ (LinearMap.range (firstCols hk Z).mulVecLin) = k :=
  (hZ.firstCols hk).finrank_range_mulVecLin

private noncomputable def matLinearIsometryEquiv {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Qᵀ * Q = 1) : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  have hQQ : Q * Qᵀ = 1 := mul_transpose_eq_one_of_transpose_mul_eq_one hQ
  { toLinearEquiv :=
      { toLinearMap := Q.toEuclideanLin
        invFun := Qᵀ.toEuclideanLin
        left_inv := fun x ↦ by
          ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hQ]
        right_inv := fun x ↦ by
          ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hQQ] }
    norm_map' := fun x ↦ by
      change ‖WithLp.toLp 2 (Q *ᵥ x.ofLp)‖ = ‖x‖
      rw [← weightedVecNorm_transpose_mul_self Q x.ofLp, hQ, weightedVecNorm_one,
        WithLp.toLp_ofLp] }

private lemma projectionGap_map_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Φ : E ≃ₗᵢ[ℝ] E) (A B : Submodule ℝ E) :
    (A.map Φ.toLinearMap).projectionGap (B.map Φ.toLinearMap) = A.projectionGap B := by
  have hle : ∀ (Ψ : E ≃ₗᵢ[ℝ] E) (U V : Submodule ℝ E),
      (U.map Ψ.toLinearMap).projectionGap (V.map Ψ.toLinearMap) ≤ U.projectionGap V :=
    fun Ψ U V ↦ by
      have hp : ∀ (K : Submodule ℝ E) (y : E),
          (K.map Ψ.toLinearMap).starProjection y = Ψ (K.starProjection (Ψ.symm y)) := fun K y ↦ by
        refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
          (Submodule.mem_map.mpr ⟨K.starProjection (Ψ.symm y), K.starProjection_apply_mem _, rfl⟩)
          fun w hw ↦ ?_
        obtain ⟨a, haK, rfl⟩ := Submodule.mem_map.mp hw
        have hy : y - Ψ (K.starProjection (Ψ.symm y)) =
            Ψ (Ψ.symm y - K.starProjection (Ψ.symm y)) := by rw [map_sub, Ψ.apply_symm_apply]
        rw [hy]
        change ⟪Ψ (Ψ.symm y - K.starProjection (Ψ.symm y)), Ψ a⟫_ℝ = 0
        rw [Ψ.inner_map_map]
        exact Submodule.inner_left_of_mem_orthogonal haK
          (Submodule.sub_starProjection_mem_orthogonal _)
      rw [Submodule.projectionGap_def, Submodule.projectionGap_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
      have hdiff : ((U.map Ψ.toLinearMap).starProjection - (V.map Ψ.toLinearMap).starProjection) y =
          Ψ ((U.starProjection - V.starProjection) (Ψ.symm y)) := by simp [hp, map_sub]
      rw [hdiff, Ψ.norm_map]
      simpa only [Ψ.symm.norm_map] using
        (U.starProjection - V.starProjection).le_opNorm (Ψ.symm y)
  refine le_antisymm (hle Φ A B) ?_
  have hmap_cancel : ∀ K : Submodule ℝ E, (K.map Φ.toLinearMap).map Φ.symm.toLinearMap = K :=
    fun K ↦ by
      ext x; simp only [Submodule.mem_map]; constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha
      · intro hx; exact ⟨Φ x, ⟨x, hx, rfl⟩, Φ.symm_apply_apply x⟩
  exact (projectionGap_congr (hmap_cancel A).symm (hmap_cancel B).symm).trans_le
    (hle Φ.symm (A.map Φ.toLinearMap) (B.map Φ.toLinearMap))

private def shiftCols {n r k : ℕ} (hr_n : r ≤ n) (hk : k ≤ r) : Matrix (Fin n) (Fin (r - k)) ℝ :=
  Matrix.of fun i j ↦ if i = ⟨k + j.1, by omega⟩ then 1 else 0

private lemma transpose_shiftCols_mul_self {n r k : ℕ} (hr_n : r ≤ n) (hk : k ≤ r) :
    (shiftCols hr_n hk)ᵀ * shiftCols hr_n hk = 1 := by
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single ⟨k + a.1, by omega⟩]
  · have heq : (⟨k + a.1, by omega⟩ : Fin n) = ⟨k + b.1, by omega⟩ ↔ a = b := by
      constructor
      · intro h; ext; have := congrArg Fin.val h; dsimp at this; omega
      · rintro rfl; rfl
    simp [shiftCols, heq]
  · intro i _ hne; simp [shiftCols, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma transpose_firstCols_one_mul_shiftCols {n r k : ℕ} (hr_n : r ≤ n) (hk : k ≤ r) :
    (firstCols (hk.trans hr_n) (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ * shiftCols hr_n hk = 0 := by
  ext a b; rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i = ⟨k + b.1, by omega⟩
  · have hne : i ≠ Fin.castLE (hk.trans hr_n) a := by
      intro h; have := congrArg Fin.val (hi.symm.trans h); dsimp at this; omega
    simp [firstCols_apply, hne]
  · simp [shiftCols, hi]

/-- Exact `N⁻¹`-weighted subspace distance formula `‖Δ‖ / √(1 + ‖Δ‖²)` between the graph subspace
`range (firstCols hr_n Z * graphLiftMat hk Δ)` and `range (firstCols (hk.trans hr_n) Z)`. -/
theorem weightedSubspaceDist_firstCols_mul_graphLiftMat {n r k : ℕ}
    {N Z : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) (hZ : IsWeightedOrthonormal N⁻¹ Z)
    (hr_n : r ≤ n) (hk : k ≤ r) (Δ : Matrix (Fin (r - k)) (Fin k) ℝ) :
    weightedSubspaceDist N
      (LinearMap.range (firstCols hr_n Z * graphLiftMat hk Δ).mulVecLin)
      (LinearMap.range (firstCols (hk.trans hr_n) Z).mulVecLin) =
      ‖Δ‖ / Real.sqrt (1 + ‖Δ‖ ^ 2) := by
  obtain ⟨L_N, -, hL_unit, hLN⟩ := exists_cholesky_inv hN
  have hdim : Module.finrank ℝ
      (LinearMap.range (firstCols hr_n Z * graphLiftMat hk Δ).mulVecLin) =
      Module.finrank ℝ (LinearMap.range (firstCols (hk.trans hr_n) Z).mulVecLin) := by
    rw [finrank_range_firstCols_mul_graphLiftMat hZ hr_n hk Δ,
      finrank_range_firstCols hZ (hk.trans hr_n)]
  let Q := L_N * Z
  have hQ : Qᵀ * Q = 1 := by
    calc (L_N * Z)ᵀ * (L_N * Z) = Zᵀ * (L_Nᵀ * L_N) * Z := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [← hLN, isWeightedOrthonormal_iff.mp hZ]
  let Φ := matLinearIsometryEquiv Q hQ
  let E_k := firstCols (hk.trans hr_n) (1 : Matrix (Fin n) (Fin n) ℝ)
  let E_r := firstCols hr_n (1 : Matrix (Fin n) (Fin n) ℝ)
  let S := shiftCols hr_n hk
  let M_Δ : Matrix (Fin n) (Fin n) ℝ := S * Δ * E_kᵀ
  let U₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range E_k.toEuclideanLin
  let X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M_Δ
  have hEk_orth : E_kᵀ * E_k = 1 := by
    have h1 : IsWeightedOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) :=
      by simp [isWeightedOrthonormal_iff]
    simpa [E_k, isWeightedOrthonormal_iff] using h1.firstCols (hk.trans hr_n)
  have hS_orth : Sᵀ * S = 1 := transpose_shiftCols_mul_self hr_n hk
  have hEk_S : E_kᵀ * S = 0 := transpose_firstCols_one_mul_shiftCols hr_n hk
  have hnorm_MΔ : ‖M_Δ‖ = ‖Δ‖ := by
    calc ‖S * Δ * E_kᵀ‖ = ‖S * (Δ * E_kᵀ)‖ := by rw [Matrix.mul_assoc]
      _ = ‖Δ * E_kᵀ‖ := l2_opNorm_mul_of_transpose_mul_self_eq_one hS_orth (Δ * E_kᵀ)
      _ = ‖(Δ * E_kᵀ)ᴴ‖ := (Matrix.l2_opNorm_conjTranspose _).symm
      _ = ‖E_k * Δᴴ‖ := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial E_kᵀ,
              Matrix.transpose_transpose]
      _ = ‖Δᴴ‖ := l2_opNorm_mul_of_transpose_mul_self_eq_one hEk_orth Δᴴ
      _ = ‖Δ‖ := Matrix.l2_opNorm_conjTranspose Δ
  have hmem_orth : ∀ z : EuclideanSpace ℝ (Fin n), z ∈ U₀ᗮ ↔ E_kᵀ *ᵥ z.ofLp = 0 := fun z ↦ by
    rw [Submodule.mem_orthogonal]
    have hinner : ∀ v : EuclideanSpace ℝ (Fin k),
        ⟪E_k.toEuclideanLin v, z⟫_ℝ = v.ofLp ⬝ᵥ (E_kᵀ *ᵥ z.ofLp) := fun v ↦ by
      have hdot : z.ofLp ⬝ᵥ (E_k *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (E_kᵀ *ᵥ z.ofLp) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      simpa [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct] using hdot
    constructor
    · intro hz; ext l
      have he : E_k.toEuclideanLin (EuclideanSpace.single l (1 : ℝ)) ∈ U₀ := ⟨_, rfl⟩
      have hl := (hinner (EuclideanSpace.single l (1 : ℝ))).symm.trans (hz _ he)
      simpa [EuclideanSpace.single] using hl
    · rintro hz _ ⟨v, rfl⟩; rw [hinner v, hz, dotProduct_zero]
  have hX_ang : U₀.IsAngularOperator X := by
    rw [Submodule.isAngularOperator_iff]
    refine ⟨fun z hz ↦ ?_, fun z ↦ (hmem_orth _).mpr ?_⟩
    · rw [hmem_orth] at hz
      ext i; change ((S * Δ * E_kᵀ) *ᵥ z.ofLp) i = 0
      rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]; rfl
    · change E_kᵀ *ᵥ ((S * Δ * E_kᵀ) *ᵥ z.ofLp) = 0
      have h0 : E_kᵀ * (S * Δ * E_kᵀ) = 0 := by
        calc E_kᵀ * (S * Δ * E_kᵀ) = (E_kᵀ * S) * (Δ * E_kᵀ) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hEk_S, Matrix.zero_mul]
      rw [Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]
  have hmat_lift : (1 + M_Δ) * E_k = E_r * graphLiftMat hk Δ := by
    have hsimp : (1 + M_Δ) * E_k = E_k + S * Δ := by
      calc (1 + S * Δ * E_kᵀ) * E_k = E_k + S * Δ * (E_kᵀ * E_k) := by
            rw [Matrix.add_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = E_k + S * Δ := by rw [hEk_orth, Matrix.mul_one]
    rw [hsimp]; ext i j
    have hrhs : (E_r * graphLiftMat hk Δ) i j =
        if hir : i.1 < r then graphLiftMat hk Δ ⟨i.1, hir⟩ j else 0 := by
      rw [Matrix.mul_apply]
      by_cases hir : i.1 < r
      · rw [dite_eq_left hir, Finset.sum_eq_single ⟨i.1, hir⟩]
        · simp [E_r, firstCols_apply, Matrix.one_apply]
        · intro l _ hne
          have hne' : i ≠ Fin.castLE hr_n l := fun h ↦ hne (by ext; exact (congrArg Fin.val h).symm)
          simp [E_r, firstCols_apply, hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hir]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hne' : i ≠ Fin.castLE hr_n l := fun h ↦ hir (h ▸ l.2)
        simp [E_r, firstCols_apply, hne']
    rw [hrhs, Matrix.add_apply, Matrix.mul_apply]
    by_cases hir : i.1 < r
    · rw [dite_eq_left hir]
      by_cases hik : i.1 < k
      · have hs0 : ∑ l : Fin (r - k), S i l * Δ l j = 0 := Finset.sum_eq_zero fun l _ ↦ by
          have hne : i ≠ ⟨k + l.1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [S, shiftCols, hne]
        have heq : (i = Fin.castLE (hk.trans hr_n) j) ↔ (⟨i.1, hik⟩ : Fin k) = j :=
          ⟨fun h ↦ by ext; simpa using congrArg Fin.val h,
           fun h ↦ by ext; simpa using congrArg Fin.val h⟩
        rw [hs0, add_zero]; simp [E_k, firstCols_apply, Matrix.one_apply, hik, heq]
      · have hne : i ≠ Fin.castLE (hk.trans hr_n) j := fun h ↦
          hik (by have := congrArg Fin.val h; dsimp at this; omega)
        have he0 : E_k i j = 0 := by simp [E_k, firstCols_apply, hne]
        rw [he0, zero_add, Finset.sum_eq_single ⟨i.1 - k, by omega⟩]
        · have hi_eq : i = ⟨k + (i.1 - k), by omega⟩ := by ext; dsimp; omega
          simp [S, shiftCols, ← hi_eq, hik]
        · intro l _ hne_l
          have hne_i : i ≠ ⟨k + l.1, by omega⟩ := fun h ↦ hne_l <| by
            ext; have := congrArg Fin.val h; dsimp at this ⊢; omega
          simp [S, shiftCols, hne_i]
        · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right hir]
      have hne : i ≠ Fin.castLE (hk.trans hr_n) j := fun h ↦
        hir (by have := congrArg Fin.val h; dsimp at this; omega)
      have he0 : E_k i j = 0 := by simp [E_k, firstCols_apply, hne]
      have hs0 : ∑ l : Fin (r - k), S i l * Δ l j = 0 := Finset.sum_eq_zero fun l _ ↦ by
        have hne_i : i ≠ ⟨k + l.1, by omega⟩ := fun h ↦
          hir (by have := congrArg Fin.val h; dsimp at this; omega)
        simp [S, shiftCols, hne_i]
      rw [he0, hs0, add_zero]
  have hmul_firstCols : ∀ {q : ℕ} (hq : q ≤ n),
      Q * firstCols hq (1 : Matrix (Fin n) (Fin n) ℝ) = L_N * firstCols hq Z := fun hq ↦ by
    ext p j; rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hq j)]
    · simp [Q, firstCols_apply, Matrix.mul_apply]
    · intro l _ hne; simp [firstCols_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmap_mat : ∀ {q : ℕ} (M : Matrix (Fin n) (Fin q) ℝ),
      (LinearMap.range M.toEuclideanLin).map Φ.toLinearMap =
        LinearMap.range (Q * M).toEuclideanLin := fun M ↦ by
    ext w; constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨v, by ext p; simp [Φ, matLinearIsometryEquiv, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec_mulVec]⟩
    · rintro ⟨v, rfl⟩
      exact ⟨M.toEuclideanLin v, ⟨v, rfl⟩, by ext p; simp [Φ, matLinearIsometryEquiv,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]⟩
  have hact : ∀ v : EuclideanSpace ℝ (Fin k),
      E_k.toEuclideanLin v + X (E_k.toEuclideanLin v) = ((1 + M_Δ) * E_k).toEuclideanLin v :=
    fun v ↦ by
      ext p
      simp [X, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.add_mul, Matrix.mulVec_mulVec]
  have hgraph_eq :
      U₀.graphSubspace X = LinearMap.range (E_r * graphLiftMat hk Δ).toEuclideanLin := by
    rw [← hmat_lift]; ext w; rw [Submodule.mem_graphSubspace]; constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v, (hact v).symm⟩
    · rintro ⟨v, rfl⟩; exact ⟨E_k.toEuclideanLin v, ⟨v, rfl⟩, hact v⟩
  have hmap_U₀ : U₀.map Φ.toLinearMap =
      (LinearMap.range (firstCols (hk.trans hr_n) Z).mulVecLin).map
        (whitenEquiv L_N hL_unit).toLinearMap := by
    rw [hmap_mat E_k, hmul_firstCols (hk.trans hr_n),
      map_whitenEquiv_range_mulVecLin L_N hL_unit]
  have hmap_G : (U₀.graphSubspace X).map Φ.toLinearMap =
      (LinearMap.range (firstCols hr_n Z * graphLiftMat hk Δ).mulVecLin).map
        (whitenEquiv L_N hL_unit).toLinearMap := by
    rw [hgraph_eq, hmap_mat (E_r * graphLiftMat hk Δ), ← Matrix.mul_assoc Q E_r,
      hmul_firstCols hr_n, Matrix.mul_assoc L_N, map_whitenEquiv_range_mulVecLin L_N hL_unit]
  have hgap := weightedSubspaceDist_eq_projectionGap hN hLN hdim
  dsimp only at hgap
  rw [hgap, Submodule.projectionGap_comm, projectionGap_congr hmap_U₀.symm hmap_G.symm,
    projectionGap_map_linearIsometryEquiv Φ, hX_ang.projectionGap_graphSubspace,
    Matrix.l2_opNorm_toEuclideanCLM, hnorm_MΔ]

/-- Strict acute-angle bound `< 1` for the weighted graph subspace distance. -/
theorem weightedSubspaceDist_firstCols_mul_graphLiftMat_lt_one {n r k : ℕ}
    {N Z : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) (hZ : IsWeightedOrthonormal N⁻¹ Z)
    (hr_n : r ≤ n) (hk : k ≤ r) (Δ : Matrix (Fin (r - k)) (Fin k) ℝ) :
    weightedSubspaceDist N
      (LinearMap.range (firstCols hr_n Z * graphLiftMat hk Δ).mulVecLin)
      (LinearMap.range (firstCols (hk.trans hr_n) Z).mulVecLin) < 1 := by
  rw [weightedSubspaceDist_firstCols_mul_graphLiftMat hN hZ hr_n hk Δ]
  have hden : 0 < Real.sqrt (1 + ‖Δ‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_one hden]
  exact (sq_lt_sq₀ (norm_nonneg Δ) hden.le).mp (by rw [Real.sq_sqrt (by positivity)]; linarith)

/-- Tangent formula `tan Θ(S_k, Z_k) = ‖Δ‖` for the `N⁻¹`-weighted graph subspace. -/
theorem tan_weightedMaxAngle_firstCols_mul_graphLiftMat {n r k : ℕ}
    {N Z : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) (hZ : IsWeightedOrthonormal N⁻¹ Z)
    (hr_n : r ≤ n) (hk : k ≤ r) (Δ : Matrix (Fin (r - k)) (Fin k) ℝ) :
    Real.tan (weightedMaxAngle N
      (LinearMap.range (firstCols hr_n Z * graphLiftMat hk Δ).mulVecLin)
      (LinearMap.range (firstCols (hk.trans hr_n) Z).mulVecLin)) = ‖Δ‖ := by
  rw [← arcsin_weightedSubspaceDist hN, Real.tan_arcsin,
    weightedSubspaceDist_firstCols_mul_graphLiftMat hN hZ hr_n hk Δ]
  have hden : 0 < Real.sqrt (1 + ‖Δ‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : 1 - (‖Δ‖ / Real.sqrt (1 + ‖Δ‖ ^ 2)) ^ 2 = (1 / Real.sqrt (1 + ‖Δ‖ ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity),
      one_sub_div (by positivity : (1 + ‖Δ‖ ^ 2 : ℝ) ≠ 0)]; ring
  rw [hsq, Real.sqrt_sq (by positivity), div_div_div_cancel_right₀ hden.ne', div_one]

/-! ### 4. Concrete `Fin 2` and `Fin 3` Weighted Canonical-Angle and Graph-Distance Witnesses -/

/-- Concrete `Fin 2` witness with anisotropic covariance `N = diag(1, 4)` verifying zero,
orthogonal (`π / 2`), and acute (`π / 4`, `dist = 1 / √2`) `N⁻¹`-weighted canonical angles. -/
theorem weightedMaxAngle_finTwo_anisotropic_witness :
    let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let Z₁ : Matrix (Fin 2) (Fin 1) ℝ := firstCols (by decide : 1 ≤ 2) Z
    let Z₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ Z i 1
    let Δ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1]
    N.PosDef ∧ IsWeightedOrthonormal N⁻¹ Z ∧
      weightedMaxAngle N (LinearMap.range Z₁.mulVecLin) (LinearMap.range Z₁.mulVecLin) = 0 ∧
      weightedSubspaceDist N (LinearMap.range Z₁.mulVecLin) (LinearMap.range Z₂.mulVecLin) = 1 ∧
      weightedMaxAngle N (LinearMap.range (Z * graphLiftMat (by decide : 1 ≤ 2) Δ).mulVecLin)
        (LinearMap.range Z₁.mulVecLin) = Real.pi / 4 ∧
      weightedSubspaceDist N (LinearMap.range (Z * graphLiftMat (by decide : 1 ≤ 2) Δ).mulVecLin)
        (LinearMap.range Z₁.mulVecLin) = 1 / Real.sqrt 2 := by
  dsimp only
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let Z₁ : Matrix (Fin 2) (Fin 1) ℝ := firstCols (by decide : 1 ≤ 2) Z
  let Z₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ Z i 1
  let Δ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1]
  have hN : N.PosDef := by rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hN_inv : N⁻¹ = Matrix.diagonal ![1, 1 / 4] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num
  have hZ : IsWeightedOrthonormal N⁻¹ Z := by
    rw [isWeightedOrthonormal_iff, hN_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hblock : blockCols (by decide : 1 ≤ 2) Z₁ Z₂ = Z := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z₁, Z₂, Z, blockCols_apply]
  have hZ₂_orth : IsWeightedOrthonormal N⁻¹ Z₂ := by
    rw [isWeightedOrthonormal_iff, hN_inv]
    ext i j; fin_cases i; fin_cases j
    simp [Z₂, Z, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num
  have hΔ_norm : ‖Δ‖ = 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i; norm_num
    · simpa using norm_le_pi_norm (![1] : Fin 1 → ℝ) 0
  have hdist_orth : weightedSubspaceDist N (LinearMap.range Z₁.mulVecLin)
      (LinearMap.range Z₂.mulVecLin) = 1 := by
    rw [weightedSubspaceDist_of_orthonormal_compl hN (by decide : 1 ≤ 2) (hblock ▸ hZ) hZ₂_orth]
    have hprod : Z₂ᵀ * N⁻¹ * Z₂ = Δ := by
      rw [hN_inv]; ext i j; fin_cases i; fin_cases j
      simp [Z₂, Z, Δ, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num
    rw [hprod, hΔ_norm]
  have hZ_all : firstCols (le_rfl : 2 ≤ 2) Z = Z := by ext i j; rfl
  have hdist_acute : weightedSubspaceDist N
      (LinearMap.range (Z * graphLiftMat (by decide : 1 ≤ 2) Δ).mulVecLin)
      (LinearMap.range Z₁.mulVecLin) = 1 / Real.sqrt 2 := by
    have h := weightedSubspaceDist_firstCols_mul_graphLiftMat hN hZ (le_rfl : 2 ≤ 2)
      (by decide : 1 ≤ 2) Δ
    rw [hZ_all, hΔ_norm, show (1 + 1 ^ 2 : ℝ) = 2 by norm_num] at h
    exact h
  have hsin_eq : (1 : ℝ) / Real.sqrt 2 = Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, div_eq_div_iff (Real.sqrt_pos.mpr zero_lt_two).ne' two_ne_zero,
      one_mul, ← sq, Real.sq_sqrt zero_le_two]
  have hangle_acute : weightedMaxAngle N
      (LinearMap.range (Z * graphLiftMat (by decide : 1 ≤ 2) Δ).mulVecLin)
      (LinearMap.range Z₁.mulVecLin) = Real.pi / 4 := by
    rw [← arcsin_weightedSubspaceDist hN, hdist_acute, hsin_eq]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  exact ⟨hN, hZ, weightedMaxAngle_self hN _, hdist_orth, hangle_acute, hdist_acute⟩

/-- Concrete `Fin 3` witness with `N = diag(1, 4, 9)`, `Z = diag(1, 2, 3)`, and `2 × 1`
perturbation `Δ = (3, 4)ᵀ` (`‖Δ‖ = 5`) attaining `weightedSubspaceDist = 5 / √26`. -/
theorem weightedSubspaceDist_finThree_graph_witness :
    let N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 4, 9]
    let Z : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
    let Δ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![3, 4] i
    N.PosDef ∧ IsWeightedOrthonormal N⁻¹ Z ∧ ‖Δ‖ = 5 ∧
      weightedSubspaceDist N
        (LinearMap.range
          (firstCols (le_rfl : 3 ≤ 3) Z * graphLiftMat (by decide : 1 ≤ 3) Δ).mulVecLin)
        (LinearMap.range (firstCols (by decide : 1 ≤ 3) Z).mulVecLin) =
        5 / Real.sqrt 26 := by
  dsimp only
  let N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 4, 9]
  let Z : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
  let Δ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![3, 4] i
  have hN : N.PosDef := by rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hN_inv : N⁻¹ = Matrix.diagonal ![1, 1 / 4, 1 / 9] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num
  have hZ : IsWeightedOrthonormal N⁻¹ Z := by
    rw [isWeightedOrthonormal_iff, hN_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Z, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hΔ_sq : Δᴴ * Δ = Matrix.diagonal ![25] := by
    ext i j; fin_cases i; fin_cases j
    simp [Δ, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num
  have h25 : ‖(Matrix.diagonal (![25] : Fin 1 → ℝ))‖ = 25 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i; norm_num
    · simpa using norm_le_pi_norm (![25] : Fin 1 → ℝ) 0
  have hΔ_norm : ‖Δ‖ = 5 := by
    refine (sq_eq_sq₀ (norm_nonneg Δ) (by norm_num)).mp ?_
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hΔ_sq, h25]; norm_num
  refine ⟨hN, hZ, hΔ_norm, ?_⟩
  rw [weightedSubspaceDist_firstCols_mul_graphLiftMat hN hZ (le_rfl : 3 ≤ 3) (by decide : 1 ≤ 3) Δ,
    hΔ_norm]
  norm_num

end Papers.arxiv_2310_18618
