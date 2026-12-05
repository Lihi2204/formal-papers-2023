module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Won-Kwang Park, "Application and analysis
   of MUSIC algorithm for anomaly detection in microwave imaging without a switching device",
   arXiv:2306.14555, https://arxiv.org/abs/2306.14555, DOI:
   https://doi.org/10.1016/j.ymssp.2025.113705. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14555.BornScattering
public import TauCeti.Analysis.InnerProductSpace.RankOne
public import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Singular Value Decomposition, Noise Projectors, and MUSIC Peak Localization

Formalizes the Section 2 singular value decomposition `\eqref{SVD}`, noise-subspace projection
operators `F_noise` (`noiseProjLeft`) and `G_noise` (`noiseProjRight`), unit-norm test vectors
`rxTestVec` and `txTestVec`, and peak/range localization for rank-one matrices and the Born
scattering matrix `bornScatteringMatrix`.

## Main declarations

* `Papers.arxiv_2306_14555.self_comp_adjoint_eq_smul_rankOne`,
  `Papers.arxiv_2306_14555.adjoint_comp_self_eq_smul_rankOne`: exact Gram operators `A A†` and
  `A† A` for any rank-one linear operator `A = c • (rankOne ℂ u v).toLinearMap`.
* `Papers.arxiv_2306_14555.range_self_comp_adjoint_of_rankOne`,
  `Papers.arxiv_2306_14555.range_adjoint_comp_self_of_rankOne`,
  `Papers.arxiv_2306_14555.finrank_noiseSubspace_left`,
  `Papers.arxiv_2306_14555.pos_finrank_noiseSubspace_left`,
  `Papers.arxiv_2306_14555.finrank_noiseSubspace_right`,
  `Papers.arxiv_2306_14555.pos_finrank_noiseSubspace_right`: one-dimensional signal subspaces
  and `(N - 1)`- / `(M - 1)`-dimensional noise subspaces (explicitly showing why `1 < N` and
  `1 < M` ensure nontrivial noise subspaces).
* `Papers.arxiv_2306_14555.singularValues_of_rankOne_eq_zero`,
  `Papers.arxiv_2306_14555.singularValues_of_rankOne_zero`,
  `Papers.arxiv_2306_14555.svd_of_rankOne`: exact `\eqref{SVD}` single-nonzero-singular-value
  decomposition `τ_1 U_1 V_1*` via `LinearMap.singularValues`.
* `Papers.arxiv_2306_14555.noiseProjLeft_eq_sub_rankOne`,
  `Papers.arxiv_2306_14555.noiseProjRight_eq_sub_rankOne`,
  `Papers.arxiv_2306_14555.noiseProjLeft_eq_sub_leftSingularVector`,
  `Papers.arxiv_2306_14555.noiseProjRight_eq_sub_rightSingularBasis`,
  `Papers.arxiv_2306_14555.norm_noiseProjLeft_sq_eq`,
  `Papers.arxiv_2306_14555.norm_noiseProjRight_sq_eq`,
  `Papers.arxiv_2306_14555.noiseProjLeft_apply_eq_zero_iff`,
  `Papers.arxiv_2306_14555.noiseProjRight_apply_eq_zero_iff`: `\mathbb{F}_{\noise} = I - U_1 U_1*`
  and `\mathbb{G}_{\noise} = I - V_1 V_1*`, Pythagorean norm identities, and kernel/range
  criteria.
* `Papers.arxiv_2306_14555.noiseProjLeft_born_rxTestVec_eq_zero_iff`,
  `Papers.arxiv_2306_14555.noiseProjRight_born_txTestVec_eq_zero_iff`,
  `Papers.arxiv_2306_14555.noiseProjLeft_born_center_eq_zero`,
  `Papers.arxiv_2306_14555.noiseProjRight_born_center_eq_zero`,
  `Papers.arxiv_2306_14555.rxMusicIndicator_ge_one_of_ne_zero`,
  `Papers.arxiv_2306_14555.txMusicIndicator_ge_one_of_ne_zero`,
  `Papers.arxiv_2306_14555.rxMusicIndicator_unique_peak_of_projInjective`,
  `Papers.arxiv_2306_14555.txMusicIndicator_unique_peak_of_projInjective`,
  `Papers.arxiv_2306_14555.musicIndicator_unique_peak_of_projInjective`: MUSIC localization and
  peak characterization on `bornScatteringMatrix`.

## Source correspondence

* `MUSIC_Switching.tex`:
  Equations `\eqref{SVD}`, `\eqref{TestVector}`, signal/noise subspace projections `F_noise` and
  `G_noise`, and the range-collinearity / peak localization theorem (`lines 304–333`).

## Formalization Notes

* Notice in `\eqref{TestVector}` (`lines 314, 322`), `f(r)` and `g(r)` print mismatched norm
  denominators; here `rxTestVec` and `txTestVec` have unit norm. Exact localization `r = r_★`
  additionally requires projective injectivity of the steering vectors (`r ↦ [E(a_n, r)]` and
  `r ↦ [conj E(b_m, r)]`), which fails for degenerate arrays such as `N = 1` or `M = 1`.
-/

public section

noncomputable section

open Complex
open scoped InnerProductSpace

namespace Papers.arxiv_2306_14555

/-! ### Exact Gram operators, SVD, and noise projectors for rank-one matrices -/

section RankOneSVD

variable {N M : ℕ} (K : Matrix (Fin N) (Fin M) ℂ) (c : ℂ)
  (u : EuclideanSpace ℂ (Fin N)) (v : EuclideanSpace ℂ (Fin M))

/-- Adjoint of a scalar multiple of a rank-one map `c • (rankOne ℂ u v).toLinearMap`. -/
theorem adjoint_smul_rankOne :
    LinearMap.adjoint (c • (InnerProductSpace.rankOne ℂ u v).toLinearMap) =
      star c • (InnerProductSpace.rankOne ℂ v u).toLinearMap := by
  refine ((LinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_star]
  rw [← inner_conj_symm x u, starRingEnd_apply]
  ring

/-- Target Gram operator `A A† = (‖c‖² ‖v‖²) • rankOne ℂ u u` for a rank-one operator. -/
theorem self_comp_adjoint_eq_smul_rankOne
    (hK : K.toEuclideanLin = c • (InnerProductSpace.rankOne ℂ u v).toLinearMap) :
    K.toEuclideanLin ∘ₗ LinearMap.adjoint K.toEuclideanLin =
      ((‖c‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) •
        (InnerProductSpace.rankOne ℂ u u).toLinearMap := by
  ext x n
  rw [hK, adjoint_smul_rankOne]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, smul_smul,
    PiLp.smul_apply, smul_eq_mul]
  congr 1
  have hc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj c
  calc
    c * (star c * ⟪u, x⟫_ℂ * ((‖v‖ : ℂ) ^ 2))
      = (c * star c) * (((‖v‖ : ℂ) ^ 2) * ⟪u, x⟫_ℂ) := by ring
    _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * (((‖v‖ : ℂ) ^ 2) * ⟪u, x⟫_ℂ) := by rw [hc]
    _ = ((‖c‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) * ⟪u, x⟫_ℂ := by push_cast; ring

/-- Source Gram operator `A† A = (‖c‖² ‖u‖²) • rankOne ℂ v v` for a rank-one operator. -/
theorem adjoint_comp_self_eq_smul_rankOne
    (hK : K.toEuclideanLin = c • (InnerProductSpace.rankOne ℂ u v).toLinearMap) :
    LinearMap.adjoint K.toEuclideanLin ∘ₗ K.toEuclideanLin =
      ((‖c‖ ^ 2 * ‖u‖ ^ 2 : ℝ) : ℂ) •
        (InnerProductSpace.rankOne ℂ v v).toLinearMap := by
  ext x m
  rw [hK, adjoint_smul_rankOne]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, smul_smul,
    PiLp.smul_apply, smul_eq_mul]
  congr 1
  have hc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    simpa [mul_comm, Complex.normSq_eq_norm_sq] using Complex.mul_conj c
  calc
    star c * (c * ⟪v, x⟫_ℂ * ((‖u‖ : ℂ) ^ 2))
      = (star c * c) * (((‖u‖ : ℂ) ^ 2) * ⟪v, x⟫_ℂ) := by ring
    _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * (((‖u‖ : ℂ) ^ 2) * ⟪v, x⟫_ℂ) := by rw [hc]
    _ = ((‖c‖ ^ 2 * ‖u‖ ^ 2 : ℝ) : ℂ) * ⟪v, x⟫_ℂ := by push_cast; ring

variable {K c u v}

/-- Signal space of `A` equals `ℂ ∙ u` when `c ≠ 0` and `v ≠ 0`. -/
theorem range_of_rankOne_eq_span
    (hK : K.toEuclideanLin = c • (InnerProductSpace.rankOne ℂ u v).toLinearMap)
    (hc : c ≠ 0) (hv : v ≠ 0) :
    LinearMap.range K.toEuclideanLin = ℂ ∙ u := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [hK, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      smul_smul, Submodule.mem_span_singleton]
    exact ⟨c * ⟪v, x⟫_ℂ, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    have hvv : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv
    refine ⟨(c * ⟪v, v⟫_ℂ)⁻¹ • v, ?_⟩
    rw [hK, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      inner_smul_right, smul_smul]
    have hmul : c * ((c * ⟪v, v⟫_ℂ)⁻¹ * ⟪v, v⟫_ℂ) = 1 := by
      rw [show c * ((c * ⟪v, v⟫_ℂ)⁻¹ * ⟪v, v⟫_ℂ) = (c * ⟪v, v⟫_ℂ) * (c * ⟪v, v⟫_ℂ)⁻¹ by ring]
      exact mul_inv_cancel₀ (mul_ne_zero hc hvv)
    rw [hmul, one_smul]

/-- Target Gram range `Range(K K†)` equals `ℂ ∙ u` when `c ≠ 0`, `u ≠ 0`, and `v ≠ 0`. -/
theorem range_self_comp_adjoint_of_rankOne
    (hK : K.toEuclideanLin = c • (InnerProductSpace.rankOne ℂ u v).toLinearMap)
    (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    LinearMap.range (K.toEuclideanLin ∘ₗ LinearMap.adjoint K.toEuclideanLin) = ℂ ∙ u := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [self_comp_adjoint_eq_smul_rankOne K c u v hK, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, smul_smul,
      Submodule.mem_span_singleton]
    exact ⟨((‖c‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) * ⟪u, x⟫_ℂ, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    have hs : ((‖c‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) * ⟪u, u⟫_ℂ ≠ 0 := by
      refine mul_ne_zero ?_ (inner_self_ne_zero.mpr hu)
      exact_mod_cast mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))
    refine ⟨(((‖c‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) * ⟪u, u⟫_ℂ)⁻¹ • u, ?_⟩
    rw [self_comp_adjoint_eq_smul_rankOne K c u v hK, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_right, smul_smul]
    have hmul :
        ((‖c‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) *
          ((((‖c‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) * ⟪u, u⟫_ℂ)⁻¹ * ⟪u, u⟫_ℂ) = 1 := by
      rw [show ((‖c‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) *
          ((((‖c‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) * ⟪u, u⟫_ℂ)⁻¹ * ⟪u, u⟫_ℂ) =
          (((‖c‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) * ⟪u, u⟫_ℂ) *
            (((‖c‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) * ⟪u, u⟫_ℂ)⁻¹ by ring]
      exact mul_inv_cancel₀ hs
    rw [hmul, one_smul]

/-- Source Gram range `Range(K† K)` equals `ℂ ∙ v` when `c ≠ 0`, `u ≠ 0`, and `v ≠ 0`. -/
theorem range_adjoint_comp_self_of_rankOne
    (hK : K.toEuclideanLin = c • (InnerProductSpace.rankOne ℂ u v).toLinearMap)
    (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    LinearMap.range (LinearMap.adjoint K.toEuclideanLin ∘ₗ K.toEuclideanLin) = ℂ ∙ v := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [adjoint_comp_self_eq_smul_rankOne K c u v hK, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, smul_smul,
      Submodule.mem_span_singleton]
    exact ⟨((‖c‖ ^ 2 * ‖u‖ ^ 2 : ℝ) : ℂ) * ⟪v, x⟫_ℂ, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    have hs : ((‖c‖ ^ 2 * ‖u‖ ^ 2 : ℝ) : ℂ) * ⟪v, v⟫_ℂ ≠ 0 := by
      refine mul_ne_zero ?_ (inner_self_ne_zero.mpr hv)
      exact_mod_cast mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))
    refine ⟨(((‖c‖ ^ 2 * ‖u‖ ^ 2 : ℝ) : ℂ) * ⟪v, v⟫_ℂ)⁻¹ • v, ?_⟩
    rw [adjoint_comp_self_eq_smul_rankOne K c u v hK, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_right, smul_smul]
    have hmul :
        ((‖c‖ ^ 2 * ‖u‖ ^ 2 : ℝ) : ℂ) *
          ((((‖c‖ ^ 2 * ‖u‖ ^ 2 : ℝ) : ℂ) * ⟪v, v⟫_ℂ)⁻¹ * ⟪v, v⟫_ℂ) = 1 := by
      rw [show ((‖c‖ ^ 2 * ‖u‖ ^ 2 : ℝ) : ℂ) *
          ((((‖c‖ ^ 2 * ‖u‖ ^ 2 : ℝ) : ℂ) * ⟪v, v⟫_ℂ)⁻¹ * ⟪v, v⟫_ℂ) =
          (((‖c‖ ^ 2 * ‖u‖ ^ 2 : ℝ) : ℂ) * ⟪v, v⟫_ℂ) *
            (((‖c‖ ^ 2 * ‖u‖ ^ 2 : ℝ) : ℂ) * ⟪v, v⟫_ℂ)⁻¹ by ring]
      exact mul_inv_cancel₀ hs
    rw [hmul, one_smul]

/-- Left noise subspace `Range(K K†)ᗮ` has exact dimension `N - 1`. -/
theorem finrank_noiseSubspace_left
    (hK : K.toEuclideanLin = c • (InnerProductSpace.rankOne ℂ u v).toLinearMap)
    (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    Module.finrank ℂ (LinearMap.range (K.toEuclideanLin ∘ₗ LinearMap.adjoint K.toEuclideanLin))ᗮ =
      N - 1 := by
  rw [range_self_comp_adjoint_of_rankOne hK hc hu hv]
  have hsum := (ℂ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hu, finrank_euclideanSpace_fin] at hsum
  omega

/-- Strictly more than one receiver (`1 < N`) ensures a nontrivial left noise subspace. -/
theorem pos_finrank_noiseSubspace_left (hN : 1 < N)
    (hK : K.toEuclideanLin = c • (InnerProductSpace.rankOne ℂ u v).toLinearMap)
    (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    0 < Module.finrank ℂ
      (LinearMap.range (K.toEuclideanLin ∘ₗ LinearMap.adjoint K.toEuclideanLin))ᗮ := by
  rw [finrank_noiseSubspace_left hK hc hu hv]
  omega

/-- Right noise subspace `Range(K† K)ᗮ` has exact dimension `M - 1`. -/
theorem finrank_noiseSubspace_right
    (hK : K.toEuclideanLin = c • (InnerProductSpace.rankOne ℂ u v).toLinearMap)
    (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    Module.finrank ℂ (LinearMap.range (LinearMap.adjoint K.toEuclideanLin ∘ₗ K.toEuclideanLin))ᗮ =
      M - 1 := by
  rw [range_adjoint_comp_self_of_rankOne hK hc hu hv]
  have hsum := (ℂ ∙ v).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hv, finrank_euclideanSpace_fin] at hsum
  omega

/-- Strictly more than one transmitter (`1 < M`) ensures a nontrivial right noise subspace. -/
theorem pos_finrank_noiseSubspace_right (hM : 1 < M)
    (hK : K.toEuclideanLin = c • (InnerProductSpace.rankOne ℂ u v).toLinearMap)
    (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    0 < Module.finrank ℂ
      (LinearMap.range (LinearMap.adjoint K.toEuclideanLin ∘ₗ K.toEuclideanLin))ᗮ := by
  rw [finrank_noiseSubspace_right hK hc hu hv]
  omega

/-- All singular values of a rank-one operator vanish from index `1` onward. -/
theorem singularValues_of_rankOne_eq_zero
    (hK : K.toEuclideanLin = c • (InnerProductSpace.rankOne ℂ u v).toLinearMap)
    (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) {i : ℕ} (hi : 1 ≤ i) :
    K.toEuclideanLin.singularValues i = 0 := by
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range, range_of_rankOne_eq_span hK hc hv,
    finrank_span_singleton hu]
  exact hi

private lemma inner_sub_proj_unit_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {w : E} (hw : ‖w‖ = 1) (x : E) (α : ℂ) :
    ⟪x - ⟪w, x⟫_ℂ • w, α • w⟫_ℂ = 0 := by
  rw [inner_sub_left, inner_smul_right, inner_smul_right, inner_smul_left,
    inner_self_eq_norm_sq_to_K, hw, ← inner_conj_symm x w]
  simp only [map_one, one_pow, mul_one, starRingEnd_apply]
  ring

/-- First singular value of a rank-one operator `c • (rankOne ℂ u v).toLinearMap` equals
`‖c‖ * ‖u‖ * ‖v‖`. -/
theorem singularValues_of_rankOne_zero
    (hK : K.toEuclideanLin = c • (InnerProductSpace.rankOne ℂ u v).toLinearMap)
    (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    K.toEuclideanLin.singularValues 0 = ‖c‖ * ‖u‖ * ‖v‖ := by
  have hle : K.toEuclideanLin.singularValues 0 ≤ ‖c‖ * ‖u‖ * ‖v‖ := by
    refine LinearMap.singularValues_le_of_norm_apply_le (by positivity) (fun x ↦ ?_) 0
    rw [hK, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      smul_smul, norm_smul, norm_mul]
    calc
      ‖c‖ * ‖⟪v, x⟫_ℂ‖ * ‖u‖
        ≤ ‖c‖ * (‖v‖ * ‖x‖) * ‖u‖ := by
          gcongr
          exact norm_inner_le_norm v x
      _ = ‖c‖ * ‖u‖ * ‖v‖ * ‖x‖ := by ring
  have hMpos : 0 < Module.finrank ℂ (EuclideanSpace ℂ (Fin M)) :=
    Module.finrank_pos_iff.mpr ⟨⟨v, 0, hv⟩⟩
  let x₀ : EuclideanSpace ℂ (Fin M) := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hAx₀_eq : K.toEuclideanLin x₀ = (c * (‖v‖ : ℂ)) • u := by
    rw [hK, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      smul_smul, inner_smul_right, inner_self_eq_norm_sq_to_K]
    congr 1
    push_cast
    have hnv : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
    calc
      c * ((‖v‖ : ℂ)⁻¹ * (‖v‖ : ℂ) ^ 2)
        = c * (((‖v‖ : ℂ)⁻¹ * (‖v‖ : ℂ)) * (‖v‖ : ℂ)) := by ring
      _ = c * (‖v‖ : ℂ) := by rw [inv_mul_cancel₀ hnv, one_mul]
  have hAx₀_norm : ‖K.toEuclideanLin x₀‖ = ‖c‖ * ‖u‖ * ‖v‖ := by
    rw [hAx₀_eq, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
    ring
  have hAx₀_single :
      K.toEuclideanLin x₀ =
        ((K.toEuclideanLin.singularValues 0 : ℝ) : ℂ) •
          ⟪K.toEuclideanLin.rightSingularBasis ⟨0, hMpos⟩, x₀⟫_ℂ •
            K.toEuclideanLin.leftSingularVector ⟨0, hMpos⟩ := by
    rw [K.toEuclideanLin.apply_eq_sum_singularValues_smul x₀,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hMpos⟩ : Fin _))]
    rw [Finset.sum_eq_zero, add_zero]
    · simp only [Complex.coe_algebraMap]
    · intro i hi
      have hi0 : 1 ≤ (i : ℕ) :=
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ Finset.ne_of_mem_erase hi (Fin.ext h0))
      simp [singularValues_of_rankOne_eq_zero hK hc hu hv hi0]
  have hge : ‖c‖ * ‖u‖ * ‖v‖ ≤ K.toEuclideanLin.singularValues 0 := by
    have hnn : 0 ≤ K.toEuclideanLin.singularValues 0 := K.toEuclideanLin.singularValues_nonneg 0
    calc
      ‖c‖ * ‖u‖ * ‖v‖
        = ‖K.toEuclideanLin x₀‖ := hAx₀_norm.symm
      _ = K.toEuclideanLin.singularValues 0 *
            (‖⟪K.toEuclideanLin.rightSingularBasis ⟨0, hMpos⟩, x₀⟫_ℂ‖ *
              ‖K.toEuclideanLin.leftSingularVector ⟨0, hMpos⟩‖) := by
          rw [hAx₀_single, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hnn]
      _ ≤ K.toEuclideanLin.singularValues 0 *
            ((‖K.toEuclideanLin.rightSingularBasis ⟨0, hMpos⟩‖ * ‖x₀‖) * 1) := by
          gcongr
          · exact norm_inner_le_norm _ _
          · exact K.toEuclideanLin.norm_leftSingularVector_le_one ⟨0, hMpos⟩
      _ = K.toEuclideanLin.singularValues 0 := by
          rw [K.toEuclideanLin.rightSingularBasis.norm_eq_one ⟨0, hMpos⟩, hx₀_norm, mul_one,
            mul_one, mul_one]
  exact le_antisymm hle hge

/-- Exact rank-one singular value decomposition `K = τ₁ U₁ V₁*` in terms of
`LinearMap.singularValues`, `LinearMap.leftSingularVector`, and `LinearMap.rightSingularBasis`. -/
theorem svd_of_rankOne (hM : 0 < M)
    (hK : K.toEuclideanLin = c • (InnerProductSpace.rankOne ℂ u v).toLinearMap)
    (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    let hdim : 0 < Module.finrank ℂ (EuclideanSpace ℂ (Fin M)) := by
      simpa [finrank_euclideanSpace_fin] using hM
    K.toEuclideanLin =
      ((K.toEuclideanLin.singularValues 0 : ℝ) : ℂ) •
        (InnerProductSpace.rankOne ℂ
          (K.toEuclideanLin.leftSingularVector ⟨0, hdim⟩)
          (K.toEuclideanLin.rightSingularBasis ⟨0, hdim⟩)).toLinearMap := by
  intro hdim
  conv_lhs =>
    rw [K.toEuclideanLin.eq_sum_singularValues_smul_rankOne,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hdim⟩ : Fin _))]
  rw [Finset.sum_eq_zero, add_zero]
  · simp only [Complex.coe_algebraMap]
  · intro j hj
    have hj_ge : 1 ≤ (j : ℕ) :=
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ Finset.ne_of_mem_erase hj (Fin.ext h0))
    simp [singularValues_of_rankOne_eq_zero hK hc hu hv hj_ge]

/-- Receiver-side noise projector `F_noise = I - U_unit U_unit^* = I - rankOneDivNormSq ℂ u u`. -/
theorem noiseProjLeft_eq_sub_rankOne
    (hK : K.toEuclideanLin = c • (InnerProductSpace.rankOne ℂ u v).toLinearMap)
    (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    let unitU : EuclideanSpace ℂ (Fin N) := ((‖u‖⁻¹ : ℝ) : ℂ) • u
    noiseProjLeft K =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)) -
        InnerProductSpace.rankOne ℂ unitU unitU := by
  intro unitU
  have hunitU : ‖unitU‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hspan : ℂ ∙ u = ℂ ∙ unitU := by
    symm
    exact Submodule.span_singleton_smul_eq
      (Ne.isUnit (by exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr hu))) u
  have hrange : LinearMap.range (K.toEuclideanLin ∘ₗ LinearMap.adjoint K.toEuclideanLin) =
      ℂ ∙ unitU :=
    (range_self_comp_adjoint_of_rankOne hK hc hu hv).trans hspan
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [noiseProjLeft_def]
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [Submodule.mem_orthogonal', hrange]
    intro w hw
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [sub_apply, ContinuousLinearMap.id_apply,
      InnerProductSpace.rankOne_apply]
    exact inner_sub_proj_unit_eq_zero hunitU x α
  · rw [sub_apply, ContinuousLinearMap.id_apply, sub_sub_cancel,
      InnerProductSpace.rankOne_apply]
    exact Submodule.le_orthogonal_orthogonal _ (hrange ▸ Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)

/-- Transmitter-side noise projector `G_noise = I - V_unit V_unit^*`. -/
theorem noiseProjRight_eq_sub_rankOne
    (hK : K.toEuclideanLin = c • (InnerProductSpace.rankOne ℂ u v).toLinearMap)
    (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    let unitV : EuclideanSpace ℂ (Fin M) := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    noiseProjRight K =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin M)) -
        InnerProductSpace.rankOne ℂ unitV unitV := by
  intro unitV
  have hunitV : ‖unitV‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hspan : ℂ ∙ v = ℂ ∙ unitV := by
    symm
    exact Submodule.span_singleton_smul_eq
      (Ne.isUnit (by exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr hv))) v
  have hrange : LinearMap.range (LinearMap.adjoint K.toEuclideanLin ∘ₗ K.toEuclideanLin) =
      ℂ ∙ unitV :=
    (range_adjoint_comp_self_of_rankOne hK hc hu hv).trans hspan
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [noiseProjRight_def]
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [Submodule.mem_orthogonal', hrange]
    intro w hw
    obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [sub_apply, ContinuousLinearMap.id_apply,
      InnerProductSpace.rankOne_apply]
    exact inner_sub_proj_unit_eq_zero hunitV x β
  · rw [sub_apply, ContinuousLinearMap.id_apply, sub_sub_cancel,
      InnerProductSpace.rankOne_apply]
    exact Submodule.le_orthogonal_orthogonal _ (hrange ▸ Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)

/-- Pointwise evaluation `F_noise(x) = x - rankOneDivNormSq ℂ u u x`. -/
theorem noiseProjLeft_eq_sub_rankOneDivNormSq
    (hK : K.toEuclideanLin = c • (InnerProductSpace.rankOne ℂ u v).toLinearMap)
    (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    noiseProjLeft K =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)) - TauCeti.rankOneDivNormSq ℂ u u := by
  rw [noiseProjLeft_eq_sub_rankOne hK hc hu hv]
  congr 1
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [InnerProductSpace.rankOne_apply, TauCeti.rankOneDivNormSq_apply, inner_smul_left,
    smul_smul, Complex.conj_ofReal]
  congr 1
  simp only [Complex.coe_algebraMap, Complex.ofReal_inv, ← inv_pow]
  ring

/-- Exact projector formula `F_noise = I - U₁ U₁*` using `LinearMap.leftSingularVector`. -/
theorem noiseProjLeft_eq_sub_leftSingularVector (hM : 0 < M)
    (hK : K.toEuclideanLin = c • (InnerProductSpace.rankOne ℂ u v).toLinearMap)
    (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    let hdim : 0 < Module.finrank ℂ (EuclideanSpace ℂ (Fin M)) := by
      simpa [finrank_euclideanSpace_fin] using hM
    noiseProjLeft K =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)) -
        InnerProductSpace.rankOne ℂ
          (K.toEuclideanLin.leftSingularVector ⟨0, hdim⟩)
          (K.toEuclideanLin.leftSingularVector ⟨0, hdim⟩) := by
  intro hdim
  let u₁ := K.toEuclideanLin.leftSingularVector ⟨0, hdim⟩
  let unitU : EuclideanSpace ℂ (Fin N) := ((‖u‖⁻¹ : ℝ) : ℂ) • u
  have hunitU_norm : ‖unitU‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hσ_pos : 0 < K.toEuclideanLin.singularValues 0 := by
    rw [singularValues_of_rankOne_zero hK hc hu hv]
    exact mul_pos (mul_pos (norm_pos_iff.mpr hc) (norm_pos_iff.mpr hu)) (norm_pos_iff.mpr hv)
  have hu₁_norm : ‖u₁‖ = 1 :=
    K.toEuclideanLin.orthonormal_leftSingularVector.1 ⟨⟨0, hdim⟩, hσ_pos.ne'⟩
  have hu₁_mem : u₁ ∈ ℂ ∙ unitU := by
    have hσc : ((K.toEuclideanLin.singularValues 0 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hσ_pos.ne'
    have hsmul_mem : _ ∈ LinearMap.range K.toEuclideanLin :=
      ⟨K.toEuclideanLin.rightSingularBasis ⟨0, hdim⟩,
        K.toEuclideanLin.apply_rightSingularBasis ⟨0, hdim⟩⟩
    rw [range_of_rankOne_eq_span hK hc hv] at hsmul_mem
    have hspan : ℂ ∙ u = ℂ ∙ unitU := by
      symm
      exact Submodule.span_singleton_smul_eq
        (Ne.isUnit (by exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr hu))) u
    rw [hspan] at hsmul_mem
    have hσc_rc : (RCLike.ofReal (K.toEuclideanLin.singularValues 0) : ℂ) ≠ 0 := by
      simpa [Complex.coe_algebraMap] using hσc
    exact (Submodule.smul_mem_iff _ hσc_rc).mp hsmul_mem
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hu₁_mem
  have hα_norm : ‖α‖ = 1 := by
    have hnorm := congrArg norm hα
    rw [norm_smul, hunitU_norm, mul_one, hu₁_norm] at hnorm
    exact hnorm
  have hα_mul : α * star α = 1 := by
    simpa [Complex.normSq_eq_norm_sq, hα_norm] using Complex.mul_conj α
  rw [noiseProjLeft_eq_sub_rankOne hK hc hu hv]
  congr 1
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change (InnerProductSpace.rankOne ℂ unitU unitU) x = (InnerProductSpace.rankOne ℂ u₁ u₁) x
  rw [← hα]
  simp only [InnerProductSpace.rankOne_apply, inner_smul_left, smul_smul]
  congr 1
  nth_rw 1 [← mul_one ⟪unitU, x⟫_ℂ, ← hα_mul]
  change ⟪unitU, x⟫_ℂ * (α * star α) = star α * ⟪unitU, x⟫_ℂ * α
  ring

/-- Exact projector formula `G_noise = I - V₁ V₁*` using `LinearMap.rightSingularBasis`. -/
theorem noiseProjRight_eq_sub_rightSingularBasis (hM : 0 < M)
    (hK : K.toEuclideanLin = c • (InnerProductSpace.rankOne ℂ u v).toLinearMap)
    (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    let hdim : 0 < Module.finrank ℂ (EuclideanSpace ℂ (Fin M)) := by
      simpa [finrank_euclideanSpace_fin] using hM
    noiseProjRight K =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin M)) -
        InnerProductSpace.rankOne ℂ
          (K.toEuclideanLin.rightSingularBasis ⟨0, hdim⟩)
          (K.toEuclideanLin.rightSingularBasis ⟨0, hdim⟩) := by
  intro hdim
  let v₁ := K.toEuclideanLin.rightSingularBasis ⟨0, hdim⟩
  let unitV : EuclideanSpace ℂ (Fin M) := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hunitV_norm : ‖unitV‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hσ_pos : 0 < K.toEuclideanLin.singularValues 0 := by
    rw [singularValues_of_rankOne_zero hK hc hu hv]
    exact mul_pos (mul_pos (norm_pos_iff.mpr hc) (norm_pos_iff.mpr hu)) (norm_pos_iff.mpr hv)
  have hv₁_norm : ‖v₁‖ = 1 := K.toEuclideanLin.rightSingularBasis.norm_eq_one ⟨0, hdim⟩
  have hv₁_mem : v₁ ∈ ℂ ∙ unitV := by
    have hσ2 : ((K.toEuclideanLin.singularValues 0 ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 hσ_pos.ne'
    have hsmul_mem : _ ∈
        LinearMap.range (LinearMap.adjoint K.toEuclideanLin ∘ₗ K.toEuclideanLin) :=
      ⟨v₁, K.toEuclideanLin.adjoint_comp_self_rightSingularBasis ⟨0, hdim⟩⟩
    rw [range_adjoint_comp_self_of_rankOne hK hc hu hv] at hsmul_mem
    have hspan : ℂ ∙ v = ℂ ∙ unitV := by
      symm
      exact Submodule.span_singleton_smul_eq
        (Ne.isUnit (by exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr hv))) v
    rw [hspan] at hsmul_mem
    have hσ2_rc :
        (RCLike.ofReal (K.toEuclideanLin.singularValues 0 ^ 2) : ℂ) ≠ 0 := by
      simpa [Complex.coe_algebraMap] using hσ2
    exact (Submodule.smul_mem_iff _ hσ2_rc).mp hsmul_mem
  obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp hv₁_mem
  have hβ_norm : ‖β‖ = 1 := by
    have hnorm := congrArg norm hβ
    rw [norm_smul, hunitV_norm, mul_one, hv₁_norm] at hnorm
    exact hnorm
  have hβ_mul : β * star β = 1 := by
    simpa [Complex.normSq_eq_norm_sq, hβ_norm] using Complex.mul_conj β
  rw [noiseProjRight_eq_sub_rankOne hK hc hu hv]
  congr 1
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change (InnerProductSpace.rankOne ℂ unitV unitV) x = (InnerProductSpace.rankOne ℂ v₁ v₁) x
  rw [← hβ]
  simp only [InnerProductSpace.rankOne_apply, inner_smul_left, smul_smul]
  congr 1
  nth_rw 1 [← mul_one ⟪unitV, x⟫_ℂ, ← hβ_mul]
  change ⟪unitV, x⟫_ℂ * (β * star β) = star β * ⟪unitV, x⟫_ℂ * β
  ring

/-- Pythagorean squared-norm formula `‖F_noise(f)‖² = ‖f‖² - ‖⟪unitU, f⟫‖²`. -/
theorem norm_noiseProjLeft_sq_eq
    (hK : K.toEuclideanLin = c • (InnerProductSpace.rankOne ℂ u v).toLinearMap)
    (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (f : EuclideanSpace ℂ (Fin N)) :
    ‖noiseProjLeft K f‖ ^ 2 = ‖f‖ ^ 2 - ‖⟪((‖u‖⁻¹ : ℝ) : ℂ) • u, f⟫_ℂ‖ ^ 2 := by
  let unitU : EuclideanSpace ℂ (Fin N) := ((‖u‖⁻¹ : ℝ) : ℂ) • u
  have hunitU : ‖unitU‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection f (ℂ ∙ unitU)
  rw [Submodule.starProjection_unit_singleton ℂ hunitU f, norm_smul, hunitU, mul_one] at hpyth
  have hproj : noiseProjLeft K f = (ℂ ∙ unitU)ᗮ.starProjection f := by
    rw [noiseProjLeft_eq_sub_rankOne hK hc hu hv, sub_apply,
      ContinuousLinearMap.id_apply, InnerProductSpace.rankOne_apply]
    refine (Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_).symm
    · rw [Submodule.mem_orthogonal']
      intro w hw
      obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hw
      exact inner_sub_proj_unit_eq_zero hunitU f α
    · rw [sub_sub_cancel]
      exact Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
  rw [hproj]
  linarith

/-- Pythagorean squared-norm formula `‖G_noise(g)‖² = ‖g‖² - ‖⟪unitV, g⟫‖²`. -/
theorem norm_noiseProjRight_sq_eq
    (hK : K.toEuclideanLin = c • (InnerProductSpace.rankOne ℂ u v).toLinearMap)
    (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (g : EuclideanSpace ℂ (Fin M)) :
    ‖noiseProjRight K g‖ ^ 2 = ‖g‖ ^ 2 - ‖⟪((‖v‖⁻¹ : ℝ) : ℂ) • v, g⟫_ℂ‖ ^ 2 := by
  let unitV : EuclideanSpace ℂ (Fin M) := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hunitV : ‖unitV‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection g (ℂ ∙ unitV)
  rw [Submodule.starProjection_unit_singleton ℂ hunitV g, norm_smul, hunitV, mul_one] at hpyth
  have hproj : noiseProjRight K g = (ℂ ∙ unitV)ᗮ.starProjection g := by
    rw [noiseProjRight_eq_sub_rankOne hK hc hu hv, sub_apply,
      ContinuousLinearMap.id_apply, InnerProductSpace.rankOne_apply]
    refine (Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_).symm
    · rw [Submodule.mem_orthogonal']
      intro w hw
      obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hw
      exact inner_sub_proj_unit_eq_zero hunitV g β
    · rw [sub_sub_cancel]
      exact Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
  rw [hproj]
  linarith

/-- Receiver noise projection annihilates `f` iff `f` is collinear with `u` (`f ∈ Range(K K†)`). -/
theorem noiseProjLeft_apply_eq_zero_iff
    (hK : K.toEuclideanLin = c • (InnerProductSpace.rankOne ℂ u v).toLinearMap)
    (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (f : EuclideanSpace ℂ (Fin N)) :
    noiseProjLeft K f = 0 ↔ ∃ α : ℂ, f = α • u := by
  rw [noiseProjLeft_def, Submodule.starProjection_apply_eq_zero_iff,
    Submodule.orthogonal_orthogonal, range_self_comp_adjoint_of_rankOne hK hc hu hv,
    Submodule.mem_span_singleton]
  exact ⟨fun ⟨α, hα⟩ ↦ ⟨α, hα.symm⟩, fun ⟨α, hα⟩ ↦ ⟨α, hα.symm⟩⟩

/-- Transmitter noise projection annihilates `g` iff `g` is collinear with `v`
(`g ∈ Range(K† K)`). -/
theorem noiseProjRight_apply_eq_zero_iff
    (hK : K.toEuclideanLin = c • (InnerProductSpace.rankOne ℂ u v).toLinearMap)
    (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (g : EuclideanSpace ℂ (Fin M)) :
    noiseProjRight K g = 0 ↔ ∃ β : ℂ, g = β • v := by
  rw [noiseProjRight_def, Submodule.starProjection_apply_eq_zero_iff,
    Submodule.orthogonal_orthogonal, range_adjoint_comp_self_of_rankOne hK hc hu hv,
    Submodule.mem_span_singleton]
  exact ⟨fun ⟨β, hβ⟩ ↦ ⟨β, hβ.symm⟩, fun ⟨β, hβ⟩ ↦ ⟨β, hβ.symm⟩⟩

end RankOneSVD

/-! ### Localization of the Born scattering matrix and MUSIC indicators -/

section BornLocalization

variable {N M : ℕ} {bg : BackgroundMedium} {anom : CircularAnomaly} {arr : BistaticArray N M}

/-- Receiver noise projector kills `rxTestVec` at `r` iff the receiver steering vector at `r` is
a scalar multiple of `rxFieldVec bg.wavenumber arr anom.center`. -/
theorem noiseProjLeft_born_rxTestVec_eq_zero_iff
    (hbf : bornFactor bg anom ≠ 0)
    (hrx : rxFieldVec bg.wavenumber arr anom.center ≠ 0)
    (htx : txFieldConjVec bg.wavenumber arr anom.center ≠ 0)
    (r : EuclideanSpace ℝ (Fin 2)) :
    noiseProjLeft (bornScatteringMatrix bg anom arr) (rxTestVec bg.wavenumber arr r) = 0 ↔
      ∃ α : ℂ, rxFieldVec bg.wavenumber arr r = α • rxFieldVec bg.wavenumber arr anom.center := by
  rw [noiseProjLeft_apply_eq_zero_iff (toEuclideanLin_bornScatteringMatrix bg anom arr) hbf hrx htx]
  constructor
  · rintro ⟨α, hα⟩
    by_cases hr0 : rxFieldVec bg.wavenumber arr r = 0
    · exact ⟨0, by rw [hr0, zero_smul]⟩
    · have hnorm : (‖rxFieldVec bg.wavenumber arr r‖ : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.mpr hr0
      refine ⟨(‖rxFieldVec bg.wavenumber arr r‖ : ℂ) * α, ?_⟩
      rw [rxTestVec_def] at hα
      have hscaled := congrArg ((‖rxFieldVec bg.wavenumber arr r‖ : ℂ) • ·) hα
      rw [smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hnorm, one_smul, smul_smul] at hscaled
      exact hscaled
  · rintro ⟨α, hα⟩
    rw [rxTestVec_def, hα, smul_smul]
    exact ⟨_, rfl⟩

/-- Transmitter noise projector kills `txTestVec` at `r` iff `txFieldConjVec` at `r` is a scalar
multiple of `txFieldConjVec bg.wavenumber arr anom.center`. -/
theorem noiseProjRight_born_txTestVec_eq_zero_iff
    (hbf : bornFactor bg anom ≠ 0)
    (hrx : rxFieldVec bg.wavenumber arr anom.center ≠ 0)
    (htx : txFieldConjVec bg.wavenumber arr anom.center ≠ 0)
    (r : EuclideanSpace ℝ (Fin 2)) :
    noiseProjRight (bornScatteringMatrix bg anom arr) (txTestVec bg.wavenumber arr r) = 0 ↔
      ∃ β : ℂ,
        txFieldConjVec bg.wavenumber arr r = β • txFieldConjVec bg.wavenumber arr anom.center := by
  rw [noiseProjRight_apply_eq_zero_iff
    (toEuclideanLin_bornScatteringMatrix bg anom arr) hbf hrx htx]
  constructor
  · rintro ⟨β, hβ⟩
    by_cases hr0 : txFieldVec bg.wavenumber arr r = 0
    · have hconj0 : txFieldConjVec bg.wavenumber arr r = 0 := by
        rw [← norm_eq_zero, norm_txFieldConjVec, norm_eq_zero]
        exact hr0
      exact ⟨0, by rw [hconj0, zero_smul]⟩
    · have hnorm : (‖txFieldVec bg.wavenumber arr r‖ : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.mpr hr0
      refine ⟨(‖txFieldVec bg.wavenumber arr r‖ : ℂ) * β, ?_⟩
      rw [txTestVec_def] at hβ
      have hscaled := congrArg ((‖txFieldVec bg.wavenumber arr r‖ : ℂ) • ·) hβ
      rw [smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hnorm, one_smul, smul_smul] at hscaled
      exact hscaled
  · rintro ⟨β, hβ⟩
    rw [txTestVec_def, hβ, smul_smul]
    exact ⟨_, rfl⟩

/-- At the true anomaly center `r = r_★`, the receiver noise projection vanishes. -/
theorem noiseProjLeft_born_center_eq_zero
    (hbf : bornFactor bg anom ≠ 0)
    (hrx : rxFieldVec bg.wavenumber arr anom.center ≠ 0)
    (htx : txFieldConjVec bg.wavenumber arr anom.center ≠ 0) :
    noiseProjLeft (bornScatteringMatrix bg anom arr)
      (rxTestVec bg.wavenumber arr anom.center) = 0 :=
  (noiseProjLeft_born_rxTestVec_eq_zero_iff hbf hrx htx anom.center).mpr ⟨1, (one_smul _ _).symm⟩

/-- At the true anomaly center `r = r_★`, the transmitter noise projection vanishes. -/
theorem noiseProjRight_born_center_eq_zero
    (hbf : bornFactor bg anom ≠ 0)
    (hrx : rxFieldVec bg.wavenumber arr anom.center ≠ 0)
    (htx : txFieldConjVec bg.wavenumber arr anom.center ≠ 0) :
    noiseProjRight (bornScatteringMatrix bg anom arr)
      (txTestVec bg.wavenumber arr anom.center) = 0 :=
  (noiseProjRight_born_txTestVec_eq_zero_iff hbf hrx htx anom.center).mpr ⟨1, (one_smul _ _).symm⟩

/-- Away from steering collinearity, `‖F_noise(f(r))‖ ≤ 1` so `rxMusicIndicator ≥ 1`. -/
theorem rxMusicIndicator_ge_one_of_ne_zero
    (K : Matrix (Fin N) (Fin M) ℂ) (k : ℂ) (arr : BistaticArray N M)
    (r : EuclideanSpace ℝ (Fin 2)) (hfr : rxFieldVec k arr r ≠ 0)
    (hpos : noiseProjLeft K (rxTestVec k arr r) ≠ 0) :
    1 ≤ rxMusicIndicator K k arr r := by
  rw [rxMusicIndicator_def, noiseProjLeft_def]
  have hle : ‖(LinearMap.range (K.toEuclideanLin ∘ₗ
      LinearMap.adjoint K.toEuclideanLin))ᗮ.starProjection (rxTestVec k arr r)‖ ≤ 1 :=
    (Submodule.norm_starProjection_apply_le
      (LinearMap.range (K.toEuclideanLin ∘ₗ LinearMap.adjoint K.toEuclideanLin))ᗮ
      (rxTestVec k arr r)).trans_eq (norm_rxTestVec hfr)
  have hnp : 0 < ‖noiseProjLeft K (rxTestVec k arr r)‖ := norm_pos_iff.mpr hpos
  rw [noiseProjLeft_def] at hnp
  exact (one_le_inv₀ hnp).mpr hle

/-- Away from steering collinearity, `‖G_noise(g(r))‖ ≤ 1` so `txMusicIndicator ≥ 1`. -/
theorem txMusicIndicator_ge_one_of_ne_zero
    (K : Matrix (Fin N) (Fin M) ℂ) (k : ℂ) (arr : BistaticArray N M)
    (r : EuclideanSpace ℝ (Fin 2)) (hgr : txFieldVec k arr r ≠ 0)
    (hpos : noiseProjRight K (txTestVec k arr r) ≠ 0) :
    1 ≤ txMusicIndicator K k arr r := by
  rw [txMusicIndicator_def, noiseProjRight_def]
  have hle : ‖(LinearMap.range (LinearMap.adjoint K.toEuclideanLin ∘ₗ
      K.toEuclideanLin))ᗮ.starProjection (txTestVec k arr r)‖ ≤ 1 :=
    (Submodule.norm_starProjection_apply_le
      (LinearMap.range (LinearMap.adjoint K.toEuclideanLin ∘ₗ K.toEuclideanLin))ᗮ
      (txTestVec k arr r)).trans_eq (norm_txTestVec hgr)
  have hnp : 0 < ‖noiseProjRight K (txTestVec k arr r)‖ := norm_pos_iff.mpr hpos
  rw [noiseProjRight_def] at hnp
  exact (one_le_inv₀ hnp).mpr hle

/-- Receiver-side MUSIC peak localization under projective injectivity of the receiver steering
vector map `r ↦ rxFieldVec bg.wavenumber arr r`. -/
theorem rxMusicIndicator_unique_peak_of_projInjective
    (hbf : bornFactor bg anom ≠ 0)
    (hrx : rxFieldVec bg.wavenumber arr anom.center ≠ 0)
    (htx : txFieldConjVec bg.wavenumber arr anom.center ≠ 0)
    (hinj : ∀ r : EuclideanSpace ℝ (Fin 2),
      (∃ α : ℂ, rxFieldVec bg.wavenumber arr r =
        α • rxFieldVec bg.wavenumber arr anom.center) → r = anom.center)
    (r : EuclideanSpace ℝ (Fin 2)) :
    (noiseProjLeft (bornScatteringMatrix bg anom arr) (rxTestVec bg.wavenumber arr r) = 0 ↔
        r = anom.center) ∧
      (r ≠ anom.center → rxFieldVec bg.wavenumber arr r ≠ 0 →
        1 ≤ rxMusicIndicator (bornScatteringMatrix bg anom arr) bg.wavenumber arr r) := by
  refine ⟨?_, fun hne hfr ↦ ?_⟩
  · constructor
    · intro h0
      exact hinj r ((noiseProjLeft_born_rxTestVec_eq_zero_iff hbf hrx htx r).mp h0)
    · rintro rfl
      exact noiseProjLeft_born_center_eq_zero hbf hrx htx
  · refine rxMusicIndicator_ge_one_of_ne_zero _ _ _ r hfr ?_
    intro h0
    exact hne (hinj r ((noiseProjLeft_born_rxTestVec_eq_zero_iff hbf hrx htx r).mp h0))

/-- Transmitter-side MUSIC peak localization under projective injectivity of the conjugated
transmitter steering vector map `r ↦ txFieldConjVec bg.wavenumber arr r`. -/
theorem txMusicIndicator_unique_peak_of_projInjective
    (hbf : bornFactor bg anom ≠ 0)
    (hrx : rxFieldVec bg.wavenumber arr anom.center ≠ 0)
    (htx : txFieldConjVec bg.wavenumber arr anom.center ≠ 0)
    (hinj : ∀ r : EuclideanSpace ℝ (Fin 2),
      (∃ β : ℂ, txFieldConjVec bg.wavenumber arr r =
        β • txFieldConjVec bg.wavenumber arr anom.center) → r = anom.center)
    (r : EuclideanSpace ℝ (Fin 2)) :
    (noiseProjRight (bornScatteringMatrix bg anom arr) (txTestVec bg.wavenumber arr r) = 0 ↔
        r = anom.center) ∧
      (r ≠ anom.center → txFieldVec bg.wavenumber arr r ≠ 0 →
        1 ≤ txMusicIndicator (bornScatteringMatrix bg anom arr) bg.wavenumber arr r) := by
  refine ⟨?_, fun hne hgr ↦ ?_⟩
  · constructor
    · intro h0
      exact hinj r ((noiseProjRight_born_txTestVec_eq_zero_iff hbf hrx htx r).mp h0)
    · rintro rfl
      exact noiseProjRight_born_center_eq_zero hbf hrx htx
  · refine txMusicIndicator_ge_one_of_ne_zero _ _ _ r hgr ?_
    intro h0
    exact hne (hinj r ((noiseProjRight_born_txTestVec_eq_zero_iff hbf hrx htx r).mp h0))

/-- Combined non-switching MUSIC peak localization for `musicIndicator`: both noise projections
vanish iff `r = r_★`, and away from `r_★` the combined indicator satisfies `1 ≤ F(r)`. -/
theorem musicIndicator_unique_peak_of_projInjective
    (hbf : bornFactor bg anom ≠ 0)
    (hrx : rxFieldVec bg.wavenumber arr anom.center ≠ 0)
    (htx : txFieldConjVec bg.wavenumber arr anom.center ≠ 0)
    (hinjRx : ∀ r : EuclideanSpace ℝ (Fin 2),
      (∃ α : ℂ, rxFieldVec bg.wavenumber arr r =
        α • rxFieldVec bg.wavenumber arr anom.center) → r = anom.center)
    (hinjTx : ∀ r : EuclideanSpace ℝ (Fin 2),
      (∃ β : ℂ, txFieldConjVec bg.wavenumber arr r =
        β • txFieldConjVec bg.wavenumber arr anom.center) → r = anom.center)
    (r : EuclideanSpace ℝ (Fin 2)) :
    ((noiseProjLeft (bornScatteringMatrix bg anom arr) (rxTestVec bg.wavenumber arr r) = 0 ∧
        noiseProjRight (bornScatteringMatrix bg anom arr) (txTestVec bg.wavenumber arr r) = 0) ↔
        r = anom.center) ∧
      (r ≠ anom.center → rxFieldVec bg.wavenumber arr r ≠ 0 →
        txFieldVec bg.wavenumber arr r ≠ 0 →
        1 ≤ musicIndicator (bornScatteringMatrix bg anom arr) bg.wavenumber arr r) := by
  have hL := rxMusicIndicator_unique_peak_of_projInjective hbf hrx htx hinjRx r
  have hR := txMusicIndicator_unique_peak_of_projInjective hbf hrx htx hinjTx r
  refine ⟨⟨fun h ↦ hL.1.mp h.1, fun hr ↦ ⟨hL.1.mpr hr, hR.1.mpr hr⟩⟩, fun hne hfr hgr ↦ ?_⟩
  rw [musicIndicator_def]
  linarith [hL.2 hne hfr, hR.2 hne hgr]

end BornLocalization

end Papers.arxiv_2306_14555

end

end
