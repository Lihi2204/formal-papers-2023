module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rossen Nenov, Dang-Khoa Nguyen, Peter
   Balazs, Radu Ioan Bot, "Accelerated Griffin-Lim algorithm: A fast and provably converging
   numerical method for phase retrieval", arXiv:2306.12504, https://arxiv.org/abs/2306.12504.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12504.Defs

/-!
# Orthogonal Projection, Magnitude Distance, Minimizer Equivalence, and SSNR

Metric and variational properties of the projections `projC1` and `projC2`, equivalence between
signal-domain and coefficient-domain phase retrieval objectives, specialization of AGLA to FGLA at
`γ = 1`, and monotonicity of the Spectrogram Signal to Noise Ratio (SSNR).

## Main declarations

- **Orthogonal projection onto `C₁`**: `projC1_eq_starProjection`, `projC1_eq_self_of_mem`,
  `projC1_eq_self_iff`, `projC1_idempotent`, `projC1_moorePenroseInverse_apply`,
  `moorePenroseInverse_apply_of_injective`, `sub_projC1_mem_orthogonal`,
  `projC1_sub_mem_orthogonal`, `norm_sq_projC1_add`, `norm_sq_projC1_sub`,
  `complexToRealIso_mem_realCoeffSubspace_orthogonal_iff`, `realCoeffSubspace_orthogonal_iff`,
  `complexToRealIso_projC1`, `continuous_projC1`, `continuous_realProjC1`.
- **Distance to `C₂` and properties of `P_{C₂}`**: `norm_sub_projC2_eq`,
  `norm_absVec_sub_sVec_le_dist`, `infDist_magSet_eq_norm_abs_sub`,
  `infDist_magSet_eq_norm_sub_projC2`, `projC2_mem_projC2Set`, `norm_sub_realProjC2_eq`,
  `infDist_realMagSet_eq`, `infDist_realMagSet_eq_norm_sub_realProjC2`,
  `projC2Set_eq_singleton_of_notMem_nonregSet`, `continuousAt_projC2_of_notMem_nonregSet`,
  `continuousOn_projC2_compl_nonregSet`, `continuousAt_realProjC2_of_notMem_realNonregSet`,
  `continuousOn_realProjC2_compl_realNonregSet`.
- **Minimizer equivalence**: `objFun_apply_mem_coeffSubspace`,
  `objFun_apply_notMem_coeffSubspace`, `objFun_nonneg`, `objFun_apply_linearMap`,
  `objFun_eq_signalObj_moorePenrose`, `objFun_linearMap_le_iff`, `isMinOn_objFun_iff_signalObj`,
  `isMinOn_signalObj_iff_objFun`, `isLocalMin_objFun_iff_signalObj`,
  `isLocalMin_signalObj_iff_objFun`, and real-coordinate objective identities.
- **AGLA at `γ = 1`**: `aglaC_eq_fglaC_of_gamma_eq_one`, `aglaT_eq_fglaT_of_gamma_eq_one`,
  `aglaDelta_eq_fglaDelta_of_gamma_eq_one`, `aglaOutput_eq_fglaOutput_of_gamma_eq_one`.
- **SSNR monotonicity**: `norm_sVec_pos_iff`, `ssnr_le_ssnr_iff`, `ssnr_lt_ssnr_iff`,
  `ssnr_le_ssnr_iff_objFun`, `ssnr_lt_ssnr_iff_objFun`, `isMaxOn_ssnr_iff_isMinOn_signalObj`,
  `isMaxOn_ssnr_iff_isMinOn_objFun`.

## Source correspondence

- Section 2 and Appendix (`\ref{d2}`, `\eqref{dc2}`, minimizer correspondence between
  `\eqref{GOAL}` and `\eqref{obj}`): magnitude distance formulas, single-valuedness of
  `\overline{P}_{C₂}` off `D`, and global/local minimizer equivalences.
- Section 3 (`\label{alg:AGLA}` at `γ = 1`): reduction of AGLA iterates to FGLA.
- Section 4 (`\eqref{orth.}`, `\eqref{PR1}`): Pythagorean orthogonal projection identities for
  `P_{C₁} = T T†` and compatibility with the real-coordinate representation.
- Section 6 (`\mathrm{SSNR}`): equivalence of maximizing SSNR and minimizing the objectives.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2306_12504

/-! ### Orthogonal projection `P_{C₁} = T T†` and Pythagorean identities -/

section ProjC1

variable {L M : ℕ} (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))

/-- `projC1 T` coincides with the orthogonal projection onto `coeffSubspace T`. -/
theorem projC1_eq_starProjection (c : EuclideanSpace ℂ (Fin M)) :
    projC1 T c = (coeffSubspace T).starProjection c := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (projC1_mem T c) ?_).symm
  intro w hw
  obtain ⟨x, rfl⟩ := (mem_coeffSubspace_iff).1 hw
  rw [projC1_def, inner_sub_left]
  have hsym := T.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp c (T x)
  have hidemp := T.isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply x
  change ⟪c, T x⟫_ℂ - ⟪(T ∘ₗ T.moorePenroseInverse) c, T x⟫_ℂ = 0
  rw [hsym, LinearMap.comp_apply, hidemp, sub_self]

/-- Any point in `coeffSubspace T` is fixed by `projC1 T`. -/
theorem projC1_eq_self_of_mem {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)}
    {c : EuclideanSpace ℂ (Fin M)} (hc : c ∈ coeffSubspace T) : projC1 T c = c := by
  rw [projC1_eq_starProjection, Submodule.starProjection_eq_self_iff.2 hc]

/-- A vector is fixed by `projC1 T` if and only if it belongs to `coeffSubspace T`. -/
theorem projC1_eq_self_iff {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)}
    {c : EuclideanSpace ℂ (Fin M)} : projC1 T c = c ↔ c ∈ coeffSubspace T := by
  rw [projC1_eq_starProjection, Submodule.starProjection_eq_self_iff]

/-- `projC1 T` is idempotent. -/
theorem projC1_idempotent (c : EuclideanSpace ℂ (Fin M)) :
    projC1 T (projC1 T c) = projC1 T c :=
  projC1_eq_self_of_mem (projC1_mem T c)

/-- On `coeffSubspace T`, `T ∘ T†` acts as the identity. -/
theorem projC1_moorePenroseInverse_apply
    {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)}
    {c : EuclideanSpace ℂ (Fin M)} (hc : c ∈ coeffSubspace T) :
    T (T.moorePenroseInverse c) = c := by
  rw [← projC1_def, projC1_eq_self_of_mem hc]

/-- For injective `T`, the Moore–Penrose pseudoinverse `T†` is a left inverse of `T`. -/
theorem moorePenroseInverse_apply_of_injective
    {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)}
    (hT : Function.Injective T) (x : EuclideanSpace ℂ (Fin L)) :
    T.moorePenroseInverse (T x) = x :=
  LinearMap.congr_fun (T.moorePenroseInverse_comp_of_injective hT) x

/-- The projection residual `c - projC1 T c` lies in the orthogonal complement of
`coeffSubspace T`. -/
theorem sub_projC1_mem_orthogonal (c : EuclideanSpace ℂ (Fin M)) :
    c - projC1 T c ∈ (coeffSubspace T)ᗮ := by
  rw [projC1_eq_starProjection]
  exact (coeffSubspace T).sub_starProjection_mem_orthogonal c

/-- The negated projection residual `projC1 T c - c` lies in the orthogonal complement of
`coeffSubspace T`. -/
theorem projC1_sub_mem_orthogonal (c : EuclideanSpace ℂ (Fin M)) :
    projC1 T c - c ∈ (coeffSubspace T)ᗮ := by
  rw [← neg_sub c (projC1 T c)]
  exact (coeffSubspace T)ᗮ.neg_mem (sub_projC1_mem_orthogonal T c)

/-- Pythagorean identity for the orthogonal projection onto `coeffSubspace T`. -/
theorem norm_sq_projC1_add {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)}
    (x : EuclideanSpace ℂ (Fin M)) {y : EuclideanSpace ℂ (Fin M)} (hy : y ∈ coeffSubspace T) :
    ‖projC1 T x - x‖ ^ 2 + ‖y‖ ^ 2 = ‖projC1 T x - x + y‖ ^ 2 := by
  have horth : ⟪projC1 T x - x, y⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal' (coeffSubspace T) _).1 (projC1_sub_mem_orthogonal T x) y hy
  rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]

/-- Rewritten Pythagorean identity `‖projC1 T x - x‖^2 + ‖z - projC1 T x‖^2 = ‖z - x‖^2` for
`z ∈ coeffSubspace T`. -/
theorem norm_sq_projC1_sub {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)}
    (x : EuclideanSpace ℂ (Fin M)) {z : EuclideanSpace ℂ (Fin M)} (hz : z ∈ coeffSubspace T) :
    ‖projC1 T x - x‖ ^ 2 + ‖z - projC1 T x‖ ^ 2 = ‖z - x‖ ^ 2 := by
  have hy : z - projC1 T x ∈ coeffSubspace T := (coeffSubspace T).sub_mem hz (projC1_mem T x)
  have h := norm_sq_projC1_add x hy
  have heq : projC1 T x - x + (z - projC1 T x) = z - x := by abel
  rwa [heq] at h

/-- Orthogonal complement membership commutes with `complexToRealIso M` because `coeffSubspace T` is
a complex subspace. -/
theorem complexToRealIso_mem_realCoeffSubspace_orthogonal_iff
    {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)}
    {v : EuclideanSpace ℂ (Fin M)} :
    complexToRealIso M v ∈ (realCoeffSubspace T)ᗮ ↔ v ∈ (coeffSubspace T)ᗮ := by
  rw [Submodule.mem_orthogonal, Submodule.mem_orthogonal]
  constructor
  · intro h u hu
    have hre : (⟪u, v⟫_ℂ).re = 0 := by
      have h0 := h (complexToRealIso M u) (complexToRealIso_mem_realCoeffSubspace_iff.2 hu)
      rwa [inner_complexToRealIso] at h0
    have him_aux : (⟪Complex.I • u, v⟫_ℂ).re = 0 := by
      have h1 := h (complexToRealIso M (Complex.I • u))
        (complexToRealIso_mem_realCoeffSubspace_iff.2 ((coeffSubspace T).smul_mem Complex.I hu))
      rwa [inner_complexToRealIso] at h1
    have him : (⟪u, v⟫_ℂ).im = 0 := by
      simpa [inner_smul_left] using him_aux
    exact Complex.ext hre him
  · intro h y hy
    rw [mem_realCoeffSubspace_iff] at hy
    have heq := h ((complexToRealIso M).symm y) hy
    have hy' : y = complexToRealIso M ((complexToRealIso M).symm y) :=
      ((complexToRealIso M).apply_symm_apply y).symm
    rw [hy', inner_complexToRealIso, heq, Complex.zero_re]

/-- Orthogonal complement membership for `realCoeffSubspace T` in terms of
`(complexToRealIso M).symm`. -/
theorem realCoeffSubspace_orthogonal_iff
    {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)}
    {w : EuclideanSpace ℝ (Fin M ⊕ Fin M)} :
    w ∈ (realCoeffSubspace T)ᗮ ↔ (complexToRealIso M).symm w ∈ (coeffSubspace T)ᗮ := by
  rw [← complexToRealIso_mem_realCoeffSubspace_orthogonal_iff (T := T),
    (complexToRealIso M).apply_symm_apply w]

/-- `complexToRealIso M` intertwines `projC1 T` and `realProjC1 T`. -/
theorem complexToRealIso_projC1 (c : EuclideanSpace ℂ (Fin M)) :
    complexToRealIso M (projC1 T c) = realProjC1 T (complexToRealIso M c) := by
  rw [realProjC1_apply]
  refine (Submodule.eq_starProjection_of_mem_orthogonal
    (complexToRealIso_mem_realCoeffSubspace_iff.2 (projC1_mem T c)) ?_).symm
  rw [← map_sub, complexToRealIso_mem_realCoeffSubspace_orthogonal_iff]
  exact sub_projC1_mem_orthogonal T c

/-- Continuity of `projC1 T`. -/
theorem continuous_projC1 : Continuous (projC1 T) := by
  have hfun : projC1 T = (coeffSubspace T).starProjection := funext (projC1_eq_starProjection T)
  rw [hfun]
  exact (coeffSubspace T).starProjection.continuous

/-- Continuity of `realProjC1 T`. -/
theorem continuous_realProjC1 : Continuous (realProjC1 T) := by
  rw [realProjC1_def]
  exact (realCoeffSubspace T).starProjection.continuous

end ProjC1

/-! ### Distance to `C₂`, characterization of `P_{C₂}`, and continuity off `D` -/

section MagnitudeProjection

variable {M : ℕ}

private theorem realMagSet_eq_image (s : Fin M → ℝ) :
    realMagSet s = (complexToRealIso M) '' magSet s := by
  ext y
  constructor
  · intro hy
    exact ⟨(complexToRealIso M).symm y, mem_realMagSet_iff.1 hy,
      (complexToRealIso M).apply_symm_apply y⟩
  · rintro ⟨w, hw, rfl⟩
    exact complexToRealIso_mem_realMagSet_iff.2 hw

/-- Exact distance formula from `c` to the selector `projC2 s c`. -/
theorem norm_sub_projC2_eq (s : Fin M → ℝ) (c : EuclideanSpace ℂ (Fin M)) :
    ‖c - projC2 s c‖ = ‖absVec c - sVec s‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.sub_apply, absVec_apply, sVec_apply]
  by_cases hci : c i = 0
  · rw [projC2_apply_of_eq_zero hci, hci, zero_sub, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, norm_zero, zero_sub, neg_sq]
  · rw [projC2_apply_of_ne_zero hci]
    have hnorm_pos : 0 < ‖c i‖ := norm_pos_iff.2 hci
    have hrewrite :
        c i - (s i : ℂ) * c i / (‖c i‖ : ℂ) = ((1 - s i / ‖c i‖ : ℝ) : ℂ) * c i := by
      push_cast
      ring
    rw [hrewrite, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hnorm_pos.ne']

/-- Lower bound `‖absVec c - sVec s‖ ≤ dist c v` for any `v ∈ magSet s`. -/
theorem norm_absVec_sub_sVec_le_dist {s : Fin M → ℝ} {c v : EuclideanSpace ℂ (Fin M)}
    (hv : v ∈ magSet s) : ‖absVec c - sVec s‖ ≤ dist c v := by
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, absVec_apply, sVec_apply]
  rw [← mem_magSet_iff.1 hv i, ← sq_abs (‖c i‖ - ‖v i‖)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (c i) (v i)) 2

/-- Explicit formula for the metric distance to `magSet s`. -/
theorem infDist_magSet_eq_norm_abs_sub {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    (c : EuclideanSpace ℂ (Fin M)) :
    Metric.infDist c (magSet s) = ‖absVec c - sVec s‖ := by
  refine le_antisymm ?_
    ((Metric.le_infDist (nonempty_magSet hs)).2 fun v hv ↦ norm_absVec_sub_sVec_le_dist hv)
  rw [← norm_sub_projC2_eq s c, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (projC2_mem hs c)

/-- The metric distance from `c` to `magSet s` is attained by `projC2 s c`. -/
theorem infDist_magSet_eq_norm_sub_projC2 {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    (c : EuclideanSpace ℂ (Fin M)) :
    Metric.infDist c (magSet s) = ‖c - projC2 s c‖ := by
  rw [infDist_magSet_eq_norm_abs_sub hs c, norm_sub_projC2_eq]

/-- `projC2 s c` always lies in the set-valued metric projection `projC2Set s c`. -/
theorem projC2_mem_projC2Set {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    (c : EuclideanSpace ℂ (Fin M)) : projC2 s c ∈ projC2Set s c := by
  refine (mem_projC2Set_iff).2 ⟨projC2_mem hs c, fun z hz ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_projC2_eq]
  exact norm_absVec_sub_sVec_le_dist hz

/-- Exact distance formula from `y` to the real-coordinate selector `realProjC2 s y`. -/
theorem norm_sub_realProjC2_eq (s : Fin M → ℝ) (y : EuclideanSpace ℝ (Fin M ⊕ Fin M)) :
    ‖y - realProjC2 s y‖ = ‖absVec ((complexToRealIso M).symm y) - sVec s‖ := by
  rw [realProjC2_apply]
  have hy : y = complexToRealIso M ((complexToRealIso M).symm y) :=
    ((complexToRealIso M).apply_symm_apply y).symm
  nth_rw 1 [hy]
  rw [← map_sub, norm_complexToRealIso, norm_sub_projC2_eq]

/-- Explicit formula for the metric distance to `realMagSet s`. -/
theorem infDist_realMagSet_eq {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    (y : EuclideanSpace ℝ (Fin M ⊕ Fin M)) :
    Metric.infDist y (realMagSet s) = ‖absVec ((complexToRealIso M).symm y) - sVec s‖ := by
  have hy : y = complexToRealIso M ((complexToRealIso M).symm y) :=
    ((complexToRealIso M).apply_symm_apply y).symm
  nth_rw 1 [hy]
  rw [realMagSet_eq_image, Metric.infDist_image (complexToRealIso M).isometry,
    infDist_magSet_eq_norm_abs_sub hs]

/-- The metric distance from `y` to `realMagSet s` is attained by `realProjC2 s y`. -/
theorem infDist_realMagSet_eq_norm_sub_realProjC2 {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    (y : EuclideanSpace ℝ (Fin M ⊕ Fin M)) :
    Metric.infDist y (realMagSet s) = ‖y - realProjC2 s y‖ := by
  rw [infDist_realMagSet_eq hs y, norm_sub_realProjC2_eq]

private theorem complex_eq_proj_of_norm_sub_eq {a b : ℂ} (ha : a ≠ 0)
    (heq : ‖a - b‖ ^ 2 = (‖a‖ - ‖b‖) ^ 2) :
    b = (‖b‖ : ℂ) * a / (‖a‖ : ℂ) := by
  have h1 : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * (a.re * b.re + a.im * b.im) + ‖b‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hinner : a.re * b.re + a.im * b.im = ‖a‖ * ‖b‖ := by linarith
  have ha2 : a.re * a.re + a.im * a.im = ‖a‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hb2 : b.re * b.re + b.im * b.im = ‖b‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hdiff_sq : Complex.normSq ((‖b‖ : ℂ) * a - (‖a‖ : ℂ) * b) = 0 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    nlinarith [ha2, hb2, hinner]
  have hdiff : (‖b‖ : ℂ) * a - (‖a‖ : ℂ) * b = 0 := Complex.normSq_eq_zero.1 hdiff_sq
  have hmul : (‖a‖ : ℂ) * b = (‖b‖ : ℂ) * a := (sub_eq_zero.1 hdiff).symm
  have hna : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ha)
  exact eq_div_of_mul_eq hna (by rw [mul_comm, hmul])

/-- Outside the nonregularity locus `nonregSet s`, `projC2 s c` is the unique nearest point in
`magSet s` to `c`. -/
theorem projC2Set_eq_singleton_of_notMem_nonregSet {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    {c : EuclideanSpace ℂ (Fin M)} (hc : c ∉ nonregSet s) :
    projC2Set s c = {projC2 s c} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨projC2_mem_projC2Set hs c, fun v hv ↦ ?_⟩
  obtain ⟨hv_mem, hv_min⟩ := (mem_projC2Set_iff).1 hv
  have hdist : ‖c - v‖ = ‖absVec c - sVec s‖ := by
    rw [← dist_eq_norm]
    refine le_antisymm ?_ (norm_absVec_sub_sVec_le_dist hv_mem)
    exact (hv_min (projC2 s c) (projC2_mem hs c)).trans_eq
      (by rw [dist_eq_norm, norm_sub_projC2_eq])
  have hsq : ∑ i : Fin M, ‖c i - v i‖ ^ 2 = ∑ i : Fin M, (‖c i‖ - s i) ^ 2 := by
    have hsq' : ‖c - v‖ ^ 2 = ‖absVec c - sVec s‖ ^ 2 := by rw [hdist]
    simpa [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq] using hsq'
  have hle_i : ∀ i : Fin M, (‖c i‖ - s i) ^ 2 ≤ ‖c i - v i‖ ^ 2 := fun i ↦ by
    rw [← mem_magSet_iff.1 hv_mem i, ← sq_abs (‖c i‖ - ‖v i‖)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (c i) (v i)) 2
  have hsum_diff : ∑ i : Fin M, (‖c i - v i‖ ^ 2 - (‖c i‖ - s i) ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib, hsq, sub_self]
  have heq_i : ∀ i : Fin M, ‖c i - v i‖ ^ 2 = (‖c i‖ - s i) ^ 2 := fun i ↦
    sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.2 (hle_i j)).1
      hsum_diff i (Finset.mem_univ i))
  rw [mem_nonregSet_iff, not_exists] at hc
  ext i
  by_cases hsi : s i = 0
  · have hv0 : v i = 0 := norm_eq_zero.1 ((mem_magSet_iff.1 hv_mem i).trans hsi)
    by_cases hci : c i = 0 <;> simp [hci, hsi, hv0]
  · have hci : c i ≠ 0 := fun h0 ↦ hc i ⟨h0, hsi⟩
    have hveq : ‖c i - v i‖ ^ 2 = (‖c i‖ - ‖v i‖) ^ 2 := by
      rw [heq_i i, mem_magSet_iff.1 hv_mem i]
    rw [projC2_apply_of_ne_zero hci, ← mem_magSet_iff.1 hv_mem i]
    exact complex_eq_proj_of_norm_sub_eq hci hveq

/-- `projC2 s` is continuous at every point outside `nonregSet s`. -/
theorem continuousAt_projC2_of_notMem_nonregSet {s : Fin M → ℝ}
    {c : EuclideanSpace ℂ (Fin M)} (hc : c ∉ nonregSet s) :
    ContinuousAt (projC2 s) c := by
  have hfun : projC2 s = fun w ↦ WithLp.toLp 2 (fun i ↦ projC2 s w i) := by
    ext w i
    rfl
  rw [hfun]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin M ↦ ℂ)).continuousAt.comp
    (continuousAt_pi.2 fun i ↦ ?_)
  rw [mem_nonregSet_iff, not_exists] at hc
  by_cases hsi : s i = 0
  · have hconst : (fun w : EuclideanSpace ℂ (Fin M) ↦ projC2 s w i) = fun _ ↦ 0 := by
      ext w
      by_cases hw : w i = 0 <;> simp [hw, hsi]
    rw [hconst]
    exact continuousAt_const
  · have hci : c i ≠ 0 := fun h0 ↦ hc i ⟨h0, hsi⟩
    let g : EuclideanSpace ℂ (Fin M) → ℂ := fun w ↦ (s i : ℂ) * w i / (‖w i‖ : ℂ)
    have hcoord : Continuous (fun w : EuclideanSpace ℂ (Fin M) ↦ w i) :=
      PiLp.continuous_apply 2 _ i
    have hnorm : Continuous (fun w : EuclideanSpace ℂ (Fin M) ↦ (‖w i‖ : ℂ)) :=
      Complex.continuous_ofReal.comp hcoord.norm
    have hg : ContinuousAt g c :=
      (continuousAt_const.mul hcoord.continuousAt).div hnorm.continuousAt
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hci))
    have hnhds : {w : EuclideanSpace ℂ (Fin M) | w i ≠ 0} ∈ nhds c :=
      (isOpen_ne.preimage hcoord).mem_nhds hci
    exact hg.congr (Filter.eventuallyEq_of_mem hnhds fun w hw ↦ (projC2_apply_of_ne_zero hw).symm)

/-- `projC2 s` is continuous on `(nonregSet s)ᶜ`. -/
theorem continuousOn_projC2_compl_nonregSet (s : Fin M → ℝ) :
    ContinuousOn (projC2 s) (nonregSet s)ᶜ :=
  fun _ hc ↦ (continuousAt_projC2_of_notMem_nonregSet hc).continuousWithinAt

/-- `realProjC2 s` is continuous at every point outside `realNonregSet s`. -/
theorem continuousAt_realProjC2_of_notMem_realNonregSet {s : Fin M → ℝ}
    {y : EuclideanSpace ℝ (Fin M ⊕ Fin M)} (hy : y ∉ realNonregSet s) :
    ContinuousAt (realProjC2 s) y := by
  have hfun : realProjC2 s = fun z ↦ complexToRealIso M (projC2 s ((complexToRealIso M).symm z)) :=
    funext (realProjC2_apply s)
  rw [hfun]
  have hy' : (complexToRealIso M).symm y ∉ nonregSet s := by
    simpa [mem_realNonregSet_iff] using hy
  exact (complexToRealIso M).continuous.continuousAt.comp
    ((continuousAt_projC2_of_notMem_nonregSet hy').comp
      (complexToRealIso M).symm.continuous.continuousAt)

/-- `realProjC2 s` is continuous on `(realNonregSet s)ᶜ`. -/
theorem continuousOn_realProjC2_compl_realNonregSet (s : Fin M → ℝ) :
    ContinuousOn (realProjC2 s) (realNonregSet s)ᶜ :=
  fun _ hy ↦ (continuousAt_realProjC2_of_notMem_realNonregSet hy).continuousWithinAt

end MagnitudeProjection

/-! ### Minimizer equivalence between signal-domain and coefficient-domain objectives -/

section MinimizerEquivalence

variable {L M : ℕ} (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))
  (s : Fin M → ℝ)

/-- Evaluation of `objFun T s` on `coeffSubspace T`. -/
theorem objFun_apply_mem_coeffSubspace {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    {c : EuclideanSpace ℂ (Fin M)} (hc : c ∈ coeffSubspace T) :
    objFun T s c = (((1 / 2 : ℝ) * ‖absVec c - sVec s‖ ^ 2 : ℝ) : EReal) := by
  rw [objFun_def, VariationalAnalysis.charIndicator_of_mem hc, zero_add,
    infDist_magSet_eq_norm_abs_sub hs c]

/-- Outside `coeffSubspace T`, `objFun T s` evaluates to `⊤`. -/
theorem objFun_apply_notMem_coeffSubspace {c : EuclideanSpace ℂ (Fin M)}
    (hc : c ∉ coeffSubspace T) : objFun T s c = ⊤ := by
  rw [objFun_def, VariationalAnalysis.charIndicator_of_notMem hc, EReal.top_add_coe]

/-- `objFun T s` is everywhere nonnegative. -/
theorem objFun_nonneg (c : EuclideanSpace ℂ (Fin M)) : (0 : EReal) ≤ objFun T s c := by
  rw [objFun_def]
  refine add_nonneg ?_ (EReal.coe_nonneg.2 (mul_nonneg (by norm_num) (sq_nonneg _)))
  by_cases hc : c ∈ coeffSubspace T
  · simp [VariationalAnalysis.charIndicator_of_mem hc]
  · simp [VariationalAnalysis.charIndicator_of_notMem hc]

/-- Evaluation of `realObjFun T s` on `realCoeffSubspace T`. -/
theorem realObjFun_apply_mem_realCoeffSubspace {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    {y : EuclideanSpace ℝ (Fin M ⊕ Fin M)} (hy : y ∈ realCoeffSubspace T) :
    realObjFun T s y =
      (((1 / 2 : ℝ) * ‖absVec ((complexToRealIso M).symm y) - sVec s‖ ^ 2 : ℝ) : EReal) := by
  rw [realObjFun_def, VariationalAnalysis.charIndicator_of_mem hy, zero_add,
    infDist_realMagSet_eq hs y]

/-- Outside `realCoeffSubspace T`, `realObjFun T s` evaluates to `⊤`. -/
theorem realObjFun_apply_notMem_realCoeffSubspace {y : EuclideanSpace ℝ (Fin M ⊕ Fin M)}
    (hy : y ∉ realCoeffSubspace T) : realObjFun T s y = ⊤ := by
  rw [realObjFun_def, VariationalAnalysis.charIndicator_of_notMem hy, EReal.top_add_coe]

/-- `realObjFun T s` is everywhere nonnegative. -/
theorem realObjFun_nonneg (y : EuclideanSpace ℝ (Fin M ⊕ Fin M)) :
    (0 : EReal) ≤ realObjFun T s y := by
  rw [realObjFun_def]
  refine add_nonneg ?_ (EReal.coe_nonneg.2 (mul_nonneg (by norm_num) (sq_nonneg _)))
  by_cases hy : y ∈ realCoeffSubspace T
  · simp [VariationalAnalysis.charIndicator_of_mem hy]
  · simp [VariationalAnalysis.charIndicator_of_notMem hy]

/-- Evaluation of `objFun T s` at `T x` in terms of `signalObj T s x`. -/
theorem objFun_apply_linearMap {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    (x : EuclideanSpace ℂ (Fin L)) :
    objFun T s (T x) = (((1 / 2 : ℝ) * signalObj T s x ^ 2 : ℝ) : EReal) := by
  rw [objFun_apply_mem_coeffSubspace T hs ⟨x, rfl⟩, signalObj_def]

/-- Evaluation of `objFun T s` on `c ∈ coeffSubspace T` in terms of `signalObj` at `T† c`. -/
theorem objFun_eq_signalObj_moorePenrose {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    {c : EuclideanSpace ℂ (Fin M)} (hc : c ∈ coeffSubspace T) :
    objFun T s c = (((1 / 2 : ℝ) * signalObj T s (T.moorePenroseInverse c) ^ 2 : ℝ) : EReal) := by
  have hTc : T (T.moorePenroseInverse c) = c := projC1_moorePenroseInverse_apply hc
  conv_lhs => rw [← hTc]
  exact objFun_apply_linearMap T hs (T.moorePenroseInverse c)

private theorem half_sq_coe_le_half_sq_coe_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (((1 / 2 : ℝ) * a ^ 2 : ℝ) : EReal) ≤ (((1 / 2 : ℝ) * b ^ 2 : ℝ) : EReal) ↔ a ≤ b := by
  rw [EReal.coe_le_coe_iff]
  constructor
  · intro h
    have hsq : a ^ 2 ≤ b ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ ha hb (by norm_num : 2 ≠ 0)).1 hsq
  · intro h
    have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha h 2
    linarith

private theorem half_sq_coe_lt_half_sq_coe_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (((1 / 2 : ℝ) * a ^ 2 : ℝ) : EReal) < (((1 / 2 : ℝ) * b ^ 2 : ℝ) : EReal) ↔ a < b := by
  rw [EReal.coe_lt_coe_iff]
  constructor
  · intro h
    have hsq : a ^ 2 < b ^ 2 := by linarith
    exact (pow_lt_pow_iff_left₀ ha hb (by norm_num : 2 ≠ 0)).1 hsq
  · intro h
    have hsq : a ^ 2 < b ^ 2 := (pow_lt_pow_iff_left₀ ha hb (by norm_num : 2 ≠ 0)).2 h
    linarith

/-- Nonnegativity of `signalObj T s x`. -/
theorem signalObj_nonneg (x : EuclideanSpace ℂ (Fin L)) : 0 ≤ signalObj T s x :=
  norm_nonneg _

/-- Monotonicity correspondence between `objFun T s (T ·)` and `signalObj T s`. -/
theorem objFun_linearMap_le_iff {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    (x y : EuclideanSpace ℂ (Fin L)) :
    objFun T s (T x) ≤ objFun T s (T y) ↔ signalObj T s x ≤ signalObj T s y := by
  rw [objFun_apply_linearMap T hs x, objFun_apply_linearMap T hs y]
  exact half_sq_coe_le_half_sq_coe_iff (signalObj_nonneg T s x) (signalObj_nonneg T s y)

/-- Strict monotonicity correspondence between `objFun T s (T ·)` and `signalObj T s`. -/
theorem objFun_linearMap_lt_iff {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    (x y : EuclideanSpace ℂ (Fin L)) :
    objFun T s (T x) < objFun T s (T y) ↔ signalObj T s x < signalObj T s y := by
  rw [objFun_apply_linearMap T hs x, objFun_apply_linearMap T hs y]
  exact half_sq_coe_lt_half_sq_coe_iff (signalObj_nonneg T s x) (signalObj_nonneg T s y)

/-- Global minimizer equivalence: `c` minimizes `objFun T s` globally if and only if
`c ∈ coeffSubspace T` and `T† c` minimizes `signalObj T s` globally. -/
theorem isMinOn_objFun_iff_signalObj {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    {c : EuclideanSpace ℂ (Fin M)} :
    IsMinOn (objFun T s) Set.univ c ↔
      c ∈ coeffSubspace T ∧ IsMinOn (signalObj T s) Set.univ (T.moorePenroseInverse c) := by
  rw [isMinOn_univ_iff, isMinOn_univ_iff]
  constructor
  · intro hmin
    have hc : c ∈ coeffSubspace T := by
      by_contra hnot
      have h0 := hmin (T 0)
      rw [objFun_apply_notMem_coeffSubspace T s hnot, objFun_apply_linearMap T hs 0] at h0
      exact not_le_of_gt (EReal.coe_lt_top _) h0
    refine ⟨hc, fun x ↦ ?_⟩
    have hle := hmin (T x)
    rw [← projC1_moorePenroseInverse_apply hc] at hle
    exact (objFun_linearMap_le_iff T hs (T.moorePenroseInverse c) x).1 hle
  · rintro ⟨hc, hmin⟩ w
    by_cases hw : w ∈ coeffSubspace T
    · obtain ⟨x, rfl⟩ := (mem_coeffSubspace_iff).1 hw
      rw [← projC1_moorePenroseInverse_apply hc]
      exact (objFun_linearMap_le_iff T hs (T.moorePenroseInverse c) x).2 (hmin x)
    · rw [objFun_apply_notMem_coeffSubspace T s hw]
      exact le_top

/-- Global minimizer equivalence: `x` minimizes `signalObj T s` globally if and only if `T x`
minimizes `objFun T s` globally. -/
theorem isMinOn_signalObj_iff_objFun {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    {x : EuclideanSpace ℂ (Fin L)} :
    IsMinOn (signalObj T s) Set.univ x ↔ IsMinOn (objFun T s) Set.univ (T x) := by
  rw [isMinOn_univ_iff, isMinOn_univ_iff]
  constructor
  · intro hmin w
    by_cases hw : w ∈ coeffSubspace T
    · obtain ⟨y, rfl⟩ := (mem_coeffSubspace_iff).1 hw
      exact (objFun_linearMap_le_iff T hs x y).2 (hmin y)
    · rw [objFun_apply_notMem_coeffSubspace T s hw]
      exact le_top
  · intro hmin y
    exact (objFun_linearMap_le_iff T hs x y).1 (hmin (T y))

/-- Local minimizer equivalence on `coeffSubspace T`: `c ∈ coeffSubspace T` is a local minimizer
of `objFun T s` if and only if `T† c` is a local minimizer of `signalObj T s`. -/
theorem isLocalMin_objFun_iff_signalObj {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    {c : EuclideanSpace ℂ (Fin M)} (hc : c ∈ coeffSubspace T) :
    IsLocalMin (objFun T s) c ↔ IsLocalMin (signalObj T s) (T.moorePenroseInverse c) := by
  constructor
  · intro hmin
    have htend : Filter.Tendsto T (nhds (T.moorePenroseInverse c)) (nhds c) := by
      have hcont : ContinuousAt T (T.moorePenroseInverse c) :=
        (LinearMap.continuous_of_finiteDimensional T).continuousAt
      simpa [projC1_moorePenroseInverse_apply hc] using hcont.tendsto
    refine (htend.eventually hmin).mono fun y hy ↦ ?_
    rw [← projC1_moorePenroseInverse_apply hc] at hy
    exact (objFun_linearMap_le_iff T hs (T.moorePenroseInverse c) y).1 hy
  · intro hmin
    have htend :
        Filter.Tendsto T.moorePenroseInverse (nhds c) (nhds (T.moorePenroseInverse c)) :=
      (LinearMap.continuous_of_finiteDimensional T.moorePenroseInverse).continuousAt.tendsto
    refine (htend.eventually hmin).mono fun w hw ↦ ?_
    by_cases hw_mem : w ∈ coeffSubspace T
    · rw [← projC1_moorePenroseInverse_apply hc, ← projC1_moorePenroseInverse_apply hw_mem]
      exact (objFun_linearMap_le_iff T hs (T.moorePenroseInverse c)
        (T.moorePenroseInverse w)).2 hw
    · rw [objFun_apply_notMem_coeffSubspace T s hw_mem]
      exact le_top

/-- Local minimizer equivalence under injectivity of `T`: `x` is a local minimizer of
`signalObj T s` if and only if `T x` is a local minimizer of `objFun T s`. -/
theorem isLocalMin_signalObj_iff_objFun
    {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)}
    (hT : Function.Injective T) {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    {x : EuclideanSpace ℂ (Fin L)} :
    IsLocalMin (signalObj T s) x ↔ IsLocalMin (objFun T s) (T x) := by
  constructor
  · intro hmin
    have htend : Filter.Tendsto T.moorePenroseInverse (nhds (T x)) (nhds x) := by
      have hcont : ContinuousAt T.moorePenroseInverse (T x) :=
        (LinearMap.continuous_of_finiteDimensional T.moorePenroseInverse).continuousAt
      simpa [moorePenroseInverse_apply_of_injective hT x] using hcont.tendsto
    refine (htend.eventually hmin).mono fun w hw ↦ ?_
    by_cases hw_mem : w ∈ coeffSubspace T
    · rw [← projC1_moorePenroseInverse_apply hw_mem]
      exact (objFun_linearMap_le_iff T hs x (T.moorePenroseInverse w)).2 hw
    · rw [objFun_apply_notMem_coeffSubspace T s hw_mem]
      exact le_top
  · intro hmin
    have htend : Filter.Tendsto T (nhds x) (nhds (T x)) :=
      (LinearMap.continuous_of_finiteDimensional T).continuousAt.tendsto
    refine (htend.eventually hmin).mono fun y hy ↦ ?_
    exact (objFun_linearMap_le_iff T hs x y).1 hy

end MinimizerEquivalence

/-! ### Reduction of AGLA to FGLA at `γ = 1` -/

section AGLAReduction

variable {L M : ℕ} (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))
  (s : Fin M → ℝ) (α β : ℝ) (c₀ t₀ d₀ : EuclideanSpace ℂ (Fin M))

private theorem aglaCT_eq_fglaCT_of_gamma_eq_one (n : ℕ) :
    aglaC T s α β 1 c₀ t₀ d₀ n = fglaC T s α c₀ t₀ n ∧
      aglaT T s α β 1 c₀ t₀ d₀ n = fglaT T s α c₀ t₀ n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have ht : aglaT T s α β 1 c₀ t₀ d₀ (k + 1) = fglaT T s α c₀ t₀ (k + 1) := by
      rw [aglaT_succ, fglaT_succ, sub_self, Complex.ofReal_zero, zero_smul, zero_add,
        Complex.ofReal_one, one_smul, ih.1]
    have hc : aglaC T s α β 1 c₀ t₀ d₀ (k + 1) = fglaC T s α c₀ t₀ (k + 1) := by
      rw [aglaC_succ, fglaC_succ, ht, ih.2]
    exact ⟨hc, ht⟩

/-- For `γ = 1`, the AGLA coefficient sequence `aglaC` coincides with `fglaC`. -/
theorem aglaC_eq_fglaC_of_gamma_eq_one (n : ℕ) :
    aglaC T s α β 1 c₀ t₀ d₀ n = fglaC T s α c₀ t₀ n :=
  (aglaCT_eq_fglaCT_of_gamma_eq_one T s α β c₀ t₀ d₀ n).1

/-- For `γ = 1`, the AGLA projected sequence `aglaT` coincides with `fglaT`. -/
theorem aglaT_eq_fglaT_of_gamma_eq_one (n : ℕ) :
    aglaT T s α β 1 c₀ t₀ d₀ n = fglaT T s α c₀ t₀ n :=
  (aglaCT_eq_fglaCT_of_gamma_eq_one T s α β c₀ t₀ d₀ n).2

/-- For `γ = 1`, the AGLA step-difference norms `aglaDelta` coincide with `fglaDelta`. -/
theorem aglaDelta_eq_fglaDelta_of_gamma_eq_one (n : ℕ) :
    aglaDelta T s α β 1 c₀ t₀ d₀ n = fglaDelta T s α c₀ t₀ n := by
  rw [aglaDelta_def, fglaDelta_def, aglaT_eq_fglaT_of_gamma_eq_one,
    aglaT_eq_fglaT_of_gamma_eq_one]

/-- For `γ = 1`, the AGLA output signals coincide with `fglaOutput`. -/
theorem aglaOutput_eq_fglaOutput_of_gamma_eq_one (N : ℕ) :
    aglaOutput T s α β 1 c₀ t₀ d₀ N = fglaOutput T s α c₀ t₀ N := by
  rw [aglaOutput_def, fglaOutput_def, aglaC_eq_fglaC_of_gamma_eq_one]

end AGLAReduction

/-! ### Spectrogram Signal to Noise Ratio (SSNR) monotonicity -/

section SSNR

variable {L M : ℕ} (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))

/-- `0 < ‖sVec s‖` if and only if `s ≠ 0`. -/
theorem norm_sVec_pos_iff (s : Fin M → ℝ) : 0 < ‖sVec s‖ ↔ s ≠ 0 := by
  rw [norm_pos_iff, ne_eq, ne_eq]
  refine not_congr ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ ?_⟩
  · simpa [sVec_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin M) ↦ v i) h
  · ext i
    simp [sVec_apply, h]

/-- Under nonzero reference magnitudes `s ≠ 0` and positive objective residuals (guarding against
totalization of `Real.logb 10 0`), comparing SSNR reverses the comparison on `signalObj`. -/
theorem ssnr_le_ssnr_iff {s : Fin M → ℝ} (hs0 : s ≠ 0) {x y : EuclideanSpace ℂ (Fin L)}
    (hx : 0 < signalObj T s x) (hy : 0 < signalObj T s y) :
    ssnr T s x ≤ ssnr T s y ↔ signalObj T s y ≤ signalObj T s x := by
  have hsnorm : 0 < ‖sVec s‖ := (norm_sVec_pos_iff s).2 hs0
  rw [ssnr_def, ssnr_def]
  have hmul :
      (-10 : ℝ) * Real.logb 10 (signalObj T s x / ‖sVec s‖) ≤
        (-10 : ℝ) * Real.logb 10 (signalObj T s y / ‖sVec s‖) ↔
      Real.logb 10 (signalObj T s y / ‖sVec s‖) ≤
        Real.logb 10 (signalObj T s x / ‖sVec s‖) := by
    constructor <;> intro h <;> linarith
  rw [hmul, Real.logb_le_logb (by norm_num) (div_pos hy hsnorm) (div_pos hx hsnorm),
    div_le_div_iff_of_pos_right hsnorm]

/-- Strict SSNR comparison reverses the strict comparison on `signalObj`. -/
theorem ssnr_lt_ssnr_iff {s : Fin M → ℝ} (hs0 : s ≠ 0) {x y : EuclideanSpace ℂ (Fin L)}
    (hx : 0 < signalObj T s x) (hy : 0 < signalObj T s y) :
    ssnr T s x < ssnr T s y ↔ signalObj T s y < signalObj T s x := by
  have hsnorm : 0 < ‖sVec s‖ := (norm_sVec_pos_iff s).2 hs0
  rw [ssnr_def, ssnr_def]
  have hmul :
      (-10 : ℝ) * Real.logb 10 (signalObj T s x / ‖sVec s‖) <
        (-10 : ℝ) * Real.logb 10 (signalObj T s y / ‖sVec s‖) ↔
      Real.logb 10 (signalObj T s y / ‖sVec s‖) <
        Real.logb 10 (signalObj T s x / ‖sVec s‖) := by
    constructor <;> intro h <;> linarith
  rw [hmul, Real.logb_lt_logb_iff (by norm_num) (div_pos hy hsnorm) (div_pos hx hsnorm),
    div_lt_div_iff_of_pos_right hsnorm]

/-- Comparing SSNR reverses the comparison on `objFun T s (T ·)`. -/
theorem ssnr_le_ssnr_iff_objFun {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i) (hs0 : s ≠ 0)
    {x y : EuclideanSpace ℂ (Fin L)} (hx : 0 < signalObj T s x) (hy : 0 < signalObj T s y) :
    ssnr T s x ≤ ssnr T s y ↔ objFun T s (T y) ≤ objFun T s (T x) :=
  (ssnr_le_ssnr_iff T hs0 hx hy).trans (objFun_linearMap_le_iff T hs y x).symm

/-- Strict SSNR comparison reverses the strict comparison on `objFun T s (T ·)`. -/
theorem ssnr_lt_ssnr_iff_objFun {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i) (hs0 : s ≠ 0)
    {x y : EuclideanSpace ℂ (Fin L)} (hx : 0 < signalObj T s x) (hy : 0 < signalObj T s y) :
    ssnr T s x < ssnr T s y ↔ objFun T s (T y) < objFun T s (T x) :=
  (ssnr_lt_ssnr_iff T hs0 hx hy).trans (objFun_linearMap_lt_iff T hs y x).symm

/-- When all signals have positive magnitude residual, maximizing SSNR is equivalent to
minimizing `signalObj`. -/
theorem isMaxOn_ssnr_iff_isMinOn_signalObj {s : Fin M → ℝ} (hs0 : s ≠ 0)
    (hpos : ∀ z : EuclideanSpace ℂ (Fin L), 0 < signalObj T s z)
    {x : EuclideanSpace ℂ (Fin L)} :
    IsMaxOn (ssnr T s) Set.univ x ↔ IsMinOn (signalObj T s) Set.univ x := by
  rw [isMaxOn_univ_iff, isMinOn_univ_iff]
  exact forall_congr' fun z ↦ ssnr_le_ssnr_iff T hs0 (hpos z) (hpos x)

/-- When all signals have positive magnitude residual and `∀ i, 0 ≤ s i`, maximizing SSNR at `x`
is equivalent to globally minimizing `objFun T s` at `T x`. -/
theorem isMaxOn_ssnr_iff_isMinOn_objFun {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i) (hs0 : s ≠ 0)
    (hpos : ∀ z : EuclideanSpace ℂ (Fin L), 0 < signalObj T s z)
    {x : EuclideanSpace ℂ (Fin L)} :
    IsMaxOn (ssnr T s) Set.univ x ↔ IsMinOn (objFun T s) Set.univ (T x) :=
  (isMaxOn_ssnr_iff_isMinOn_signalObj T hs0 hpos).trans (isMinOn_signalObj_iff_objFun T hs)

end SSNR

end Papers.arxiv_2306_12504
