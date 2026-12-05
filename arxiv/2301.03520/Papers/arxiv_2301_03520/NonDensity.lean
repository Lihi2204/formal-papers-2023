module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Casazza, F. Akrami, "Classifying weak
   phase retrieval", arXiv:2301.03520, https://arxiv.org/abs/2301.03520. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03520.WeakPhaseBasics
public import Papers.arxiv_2301_03520.FullSparkContinuation

/-!
# Non-Density of Weak Phase Retrievable Frames in All Frames

Formalizes Section 5 of Casazza and Akrami (*Classifying weak phase retrieval*,
`arXiv:2301.03520`):
- The non-density construction via non-weakly-same-sign pairs and orthogonal hyperplane spans.
- The unit sphere `subspaceSphere X` of a subspace `X ≤ EuclideanSpace ℝ (Fin n)` and the
  asymmetric subspace distance `subspaceDist X Y`.
- Hyperplane normal closeness (Proposition `\label{P1}`): if `X, Y` are hyperplanes in `ℝ^n`
  (`n ≥ 2`) with unit normals `u ⊥ X`, `v ⊥ Y` and `subspaceDist X Y < ε`, then
  `min ‖u - v‖ ‖u + v‖ < √2 * ε < 6 * ε`.
- Basis-to-subspace perturbation (Lemma `\label{L1}`): if `{x_i}` and `{y_i}` (`i : Fin k`) are
  bases for subspaces `X, Y`, `{x_i}` has upper basis bound `B`, and `∑ ‖x_i - y_i‖ < ε`, then
  `subspaceDist X Y < 2 * ε * B` (without requiring `1 ≤ k` or `B * ε ≤ 1`).
- Unconditional basis perturbation (Lemma `\label{L3}`): if `{x_i}` is a basis for `ℝ^n` with
  unconditional basis constant `B` and `∑ ‖x_i - y_i‖ < ε` with `ε * B < 1`, then `{y_i}` is a
  basis for `ℝ^n` satisfying `(1 - ε * B) ‖∑ a_i x_i‖ ≤ ‖∑ a_i y_i‖ ≤ (1 + ε * B) ‖∑ a_i x_i‖`
  with unconditional basis constant `B * (1 + ε * B) / (1 - ε * B)`.
- Main theorem of Section 5: for every `n ≥ 2` and `m = 2 * n - 2`, weak phase retrievable
  frames are not dense in all `m`-element frames in `EuclideanSpace ℝ (Fin n)`.
- Sharpness and erratum witnesses: for `n = 1` every frame does weak phase retrieval, and for
  every `n ≥ 1` and `m ≥ 2 * n - 1`, weak phase retrievable frames are dense in all `m`-element
  frames.

## Main declarations

- Subspace distance and hyperplane normal bounds (`Papers.arxiv_2301_03520`):
  `subspaceSphere`, `subspaceDist`, `subspaceDist_nonneg`,
  `exists_norm_eq_norm_sub_lt_of_subspaceDist_lt`,
  `hyperplaneNormalClose_of_subspaceDist_lt_sqrtTwo`,
  `hyperplaneNormalClose_of_subspaceDist_lt`.
- Basis perturbation lemmas (`Papers.arxiv_2301_03520`):
  `HasBasisBounds`, `hasBasisBounds_def`, `hasBasisBounds_iff`,
  `subspaceDist_lt_of_sum_norm_sub_lt`, `HasUnconditionalBasisConst`,
  `hasUnconditionalBasisConst_def`, `hasUnconditionalBasisConst_iff`,
  `exists_basis_equiv_of_sum_norm_sub_lt`.
- Non-density theorem and sharpness/erratum witnesses (`Papers.arxiv_2301_03520`):
  `not_doesWeakPhaseRetrieval_of_two_perp_splits`,
  `exists_frame_openBall_not_doesWeakPhaseRetrieval`,
  `isFrame_implies_doesWeakPhaseRetrieval_finOne`,
  `exists_isFrame_doesWeakPhaseRetrieval_within_of_two_mul_sub_one_le`,
  `erratum_lemma_L3_short_vector_counterexample`,
  `erratum_lemma_L3_orthonormal_equiv_counterexample`,
  `erratum_lemma_L3_orthonormal_const_counterexample`,
  `erratum_lemma_L3_not_basis_of_ge_one`.

## Source correspondence

Corresponds to `main.tex` Section 5 (lines 294–438):
- Easy non-density construction (lines 302–308): `not_doesWeakPhaseRetrieval_of_two_perp_splits`.
- Sphere and distance definitions (lines 311–323): `subspaceSphere`, `subspaceDist`,
  `exists_norm_eq_norm_sub_lt_of_subspaceDist_lt`.
- Proposition `\label{P1}` (lines 325–345): `hyperplaneNormalClose_of_subspaceDist_lt`.
- Lemma `\label{L1}` (lines 347–374): `HasBasisBounds`, `subspaceDist_lt_of_sum_norm_sub_lt`.
- Lemma `\label{L3}` (lines 376–404): `HasUnconditionalBasisConst`,
  `exists_basis_equiv_of_sum_norm_sub_lt`.
- Section 5 Theorem (lines 406–437): `exists_frame_openBall_not_doesWeakPhaseRetrieval`,
  `isFrame_implies_doesWeakPhaseRetrieval_finOne`,
  `exists_isFrame_doesWeakPhaseRetrieval_within_of_two_mul_sub_one_le`.

## Formalization Notes

- Lemma `\label{L3}` (lines 376–404): the statement omits `ε * B < 1` and the unit-norm /
  lower-norm hypothesis `‖x_i‖ ≥ 1` (needed when concluding `|a_i| ≤ B ‖∑ a_j x_j‖` from an
  unconditional basis constant alone), claims `(1 + ε * B)`-equivalence instead of
  `(1 - ε * B)⁻¹`, and writes `B(1 + ε B)^2` (and `B(1 + ε B)` in the proof) instead of
  `B(1 + ε B) / (1 - ε B)`. See `erratum_lemma_L3_short_vector_counterexample`,
  `erratum_lemma_L3_orthonormal_equiv_counterexample`,
  `erratum_lemma_L3_orthonormal_const_counterexample`, `erratum_lemma_L3_not_basis_of_ge_one`,
  and `exists_basis_equiv_of_sum_norm_sub_lt`.
- Section 5 Theorem (lines 406–437, and abstract lines 93–94): states non-density "for all
  `m ≥ 2n - 2`", whereas for `m ≥ 2n - 1` (and for `n = 1`) full-spark families do phase
  retrieval and are dense in all `m`-element frames. Non-density holds strictly at `m = 2n - 2`
  for `n ≥ 2` (`exists_frame_openBall_not_doesWeakPhaseRetrieval` vs.
  `exists_isFrame_doesWeakPhaseRetrieval_within_of_two_mul_sub_one_le`).
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2301_03520

/-! ### Easy Hyperplane Construction Failing Weak Phase Retrieval -/

section EasyConstruction

/-- If `u, v : EuclideanSpace ℝ (Fin n)` satisfy `¬ WeaklySamePhase (u + v) (u - v)`, and a
family `x : ι → EuclideanSpace ℝ (Fin n)` satisfies `⟪u, x i⟫ = 0` on `I` and `⟪v, x i⟫ = 0`
on `Iᶜ`, then `x` fails weak phase retrieval. -/
theorem not_doesWeakPhaseRetrieval_of_two_perp_splits {n : ℕ} {ι : Type*}
    {x : ι → EuclideanSpace ℝ (Fin n)} (I : Set ι)
    {u v : EuclideanSpace ℝ (Fin n)} (hnot : ¬ WeaklySamePhase (u + v) (u - v))
    (hu_orth : ∀ i ∈ I, ⟪u, x i⟫_ℝ = 0) (hv_orth : ∀ i ∉ I, ⟪v, x i⟫_ℝ = 0) :
    ¬ DoesWeakPhaseRetrieval x := by
  intro hwpr
  apply hnot
  refine hwpr (u + v) (u - v) fun i ↦ ?_
  by_cases hi : i ∈ I
  · rw [inner_add_left, inner_sub_left, hu_orth i hi, zero_add, zero_sub, abs_neg]
  · rw [inner_add_left, inner_sub_left, hv_orth i hi, add_zero, sub_zero]

end EasyConstruction

/-! ### Sphere of a Subspace, Subspace Distance, and Hyperplane Normals (Prop. P1) -/

section SubspaceDistance

/-- The unit sphere `S_X = {x ∈ X | ‖x‖ = 1}` of a subspace `X ≤ EuclideanSpace ℝ (Fin n)`. -/
def subspaceSphere {n : ℕ} (X : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ X ∧ ‖x‖ = 1}

/-- Definitional equation for `subspaceSphere`. -/
theorem subspaceSphere_def {n : ℕ} (X : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    subspaceSphere X = {x | x ∈ X ∧ ‖x‖ = 1} := rfl

@[simp, grind =]
theorem mem_subspaceSphere_iff {n : ℕ} {X : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ subspaceSphere X ↔ x ∈ X ∧ ‖x‖ = 1 := Iff.rfl

/-- If `X ≠ ⊥`, its unit sphere `subspaceSphere X` is nonempty. -/
theorem subspaceSphere_nonempty_of_ne_bot {n : ℕ} {X : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hX : X ≠ ⊥) : (subspaceSphere X).Nonempty := by
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX
  exact ⟨‖v‖⁻¹ • v, X.smul_mem _ hv_mem, norm_smul_inv_norm hv_ne⟩

/-- The unit sphere `subspaceSphere X` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_subspaceSphere {n : ℕ} (X : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    IsCompact (subspaceSphere X) := by
  have heq : subspaceSphere X = (X : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1 := by
    ext x; simp [subspaceSphere]
  rw [heq]
  exact (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).inter_left
    (Submodule.isClosed_of_finiteDimensional X)

/-- The asymmetric subspace distance
`d(X, Y) = sSup_{x ∈ S_X} sInf_{y ∈ S_Y} ‖x - y‖`. -/
def subspaceDist {n : ℕ} (X Y : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup ((fun x ↦ sInf ((fun y ↦ ‖x - y‖) '' subspaceSphere Y)) '' subspaceSphere X)

/-- Definitional equation for `subspaceDist`. -/
theorem subspaceDist_def {n : ℕ} (X Y : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    subspaceDist X Y =
      sSup ((fun x ↦ sInf ((fun y ↦ ‖x - y‖) '' subspaceSphere Y)) '' subspaceSphere X) := rfl

private lemma sInf_dist_nonneg {n : ℕ} (Y : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ sInf ((fun y ↦ ‖x - y‖) '' subspaceSphere Y) :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

private lemma sInf_dist_le_two {n : ℕ} {Y : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hY : (subspaceSphere Y).Nonempty) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    sInf ((fun y ↦ ‖x - y‖) '' subspaceSphere Y) ≤ 2 := by
  obtain ⟨y, hy⟩ := hY
  have hle : sInf ((fun z ↦ ‖x - z‖) '' subspaceSphere Y) ≤ ‖x - y‖ :=
    csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨y, hy, rfl⟩
  have htri : ‖x - y‖ ≤ 2 := by
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ = 1 + 1 := by rw [hx, hy.2]
      _ = 2 := by norm_num
  exact hle.trans htri

/-- `subspaceDist X Y` is nonnegative when `X ≠ ⊥`. -/
theorem subspaceDist_nonneg {n : ℕ} {X Y : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hX : X ≠ ⊥) : 0 ≤ subspaceDist X Y := by
  obtain ⟨x, hx⟩ := subspaceSphere_nonempty_of_ne_bot hX
  have hbdd : BddAbove ((fun x ↦ sInf ((fun y ↦ ‖x - y‖) '' subspaceSphere Y)) ''
      subspaceSphere X) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨x', hx', rfl⟩
    by_cases hYe : (subspaceSphere Y).Nonempty
    · exact sInf_dist_le_two hYe hx'.2
    · rw [Set.not_nonempty_iff_eq_empty.mp hYe]
      change sInf ((fun y ↦ ‖x' - y‖) '' ∅) ≤ 2
      rw [Set.image_empty, Real.sInf_empty]
      norm_num
  exact le_csSup_of_le hbdd ⟨x, hx, rfl⟩ (sInf_dist_nonneg Y x)

/-- If `d(X, Y) < ε` and `Y ≠ ⊥`, then for every nonzero `u ∈ X` there exists `v ∈ Y`
with `‖v‖ = ‖u‖` and `‖u - v‖ < ε * ‖u‖`. -/
theorem exists_norm_eq_norm_sub_lt_of_subspaceDist_lt {n : ℕ}
    {X Y : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hY : Y ≠ ⊥)
    {ε : ℝ} (hd : subspaceDist X Y < ε) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ X)
    (hu_ne : u ≠ 0) :
    ∃ v ∈ Y, ‖v‖ = ‖u‖ ∧ ‖u - v‖ < ε * ‖u‖ := by
  have hSnY : (subspaceSphere Y).Nonempty := subspaceSphere_nonempty_of_ne_bot hY
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let x₀ : EuclideanSpace ℝ (Fin n) := ‖u‖⁻¹ • u
  have hx₀_sphere : x₀ ∈ subspaceSphere X := ⟨X.smul_mem _ hu, norm_smul_inv_norm hu_ne⟩
  have hbdd : BddAbove ((fun x ↦ sInf ((fun y ↦ ‖x - y‖) '' subspaceSphere Y)) ''
      subspaceSphere X) := ⟨2, by
    rintro _ ⟨x', hx', rfl⟩
    exact sInf_dist_le_two hSnY hx'.2⟩
  have hsInf_lt : sInf ((fun y ↦ ‖x₀ - y‖) '' subspaceSphere Y) < ε :=
    lt_of_le_of_lt (le_csSup hbdd ⟨x₀, hx₀_sphere, rfl⟩) hd
  have hbb : BddBelow ((fun y ↦ ‖x₀ - y‖) '' subspaceSphere Y) :=
    ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩
  obtain ⟨r, hr_mem, hrz_lt⟩ := (csInf_lt_iff hbb (hSnY.image _)).mp hsInf_lt
  rcases hr_mem with ⟨z, hz_sphere, hrz⟩
  have hxz_lt : ‖x₀ - z‖ < ε := by
    change ‖x₀ - z‖ = r at hrz
    linarith
  refine ⟨‖u‖ • z, Y.smul_mem _ hz_sphere.1, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hu_norm_pos.le, hz_sphere.2, mul_one]
  · have hu_eq : u = ‖u‖ • x₀ := by
      simp [x₀, smul_smul, mul_inv_cancel₀ hu_norm_pos.ne']
    calc ‖u - ‖u‖ • z‖ = ‖‖u‖ • x₀ - ‖u‖ • z‖ := by rw [← hu_eq]
      _ = ‖‖u‖ • (x₀ - z)‖ := by rw [smul_sub]
      _ = ‖u‖ * ‖x₀ - z‖ := by rw [norm_smul, Real.norm_of_nonneg hu_norm_pos.le]
      _ = ‖x₀ - z‖ * ‖u‖ := mul_comm _ _
      _ < ε * ‖u‖ := mul_lt_mul_of_pos_right hxz_lt hu_norm_pos

/-- Sharp hyperplane normal closeness: if `X, Y` are hyperplanes in `EuclideanSpace ℝ (Fin n)`
(`n ≥ 2`) with unit normals `u ⊥ X` and `v ⊥ Y`, and `subspaceDist X Y < ε`, then
`min ‖u - v‖ ‖u + v‖ < Real.sqrt 2 * ε`. -/
theorem hyperplaneNormalClose_of_subspaceDist_lt_sqrtTwo {n : ℕ} (hn : 2 ≤ n)
    {X Y : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n)}
    (hX : Xᗮ = Submodule.span ℝ {u}) (hY : Yᗮ = Submodule.span ℝ {v})
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {ε : ℝ} (hd : subspaceDist X Y < ε) :
    min ‖u - v‖ ‖u + v‖ < Real.sqrt 2 * ε := by
  have hX_ne_bot : X ≠ ⊥ := fun hbot ↦ by
    have hXtop : Xᗮ = ⊤ := by rw [hbot, Submodule.bot_orthogonal_eq_top]
    have hfin := congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) ↦
      Module.finrank ℝ S) (hXtop.symm.trans hX)
    rw [finrank_top, finrank_euclideanSpace_fin] at hfin
    have hle := finrank_span_le_card (R := ℝ) ({u} : Set (EuclideanSpace ℝ (Fin n)))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at hle
    omega
  have hY_ne_bot : Y ≠ ⊥ := fun hbot ↦ by
    have hYtop : Yᗮ = ⊤ := by rw [hbot, Submodule.bot_orthogonal_eq_top]
    have hfin := congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) ↦
      Module.finrank ℝ S) (hYtop.symm.trans hY)
    rw [finrank_top, finrank_euclideanSpace_fin] at hfin
    have hle := finrank_span_le_card (R := ℝ) ({v} : Set (EuclideanSpace ℝ (Fin n)))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at hle
    omega
  have hε_pos : 0 < ε := lt_of_le_of_lt (subspaceDist_nonneg hX_ne_bot) hd
  have hX_orth : X = (Submodule.span ℝ {u})ᗮ := by
    have hcl : X.topologicalClosure = X :=
      (Submodule.isClosed_of_finiteDimensional X).submodule_topologicalClosure_eq
    rw [← hcl, ← Submodule.orthogonal_orthogonal_eq_closure, hX]
  have hY_orth : Y = (Submodule.span ℝ {v})ᗮ := by
    have hcl : Y.topologicalClosure = Y :=
      (Submodule.isClosed_of_finiteDimensional Y).submodule_topologicalClosure_eq
    rw [← hcl, ← Submodule.orthogonal_orthogonal_eq_closure, hY]
  let c : ℝ := ⟪u, v⟫_ℝ
  have hc_le : |c| ≤ 1 := by
    have hcs := abs_real_inner_le_norm u v
    rwa [hu, hv, mul_one] at hcs
  have hmin_sq : (min ‖u - v‖ ‖u + v‖) ^ 2 = 2 * (1 - |c|) := by
    have hsub_sq : ‖u - v‖ ^ 2 = 2 - 2 * c := by
      rw [norm_sub_sq_real, hu, hv, one_pow]
      ring
    have hadd_sq : ‖u + v‖ ^ 2 = 2 + 2 * c := by
      rw [norm_add_sq_real, hu, hv, one_pow]
      ring
    by_cases hc0 : 0 ≤ c
    · have hle : ‖u - v‖ ≤ ‖u + v‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hsub_sq, hadd_sq]
        linarith
      rw [min_eq_left hle, hsub_sq, abs_of_nonneg hc0]
      ring
    · have hlt : c < 0 := lt_of_not_ge hc0
      have hle : ‖u + v‖ ≤ ‖u - v‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hsub_sq, hadd_sq]
        linarith
      rw [min_eq_right hle, hadd_sq, abs_of_neg hlt]
      ring
  by_cases hc_eq : |c| = 1
  · have hmin0 : min ‖u - v‖ ‖u + v‖ = 0 := by
      have hsq0 : (min ‖u - v‖ ‖u + v‖) ^ 2 = 0 := by rw [hmin_sq, hc_eq]; ring
      exact sq_eq_zero_iff.mp hsq0
    rw [hmin0]
    exact mul_pos (Real.sqrt_pos.mpr zero_lt_two) hε_pos
  · have hc_lt : |c| < 1 := lt_of_le_of_ne hc_le hc_eq
    have hc2_lt : c ^ 2 < 1 := by
      have : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
      rw [this]
      nlinarith [abs_nonneg c]
    let p : EuclideanSpace ℝ (Fin n) := v - c • u
    have hp_mem : p ∈ X := by
      rw [hX_orth, Submodule.mem_orthogonal_singleton_iff_inner_left]
      rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one, real_inner_comm, sub_self]
    have hp_norm_sq : ‖p‖ ^ 2 = 1 - c ^ 2 := by
      have hvu : ⟪v, u⟫_ℝ = c := (real_inner_comm v u).symm
      rw [norm_sub_sq_real, hv, one_pow, inner_smul_right, hvu]
      have hcu_norm : ‖c • u‖ ^ 2 = c ^ 2 := by
        rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
      rw [hcu_norm]
      change 1 - 2 * (c * c) + c ^ 2 = 1 - c ^ 2
      ring
    have hp_norm_pos : 0 < ‖p‖ := by
      have hsq_pos : 0 < ‖p‖ ^ 2 := by rw [hp_norm_sq]; linarith
      exact lt_of_le_of_ne (norm_nonneg p) (fun h ↦ by
        rw [← h, zero_pow (by decide : 2 ≠ 0)] at hsq_pos
        exact lt_irrefl 0 hsq_pos)
    have hp_ne : p ≠ 0 := norm_pos_iff.mp hp_norm_pos
    let x₀ : EuclideanSpace ℝ (Fin n) := ‖p‖⁻¹ • p
    have hx₀_sphere : x₀ ∈ subspaceSphere X := ⟨X.smul_mem _ hp_mem, norm_smul_inv_norm hp_ne⟩
    have hp_inner : ⟪p, v⟫_ℝ = ‖p‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hv, one_pow, inner_smul_left,
        starRingEnd_apply, star_trivial, hp_norm_sq]
      change 1 - c * c = 1 - c ^ 2
      ring
    have hx₀_inner : ⟪x₀, v⟫_ℝ = ‖p‖ := by
      rw [inner_smul_left, starRingEnd_apply, star_trivial, hp_inner, sq,
        ← mul_assoc, inv_mul_cancel₀ hp_norm_pos.ne', one_mul]
    have hy_orth (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ subspaceSphere Y) :
        ⟪y, v⟫_ℝ = 0 := by
      have hy' : y ∈ (Submodule.span ℝ {v})ᗮ := hY_orth ▸ hy.1
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp hy'
    have hp_le_dist (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ subspaceSphere Y) :
        ‖p‖ ≤ ‖x₀ - y‖ := by
      have hsub_inner : ⟪x₀ - y, v⟫_ℝ = ‖p‖ := by
        rw [inner_sub_left, hx₀_inner, hy_orth y hy, sub_zero]
      calc ‖p‖ = |⟪x₀ - y, v⟫_ℝ| := by rw [hsub_inner, abs_of_nonneg hp_norm_pos.le]
        _ ≤ ‖x₀ - y‖ * ‖v‖ := abs_real_inner_le_norm (x₀ - y) v
        _ = ‖x₀ - y‖ := by rw [hv, mul_one]
    have hSnY : (subspaceSphere Y).Nonempty := subspaceSphere_nonempty_of_ne_bot hY_ne_bot
    have hp_le_sInf : ‖p‖ ≤ sInf ((fun y ↦ ‖x₀ - y‖) '' subspaceSphere Y) :=
      le_csInf (hSnY.image _) fun _ ⟨y, hy, hr⟩ ↦ hr ▸ hp_le_dist y hy
    have hbdd : BddAbove ((fun x ↦ sInf ((fun y ↦ ‖x - y‖) '' subspaceSphere Y)) ''
        subspaceSphere X) := ⟨2, by
      rintro _ ⟨x', hx', rfl⟩
      exact sInf_dist_le_two hSnY hx'.2⟩
    have hp_lt_eps : ‖p‖ < ε :=
      lt_of_le_of_lt (hp_le_sInf.trans (le_csSup hbdd ⟨x₀, hx₀_sphere, rfl⟩)) hd
    have hsq_lt : (min ‖u - v‖ ‖u + v‖) ^ 2 < 2 * ε ^ 2 := by
      have h1_le : 1 - |c| ≤ 1 - c ^ 2 := by
        have hsq : c ^ 2 ≤ |c| := by
          rw [← sq_abs c]
          nlinarith [abs_nonneg c, hc_le]
        linarith
      have hp_sq_lt : 1 - c ^ 2 < ε ^ 2 := by
        rw [← hp_norm_sq]
        exact pow_lt_pow_left₀ hp_lt_eps hp_norm_pos.le (by decide)
      rw [hmin_sq]
      linarith
    have hsqrt_lt : min ‖u - v‖ ‖u + v‖ < Real.sqrt (2 * ε ^ 2) :=
      (Real.lt_sqrt (le_min (norm_nonneg _) (norm_nonneg _))).mpr hsq_lt
    rwa [Real.sqrt_mul zero_le_two, Real.sqrt_sq hε_pos.le] at hsqrt_lt

/-- **Hyperplane normal closeness**: if `X, Y` are hyperplanes in
`EuclideanSpace ℝ (Fin n)` (`n ≥ 2`) with unit normals `u ⊥ X` and `v ⊥ Y`, and
`subspaceDist X Y < ε`, then `min ‖u - v‖ ‖u + v‖ < 6 * ε`. -/
theorem hyperplaneNormalClose_of_subspaceDist_lt {n : ℕ} (hn : 2 ≤ n)
    {X Y : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n)}
    (hX : Xᗮ = Submodule.span ℝ {u}) (hY : Yᗮ = Submodule.span ℝ {v})
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {ε : ℝ} (hd : subspaceDist X Y < ε) :
    min ‖u - v‖ ‖u + v‖ < 6 * ε := by
  have hX_ne_bot : X ≠ ⊥ := fun hbot ↦ by
    have hXtop : Xᗮ = ⊤ := by rw [hbot, Submodule.bot_orthogonal_eq_top]
    have hfin := congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) ↦
      Module.finrank ℝ S) (hXtop.symm.trans hX)
    rw [finrank_top, finrank_euclideanSpace_fin] at hfin
    have hle := finrank_span_le_card (R := ℝ) ({u} : Set (EuclideanSpace ℝ (Fin n)))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at hle
    omega
  have hε_pos : 0 < ε := lt_of_le_of_lt (subspaceDist_nonneg hX_ne_bot) hd
  have hlt := hyperplaneNormalClose_of_subspaceDist_lt_sqrtTwo hn hX hY hu hv hd
  have hsqrt2 : Real.sqrt 2 < 6 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  exact hlt.trans (mul_lt_mul_of_pos_right hsqrt2 hε_pos)

end SubspaceDistance

/-! ### Basis Perturbation Lemmas (Lemmas L1 and L3) -/

section BasisPerturbation

/-- A finite family `x : ι → EuclideanSpace ℝ (Fin n)` has *basis bounds `(A, B)`* on a subspace
`X` if it is linearly independent, spans `X`, and every coefficient sequence `a : ι → ℝ` satisfies
`∀ i, A * |a i| ≤ ‖∑ j, a j • x j‖` and `∀ i, |a i| ≤ B * ‖∑ j, a j • x j‖`. -/
def HasBasisBounds {n : ℕ} {ι : Type*} [Fintype ι]
    (X : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x : ι → EuclideanSpace ℝ (Fin n)) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ LinearIndependent ℝ x ∧ Submodule.span ℝ (Set.range x) = X ∧
    ∀ a : ι → ℝ,
      (∀ i, A * |a i| ≤ ‖∑ j, a j • x j‖) ∧
        (∀ i, |a i| ≤ B * ‖∑ j, a j • x j‖)

/-- Definitional equation for `HasBasisBounds`. -/
theorem hasBasisBounds_def {n : ℕ} {ι : Type*} [Fintype ι]
    (X : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x : ι → EuclideanSpace ℝ (Fin n)) (A B : ℝ) :
    HasBasisBounds X x A B =
      (0 < A ∧ A ≤ B ∧ LinearIndependent ℝ x ∧ Submodule.span ℝ (Set.range x) = X ∧
        ∀ a : ι → ℝ,
          (∀ i, A * |a i| ≤ ‖∑ j, a j • x j‖) ∧
            (∀ i, |a i| ≤ B * ‖∑ j, a j • x j‖)) := rfl

@[simp, grind =]
theorem hasBasisBounds_iff {n : ℕ} {ι : Type*} [Fintype ι]
    {X : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {x : ι → EuclideanSpace ℝ (Fin n)} {A B : ℝ} :
    HasBasisBounds X x A B ↔
      0 < A ∧ A ≤ B ∧ LinearIndependent ℝ x ∧ Submodule.span ℝ (Set.range x) = X ∧
        ∀ a : ι → ℝ,
          (∀ i, A * |a i| ≤ ‖∑ j, a j • x j‖) ∧
            (∀ i, |a i| ≤ B * ‖∑ j, a j • x j‖) := Iff.rfl

private lemma orthonormal_norm_sq_sum_smul {n k : ℕ} {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hx : Orthonormal ℝ x) (a : Fin k → ℝ) :
    ‖∑ j : Fin k, a j • x j‖ ^ 2 = ∑ j : Fin k, a j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial]
  calc ∑ j : Fin k, a j * ∑ i : Fin k, a i * ⟪x i, x j⟫_ℝ
      = ∑ j : Fin k, a j * (a j * ⟪x j, x j⟫_ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [hx.2 hij, mul_zero])
            (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
    _ = ∑ j : Fin k, a j ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [real_inner_self_eq_norm_sq, hx.1 j, one_pow, mul_one, sq]

/-- Every orthonormal family `x : Fin k → EuclideanSpace ℝ (Fin n)` has basis bounds `(1, 1)` on
its span `Submodule.span ℝ (Set.range x)`. -/
theorem Orthonormal.hasBasisBounds {n k : ℕ} {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hx : Orthonormal ℝ x) :
    HasBasisBounds (Submodule.span ℝ (Set.range x)) x 1 1 := by
  refine ⟨zero_lt_one, le_rfl, hx.linearIndependent, rfl, fun a ↦ ?_⟩
  have hnorm_sq : ‖∑ j : Fin k, a j • x j‖ ^ 2 = ∑ j : Fin k, a j ^ 2 :=
    orthonormal_norm_sq_sum_smul hx a
  have hcoord (i : Fin k) : |a i| ≤ ‖∑ j : Fin k, a j • x j‖ := by
    have hsq : |a i| ^ 2 ≤ ‖∑ j : Fin k, a j • x j‖ ^ 2 := by
      rw [sq_abs, hnorm_sq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ i)
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
  exact ⟨fun i ↦ by simpa using hcoord i, fun i ↦ by simpa using hcoord i⟩

/-- **Subspace distance from basis perturbation**: if `x, y : Fin k → ℝ^n` are bases for
subspaces `X, Y`, `x` has basis bounds `(A, B)`, and `∑ i, ‖x i - y i‖ < ε`, then
`subspaceDist X Y < 2 * ε * B`. -/
theorem subspaceDist_lt_of_sum_norm_sub_lt {n k : ℕ}
    {X Y : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {x y : Fin k → EuclideanSpace ℝ (Fin n)} {A B ε : ℝ}
    (hx : HasBasisBounds X x A B)
    (hy_li : LinearIndependent ℝ y) (hy_span : Submodule.span ℝ (Set.range y) = Y)
    (hsum : ∑ i : Fin k, ‖x i - y i‖ < ε) :
    subspaceDist X Y < 2 * ε * B := by
  have hB_pos : 0 < B := hx.1.trans_le hx.2.1
  by_cases hk : k = 0
  · subst hk
    have hε_pos : 0 < ε := by simpa using hsum
    have hX_bot : X = ⊥ := by
      rw [← hx.2.2.2.1, Set.range_eq_empty, Submodule.span_empty]
    have hSnX_empty : subspaceSphere X = ∅ := by
      rw [hX_bot]
      ext w
      simp only [mem_subspaceSphere_iff, Submodule.mem_bot, Set.mem_empty_iff_false, iff_false,
        not_and]
      rintro rfl
      norm_num
    have hdist0 : subspaceDist X Y = 0 := by
      rw [subspaceDist, hSnX_empty, Set.image_empty, Real.sSup_empty]
    rw [hdist0]
    positivity
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    have hX_ne_bot : X ≠ ⊥ := fun hbot ↦ by
      let i0 : Fin k := ⟨0, hk_pos⟩
      have hmem : x i0 ∈ X := hx.2.2.2.1 ▸ Submodule.subset_span ⟨i0, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hx.2.2.1.ne_zero i0 hmem
    have hY_ne_bot : Y ≠ ⊥ := fun hbot ↦ by
      let i0 : Fin k := ⟨0, hk_pos⟩
      have hmem : y i0 ∈ Y := hy_span ▸ Submodule.subset_span ⟨i0, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hy_li.ne_zero i0 hmem
    have hSnX : (subspaceSphere X).Nonempty := subspaceSphere_nonempty_of_ne_bot hX_ne_bot
    have hSnY : (subspaceSphere Y).Nonempty := subspaceSphere_nonempty_of_ne_bot hY_ne_bot
    by_cases hBε : B * ε ≤ 1
    · let f : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun w ↦ sInf ((fun z ↦ ‖w - z‖) '' subspaceSphere Y)
      have hf_lip : LipschitzWith 1 f := by
        refine LipschitzWith.of_le_add_mul 1 fun w₁ w₂ ↦ ?_
        rw [NNReal.coe_one, one_mul]
        have hle_sub : f w₁ - dist w₁ w₂ ≤ f w₂ := by
          refine le_csInf (hSnY.image _) ?_
          rintro _ ⟨z, hz, rfl⟩
          have h1 : f w₁ ≤ ‖w₁ - z‖ :=
            csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨z, hz, rfl⟩
          have h2 : ‖w₁ - z‖ ≤ ‖w₂ - z‖ + dist w₁ w₂ := by
            rw [dist_eq_norm]
            calc ‖w₁ - z‖ = ‖(w₁ - w₂) + (w₂ - z)‖ := by abel_nf
              _ ≤ ‖w₁ - w₂‖ + ‖w₂ - z‖ := norm_add_le _ _
              _ = ‖w₂ - z‖ + ‖w₁ - w₂‖ := add_comm _ _
          linarith
        linarith
      obtain ⟨w₀, hw₀_sphere, hw₀_max⟩ :=
        (isCompact_subspaceSphere X).exists_isMaxOn hSnX hf_lip.continuous.continuousOn
      have hsup_le : subspaceDist X Y ≤ f w₀ := by
        refine csSup_le (hSnX.image f) ?_
        rintro _ ⟨w, hw, rfl⟩
        exact hw₀_max hw
      have hw₀_lt : f w₀ < 2 * ε * B := by
        have hw₀_span : w₀ ∈ Submodule.span ℝ (Set.range x) := hx.2.2.2.1.symm ▸ hw₀_sphere.1
        rw [Submodule.mem_span_range_iff_exists_fun] at hw₀_span
        obtain ⟨a, ha_eq⟩ := hw₀_span
        have ha_bound (i : Fin k) : |a i| ≤ B := by
          have h := (hx.2.2.2.2 a).2 i
          rwa [ha_eq, hw₀_sphere.2, mul_one] at h
        let z₀ : EuclideanSpace ℝ (Fin n) := ∑ i : Fin k, a i • y i
        have hz₀_mem : z₀ ∈ Y := by
          rw [← hy_span]
          exact Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have hdiff_lt : ‖w₀ - z₀‖ < B * ε := by
          have heq : w₀ - z₀ = ∑ i : Fin k, a i • (x i - y i) := by
            rw [← ha_eq]
            simp only [z₀, ← Finset.sum_sub_distrib, smul_sub]
          calc ‖w₀ - z₀‖
              = ‖∑ i : Fin k, a i • (x i - y i)‖ := by rw [heq]
            _ ≤ ∑ i : Fin k, ‖a i • (x i - y i)‖ := norm_sum_le _ _
            _ = ∑ i : Fin k, |a i| * ‖x i - y i‖ := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ∑ i : Fin k, B * ‖x i - y i‖ := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                exact mul_le_mul_of_nonneg_right (ha_bound i) (norm_nonneg _)
            _ = B * ∑ i : Fin k, ‖x i - y i‖ := (Finset.mul_sum _ _ _).symm
            _ < B * ε := mul_lt_mul_of_pos_left hsum hB_pos
        have hz₀_norm_pos : 0 < ‖z₀‖ := by
          have htri : ‖w₀‖ ≤ ‖z₀‖ + ‖w₀ - z₀‖ := by
            simpa [sub_add_cancel] using norm_add_le z₀ (w₀ - z₀)
          rw [hw₀_sphere.2] at htri
          linarith
        have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp hz₀_norm_pos
        let z₁ : EuclideanSpace ℝ (Fin n) := ‖z₀‖⁻¹ • z₀
        have hz₁_sphere : z₁ ∈ subspaceSphere Y :=
          ⟨Y.smul_mem _ hz₀_mem, norm_smul_inv_norm hz₀_ne⟩
        have hnorm_diff : ‖z₀ - z₁‖ = |1 - ‖z₀‖| := by
          have h1 : z₀ - z₁ = (1 - ‖z₀‖⁻¹) • z₀ := by
            rw [sub_smul, one_smul]
          rw [h1, norm_smul, Real.norm_eq_abs]
          calc |1 - ‖z₀‖⁻¹| * ‖z₀‖ = |(1 - ‖z₀‖⁻¹) * ‖z₀‖| := by
                rw [abs_mul, abs_of_nonneg hz₀_norm_pos.le]
            _ = |‖z₀‖ - 1| := by
                rw [sub_mul, one_mul, inv_mul_cancel₀ hz₀_norm_pos.ne']
            _ = |1 - ‖z₀‖| := abs_sub_comm ‖z₀‖ 1
        have hnorm_diff_le : |1 - ‖z₀‖| ≤ ‖w₀ - z₀‖ := by
          have h := abs_norm_sub_norm_le w₀ z₀
          rwa [hw₀_sphere.2] at h
        have hf_le : f w₀ ≤ ‖w₀ - z₁‖ :=
          csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨z₁, hz₁_sphere, rfl⟩
        calc f w₀ ≤ ‖w₀ - z₁‖ := hf_le
          _ ≤ ‖w₀ - z₀‖ + ‖z₀ - z₁‖ := norm_sub_le_norm_sub_add_norm_sub w₀ z₀ z₁
          _ = ‖w₀ - z₀‖ + |1 - ‖z₀‖| := by rw [hnorm_diff]
          _ ≤ ‖w₀ - z₀‖ + ‖w₀ - z₀‖ := add_le_add_right hnorm_diff_le _
          _ < B * ε + B * ε := add_lt_add hdiff_lt hdiff_lt
          _ = 2 * ε * B := by ring
      exact hsup_le.trans_lt hw₀_lt
    · have hBε_gt : 1 < B * ε := lt_of_not_ge hBε
      have hdist_le : subspaceDist X Y ≤ 2 := by
        refine csSup_le (hSnX.image _) ?_
        rintro _ ⟨w, hw, rfl⟩
        exact sInf_dist_le_two hSnY hw.2
      linarith

/-- A finite basis `x : Fin k → EuclideanSpace ℝ (Fin n)` has *unconditional basis constant `B`*
if `1 ≤ B` and for every `a : Fin k → ℝ` and every sign choice `σ : Fin k → ℝ` with
`∀ i, |σ i| ≤ 1`, `‖∑ i, (σ i * a i) • x i‖ ≤ B * ‖∑ i, a i • x i‖`, together with
`∀ i, |a i| ≤ B * ‖∑ j, a j • x j‖`. -/
def HasUnconditionalBasisConst {n k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin n)) (B : ℝ) : Prop :=
  1 ≤ B ∧ LinearIndependent ℝ x ∧ Submodule.span ℝ (Set.range x) = ⊤ ∧
    ∀ a : Fin k → ℝ,
      (∀ i, |a i| ≤ B * ‖∑ j, a j • x j‖) ∧
        ∀ σ : Fin k → ℝ, (∀ i, |σ i| ≤ 1) →
          ‖∑ i, (σ i * a i) • x i‖ ≤ B * ‖∑ i, a i • x i‖

/-- Definitional equation for `HasUnconditionalBasisConst`. -/
theorem hasUnconditionalBasisConst_def {n k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin n)) (B : ℝ) :
    HasUnconditionalBasisConst x B =
      (1 ≤ B ∧ LinearIndependent ℝ x ∧ Submodule.span ℝ (Set.range x) = ⊤ ∧
        ∀ a : Fin k → ℝ,
          (∀ i, |a i| ≤ B * ‖∑ j, a j • x j‖) ∧
            ∀ σ : Fin k → ℝ, (∀ i, |σ i| ≤ 1) →
              ‖∑ i, (σ i * a i) • x i‖ ≤ B * ‖∑ i, a i • x i‖) := rfl

@[simp, grind =]
theorem hasUnconditionalBasisConst_iff {n k : ℕ} {x : Fin k → EuclideanSpace ℝ (Fin n)} {B : ℝ} :
    HasUnconditionalBasisConst x B ↔
      1 ≤ B ∧ LinearIndependent ℝ x ∧ Submodule.span ℝ (Set.range x) = ⊤ ∧
        ∀ a : Fin k → ℝ,
          (∀ i, |a i| ≤ B * ‖∑ j, a j • x j‖) ∧
            ∀ σ : Fin k → ℝ, (∀ i, |σ i| ≤ 1) →
              ‖∑ i, (σ i * a i) • x i‖ ≤ B * ‖∑ i, a i • x i‖ := Iff.rfl

/-- An orthonormal basis `x : Fin n → EuclideanSpace ℝ (Fin n)` has unconditional basis constant
`1`. -/
theorem Orthonormal.hasUnconditionalBasisConst {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin n)}
    (hx : Orthonormal ℝ x) : HasUnconditionalBasisConst x 1 := by
  refine ⟨le_rfl, hx.linearIndependent, ?_, fun a ↦ ⟨?_, fun σ hσ ↦ ?_⟩⟩
  · have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range x)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [finrank_span_eq_card hx.linearIndependent, Fintype.card_fin, finrank_euclideanSpace_fin]
    exact Submodule.eq_top_of_finrank_eq hfin
  · intro i
    have hnorm_sq : ‖∑ j : Fin n, a j • x j‖ ^ 2 = ∑ j : Fin n, a j ^ 2 :=
      orthonormal_norm_sq_sum_smul hx a
    have hsq : |a i| ^ 2 ≤ ‖∑ j : Fin n, a j • x j‖ ^ 2 := by
      rw [sq_abs, hnorm_sq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ i)
    simpa using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
  · rw [one_mul]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      orthonormal_norm_sq_sum_smul hx (fun i ↦ σ i * a i),
      orthonormal_norm_sq_sum_smul hx a]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_pow]
    have hσ2 : σ i ^ 2 ≤ 1 := by
      rw [← sq_abs (σ i)]
      nlinarith [hσ i, abs_nonneg (σ i)]
    exact mul_le_of_le_one_left (sq_nonneg _) hσ2

/-- **Perturbation of an unconditional basis in `ℝ^n`**: if `x` is a basis
for `ℝ^n` with unconditional basis constant `B` and `∑ i, ‖x i - y i‖ < ε` with `ε * B < 1`,
then `y` is a basis for `ℝ^n`, `(1 - ε * B) * ‖∑ a_i x_i‖ ≤ ‖∑ a_i y_i‖` and
`‖∑ a_i y_i‖ ≤ (1 + ε * B) * ‖∑ a_i x_i‖`, and `y` has unconditional basis constant
`B * (1 + ε * B) / (1 - ε * B)`. -/
theorem exists_basis_equiv_of_sum_norm_sub_lt {n : ℕ}
    {x y : Fin n → EuclideanSpace ℝ (Fin n)} {B ε : ℝ}
    (hx : HasUnconditionalBasisConst x B)
    (hsum : ∑ i : Fin n, ‖x i - y i‖ < ε) (hεB : ε * B < 1) :
    LinearIndependent ℝ y ∧ Submodule.span ℝ (Set.range y) = ⊤ ∧
      (∀ a : Fin n → ℝ,
        (1 - ε * B) * ‖∑ i, a i • x i‖ ≤ ‖∑ i, a i • y i‖ ∧
        ‖∑ i, a i • y i‖ ≤ (1 + ε * B) * ‖∑ i, a i • x i‖) ∧
      HasUnconditionalBasisConst y (B * (1 + ε * B) / (1 - ε * B)) := by
  have hB_pos : 0 < B := zero_lt_one.trans_le hx.1
  have hε_nonneg : 0 ≤ ε :=
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans hsum.le
  have h1m_pos : 0 < 1 - ε * B := sub_pos.mpr hεB
  have h1p_ge : 1 ≤ 1 + ε * B := le_add_of_nonneg_right (mul_nonneg hε_nonneg hB_pos.le)
  have hbounds (a : Fin n → ℝ) :
      (1 - ε * B) * ‖∑ i, a i • x i‖ ≤ ‖∑ i, a i • y i‖ ∧
      ‖∑ i, a i • y i‖ ≤ (1 + ε * B) * ‖∑ i, a i • x i‖ := by
    let Sx : EuclideanSpace ℝ (Fin n) := ∑ i : Fin n, a i • x i
    let Sy : EuclideanSpace ℝ (Fin n) := ∑ i : Fin n, a i • y i
    have hdiff : ‖Sy - Sx‖ ≤ ε * B * ‖Sx‖ := by
      have heq : Sy - Sx = ∑ i : Fin n, a i • (y i - x i) := by
        simp only [Sy, Sx, ← Finset.sum_sub_distrib, smul_sub]
      calc ‖Sy - Sx‖
          = ‖∑ i : Fin n, a i • (y i - x i)‖ := by rw [heq]
        _ ≤ ∑ i : Fin n, ‖a i • (y i - x i)‖ := norm_sum_le _ _
        _ = ∑ i : Fin n, |a i| * ‖x i - y i‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
        _ ≤ ∑ i : Fin n, (B * ‖Sx‖) * ‖x i - y i‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_right ((hx.2.2.2 a).1 i) (norm_nonneg _)
        _ = (B * ‖Sx‖) * ∑ i : Fin n, ‖x i - y i‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ (B * ‖Sx‖) * ε :=
            mul_le_mul_of_nonneg_left hsum.le (mul_nonneg hB_pos.le (norm_nonneg _))
        _ = ε * B * ‖Sx‖ := by ring
    refine ⟨?_, ?_⟩
    · have htri : ‖Sx‖ ≤ ‖Sy‖ + ‖Sy - Sx‖ := by
        simpa [sub_add_cancel] using norm_add_le Sy (Sx - Sy) |>.trans_eq (by rw [norm_sub_rev])
      linarith
    · have htri : ‖Sy‖ ≤ ‖Sx‖ + ‖Sy - Sx‖ := by
        have h := norm_add_le Sx (Sy - Sx)
        simpa [add_sub_cancel] using h
      linarith
  have hy_li : LinearIndependent ℝ y := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hlow := (hbounds a).1
    rw [ha, norm_zero] at hlow
    have hnorm0 : ∑ i, a i • x i = 0 := by
      by_contra hne
      have hpos : 0 < ‖∑ i, a i • x i‖ := norm_pos_iff.mpr hne
      linarith [mul_pos h1m_pos hpos]
    exact Fintype.linearIndependent_iff.mp hx.2.1 a hnorm0
  have hy_span : Submodule.span ℝ (Set.range y) = ⊤ := by
    have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range y)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [finrank_span_eq_card hy_li, Fintype.card_fin, finrank_euclideanSpace_fin]
    exact Submodule.eq_top_of_finrank_eq hfin
  have hB'_ge1 : 1 ≤ B * (1 + ε * B) / (1 - ε * B) := by
    rw [le_div_iff₀ h1m_pos, one_mul]
    have hle1 : 1 ≤ B * (1 + ε * B) := by nlinarith [hx.1, h1p_ge]
    linarith [mul_nonneg hε_nonneg hB_pos.le]
  refine ⟨hy_li, hy_span, hbounds, hB'_ge1, hy_li, hy_span, fun a ↦ ⟨?_, fun σ hσ ↦ ?_⟩⟩
  · intro i
    have h1 := (hx.2.2.2 a).1 i
    have hlow := (hbounds a).1
    have hdiv : ‖∑ j, a j • x j‖ ≤ ‖∑ j, a j • y j‖ / (1 - ε * B) :=
      (le_div_iff₀' h1m_pos).mpr hlow
    calc |a i| ≤ B * ‖∑ j, a j • x j‖ := h1
      _ ≤ B * (‖∑ j, a j • y j‖ / (1 - ε * B)) := mul_le_mul_of_nonneg_left hdiv hB_pos.le
      _ ≤ B * (1 + ε * B) / (1 - ε * B) * ‖∑ j, a j • y j‖ := by
          have hle : B * (‖∑ j, a j • y j‖ / (1 - ε * B)) ≤
              B * (1 + ε * B) * (‖∑ j, a j • y j‖ / (1 - ε * B)) := by
            refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (norm_nonneg _) h1m_pos.le)
            calc B = B * 1 := (mul_one B).symm
              _ ≤ B * (1 + ε * B) := mul_le_mul_of_nonneg_left h1p_ge hB_pos.le
          calc B * (‖∑ j, a j • y j‖ / (1 - ε * B))
              ≤ B * (1 + ε * B) * (‖∑ j, a j • y j‖ / (1 - ε * B)) := hle
            _ = B * (1 + ε * B) / (1 - ε * B) * ‖∑ j, a j • y j‖ := by ring
  · have hup := (hbounds (fun i ↦ σ i * a i)).2
    have hunc := (hx.2.2.2 a).2 σ hσ
    have hlow := (hbounds a).1
    have hdiv : ‖∑ i, a i • x i‖ ≤ ‖∑ i, a i • y i‖ / (1 - ε * B) :=
      (le_div_iff₀' h1m_pos).mpr hlow
    calc ‖∑ i, (σ i * a i) • y i‖
        ≤ (1 + ε * B) * ‖∑ i, (σ i * a i) • x i‖ := hup
      _ ≤ (1 + ε * B) * (B * ‖∑ i, a i • x i‖) :=
          mul_le_mul_of_nonneg_left hunc (by positivity)
      _ ≤ (1 + ε * B) * (B * (‖∑ i, a i • y i‖ / (1 - ε * B))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdiv hB_pos.le) (by positivity)
      _ = B * (1 + ε * B) / (1 - ε * B) * ‖∑ i, a i • y i‖ := by ring

end BasisPerturbation

/-! ### Full-Spark Orthonormal Tail and Non-Density Theorem (Section 5) -/

section NonDensityTheorem
private lemma linearIndependent_hasBasisBounds {n k : ℕ}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} (hx : LinearIndependent ℝ x) :
    ∃ A B : ℝ, HasBasisBounds (Submodule.span ℝ (Set.range x)) x A B := by
  classical
  let T : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Fintype.linearCombination ℝ x
  have hT_inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    exact funext (Fintype.linearIndependent_iff.mp hx a ha)
  by_cases hk : k = 0
  · subst hk
    refine ⟨1, 1, zero_lt_one, le_rfl, hx, rfl, fun a ↦ ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  · have hpos : 0 < k := Nat.pos_of_ne_zero hk
    let S : Set (Fin k → ℝ) := Metric.sphere (0 : Fin k → ℝ) 1
    have hS_comp : IsCompact S := isCompact_sphere (0 : Fin k → ℝ) 1
    have hS_ne : S.Nonempty := by
      let a₀ : Fin k → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
      refine ⟨a₀, ?_⟩
      change dist a₀ 0 = 1
      rw [dist_zero_right, Pi.norm_def]
      have hsup : Finset.univ.sup (fun i : Fin k ↦ ‖a₀ i‖₊) = 1 := by
        refine le_antisymm ?_ ?_
        · refine Finset.sup_le fun i _ ↦ ?_
          by_cases hi : i.1 = 0 <;> simp [a₀, hi]
        · have hmem : (⟨0, hpos⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
          have hle := Finset.le_sup (f := fun i : Fin k ↦ ‖a₀ i‖₊) hmem
          simpa [a₀] using hle
      simp [hsup]
    let f : (Fin k → ℝ) → ℝ := fun a ↦ ‖T a‖
    have hf_cont : Continuous f :=
      (LinearMap.continuous_of_finiteDimensional T).norm
    obtain ⟨a_min, ha_min_mem, ha_min⟩ := hS_comp.exists_isMinOn hS_ne hf_cont.continuousOn
    have ha_min_ne : a_min ≠ 0 := fun h0 ↦ by
      have h1 : ‖a_min‖ = 1 := by simpa [S, mem_sphere_zero_iff_norm] using ha_min_mem
      rw [h0, norm_zero] at h1
      norm_num at h1
    have hA_pos : 0 < f a_min :=
      norm_pos_iff.mpr fun h0 ↦ ha_min_ne (hT_inj (by simpa [T] using h0))
    let A : ℝ := min 1 (f a_min)
    let B : ℝ := max 1 (1 / A)
    have hA_pos' : 0 < A := lt_min zero_lt_one hA_pos
    have hAB : A ≤ B := (min_le_left 1 (f a_min)).trans (le_max_left 1 (1 / A))
    refine ⟨A, B, hA_pos', hAB, hx, rfl, fun a ↦ ?_⟩
    have hlow (i : Fin k) : A * |a i| ≤ ‖∑ j, a j • x j‖ := by
      by_cases ha0 : a = 0
      · simp [ha0]
      · have han : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
        let a' : Fin k → ℝ := ‖a‖⁻¹ • a
        have ha'_mem : a' ∈ S := by
          change dist a' 0 = 1
          rw [dist_zero_right]
          exact norm_smul_inv_norm ha0
        have hmin := ha_min ha'_mem
        have hT_smul : f a' = ‖a‖⁻¹ * ‖T a‖ := by
          simp only [f, a', map_smul, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (norm_nonneg a))]
        have hle_norm : A * ‖a‖ ≤ ‖T a‖ := by
          have h1 : A ≤ ‖a‖⁻¹ * ‖T a‖ := (min_le_right 1 (f a_min)).trans (hmin.trans_eq hT_smul)
          have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg a)
          rw [mul_assoc, mul_left_comm (‖a‖⁻¹) (‖T a‖) (‖a‖), inv_mul_cancel₀ han,
            mul_one] at h2
          exact h2
        have hcoord : |a i| ≤ ‖a‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm a i
        calc A * |a i| ≤ A * ‖a‖ := mul_le_mul_of_nonneg_left hcoord hA_pos'.le
          _ ≤ ‖T a‖ := hle_norm
          _ = ‖∑ j, a j • x j‖ := by simp [T, Fintype.linearCombination_apply]
    refine ⟨hlow, fun i ↦ ?_⟩
    have h1 : A * |a i| ≤ ‖∑ j, a j • x j‖ := hlow i
    calc |a i| = A⁻¹ * (A * |a i|) := by rw [← mul_assoc, inv_mul_cancel₀ hA_pos'.ne', one_mul]
      _ ≤ A⁻¹ * ‖∑ j, a j • x j‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hA_pos'.le)
      _ = (1 / A) * ‖∑ j, a j • x j‖ := by rw [one_div]
      _ ≤ B * ‖∑ j, a j • x j‖ :=
          mul_le_mul_of_nonneg_right (le_max_right 1 (1 / A)) (norm_nonneg _)

private lemma hyperplane_orth_of_fin_eq {n : ℕ} (hn : 1 ≤ n)
    {v : Fin (n - 1) → EuclideanSpace ℝ (Fin n)} (hv : LinearIndependent ℝ v) :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧
      (Submodule.span ℝ (Set.range v))ᗮ = Submodule.span ℝ {u} := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range v)
  have hfinS : Module.finrank ℝ S = n - 1 := by
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  have hfin_add := Submodule.finrank_add_finrank_orthogonal S
  rw [finrank_euclideanSpace_fin, hfinS] at hfin_add
  have hle : Module.finrank ℝ Sᗮ ≤ 1 := by omega
  have hpos : 0 < Module.finrank ℝ Sᗮ := by omega
  have h1 : Module.finrank ℝ Sᗮ = 1 := le_antisymm hle hpos
  obtain ⟨u₀, hu₀⟩ := finrank_eq_one_iff'.mp h1
  let u : EuclideanSpace ℝ (Fin n) := ‖u₀.1‖⁻¹ • u₀.1
  have hu_ne : u₀.1 ≠ 0 := fun h ↦ hu₀.1 (Subtype.ext h)
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hu_ne
  have hu_mem : u ∈ Sᗮ := Sᗮ.smul_mem _ u₀.2
  refine ⟨u, hu_norm, ?_⟩
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
  intro z hz
  obtain ⟨c, hc⟩ := hu₀.2 ⟨z, hz⟩
  rw [Submodule.mem_span_singleton]
  refine ⟨c * ‖u₀.1‖, ?_⟩
  have hzc : c • u₀.1 = z := congrArg Subtype.val hc
  calc (c * ‖u₀.1‖) • u = (c * ‖u₀.1‖) • (‖u₀.1‖⁻¹ • u₀.1) := rfl
    _ = c • ((‖u₀.1‖ * ‖u₀.1‖⁻¹) • u₀.1) := by rw [smul_smul, smul_smul]; ring_nf
    _ = c • u₀.1 := by rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu_ne), one_smul]
    _ = z := hzc

private lemma unit_normals_nonzero_add_sub_coord {n : ℕ} (hn : 2 ≤ n)
    {x : Fin (2 * n - 2) → EuclideanSpace ℝ (Fin n)}
    (hx_mid : x ⟨n - 1, by omega⟩ = EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ))
    {y : EuclideanSpace ℝ (Fin n)}
    (hy_orth : ∀ j : Fin (n - 1), ⟪y, x ⟨n - 1 + j.1, by omega⟩⟫_ℝ = 0) :
    let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨n - 1, by omega⟩ 1
    (u + y) ⟨n - 1, by omega⟩ ≠ 0 ∧ (u - y) ⟨n - 1, by omega⟩ ≠ 0 := by
  intro u
  have hu_coord : u ⟨n - 1, by omega⟩ = 1 := by simp [u]
  have hy_coord_zero : y ⟨n - 1, by omega⟩ = 0 := by
    have h0 := hy_orth ⟨0, by omega⟩
    have hx0 : x ⟨n - 1 + 0, by omega⟩ = u := by
      simpa [u] using hx_mid
    rw [hx0] at h0
    simpa [u, EuclideanSpace.inner_single_right] using h0
  constructor
  · intro h0
    have heq : u ⟨n - 1, by omega⟩ + y ⟨n - 1, by omega⟩ = 0 := h0
    linarith
  · intro h0
    have heq : u ⟨n - 1, by omega⟩ - y ⟨n - 1, by omega⟩ = 0 := h0
    linarith

private lemma fin_cast_append_left_eq {n : ℕ} (hn : 2 ≤ n)
    (e : Fin n → EuclideanSpace ℝ (Fin n)) (w : Fin (n - 2) → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (hk1 : k < 2 * n - 2) (hk2 : k < n) :
    Fin.append e w (Fin.cast (by omega : 2 * n - 2 = n + (n - 2)) ⟨k, hk1⟩) = e ⟨k, hk2⟩ := by
  have hcast : Fin.cast (by omega : 2 * n - 2 = n + (n - 2)) ⟨k, hk1⟩ =
      Fin.castAdd (n - 2) ⟨k, hk2⟩ := Fin.ext rfl
  exact (congrArg (Fin.append e w) hcast).trans (Fin.append_left e w ⟨k, hk2⟩)

/-- **Sharp non-density at `m = 2n - 2`**: for every `n ≥ 2`, the family of
`(2n - 2)`-element weak phase retrievable frames in `EuclideanSpace ℝ (Fin n)` is not dense in
the set of all `(2n - 2)`-element frames in `EuclideanSpace ℝ (Fin n)`: there exists an explicit
`(2n - 2)`-element frame `x` and `ε > 0` such that no family `y` with
`∑ i, ‖x i - y i‖ < ε` does weak phase retrieval. -/
theorem exists_frame_openBall_not_doesWeakPhaseRetrieval {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : Fin (2 * n - 2) → EuclideanSpace ℝ (Fin n),
      FiniteFrame.IsFrame ℝ x ∧
      ∃ ε : ℝ, 0 < ε ∧
        ∀ y : Fin (2 * n - 2) → EuclideanSpace ℝ (Fin n),
          ∑ i : Fin (2 * n - 2), ‖x i - y i‖ < ε → ¬ DoesWeakPhaseRetrieval y := by
  obtain ⟨w, _, hfs⟩ := exists_orthonormal_tail_isFullSparkFamily hn
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let x : Fin (2 * n - 2) → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ Fin.append e w (Fin.cast (by omega) i)
  have hx_frame : FiniteFrame.IsFrame ℝ x :=
    hfs.isFrame_of_le (by rw [Fintype.card_fin]; omega)
  have hx_left (i : Fin (n - 1)) :
      x ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩ =
        e ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ :=
    fin_cast_append_left_eq hn e w i.1 _ _
  have hx_mid :
      x ⟨n - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) (by omega)⟩ =
        e ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ :=
    fin_cast_append_left_eq hn e w (n - 1) _ _
  let x1 : Fin (n - 1) → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩
  let x2 : Fin (n - 1) → EuclideanSpace ℝ (Fin n) := fun j ↦ x ⟨n - 1 + j.1, by omega⟩
  have hx1_li : LinearIndependent ℝ x1 := by
    have horth1 : Orthonormal ℝ x1 := by
      rw [orthonormal_iff_ite]
      intro i j
      change ⟪x ⟨i.1, by omega⟩, x ⟨j.1, by omega⟩⟫_ℝ = if i = j then 1 else 0
      rw [hx_left i, hx_left j, EuclideanSpace.inner_single_left, PiLp.single_apply,
        map_one, one_mul]
      by_cases h : i = j
      · subst h; simp
      · have hne : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨j.1, by omega⟩ := fun heq ↦
          h (Fin.ext (Fin.mk.inj heq))
        rw [ite_eq_right h, ite_eq_right hne]
    exact horth1.linearIndependent
  have hx2_li : LinearIndependent ℝ x2 := by
    let I2 : Finset (Fin (2 * n - 2)) :=
      Finset.univ.filter fun idx ↦ n - 2 ≤ idx.1
    have hI2_card : I2.card = n := by
      let emb : Fin n ↪ Fin (2 * n - 2) :=
        ⟨fun j ↦ ⟨n - 2 + j.1, by omega⟩, fun a b hab ↦ Fin.ext (by
          have h := congrArg Fin.val hab
          change n - 2 + a.1 = n - 2 + b.1 at h
          omega)⟩
      have hmap : I2 = Finset.univ.map emb := by
        ext idx
        simp only [I2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        constructor
        · intro hidx
          refine ⟨⟨idx.1 - (n - 2), by omega⟩, Fin.ext ?_⟩
          change n - 2 + (idx.1 - (n - 2)) = idx.1
          omega
        · rintro ⟨j, rfl⟩
          exact Nat.le_add_right (n - 2) j.1
      rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hli_I2 := hfs I2 hI2_card
    let emb2 : Fin (n - 1) → I2 := fun j ↦
      ⟨⟨n - 1 + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change n - 2 ≤ n - 1 + j.1; omega⟩⟩
    have hemb2_inj : Function.Injective emb2 := fun a b hab ↦ Fin.ext (by
      have h := congrArg (fun z : I2 ↦ z.1.1) hab
      change n - 1 + a.1 = n - 1 + b.1 at h
      omega)
    exact hli_I2.comp emb2 hemb2_inj
  let u₀ : EuclideanSpace ℝ (Fin n) := e ⟨n - 1, by omega⟩
  have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀, e]
  have hu₀_orth : (Submodule.span ℝ (Set.range x1))ᗮ = Submodule.span ℝ {u₀} := by
    have hu₀_mem : u₀ ∈ (Submodule.span ℝ (Set.range x1))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      rw [Submodule.mem_span_range_iff_exists_fun] at hz
      obtain ⟨c, rfl⟩ := hz
      rw [sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [inner_smul_left, starRingEnd_apply, star_trivial]
      have hne : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      have hxi : x1 i = e ⟨i.1, by omega⟩ := hx_left i
      rw [hxi]
      simp [u₀, e, EuclideanSpace.inner_single_left, hne]
    have hfin1 : Module.finrank ℝ (Submodule.span ℝ (Set.range x1)) = n - 1 := by
      rw [finrank_span_eq_card hx1_li, Fintype.card_fin]
    have hfin_add := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range x1))
    rw [finrank_euclideanSpace_fin, hfin1] at hfin_add
    have hfin_orth : Module.finrank ℝ (Submodule.span ℝ (Set.range x1))ᗮ = 1 := by omega
    have hfin_u0 :
        Module.finrank ℝ (Submodule.span ℝ ({u₀} : Set (EuclideanSpace ℝ (Fin n)))) = 1 := by
      rw [finrank_span_singleton]
      intro h0; rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
    exact (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr hu₀_mem)) (by rw [hfin_u0, hfin_orth])).symm
  obtain ⟨v₀, hv₀_norm, hv₀_orth⟩ := hyperplane_orth_of_fin_eq (by omega) hx2_li
  have hv₀_orth_x2 : ∀ j : Fin (n - 1), ⟪v₀, x2 j⟫_ℝ = 0 := fun j ↦ by
    have hv₀_mem : v₀ ∈ (Submodule.span ℝ (Set.range x2))ᗮ := by
      rw [hv₀_orth]; exact Submodule.subset_span (Set.mem_singleton v₀)
    rw [real_inner_comm]
    exact hv₀_mem (x2 j) (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨hadd_nz, hsub_nz⟩ := unit_normals_nonzero_add_sub_coord hn hx_mid hv₀_orth_x2
  let j0 : Fin n := ⟨n - 1, by omega⟩
  let δ : ℝ := min |(u₀ + v₀) j0| |(u₀ - v₀) j0|
  have hδ_pos : 0 < δ := lt_min (abs_pos.mpr hadd_nz) (abs_pos.mpr hsub_nz)
  obtain ⟨A₁, B₁, hB₁⟩ := linearIndependent_hasBasisBounds hx1_li
  obtain ⟨A₂, B₂, hB₂⟩ := linearIndependent_hasBasisBounds hx2_li
  let Bmax : ℝ := max B₁ B₂
  have hBmax_pos : 0 < Bmax :=
    lt_of_lt_of_le (hB₁.1.trans_le hB₁.2.1) (le_max_left B₁ B₂)
  let ε : ℝ := min (1 / (2 * Bmax)) (δ / (24 * Bmax))
  have hε_pos : 0 < ε :=
    lt_min (div_pos one_pos (mul_pos two_pos hBmax_pos))
      (div_pos hδ_pos (mul_pos (by norm_num) hBmax_pos))
  refine ⟨x, hx_frame, ε, hε_pos, fun y hy_dist ↦ ?_⟩
  let y1 : Fin (n - 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ y ⟨i.1, by omega⟩
  let y2 : Fin (n - 1) → EuclideanSpace ℝ (Fin n) := fun j ↦ y ⟨n - 1 + j.1, by omega⟩
  have hsum_split :
      ∑ i : Fin (n - 1), ‖x1 i - y1 i‖ + ∑ j : Fin (n - 1), ‖x2 j - y2 j‖ =
        ∑ k : Fin (2 * n - 2), ‖x k - y k‖ := by
    let f1 : Fin (n - 1) ↪ Fin (2 * n - 2) :=
      ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    let f2 : Fin (n - 1) ↪ Fin (2 * n - 2) :=
      ⟨fun j ↦ ⟨n - 1 + j.1, by omega⟩, fun a b h ↦ Fin.ext (by
        have h' := congrArg Fin.val h
        change n - 1 + a.1 = n - 1 + b.1 at h'
        omega)⟩
    have hunion : (Finset.univ.map f1) ∪ (Finset.univ.map f2) = Finset.univ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, f1, f2]
      constructor
      · intro _; trivial
      · intro _
        by_cases hk : k.1 < n - 1
        · left; exact ⟨⟨k.1, hk⟩, Fin.ext rfl⟩
        · right; exact ⟨⟨k.1 - (n - 1), by omega⟩, Fin.ext (by
            change n - 1 + (k.1 - (n - 1)) = k.1; omega)⟩
    have hdisj : Disjoint (Finset.univ.map f1) (Finset.univ.map f2) := by
      rw [Finset.disjoint_left]
      rintro k h1 h2
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h1
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h2
      have hv1 := congrArg Fin.val hi
      have hv2 := congrArg Fin.val hj
      change i.1 = k.1 at hv1
      change n - 1 + j.1 = k.1 at hv2
      omega
    have hs1 : ∑ i : Fin (n - 1), ‖x1 i - y1 i‖ =
        ∑ k ∈ Finset.univ.map f1, ‖x k - y k‖ := by
      rw [Finset.sum_map]
      rfl
    have hs2 : ∑ j : Fin (n - 1), ‖x2 j - y2 j‖ =
        ∑ k ∈ Finset.univ.map f2, ‖x k - y k‖ := by
      rw [Finset.sum_map]
      rfl
    rw [hs1, hs2, ← Finset.sum_union hdisj, hunion]
  have hsum1 : ∑ i : Fin (n - 1), ‖x1 i - y1 i‖ < ε := by
    have h2nn : 0 ≤ ∑ j : Fin (n - 1), ‖x2 j - y2 j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hsum2 : ∑ j : Fin (n - 1), ‖x2 j - y2 j‖ < ε := by
    have h1nn : 0 ≤ ∑ i : Fin (n - 1), ‖x1 i - y1 i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hB₁_pos : 0 < B₁ := hB₁.1.trans_le hB₁.2.1
  have hB₂_pos : 0 < B₂ := hB₂.1.trans_le hB₂.2.1
  have hB₁ε : B₁ * ε < 1 := by
    have h1 : ε ≤ 1 / (2 * Bmax) := min_le_left _ _
    have h2 : B₁ ≤ Bmax := le_max_left _ _
    calc B₁ * ε ≤ Bmax * (1 / (2 * Bmax)) := mul_le_mul h2 h1 hε_pos.le hBmax_pos.le
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hB₂ε : B₂ * ε < 1 := by
    have h1 : ε ≤ 1 / (2 * Bmax) := min_le_left _ _
    have h2 : B₂ ≤ Bmax := le_max_right _ _
    calc B₂ * ε ≤ Bmax * (1 / (2 * Bmax)) := mul_le_mul h2 h1 hε_pos.le hBmax_pos.le
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hy_li_of_bound {z x' : Fin (n - 1) → EuclideanSpace ℝ (Fin n)} {A B : ℝ}
      (hz : HasBasisBounds (Submodule.span ℝ (Set.range z)) z A B)
      (hsum : ∑ i : Fin (n - 1), ‖z i - x' i‖ < ε) (hBε : B * ε < 1) :
      LinearIndependent ℝ x' := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    by_contra hai
    let a_max : ℝ := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (fun j ↦ |a j|)
    have ha_max_pos : 0 < a_max :=
      lt_of_lt_of_le (abs_pos.mpr hai) (Finset.le_sup' (fun j ↦ |a j|) (Finset.mem_univ i))
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup'
      ⟨i, Finset.mem_univ i⟩ (fun j ↦ |a j|)
    have hj₀_pos : 0 < |a j₀| := hj₀ ▸ ha_max_pos
    have hlow : |a j₀| ≤ B * ‖∑ j, a j • z j‖ := by
      have h := (hz.2.2.2.2 a).2 j₀
      exact h
    have hdiff_eq : ∑ j : Fin (n - 1), a j • z j = ∑ j : Fin (n - 1), a j • (z j - x' j) := by
      simp [Finset.sum_sub_distrib, smul_sub, ha]
    have hnorm_le : ‖∑ j : Fin (n - 1), a j • z j‖ ≤ |a j₀| * ∑ j : Fin (n - 1), ‖z j - x' j‖ := by
      rw [hdiff_eq]
      calc ‖∑ j, a j • (z j - x' j)‖
          ≤ ∑ j, ‖a j • (z j - x' j)‖ := norm_sum_le _ _
        _ = ∑ j, |a j| * ‖z j - x' j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ j, |a j₀| * ‖z j - x' j‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (hj₀ ▸ Finset.le_sup' (fun t ↦ |a t|) (Finset.mem_univ j)) (norm_nonneg _)
        _ = |a j₀| * ∑ j, ‖z j - x' j‖ := (Finset.mul_sum _ _ _).symm
    have hnorm_lt : ‖∑ j, a j • z j‖ < |a j₀| * ε := by
      by_cases hsum0 : ∑ j, ‖z j - x' j‖ = 0
      · have hle0 : ‖∑ j, a j • z j‖ ≤ 0 := by simpa [hsum0] using hnorm_le
        have h0 : ‖∑ j, a j • z j‖ = 0 := le_antisymm hle0 (norm_nonneg _)
        rw [h0]
        exact mul_pos hj₀_pos hε_pos
      · exact hnorm_le.trans_lt (mul_lt_mul_of_pos_left hsum hj₀_pos)
    have hcontra : |a j₀| < B * (|a j₀| * ε) := by
      calc |a j₀| ≤ B * ‖∑ j, a j • z j‖ := hlow
        _ < B * (|a j₀| * ε) := mul_lt_mul_of_pos_left hnorm_lt (hz.1.trans_le hz.2.1)
    have h1 : B * (|a j₀| * ε) = (B * ε) * |a j₀| := by ring
    rw [h1] at hcontra
    nlinarith
  have hy1_li : LinearIndependent ℝ y1 := hy_li_of_bound hB₁ hsum1 hB₁ε
  have hy2_li : LinearIndependent ℝ y2 := hy_li_of_bound hB₂ hsum2 hB₂ε
  have hd1 : subspaceDist (Submodule.span ℝ (Set.range x1))
      (Submodule.span ℝ (Set.range y1)) < 2 * ε * B₁ :=
    subspaceDist_lt_of_sum_norm_sub_lt hB₁ hy1_li rfl hsum1
  have hd2 : subspaceDist (Submodule.span ℝ (Set.range x2))
      (Submodule.span ℝ (Set.range y2)) < 2 * ε * B₂ :=
    subspaceDist_lt_of_sum_norm_sub_lt hB₂ hy2_li rfl hsum2
  obtain ⟨u₁', hu₁'_norm, hu₁'_orth⟩ := hyperplane_orth_of_fin_eq (by omega) hy1_li
  obtain ⟨v₁', hv₁'_norm, hv₁'_orth⟩ := hyperplane_orth_of_fin_eq (by omega) hy2_li
  have hu_close := hyperplaneNormalClose_of_subspaceDist_lt hn hu₀_orth hu₁'_orth hu₀_norm
    hu₁'_norm hd1
  have hv_close := hyperplaneNormalClose_of_subspaceDist_lt hn hv₀_orth hv₁'_orth hv₀_norm
    hv₁'_norm hd2
  obtain ⟨su, hsu_abs, hsu_lt⟩ : ∃ su : ℝ, (su = 1 ∨ su = -1) ∧
      ‖u₀ - su • u₁'‖ < 6 * (2 * ε * B₁) := by
    by_cases hle : ‖u₀ - u₁'‖ ≤ ‖u₀ + u₁'‖
    · refine ⟨1, Or.inl rfl, ?_⟩
      simpa [min_eq_left hle] using hu_close
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hlt : ‖u₀ + u₁'‖ < ‖u₀ - u₁'‖ := lt_of_not_ge hle
      simpa [min_eq_right hlt.le, sub_neg_eq_add] using hu_close
  obtain ⟨sv, hsv_abs, hsv_lt⟩ : ∃ sv : ℝ, (sv = 1 ∨ sv = -1) ∧
      ‖v₀ - sv • v₁'‖ < 6 * (2 * ε * B₂) := by
    by_cases hle : ‖v₀ - v₁'‖ ≤ ‖v₀ + v₁'‖
    · refine ⟨1, Or.inl rfl, ?_⟩
      simpa [min_eq_left hle] using hv_close
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hlt : ‖v₀ + v₁'‖ < ‖v₀ - v₁'‖ := lt_of_not_ge hle
      simpa [min_eq_right hlt.le, sub_neg_eq_add] using hv_close
  let u' : EuclideanSpace ℝ (Fin n) := su • u₁'
  let v' : EuclideanSpace ℝ (Fin n) := sv • v₁'
  have hu'_norm : ‖u'‖ = 1 := by
    rcases hsu_abs with rfl | rfl <;> simp [u', hu₁'_norm]
  have hv'_norm : ‖v'‖ = 1 := by
    rcases hsv_abs with rfl | rfl <;> simp [v', hv₁'_norm]
  have hu'_bound : ‖u₀ - u'‖ < δ / 2 := by
    have hε_le : ε ≤ δ / (24 * Bmax) := min_le_right _ _
    have hB1_le : B₁ ≤ Bmax := le_max_left _ _
    calc ‖u₀ - u'‖ < 6 * (2 * ε * B₁) := hsu_lt
      _ = 12 * B₁ * ε := by ring
      _ ≤ 12 * Bmax * (δ / (24 * Bmax)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hB1_le (by norm_num)) hε_le
            hε_pos.le (by positivity)
      _ = δ / 2 := by field_simp; ring
  have hv'_bound : ‖v₀ - v'‖ < δ / 2 := by
    have hε_le : ε ≤ δ / (24 * Bmax) := min_le_right _ _
    have hB2_le : B₂ ≤ Bmax := le_max_right _ _
    calc ‖v₀ - v'‖ < 6 * (2 * ε * B₂) := hsv_lt
      _ = 12 * B₂ * ε := by ring
      _ ≤ 12 * Bmax * (δ / (24 * Bmax)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hB2_le (by norm_num)) hε_le
            hε_pos.le (by positivity)
      _ = δ / 2 := by field_simp; ring
  have hadd_ne0 : (u' + v') j0 ≠ 0 := by
    have hcoord_le : |((u₀ + v₀) - (u' + v')) j0| ≤ ‖(u₀ + v₀) - (u' + v')‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((u₀ + v₀) - (u' + v')) j0
    have hdiff_lt : ‖(u₀ + v₀) - (u' + v')‖ < δ := by
      calc ‖(u₀ + v₀) - (u' + v')‖ = ‖(u₀ - u') + (v₀ - v')‖ := by congr 1; abel
        _ ≤ ‖u₀ - u'‖ + ‖v₀ - v'‖ := norm_add_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add hu'_bound hv'_bound
        _ = δ := add_halves δ
    have hdelta_le : δ ≤ |(u₀ + v₀) j0| := min_le_left _ _
    have htri : |(u₀ + v₀) j0| ≤ |(u' + v') j0| + |((u₀ + v₀) - (u' + v')) j0| := by
      simpa using abs_add_le ((u' + v') j0) (((u₀ + v₀) - (u' + v')) j0)
    intro h0
    rw [h0, abs_zero, zero_add] at htri
    linarith
  have hsub_ne0 : (u' - v') j0 ≠ 0 := by
    have hcoord_le : |((u₀ - v₀) - (u' - v')) j0| ≤ ‖(u₀ - v₀) - (u' - v')‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((u₀ - v₀) - (u' - v')) j0
    have hdiff_lt : ‖(u₀ - v₀) - (u' - v')‖ < δ := by
      calc ‖(u₀ - v₀) - (u' - v')‖ = ‖(u₀ - u') - (v₀ - v')‖ := by congr 1; abel
        _ ≤ ‖u₀ - u'‖ + ‖v₀ - v'‖ := norm_sub_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add hu'_bound hv'_bound
        _ = δ := add_halves δ
    have hdelta_le : δ ≤ |(u₀ - v₀) j0| := min_le_right _ _
    have htri : |(u₀ - v₀) j0| ≤ |(u' - v') j0| + |((u₀ - v₀) - (u' - v')) j0| := by
      simpa using abs_add_le ((u' - v') j0) (((u₀ - v₀) - (u' - v')) j0)
    intro h0
    rw [h0, abs_zero, zero_add] at htri
    linarith
  let I : Set (Fin (2 * n - 2)) := {k | k.1 < n - 1}
  have hu'_orth_I : ∀ k ∈ I, ⟪u', y k⟫_ℝ = 0 := by
    intro k hk
    have hk_lt : k.1 < n - 1 := hk
    have hyk : y k = y1 ⟨k.1, hk_lt⟩ := rfl
    have hu₁'_mem : u₁' ∈ (Submodule.span ℝ (Set.range y1))ᗮ := by
      rw [hu₁'_orth]; exact Submodule.subset_span (Set.mem_singleton u₁')
    rw [hyk]
    change ⟪su • u₁', y1 ⟨k.1, hk_lt⟩⟫_ℝ = 0
    rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm,
      hu₁'_mem (y1 ⟨k.1, hk_lt⟩) (Submodule.subset_span ⟨⟨k.1, hk_lt⟩, rfl⟩), mul_zero]
  have hv'_orth_Ic : ∀ k ∉ I, ⟪v', y k⟫_ℝ = 0 := by
    intro k hk
    have hk_ge : n - 1 ≤ k.1 := not_lt.mp hk
    have hj : k.1 - (n - 1) < n - 1 := by omega
    have hyk : y k = y2 ⟨k.1 - (n - 1), hj⟩ := by
      dsimp only [y2]
      congr 1; ext; change k.1 = n - 1 + (k.1 - (n - 1)); omega
    have hv₁'_mem : v₁' ∈ (Submodule.span ℝ (Set.range y2))ᗮ := by
      rw [hv₁'_orth]; exact Submodule.subset_span (Set.mem_singleton v₁')
    rw [hyk]
    change ⟪sv • v₁', y2 ⟨k.1 - (n - 1), hj⟩⟫_ℝ = 0
    rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm,
      hv₁'_mem (y2 ⟨k.1 - (n - 1), hj⟩) (Submodule.subset_span ⟨⟨k.1 - (n - 1), hj⟩, rfl⟩),
      mul_zero]
  intro hwpr
  have hdisj := disjointSupport_add_sub_of_doesWeakPhaseRetrieval hwpr I hu'_norm hv'_norm
    hu'_orth_I hv'_orth_Ic
  rcases hdisj j0 with h1 | h2
  · exact hadd_ne0 h1
  · exact hsub_ne0 h2

/-- For `n = 1` and any `m ≥ 1`, every frame `x : Fin m → EuclideanSpace ℝ (Fin 1)` does
phase retrieval, hence weak phase retrieval; thus weak phase retrieval frames ARE dense in all
`m`-element frames when `n = 1`. -/
theorem isFrame_implies_doesWeakPhaseRetrieval_finOne {m : ℕ}
    {x : Fin m → EuclideanSpace ℝ (Fin 1)} (hx : FiniteFrame.IsFrame ℝ x) :
    DoesWeakPhaseRetrieval x := by
  have hspan : Submodule.span ℝ (Set.range x) = ⊤ := isFrame_implies_span_range_eq_top hx
  have hex : ∃ i₀ : Fin m, x i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hrange : Set.range x ⊆ {0} := by
      rintro _ ⟨i, rfl⟩
      simp [hall i]
    have hbot : Submodule.span ℝ (Set.range x) = ⊥ :=
      Submodule.span_eq_bot.mpr fun v hv ↦ by simpa using hrange hv
    rw [hbot] at hspan
    exact bot_ne_top hspan
  obtain ⟨i₀, hi₀⟩ := hex
  have hx0_ne : x i₀ 0 ≠ 0 := fun h0 ↦ hi₀ (PiLp.ext fun k ↦ by fin_cases k; exact h0)
  refine DoesPhaseRetrieval.doesWeakPhaseRetrieval fun u v huv ↦ ?_
  have h1 := huv i₀
  have hiu : ⟪u, x i₀⟫_ℝ = x i₀ 0 * u 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  have hiv : ⟪v, x i₀⟫_ℝ = x i₀ 0 * v 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  rw [hiu, hiv, abs_mul, abs_mul] at h1
  have habs : |u 0| = |v 0| := (mul_right_inj' (abs_ne_zero.mpr hx0_ne)).mp h1
  rcases abs_eq_abs.mp habs with hpos | hneg
  · left; ext k; fin_cases k; exact hpos
  · right; ext k; fin_cases k; exact hneg

/-- **Density for `m ≥ 2n - 1` (sharpness witness)**: for every `n ≥ 1` and `m ≥ 2 * n - 1`,
weak phase retrievable frames are dense in all `m`-element frames (in fact, every open ball
around any `m`-element family contains a full-spark, hence phase-retrievable and
weak-phase-retrievable, frame). Thus non-density holds at `m = 2 * n - 2` while density holds
for all `m ≥ 2 * n - 1` (and for `n = 1`). -/
theorem exists_isFrame_doesWeakPhaseRetrieval_within_of_two_mul_sub_one_le {n m : ℕ}
    (hn : 1 ≤ n) (hm : 2 * n - 1 ≤ m)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Fin m → EuclideanSpace ℝ (Fin n),
      FiniteFrame.IsFrame ℝ y ∧ DoesWeakPhaseRetrieval y ∧
      ∑ i : Fin m, ‖x i - y i‖ < ε := by
  obtain ⟨y, hy_fs, hy_dist⟩ := exists_fullSparkFamily_within x hε
  exact ⟨y, isFullSparkFamily_implies_isFrame_of_le hn hm hy_fs,
    (isFullSparkFamily_implies_doesPhaseRetrieval_of_le hn hm hy_fs).doesWeakPhaseRetrieval,
    hy_dist⟩

/-- **Short-vector counterexample for unconditional basis perturbation**: for `n = 1`, `x₀ = 1/2`
is a basis of `ℝ¹` with unconditional basis constant `B = 2` (and the `1 + ε * B` bound fails
for `y₀ = x₀ - 3/8` when `ε = 1/2`, `ε * B = 1`), showing both a lower vector-norm bound
`‖xᵢ‖ ≥ 1` and `ε * B < 1` with `(1 - ε B)⁻¹` are required when estimating coordinates and the
perturbed unconditional basis constant. -/
theorem erratum_lemma_L3_short_vector_counterexample :
    let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![((1 : ℝ) / 2)]
    let y : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![((1 : ℝ) / 8)]
    HasUnconditionalBasisConst x 2 ∧
      ∑ i : Fin 1, ‖x i - y i‖ < (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) * 2 = 1 ∧
      ∃ a : Fin 1 → ℝ, ¬ (‖∑ i, a i • x i‖ ≤ (1 + (1 / 2 : ℝ) * 2) * ‖∑ i, a i • y i‖) := by
  intro x y
  have hnorm_x : ∀ i : Fin 1, ‖x i‖ = 1 / 2 := fun i ↦ by
    fin_cases i
    simp [x, EuclideanSpace.norm_eq]
  have hnorm_y : ∀ i : Fin 1, ‖y i‖ = 1 / 8 := fun i ↦ by
    fin_cases i
    simp [y, EuclideanSpace.norm_eq]
  have hx_li : LinearIndependent ℝ x := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    fin_cases i
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ha
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] at h0
    have hx0 : x 0 0 = 1 / 2 := rfl
    rw [hx0] at h0
    have ha0 : a 0 = 0 := by linarith
    exact ha0
  have hx_span : Submodule.span ℝ (Set.range x) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hx_li, Fintype.card_fin, finrank_euclideanSpace_fin]
  refine ⟨⟨by norm_num, hx_li, hx_span, fun a ↦ ⟨?_, fun σ hσ ↦ ?_⟩⟩, ?_, by norm_num, ?_⟩
  · intro i
    fin_cases i
    have hsum : ‖∑ j : Fin 1, a j • x j‖ = |a 0| / 2 := by
      simp [norm_smul, Real.norm_eq_abs, hnorm_x 0, div_eq_mul_inv]
    rw [hsum]
    have hle : |a 0| ≤ 2 * (|a 0| / 2) := by linarith
    exact hle
  · have hsum_s : ‖∑ i : Fin 1, (σ i * a i) • x i‖ = |σ 0| * (|a 0| / 2) := by
      simp [norm_smul, Real.norm_eq_abs, hnorm_x 0, div_eq_mul_inv, mul_assoc]
    have hsum_a : ‖∑ i : Fin 1, a i • x i‖ = |a 0| / 2 := by
      simp [norm_smul, Real.norm_eq_abs, hnorm_x 0, div_eq_mul_inv]
    rw [hsum_s, hsum_a]
    nlinarith [hσ 0, abs_nonneg (a 0), abs_nonneg (σ 0)]
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hdiff : x 0 - y 0 = WithLp.toLp 2 ![((3 : ℝ) / 8)] := by
      ext i; fin_cases i; simp [x, y]; norm_num
    rw [hdiff]
    have hnorm_diff : ‖(WithLp.toLp 2 ![((3 : ℝ) / 8)] : EuclideanSpace ℝ (Fin 1))‖ = 3 / 8 := by
      simp [EuclideanSpace.norm_eq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 8)]
    rw [hnorm_diff]
    norm_num
  · refine ⟨fun _ ↦ 1, ?_⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_smul]
    rw [hnorm_x 0, hnorm_y 0]
    norm_num

/-- **Orthonormal basis counterexample to `(1 + ε B)`-equivalence**: even when `x = ![e₀]` is an
orthonormal basis of `ℝ¹` (`B = 1`, `‖x 0‖ = 1`) and `ε = 11 / 20` satisfies `ε * B < 1`, the
perturbation `y = ![(1 / 2) • e₀]` satisfies `∑ i, ‖x i - y i‖ = 1 / 2 < ε`, yet
`‖x 0‖ = 1 > (1 + ε * 1) * ‖y 0‖ = 31 / 40`. -/
theorem erratum_lemma_L3_orthonormal_equiv_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![e₀]
    let y : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![(1 / 2 : ℝ) • e₀]
    Orthonormal ℝ x ∧ HasUnconditionalBasisConst x 1 ∧
      ∑ i : Fin 1, ‖x i - y i‖ < (11 / 20 : ℝ) ∧
      (11 / 20 : ℝ) * 1 < 1 ∧
      ¬ (‖x 0‖ ≤ (1 + (11 / 20 : ℝ) * 1) * ‖y 0‖) := by
  intro e₀ x y
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hx_orth : Orthonormal ℝ x := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i; fin_cases j
    simp [x, e₀]
  refine ⟨hx_orth, Orthonormal.hasUnconditionalBasisConst hx_orth, ?_, by norm_num, ?_⟩
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hdiff : x 0 - y 0 = (1 / 2 : ℝ) • e₀ := by
      calc e₀ - (1 / 2 : ℝ) • e₀ = (1 : ℝ) • e₀ - (1 / 2 : ℝ) • e₀ := by rw [one_smul]
        _ = (1 - 1 / 2 : ℝ) • e₀ := (sub_smul 1 (1 / 2) e₀).symm
        _ = (1 / 2 : ℝ) • e₀ := by norm_num
    rw [hdiff, norm_smul, Real.norm_eq_abs, he₀]
    norm_num
  · have hx0 : ‖x 0‖ = 1 := he₀
    have hy0 : ‖y 0‖ = 1 / 2 := by
      change ‖(1 / 2 : ℝ) • e₀‖ = 1 / 2
      rw [norm_smul, Real.norm_eq_abs, he₀]
      norm_num
    rw [hx0, hy0]
    norm_num

/-- **Orthonormal basis counterexample to `B(1 + ε B)^2` unconditional constant**: even when
`x = ![e₀, e₁]` is the standard orthonormal basis of `ℝ²` (`B = 1`, `‖x i‖ = 1`) and `ε = 9 / 10`
satisfies `ε * B < 1`, taking `y₀ = (3 / 10, 11 / 20)` and `y₁ = e₁ = (0, 1)` gives
`∑ i, ‖x i - y i‖ = √(317 / 400) < 9 / 10 = ε`, yet for `a = ![20, -11]` and `σ = ![1, -1]`,
`‖∑ i, (σ i * a i) • y i‖ = √520 > (19 / 10) ^ 2 * 6 = 1 * (1 + ε * 1) ^ 2 * ‖∑ i, a i • y i‖`. -/
theorem erratum_lemma_L3_orthonormal_const_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₁]
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(3 / 10 : ℝ), 11 / 20], e₁]
    Orthonormal ℝ x ∧ HasUnconditionalBasisConst x 1 ∧
      ∑ i : Fin 2, ‖x i - y i‖ < (9 / 10 : ℝ) ∧
      (9 / 10 : ℝ) * 1 < 1 ∧
      (∃ (a σ : Fin 2 → ℝ), (∀ i, σ i = 1 ∨ σ i = -1) ∧
        ¬ (‖∑ i, (σ i * a i) • y i‖ ≤
          1 * (1 + (9 / 10 : ℝ) * 1) ^ 2 * ‖∑ i, a i • y i‖)) ∧
      ¬ HasUnconditionalBasisConst y (1 * (1 + (9 / 10 : ℝ) * 1) ^ 2) := by
  intro e₀ e₁ x y
  have hx_orth : Orthonormal ℝ x := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [x, e₀, e₁, EuclideanSpace.inner_single_left]
  refine ⟨hx_orth, Orthonormal.hasUnconditionalBasisConst hx_orth, ?_, by norm_num, ?_⟩
  · rw [Fin.sum_univ_two]
    have h1 : x 1 - y 1 = 0 := sub_self e₁
    have h0_0 : (x 0 - y 0) 0 = 7 / 10 := by
      change (e₀ - WithLp.toLp 2 ![(3 / 10 : ℝ), 11 / 20]) 0 = 7 / 10
      simp [e₀]
      norm_num
    have h0_1 : (x 0 - y 0) 1 = -11 / 20 := by
      change (e₀ - WithLp.toLp 2 ![(3 / 10 : ℝ), 11 / 20]) 1 = -11 / 20
      simp [e₀]
      norm_num
    have hnorm0 : ‖x 0 - y 0‖ = Real.sqrt (317 / 400) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, h0_0, h0_1]
      norm_num
    rw [h1, norm_zero, add_zero, hnorm0, Real.sqrt_lt' (by norm_num)]
    norm_num
  · let a : Fin 2 → ℝ := ![20, -11]
    let σ : Fin 2 → ℝ := ![1, -1]
    have hσ : ∀ i, σ i = 1 ∨ σ i = -1 := fun i ↦ by fin_cases i <;> simp [σ]
    let u : EuclideanSpace ℝ (Fin 2) := ∑ i : Fin 2, a i • y i
    let v : EuclideanSpace ℝ (Fin 2) := ∑ i : Fin 2, (σ i * a i) • y i
    have hu0 : u 0 = 6 := by
      simp [u, a, y, e₁, Fin.sum_univ_two]
      norm_num
    have hu1 : u 1 = 0 := by
      simp [u, a, y, e₁, Fin.sum_univ_two]
      norm_num
    have hnorm_u : ‖u‖ = 6 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, hu0, hu1]
      rw [show (6 : ℝ) ^ 2 + 0 ^ 2 = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hv0 : v 0 = 6 := by
      simp [v, a, σ, y, e₁, Fin.sum_univ_two]
      norm_num
    have hv1 : v 1 = 22 := by
      simp [v, a, σ, y, e₁, Fin.sum_univ_two]
      norm_num
    have hnorm_v : ‖v‖ = Real.sqrt 520 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, hv0, hv1]
      norm_num
    have hnot : ¬ (‖v‖ ≤ 1 * (1 + (9 / 10 : ℝ) * 1) ^ 2 * ‖u‖) := by
      rw [hnorm_v, hnorm_u]
      intro hle
      have hlt : 1 * (1 + (9 / 10 : ℝ) * 1) ^ 2 * 6 < Real.sqrt 520 :=
        Real.lt_sqrt_of_sq_lt (by norm_num)
      linarith
    refine ⟨⟨a, σ, hσ, hnot⟩, fun hy ↦ hnot ?_⟩
    exact (hy.2.2.2 a).2 σ fun i ↦ by rcases hσ i with h | h <;> simp [h]

/-- **Failure of basis preservation when `ε * B ≥ 1`**: for the orthonormal basis `x = ![e₀]` of
`ℝ¹` (`B = 1`, `‖x 0‖ = 1`), the zero perturbation `y = ![0]` satisfies
`∑ i, ‖x i - y i‖ = 1 < 2 = ε` with `1 ≤ ε * B`, yet `¬ LinearIndependent ℝ y`. Hence
`ε * B < 1` is necessary for `{y_i}` to remain a basis. -/
theorem erratum_lemma_L3_not_basis_of_ge_one :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![e₀]
    let y : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![0]
    Orthonormal ℝ x ∧ HasUnconditionalBasisConst x 1 ∧
      ∑ i : Fin 1, ‖x i - y i‖ < (2 : ℝ) ∧
      1 ≤ (2 : ℝ) * 1 ∧
      ¬ LinearIndependent ℝ y := by
  intro e₀ x y
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hx_orth : Orthonormal ℝ x := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i; fin_cases j
    simp [x, e₀]
  refine ⟨hx_orth, Orthonormal.hasUnconditionalBasisConst hx_orth, ?_, by norm_num, ?_⟩
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hdiff : x 0 - y 0 = e₀ := sub_zero e₀
    rw [hdiff, he₀]
    norm_num
  · intro hy
    exact hy.ne_zero 0 rfl

end NonDensityTheorem

end Papers.arxiv_2301_03520
