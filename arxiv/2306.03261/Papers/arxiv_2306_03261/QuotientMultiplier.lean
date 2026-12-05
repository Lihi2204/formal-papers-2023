module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyu Tan, "On Lagrange multipliers of
   constrained optimization in Hilbert spaces", arXiv:2306.03261,
   https://arxiv.org/abs/2306.03261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2306_03261.ProperMultiplier
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Quotient-Space Theory of Proper Lagrange Multipliers

Isometric duality for annihilator subspaces of Hilbert-space quotients `X ⧸ Y`, normal-cone and
orthogonal-kernel correspondence under the canonical quotient projection, quotient-space existence
and uniqueness characterizations for proper Lagrange multipliers with `Y = Ker(lamStar) ∩
closure(R(S))`, and interior preservation properties of the quotient map.

## Main declarations

- `existsUnique_orthogonal_quotient_rep`: unique minimum-norm representative in `Yᗮ` of each
  coset in `X ⧸ Y`.
- `annihilatorQuotientDualEquiv`, `annihilatorQuotientDualEquiv_mk`,
  `annihilatorQuotientDualEquiv_apply`, and `inner_annihilatorQuotientDualEquiv_symm`: explicit
  linear isometric isomorphism between `annihilatorSubspace Y` and `StrongDual ℝ (X ⧸ Y)`.
- `image_orthKer_eq_ker_annihilatorQuotientDualEquiv`: equality `[Ker(f)] = Ker(T(f))` in
  `X ⧸ Y`.
- `mem_normalConeAt_iff_annihilatorQuotientDualEquiv_mem`: correspondence between
  `f ∈ X_Y ∩ N(ζStar, K)` and `T(f) ∈ N([ζStar], [K])`.
- `exists_isProperLagrangeMultiplier_iff_quotient`: quotient-space criterion for existence of a
  proper Lagrange multiplier.
- `existsUnique_isProperLagrangeMultiplier_iff_quotient`: quotient-space criterion for uniqueness
  of the proper Lagrange multiplier via uniqueness in `N([S uStar], [K])` up to positive scalar
  multiplication.
- `quotient_mkQ_image_interior_subset`,
  `quotient_mkQ_image_interior_nonempty_of_interior_nonempty`, and
  `exists_quotient_image_interior_nonempty_of_interior_empty`: preservation of nonempty interior
  under `Y.mkQ` and failure of the converse on `ℝ²`.

## Source correspondence

- `KKT_Tan.tex` (`arXiv:2306.03261v2`), Section 3.2 (formalized extension from commented-out
  quotient-space duality material: `lem:orth_decomp`–`thm:plm_QE`, quotient uniqueness, and the
  quotient interior remark).
-/

namespace Papers.arxiv_2306_03261

open Filter Topology InnerProductSpace Set

public section

noncomputable section

section QuotientIsometry

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Every vector `ζ : X` admits a unique orthogonal representative `ζ₀ ∈ Yᗮ` in the same `Y`-coset,
and this representative realizes the quotient norm `‖Y.mkQ ζ‖ = ‖ζ₀‖ ≤ ‖ζ‖`. -/
theorem existsUnique_orthogonal_quotient_rep (Y : Submodule ℝ X) [Y.HasOrthogonalProjection]
    (ζ : X) :
    ∃! ζ₀ : X, ζ₀ ∈ Yᗮ ∧ Y.mkQ ζ = Y.mkQ ζ₀ ∧ ‖Y.mkQ ζ‖ = ‖ζ₀‖ ∧ ‖ζ₀‖ ≤ ‖ζ‖ := by
  let ζ₀ : X := Yᗮ.starProjection ζ
  have hζ₀_mem : ζ₀ ∈ Yᗮ := Submodule.starProjection_apply_mem Yᗮ ζ
  have hmk : Y.mkQ ζ = Y.mkQ ζ₀ := by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hsub : ζ - ζ₀ = Y.starProjection ζ := by simp [ζ₀]
    rw [hsub]
    exact Submodule.starProjection_apply_mem Y ζ
  have hnorm : ‖Y.mkQ ζ‖ = ‖ζ₀‖ := by
    rw [hmk, ← LinearIsometryEquiv.norm_map Y.quotientEquivOrthogonal (Y.mkQ ζ₀),
      Submodule.mkQ_apply, Y.quotientEquivOrthogonal_mk ζ₀ hζ₀_mem]
    rfl
  have hle : ‖ζ₀‖ ≤ ‖ζ‖ := Yᗮ.norm_starProjection_apply_le ζ
  refine ⟨ζ₀, ⟨hζ₀_mem, hmk, hnorm, hle⟩, ?_⟩
  rintro z ⟨hz_mem, hzmk, -, -⟩
  have hdiff_Y : z - ζ₀ ∈ Y := by
    rw [← Submodule.Quotient.eq, ← Submodule.mkQ_apply, ← Submodule.mkQ_apply]
    exact hzmk.symm.trans hmk
  have hdiff_orth : z - ζ₀ ∈ Yᗮ := Yᗮ.sub_mem hz_mem hζ₀_mem
  have hbot : z - ζ₀ ∈ (⊥ : Submodule ℝ X) := by
    rw [← Y.orthogonal_disjoint.eq_bot]
    exact ⟨hdiff_Y, hdiff_orth⟩
  exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp hbot)

private noncomputable def strongDualCongr {A B : Type*}
    [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    (e : A ≃ₗᵢ[ℝ] B) : StrongDual ℝ B ≃ₗᵢ[ℝ] StrongDual ℝ A where
  toFun φ := φ.comp (e : A →L[ℝ] B)
  map_add' φ ψ := by ext a; simp
  map_smul' c φ := by ext a; simp
  invFun ψ := ψ.comp (e.symm : B →L[ℝ] A)
  left_inv φ := by ext b; simp
  right_inv ψ := by ext a; simp
  norm_map' φ := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun a ↦ ?_
      calc
        ‖(φ.comp (e : A →L[ℝ] B)) a‖ = ‖φ (e a)‖ := rfl
        _ ≤ ‖φ‖ * ‖e a‖ := φ.le_opNorm (e a)
        _ = ‖φ‖ * ‖a‖ := by rw [e.norm_map]
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun b ↦ ?_
      calc
        ‖φ b‖ = ‖(φ.comp (e : A →L[ℝ] B)) (e.symm b)‖ := by simp
        _ ≤ ‖φ.comp (e : A →L[ℝ] B)‖ * ‖e.symm b‖ :=
          (φ.comp (e : A →L[ℝ] B)).le_opNorm (e.symm b)
        _ = ‖φ.comp (e : A →L[ℝ] B)‖ * ‖b‖ := by rw [e.symm.norm_map]

/-- Canonical linear isometric isomorphism `T : X_Y ≃ₗᵢ[ℝ] (X ⧸ Y)'` sending `f ∈ X_Y` to the
continuous linear functional `[ζ] ↦ ⟪f, ζ⟫` on the quotient space `X ⧸ Y`. -/
def annihilatorQuotientDualEquiv (Y : Submodule ℝ X) [Y.HasOrthogonalProjection]
    [CompleteSpace X] : annihilatorSubspace Y ≃ₗᵢ[ℝ] StrongDual ℝ (X ⧸ Y) :=
  (LinearIsometryEquiv.ofEq (annihilatorSubspace Y) Yᗮ (annihilatorSubspace_eq_orthogonal Y)).trans
    ((InnerProductSpace.toDual ℝ ↥Yᗮ).trans (strongDualCongr Y.quotientEquivOrthogonal))

/-- Simp-normal evaluation formula `T(f)([ζ]) = ⟪f, ζ⟫` on `Submodule.Quotient.mk ζ`. -/
@[simp]
theorem annihilatorQuotientDualEquiv_mk (Y : Submodule ℝ X) [Y.HasOrthogonalProjection]
    [CompleteSpace X] (f : annihilatorSubspace Y) (ζ : X) :
    annihilatorQuotientDualEquiv Y f (Submodule.Quotient.mk ζ) = ⟪(f : X), ζ⟫_ℝ := by
  let ζ₀ : X := Yᗮ.starProjection ζ
  have hζ₀_mem : ζ₀ ∈ Yᗮ := Submodule.starProjection_apply_mem Yᗮ ζ
  have hf_orth : (f : X) ∈ Yᗮ := by
    rw [← annihilatorSubspace_eq_orthogonal]
    exact f.2
  have hmk : (Submodule.Quotient.mk ζ : X ⧸ Y) = Submodule.Quotient.mk ζ₀ := by
    rw [Submodule.Quotient.eq]
    have hsub : ζ - ζ₀ = Y.starProjection ζ := by simp [ζ₀]
    rw [hsub]
    exact Submodule.starProjection_apply_mem Y ζ
  rw [hmk]
  change (InnerProductSpace.toDual ℝ ↥Yᗮ ⟨(f : X), hf_orth⟩)
      (Y.quotientEquivOrthogonal (Submodule.Quotient.mk ζ₀)) = ⟪(f : X), ζ⟫_ℝ
  rw [Y.quotientEquivOrthogonal_mk ζ₀ hζ₀_mem, toDual_apply_apply, Submodule.coe_inner]
  dsimp [ζ₀]
  rw [← Submodule.inner_starProjection_left_eq_right Yᗮ (f : X) ζ,
    Submodule.starProjection_eq_self_iff.mpr hf_orth]

/-- Evaluation formula `T(f)(Y.mkQ ζ) = ⟪f, ζ⟫` for `annihilatorQuotientDualEquiv`. -/
theorem annihilatorQuotientDualEquiv_apply (Y : Submodule ℝ X) [Y.HasOrthogonalProjection]
    [CompleteSpace X] (f : annihilatorSubspace Y) (ζ : X) :
    annihilatorQuotientDualEquiv Y f (Y.mkQ ζ) = ⟪(f : X), ζ⟫_ℝ := by
  simp

/-- Riesz representation formula `⟪T⁻¹(F), ζ⟫ = F(Y.mkQ ζ)` for the inverse of
`annihilatorQuotientDualEquiv`. -/
@[simp]
theorem inner_annihilatorQuotientDualEquiv_symm (Y : Submodule ℝ X) [Y.HasOrthogonalProjection]
    [CompleteSpace X] (F : StrongDual ℝ (X ⧸ Y)) (ζ : X) :
    ⟪((annihilatorQuotientDualEquiv Y).symm F : X), ζ⟫_ℝ = F (Y.mkQ ζ) := by
  rw [← annihilatorQuotientDualEquiv_apply Y ((annihilatorQuotientDualEquiv Y).symm F) ζ,
    LinearIsometryEquiv.apply_symm_apply]

/-- Quotient-image identity `[Ker(f)] = Ker(T(f))` for any `f ∈ annihilatorSubspace Y`. -/
theorem image_orthKer_eq_ker_annihilatorQuotientDualEquiv (Y : Submodule ℝ X)
    [Y.HasOrthogonalProjection] [CompleteSpace X] (f : annihilatorSubspace Y) :
    Y.mkQ '' (orthKer (f : X) : Set X) =
      (LinearMap.ker (annihilatorQuotientDualEquiv Y f).toLinearMap : Set (X ⧸ Y)) := by
  ext q
  obtain ⟨ζ, rfl⟩ := Submodule.Quotient.mk_surjective Y q
  simp only [Set.mem_image, SetLike.mem_coe, mem_orthKer_iff, Submodule.mkQ_apply,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe, annihilatorQuotientDualEquiv_mk]
  constructor
  · rintro ⟨z, hz, hmk⟩
    have hEq := congr_arg (annihilatorQuotientDualEquiv Y f) hmk
    rwa [annihilatorQuotientDualEquiv_mk, annihilatorQuotientDualEquiv_mk, hz, eq_comm] at hEq
  · intro hzero
    exact ⟨ζ, hzero, rfl⟩

/-- Normal-cone correspondence under `annihilatorQuotientDualEquiv`: for `f ∈ X_Y`,
`f ∈ N(ζStar, K)` if and only if `T(f) ∈ N([ζStar], [K])`. -/
theorem mem_normalConeAt_iff_annihilatorQuotientDualEquiv_mem (Y : Submodule ℝ X)
    [Y.HasOrthogonalProjection] [CompleteSpace X] (f : annihilatorSubspace Y)
    (ζStar : X) (K : Set X) :
    (f : X) ∈ normalConeAt ζStar K ↔
      annihilatorQuotientDualEquiv Y f ∈ quotientNormalCone Y ζStar K := by
  rw [mem_normalConeAt_iff, mem_quotientNormalCone_iff]
  constructor
  · rintro hf _ ⟨ζ, hζ, rfl⟩
    rw [← map_sub, annihilatorQuotientDualEquiv_apply]
    exact hf ζ hζ
  · intro hF ζ hζ
    have hq := hF (Y.mkQ ζ) ⟨ζ, hζ, rfl⟩
    rwa [← map_sub, annihilatorQuotientDualEquiv_apply] at hq

end QuotientIsometry

section QuotientProperMultipliers

variable {U X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace U] [CompleteSpace X] in
private lemma mem_annihilatorSubspace_elmSubspace_of_isCompatibleMultiplier
    {S : U →L[ℝ] X} {lamStar lamTilde : X}
    (hCompat : IsCompatibleMultiplier S lamStar lamTilde) :
    lamTilde ∈ annihilatorSubspace (elmSubspace S lamStar) := by
  rw [mem_annihilatorSubspace_iff]
  intro ζ hζ
  rw [elmSubspace_def, ← isCompatibleMultiplier_iff.mp hCompat] at hζ
  exact mem_orthKer_iff.mp hζ.1

omit [CompleteSpace U] in
private lemma isCompatibleMultiplier_of_quotient_consistent
    {S : U →L[ℝ] X} {lamStar ζ₀ : X}
    {Λ : StrongDual ℝ (X ⧸ elmSubspace S lamStar)}
    [(elmSubspace S lamStar).HasOrthogonalProjection]
    (hζ₀_mem : ζ₀ ∈ S.range.topologicalClosure)
    (hΛ_pos : 0 < Λ ((elmSubspace S lamStar).mkQ ζ₀))
    (hStar_pos : 0 < ⟪lamStar, ζ₀⟫_ℝ) :
    IsCompatibleMultiplier S lamStar
      ((annihilatorQuotientDualEquiv (elmSubspace S lamStar)).symm Λ : X) := by
  let Y := elmSubspace S lamStar
  let f := (annihilatorQuotientDualEquiv Y).symm Λ
  have hf_eq : annihilatorQuotientDualEquiv Y f = Λ :=
    LinearIsometryEquiv.apply_symm_apply _ Λ
  rw [isCompatibleMultiplier_iff]
  apply le_antisymm
  · intro z hz
    refine ⟨?_, hz.2⟩
    let c : ℝ := ⟪lamStar, z⟫_ℝ / ⟪lamStar, ζ₀⟫_ℝ
    have hStar_ne : ⟪lamStar, ζ₀⟫_ℝ ≠ 0 := ne_of_gt hStar_pos
    have hw_Y : z - c • ζ₀ ∈ Y := by
      rw [mem_elmSubspace_iff]
      refine ⟨?_, Submodule.sub_mem _ hz.2 (Submodule.smul_mem _ c hζ₀_mem)⟩
      rw [inner_sub_right, real_inner_smul_right]
      dsimp [c]
      rw [div_mul_cancel₀ _ hStar_ne, sub_self]
    have hmk_eq : Y.mkQ z = c • Y.mkQ ζ₀ := by
      rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact hw_Y
    have hmk_ker : Y.mkQ z ∈
        (LinearMap.ker (annihilatorQuotientDualEquiv Y f).toLinearMap : Set (X ⧸ Y)) := by
      rw [← image_orthKer_eq_ker_annihilatorQuotientDualEquiv Y f]
      exact ⟨z, hz.1, rfl⟩
    change (annihilatorQuotientDualEquiv Y f) (Y.mkQ z) = 0 at hmk_ker
    rw [hf_eq, hmk_eq, map_smul, smul_eq_mul] at hmk_ker
    have hc0 : c = 0 := (mul_eq_zero.mp hmk_ker).resolve_right (ne_of_gt hΛ_pos)
    exact mem_orthKer_iff.mpr ((div_eq_zero_iff.mp hc0).resolve_right hStar_ne)
  · intro z hz
    refine ⟨?_, hz.2⟩
    have hz_Y : z ∈ Y := by
      dsimp [Y]
      rw [elmSubspace_def]
      exact hz
    exact mem_orthKer_iff.mpr ((mem_annihilatorSubspace_iff.mp f.2) z hz_Y)

/-- Quotient-space characterization of proper Lagrange multiplier existence under a nonzero
essential Lagrange multiplier `lamStar`: a proper Lagrange multiplier exists at `uStar` if and
only if there exist `Λ ∈ N([S uStar], [K])` and `ζ₀ ∈ closure (range S)` such that `Λ([ζ₀]) > 0`
and `⟪lamStar, ζ₀⟫ > 0`, where the quotient is taken modulo `Y = Ker(lamStar) ∩ closure(R(S))`. -/
theorem exists_isProperLagrangeMultiplier_iff_quotient
    {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U} {lamStar : X}
    (hELM : IsEssentialLagrangeMultiplier θ S K uStar lamStar) (hlamStar_ne : lamStar ≠ 0) :
    (∃ lamBar : X, IsProperLagrangeMultiplier θ S K uStar lamBar) ↔
      ∃ Λ ∈ quotientNormalCone (elmSubspace S lamStar) (S uStar) K,
        ∃ ζ₀ ∈ S.range.topologicalClosure,
          0 < Λ ((elmSubspace S lamStar).mkQ ζ₀) ∧ 0 < ⟪lamStar, ζ₀⟫_ℝ := by
  let Y := elmSubspace S lamStar
  have : CompleteSpace Y := (isClosed_elmSubspace S lamStar).completeSpace_coe
  rw [exists_isProperLagrangeMultiplier_iff hELM hlamStar_ne]
  constructor
  · rintro ⟨lamTilde, hCone, ζ₀, hCompat, hConsist⟩
    have hAnn : lamTilde ∈ annihilatorSubspace Y :=
      mem_annihilatorSubspace_elmSubspace_of_isCompatibleMultiplier hCompat
    let f : annihilatorSubspace Y := ⟨lamTilde, hAnn⟩
    let Λ := annihilatorQuotientDualEquiv Y f
    have hΛCone : Λ ∈ quotientNormalCone Y (S uStar) K :=
      (mem_normalConeAt_iff_annihilatorQuotientDualEquiv_mem Y f (S uStar) K).mp hCone
    rw [isConsistentMultiplier_iff] at hConsist
    refine ⟨Λ, hΛCone, ζ₀, hConsist.1, ?_, hConsist.2.2⟩
    change 0 < annihilatorQuotientDualEquiv Y f (Y.mkQ ζ₀)
    rw [annihilatorQuotientDualEquiv_apply]
    exact hConsist.2.1
  · rintro ⟨Λ, hΛCone, ζ₀, hζ₀_mem, hΛ_pos, hStar_pos⟩
    let f : annihilatorSubspace Y := (annihilatorQuotientDualEquiv Y).symm Λ
    have hf_eq : annihilatorQuotientDualEquiv Y f = Λ :=
      LinearIsometryEquiv.apply_symm_apply _ Λ
    have hCone : (f : X) ∈ normalConeAt (S uStar) K := by
      apply (mem_normalConeAt_iff_annihilatorQuotientDualEquiv_mem Y f (S uStar) K).mpr
      rwa [hf_eq]
    have hCompat : IsCompatibleMultiplier S lamStar (f : X) :=
      isCompatibleMultiplier_of_quotient_consistent hζ₀_mem hΛ_pos hStar_pos
    have hConsist : IsConsistentMultiplier S lamStar (f : X) ζ₀ := by
      rw [isConsistentMultiplier_iff]
      refine ⟨hζ₀_mem, ?_, hStar_pos⟩
      dsimp [f]
      rwa [inner_annihilatorQuotientDualEquiv_symm]
    exact ⟨(f : X), hCone, ζ₀, hCompat, hConsist⟩

/-- Quotient-space characterization of proper Lagrange multiplier uniqueness under a nonzero
essential Lagrange multiplier `lamStar`: there exists a unique proper Lagrange multiplier at
`uStar` if and only if there exists `Λ ∈ N([S uStar], [K])` consistent with `lamStar` on some
`ζ₀ ∈ closure (range S)` and unique up to multiplication by a positive scalar among all such
elements of `N([S uStar], [K])`. -/
theorem existsUnique_isProperLagrangeMultiplier_iff_quotient
    {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U} {lamStar : X}
    (hELM : IsEssentialLagrangeMultiplier θ S K uStar lamStar) (hlamStar_ne : lamStar ≠ 0) :
    (∃! lamBar : X, IsProperLagrangeMultiplier θ S K uStar lamBar) ↔
      ∃ Λ ∈ quotientNormalCone (elmSubspace S lamStar) (S uStar) K,
        (∃ ζ₀ ∈ S.range.topologicalClosure,
          0 < Λ ((elmSubspace S lamStar).mkQ ζ₀) ∧ 0 < ⟪lamStar, ζ₀⟫_ℝ) ∧
        ∀ Λ' ∈ quotientNormalCone (elmSubspace S lamStar) (S uStar) K,
          (∃ ζ₀ ∈ S.range.topologicalClosure,
            0 < Λ' ((elmSubspace S lamStar).mkQ ζ₀) ∧ 0 < ⟪lamStar, ζ₀⟫_ℝ) →
          ∃ c : ℝ, 0 < c ∧ Λ' = c • Λ := by
  let Y := elmSubspace S lamStar
  have : CompleteSpace Y := (isClosed_elmSubspace S lamStar).completeSpace_coe
  rw [existsUnique_isProperLagrangeMultiplier_iff hELM hlamStar_ne]
  constructor
  · rintro ⟨lamTilde, hCone, ⟨ζ₀, hCompat, hConsist⟩, hKerUniq⟩
    have hAnn : lamTilde ∈ annihilatorSubspace Y :=
      mem_annihilatorSubspace_elmSubspace_of_isCompatibleMultiplier hCompat
    let f : annihilatorSubspace Y := ⟨lamTilde, hAnn⟩
    let Λ := annihilatorQuotientDualEquiv Y f
    have hΛCone : Λ ∈ quotientNormalCone Y (S uStar) K :=
      (mem_normalConeAt_iff_annihilatorQuotientDualEquiv_mem Y f (S uStar) K).mp hCone
    rw [isConsistentMultiplier_iff] at hConsist
    have hΛ_ζ₀ : 0 < Λ (Y.mkQ ζ₀) := by
      change 0 < annihilatorQuotientDualEquiv Y f (Y.mkQ ζ₀)
      rw [annihilatorQuotientDualEquiv_apply]
      exact hConsist.2.1
    refine ⟨Λ, hΛCone, ⟨ζ₀, hConsist.1, hΛ_ζ₀, hConsist.2.2⟩, ?_⟩
    rintro Λ' hΛ'Cone ⟨ζ₀', hζ₀'_mem, hΛ'_pos, hStar'_pos⟩
    let f' : annihilatorSubspace Y := (annihilatorQuotientDualEquiv Y).symm Λ'
    have hf'_eq : annihilatorQuotientDualEquiv Y f' = Λ' :=
      LinearIsometryEquiv.apply_symm_apply _ Λ'
    have hCone' : (f' : X) ∈ normalConeAt (S uStar) K := by
      apply (mem_normalConeAt_iff_annihilatorQuotientDualEquiv_mem Y f' (S uStar) K).mpr
      rwa [hf'_eq]
    have hCompat' : IsCompatibleMultiplier S lamStar (f' : X) :=
      isCompatibleMultiplier_of_quotient_consistent hζ₀'_mem hΛ'_pos hStar'_pos
    have hConsist' : IsConsistentMultiplier S lamStar (f' : X) ζ₀' := by
      rw [isConsistentMultiplier_iff]
      refine ⟨hζ₀'_mem, ?_, hStar'_pos⟩
      dsimp [f']
      rwa [inner_annihilatorQuotientDualEquiv_symm]
    have hKerEq : orthKer (f' : X) = orthKer lamTilde :=
      hKerUniq (f' : X) hCone' ⟨ζ₀', hCompat', hConsist'⟩
    have hTilde_ne : lamTilde ≠ 0 := by
      intro h0
      have hp := hConsist.2.1
      rw [h0, inner_zero_left] at hp
      exact lt_irrefl 0 hp
    let c : ℝ := ⟪(f' : X), lamTilde⟫_ℝ / ⟪lamTilde, lamTilde⟫_ℝ
    have hTT_ne : ⟪lamTilde, lamTilde⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hTilde_ne
    have hf'_smul : (f' : X) = c • lamTilde := by
      have horth : ∀ x : X, ⟪(f' : X) - c • lamTilde, x⟫_ℝ = 0 := by
        intro x
        let s : ℝ := ⟪lamTilde, x⟫_ℝ / ⟪lamTilde, lamTilde⟫_ℝ
        have hx_kerTilde : x - s • lamTilde ∈ orthKer lamTilde := by
          rw [mem_orthKer_iff, inner_sub_right, real_inner_smul_right]
          dsimp [s]
          rw [div_mul_cancel₀ _ hTT_ne, sub_self]
        rw [← hKerEq, mem_orthKer_iff, inner_sub_right, real_inner_smul_right] at hx_kerTilde
        have hfx : ⟪(f' : X), x⟫_ℝ = s * ⟪(f' : X), lamTilde⟫_ℝ := sub_eq_zero.mp hx_kerTilde
        rw [inner_sub_left, real_inner_smul_left, hfx]
        dsimp [s, c]
        ring
      exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth _))
    have hc_pos : 0 < c := by
      let r : ℝ := ⟪lamStar, ζ₀⟫_ℝ / ⟪lamStar, ζ₀'⟫_ℝ
      have hr_pos : 0 < r := div_pos hConsist.2.2 hStar'_pos
      have hr_Y : ζ₀ - r • ζ₀' ∈ Y := by
        rw [mem_elmSubspace_iff]
        refine ⟨?_, Submodule.sub_mem _ hConsist.1 (Submodule.smul_mem _ r hζ₀'_mem)⟩
        rw [inner_sub_right, real_inner_smul_right]
        dsimp [r]
        rw [div_mul_cancel₀ _ (ne_of_gt hStar'_pos), sub_self]
      have hf'_diff : ⟪(f' : X), ζ₀ - r • ζ₀'⟫_ℝ = 0 :=
        (mem_annihilatorSubspace_iff.mp f'.2) _ hr_Y
      rw [inner_sub_right, real_inner_smul_right] at hf'_diff
      have hf'_ζ₀_pos : 0 < ⟪(f' : X), ζ₀⟫_ℝ := by
        have heq : ⟪(f' : X), ζ₀⟫_ℝ = r * ⟪(f' : X), ζ₀'⟫_ℝ := sub_eq_zero.mp hf'_diff
        have hpos' : 0 < ⟪(f' : X), ζ₀'⟫_ℝ := by
          dsimp [f']
          rwa [inner_annihilatorQuotientDualEquiv_symm]
        rw [heq]
        exact mul_pos hr_pos hpos'
      rw [hf'_smul, real_inner_smul_left] at hf'_ζ₀_pos
      exact pos_of_mul_pos_left hf'_ζ₀_pos (le_of_lt hConsist.2.1)
    have hf'_sub : f' = c • f := by
      ext
      exact hf'_smul
    refine ⟨c, hc_pos, ?_⟩
    rw [← hf'_eq, hf'_sub, map_smul]
  · rintro ⟨Λ, hΛCone, ⟨ζ₀, hζ₀_mem, hΛ_pos, hStar_pos⟩, hUniqPos⟩
    let f : annihilatorSubspace Y := (annihilatorQuotientDualEquiv Y).symm Λ
    have hf_eq : annihilatorQuotientDualEquiv Y f = Λ :=
      LinearIsometryEquiv.apply_symm_apply _ Λ
    have hCone : (f : X) ∈ normalConeAt (S uStar) K := by
      apply (mem_normalConeAt_iff_annihilatorQuotientDualEquiv_mem Y f (S uStar) K).mpr
      rwa [hf_eq]
    have hCompat : IsCompatibleMultiplier S lamStar (f : X) :=
      isCompatibleMultiplier_of_quotient_consistent hζ₀_mem hΛ_pos hStar_pos
    have hConsist : IsConsistentMultiplier S lamStar (f : X) ζ₀ := by
      rw [isConsistentMultiplier_iff]
      refine ⟨hζ₀_mem, ?_, hStar_pos⟩
      dsimp [f]
      rwa [inner_annihilatorQuotientDualEquiv_symm]
    refine ⟨(f : X), hCone, ⟨ζ₀, hCompat, hConsist⟩, ?_⟩
    rintro lamHat hHatCone ⟨ζ₀', hHatCompat, hHatConsist⟩
    have hHatAnn : lamHat ∈ annihilatorSubspace Y :=
      mem_annihilatorSubspace_elmSubspace_of_isCompatibleMultiplier hHatCompat
    let f' : annihilatorSubspace Y := ⟨lamHat, hHatAnn⟩
    let Λ' := annihilatorQuotientDualEquiv Y f'
    have hΛ'Cone : Λ' ∈ quotientNormalCone Y (S uStar) K :=
      (mem_normalConeAt_iff_annihilatorQuotientDualEquiv_mem Y f' (S uStar) K).mp hHatCone
    rw [isConsistentMultiplier_iff] at hHatConsist
    have hΛ'_pos : 0 < Λ' (Y.mkQ ζ₀') := by
      change 0 < annihilatorQuotientDualEquiv Y f' (Y.mkQ ζ₀')
      rw [annihilatorQuotientDualEquiv_apply]
      exact hHatConsist.2.1
    obtain ⟨c, hc_pos, hΛ'_eq⟩ :=
      hUniqPos Λ' hΛ'Cone ⟨ζ₀', hHatConsist.1, hΛ'_pos, hHatConsist.2.2⟩
    have hf'_eq_smul : f' = c • f := by
      apply (annihilatorQuotientDualEquiv Y).injective
      rw [map_smul, hf_eq]
      exact hΛ'_eq
    have hHat_smul : lamHat = c • (f : X) := congr_arg Subtype.val hf'_eq_smul
    rw [hHat_smul]
    ext z
    simp [mem_orthKer_iff, real_inner_smul_left, mul_eq_zero, ne_of_gt hc_pos]

end QuotientProperMultipliers

section QuotientInterior

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Openness of the canonical quotient projection `Y.mkQ : X → X ⧸ Y` implies that the quotient
image of `interior K` is contained in the interior of `Y.mkQ '' K`. -/
theorem quotient_mkQ_image_interior_subset (Y : Submodule ℝ X) (K : Set X) :
    Y.mkQ '' interior K ⊆ interior (Y.mkQ '' K) :=
  (QuotientAddGroup.isOpenMap_coe : IsOpenMap (Y.mkQ : X → X ⧸ Y)).image_interior_subset K

/-- If `K` has nonempty interior in `X`, then its quotient image `Y.mkQ '' K` has nonempty
interior in `X ⧸ Y`. -/
theorem quotient_mkQ_image_interior_nonempty_of_interior_nonempty (Y : Submodule ℝ X)
    {K : Set X} (hK : (interior K).Nonempty) :
    (interior (Y.mkQ '' K)).Nonempty :=
  (hK.image Y.mkQ).mono (quotient_mkQ_image_interior_subset Y K)

/-- Concrete witness on `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) showing that the converse fails:
there exist a closed subspace `Y` and a nonempty closed convex set `K` such that
`interior (Y.mkQ '' K)` is nonempty while `interior K` is empty. -/
theorem exists_quotient_image_interior_nonempty_of_interior_empty :
    ∃ (Y : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (K : Set (EuclideanSpace ℝ (Fin 2))),
      IsClosed (Y : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsClosed K ∧ Convex ℝ K ∧ K.Nonempty ∧
      (interior (Y.mkQ '' K)).Nonempty ∧ ¬ (interior K).Nonempty := by
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E := PiLp.single 2 0 (1 : ℝ)
  let e₁ : E := PiLp.single 2 1 (1 : ℝ)
  let Y : Submodule ℝ E := Submodule.span ℝ {e₀}
  let Ksub : Submodule ℝ E := Submodule.span ℝ {e₁}
  let K : Set E := (Ksub : Set E)
  have hImgUniv : Y.mkQ '' K = Set.univ := by
    ext q
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective Y q
    refine ⟨(v 1) • e₁, Ksub.smul_mem (v 1) (Submodule.mem_span_singleton_self e₁), ?_⟩
    rw [Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hv_eq : (v 1) • e₁ - v = -(v 0) • e₀ := by
      ext i
      dsimp [e₀, e₁]
      rw [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
        Pi.smul_apply, PiLp.single_apply, PiLp.single_apply]
      fin_cases i <;> simp
    rw [hv_eq]
    exact Y.smul_mem (-(v 0)) (Submodule.mem_span_singleton_self e₀)
  have hQInt : (interior (Y.mkQ '' K)).Nonempty := by
    rw [hImgUniv, interior_univ]
    exact ⟨0, Set.mem_univ 0⟩
  have hKIntEmpty : ¬ (interior K).Nonempty := by
    rintro ⟨x, hx⟩
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (interior_subset hx)
    let y : E := t • e₁ + (r / 2) • e₀
    have hy_ball : y ∈ Metric.ball (t • e₁) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : y - t • e₁ = (r / 2) • e₀ := by dsimp [y]; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity),
        PiLp.norm_single, norm_one, mul_one]
      linarith
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hball hy_ball)
    have h0 : (s • e₁).ofLp 0 = y.ofLp 0 := congr_arg (fun v : E ↦ v.ofLp 0) hs
    have hy0 : y.ofLp 0 = r / 2 := by
      dsimp [y, e₀, e₁]
      rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, PiLp.single_apply, PiLp.single_apply]
      simp
    have hs0 : (s • e₁).ofLp 0 = 0 := by
      dsimp [e₁]
      rw [WithLp.ofLp_smul, Pi.smul_apply, PiLp.single_apply]
      simp
    linarith
  exact ⟨Y, K, Y.isClosed_of_finiteDimensional, Ksub.isClosed_of_finiteDimensional, Ksub.convex,
    ⟨0, Ksub.zero_mem⟩, hQInt, hKIntEmpty⟩

end QuotientInterior

end

end

end Papers.arxiv_2306_03261
