module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Porumbel, "Semidefinite Programming
   by Projective Cutting Planes", arXiv:2311.09365 (v1), https://arxiv.org/abs/2311.09365.
   Original paper copyright (c) 2023 Daniel Porumbel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Papers.arxiv_2311_09365.CongruenceDefs
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Column-Image Congruence, Spectral Ray Projection, and Cholesky Projection

Column-image characterizations (Property 1), rectangular congruent-expansion invariance and
first-hit lifting (Property 2), identity-base spectral ray projection with first- and
second-minimum-eigenvalue cuts (Remark 4), and positive-definite Cholesky ray projection (Case A)
from Daniel Porumbel, *Semidefinite Programming by Projective Cutting Planes*
(`arXiv:2311.09365v1`, Section 3 & Appendix Remark 4), strictly inside
`namespace Papers.arxiv_2311_09365`.

## Main declarations

* `Papers.arxiv_2311_09365.inColumnImage_refl`, `Papers.arxiv_2311_09365.InColumnImage.trans`,
  `Papers.arxiv_2311_09365.inColumnImage_iff_vecMul`,
  `Papers.arxiv_2311_09365.inColumnImage_iff_ker_le`,
  `Papers.arxiv_2311_09365.inColumnImage_of_isUnit_det`,
  `Papers.arxiv_2311_09365.inColumnImage_of_posDef`: Property 1 column-image characterizations.
* `Papers.arxiv_2311_09365.surjective_transpose_mulVec_of_injective_mulVec`,
  `Papers.arxiv_2311_09365.posSemidef_mul_mul_transpose_iff`,
  `Papers.arxiv_2311_09365.IsCongruentExpansion.posSemidef_iff`,
  `Papers.arxiv_2311_09365.sdpRaySet_eq_of_congruent`,
  `Papers.arxiv_2311_09365.IsFirstHitVec.of_transpose_mulVec_eq`,
  `Papers.arxiv_2311_09365.IsFirstHitVec.exists_lift`: Property 2 congruent-expansion invariance
  and first-hit lifting.
* `Papers.arxiv_2311_09365.smallestEigenvalue`,
  `Papers.arxiv_2311_09365.posSemidef_one_add_smul_iff_smallestEigenvalue`,
  `Papers.arxiv_2311_09365.isMaxSdpStep_one_of_smallestEigenvalue_neg`,
  `Papers.arxiv_2311_09365.exists_orthonormal_first_and_second_hit_one`,
  `Papers.arxiv_2311_09365.exists_linearIndependent_first_and_second_hit_congruent`: identity-base
  spectral ray projection and first/second-hit cuts.
* `Papers.arxiv_2311_09365.choleskyFactor`, `Papers.arxiv_2311_09365.choleskyReducedDir`,
  `Papers.arxiv_2311_09365.isUnboundedSdpRay_of_posDef_smallestEigenvalue_nonneg`,
  `Papers.arxiv_2311_09365.isMaxSdpStep_of_posDef_smallestEigenvalue_neg`,
  `Papers.arxiv_2311_09365.isFirstHitVec_cholesky_lift`: Case A Cholesky ray projection.

## Source correspondence

* Section 3, Property 1: `inColumnImage_iff_vecMul`,
  `inColumnImage_iff_ker_le`, `inColumnImage_of_isUnit_det`, `inColumnImage_of_posDef`.
* Section 3, Property 2:
  `surjective_transpose_mulVec_of_injective_mulVec`, `IsCongruentExpansion.posSemidef_iff`,
  `sdpRaySet_eq_of_congruent`, `IsFirstHitVec.of_transpose_mulVec_eq`,
  `IsFirstHitVec.exists_lift`.
* Section 3 (`\eqref{eqmaxt3}`, `\eqref{eqmaxtb}`) & Appendix Remark 4:
  `smallestEigenvalue`, `posSemidef_one_add_smul_iff_smallestEigenvalue`,
  `isMaxSdpStep_one_of_smallestEigenvalue_neg`, `exists_orthonormal_first_and_second_hit_one`,
  `exists_linearIndependent_first_and_second_hit_congruent`.
* Section 3, Case A (`\eqref{eqmaxt2}`–`\eqref{eqmaxt3}`): `choleskyFactor`, `choleskyReducedDir`,
  `isUnboundedSdpRay_of_posDef_smallestEigenvalue_nonneg`,
  `isMaxSdpStep_of_posDef_smallestEigenvalue_neg`, `isFirstHitVec_cholesky_lift`,
  `exists_firstHitVec_cholesky_of_smallestEigenvalue_neg`.

## Formalization Notes

None in the results formalized in this module.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2311_09365

open Matrix

/-! ### 1. Fredholm alternative helper and column-image characterizations (Property 1) -/

section FredholmHelper

/-- Fredholm range/kernel duality on finite real vector spaces. -/
theorem exists_mulVec_eq_iff_forall_transpose_mulVec_eq_zero {m n : Type*}
    [Fintype m] [Fintype n] (A : Matrix m n ℝ) (y : m → ℝ) :
    (∃ x : n → ℝ, A *ᵥ x = y) ↔ ∀ z : m → ℝ, Aᵀ *ᵥ z = 0 → z ⬝ᵥ y = 0 := by
  refine ⟨fun ⟨x, hx⟩ z hz ↦ ?_, fun hz ↦ ?_⟩
  · rw [← hx, dotProduct_mulVec, ← mulVec_transpose, hz, zero_dotProduct]
  · let T : (n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ m :=
      (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.toLinearMap.comp A.mulVecLin
    let S : Submodule ℝ (EuclideanSpace ℝ m) := LinearMap.range T
    let yLp : EuclideanSpace ℝ m := WithLp.toLp 2 y
    let p : EuclideanSpace ℝ m := S.starProjection yLp
    have hp : p ∈ S := S.starProjection_apply_mem yLp
    let r : EuclideanSpace ℝ m := yLp - p
    have hr_orth : r ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal yLp
    have hAt : Aᵀ *ᵥ r.ofLp = 0 := by
      refine dotProduct_self_eq_zero.mp ?_
      have h0 : ⟪T (Aᵀ *ᵥ r.ofLp), r⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal S r).mp hr_orth _ (LinearMap.mem_range_self T _)
      have h1 : ⟪T (Aᵀ *ᵥ r.ofLp), r⟫_ℝ = (Aᵀ *ᵥ r.ofLp) ⬝ᵥ (Aᵀ *ᵥ r.ofLp) := by
        calc ⟪T (Aᵀ *ᵥ r.ofLp), r⟫_ℝ = r.ofLp ⬝ᵥ (A *ᵥ (Aᵀ *ᵥ r.ofLp)) := by
              simp [T, PiLp.inner_apply, dotProduct]
          _ = (Aᵀ *ᵥ r.ofLp) ⬝ᵥ (Aᵀ *ᵥ r.ofLp) := by rw [dotProduct_mulVec, ← mulVec_transpose]
      linarith
    have hyr : ⟪yLp, r⟫_ℝ = 0 := by
      simpa [yLp, PiLp.inner_apply, dotProduct, mul_comm] using hz r.ofLp hAt
    have hpr : ⟪p, r⟫_ℝ = 0 := (Submodule.mem_orthogonal S r).mp hr_orth p hp
    have hrr : ⟪r, r⟫_ℝ = 0 := by rw [inner_sub_left yLp p r, hyr, hpr, sub_self]
    obtain ⟨x, hx⟩ := hp
    exact ⟨x, congrArg WithLp.ofLp (hx.trans (sub_eq_zero.mp (inner_self_eq_zero.mp hrr)).symm)⟩

/-- Matrix extensionality from agreement of `mulVec`. -/
theorem ext_of_mulVec_eq {m n : Type*} [Fintype n] {A B : Matrix m n ℝ}
    (h : ∀ x : n → ℝ, A *ᵥ x = B *ᵥ x) : A = B := by
  classical ext i j; simpa using congrFun (h (Pi.single j 1)) i

end FredholmHelper

section ColumnImage

variable {n : Type*} [Fintype n]

/-- Every square matrix belongs to its own column image. -/
@[simp] theorem inColumnImage_refl (X : Matrix n n ℝ) : InColumnImage X X := by
  rw [inColumnImage_def]

/-- Transitivity of column-image inclusion (`range Z ≤ range Y ≤ range X`). -/
theorem InColumnImage.trans {X Y Z : Matrix n n ℝ}
    (hXY : InColumnImage X Y) (hYZ : InColumnImage Y Z) : InColumnImage X Z := by
  rw [inColumnImage_def] at hXY hYZ ⊢; exact hYZ.trans hXY

/-- The zero matrix belongs to the column image of any matrix `X`. -/
@[simp] theorem inColumnImage_zero_right (X : Matrix n n ℝ) : InColumnImage X 0 := by
  rw [inColumnImage_iff]; exact fun _ ↦ ⟨0, by simp⟩

/-- A matrix `D` belongs to the column image of `0` if and only if `D = 0`. -/
@[simp] theorem inColumnImage_zero_left_iff {D : Matrix n n ℝ} : InColumnImage 0 D ↔ D = 0 := by
  refine ⟨fun h ↦ ext_of_mulVec_eq fun v ↦ ?_, fun h ↦ h ▸ inColumnImage_refl 0⟩
  obtain ⟨u, hu⟩ := inColumnImage_iff.mp h v; simpa using hu.symm

/-- Row-image characterization of `InColumnImage` for symmetric matrices `X` and `D`. -/
theorem inColumnImage_iff_vecMul {X D : Matrix n n ℝ} (hX : X.IsSymm) (hD : D.IsSymm) :
    InColumnImage X D ↔ ∀ v : n → ℝ, ∃ u : n → ℝ, u ᵥ* X = v ᵥ* D := by
  rw [inColumnImage_iff]; exact forall_congr' fun _ ↦ exists_congr fun _ ↦ by
    rw [← mulVec_transpose, ← mulVec_transpose, hX.eq, hD.eq]

/-- Null-space inclusion characterization of `InColumnImage` for symmetric `X` and `D`. -/
theorem inColumnImage_iff_ker_le {X D : Matrix n n ℝ} (hX : X.IsSymm) (hD : D.IsSymm) :
    InColumnImage X D ↔ ∀ d : n → ℝ, X *ᵥ d = 0 → D *ᵥ d = 0 := by
  rw [inColumnImage_iff]; refine ⟨fun h d hd ↦ ?_, fun hker v ↦ ?_⟩
  · obtain ⟨u, hu⟩ := h (D *ᵥ d); refine dotProduct_self_eq_zero.mp ?_
    calc (D *ᵥ d) ⬝ᵥ (D *ᵥ d) = d ⬝ᵥ (D *ᵥ (D *ᵥ d)) := by
            rw [dotProduct_mulVec, ← mulVec_transpose, hD.eq, dotProduct_comm]
      _ = (X *ᵥ d) ⬝ᵥ u := by rw [← hu, dotProduct_mulVec, ← mulVec_transpose, hX.eq]
      _ = 0 := by rw [hd, zero_dotProduct]
  · rw [exists_mulVec_eq_iff_forall_transpose_mulVec_eq_zero]
    intro z hz; rw [hX.eq] at hz
    rw [dotProduct_mulVec, ← mulVec_transpose, hD.eq, hker z hz, zero_dotProduct]

/-- Any nonsingular square matrix `X` (`IsUnit X.det`) contains every `D` in its column image. -/
theorem inColumnImage_of_isUnit_det [DecidableEq n] {X : Matrix n n ℝ} (hX : IsUnit X.det)
    (D : Matrix n n ℝ) : InColumnImage X D := by
  rw [inColumnImage_iff]
  exact fun v ↦ ⟨X⁻¹ *ᵥ (D *ᵥ v), by rw [mulVec_mulVec, mul_nonsing_inv X hX, one_mulVec]⟩

/-- Any positive-definite matrix `X` contains every matrix `D` in its column image. -/
theorem inColumnImage_of_posDef {X : Matrix n n ℝ} (hX : X.PosDef) (D : Matrix n n ℝ) :
    InColumnImage X D := by
  classical exact inColumnImage_of_isUnit_det (isUnit_iff_ne_zero.mpr hX.det_pos.ne') D

end ColumnImage

/-! ### 2. Congruent expansions, positive-semidefinite equivalence, and first-hit lifting -/

section CongruentExpansion

section FintypeBoth

variable {r n' : Type*} [Fintype r] [Fintype n']

/-- If `M.mulVec` is injective on finite real spaces, then `Mᵀ.mulVec` is surjective. -/
theorem surjective_transpose_mulVec_of_injective_mulVec {M : Matrix n' r ℝ}
    (hM : Function.Injective M.mulVec) : Function.Surjective Mᵀ.mulVec := by
  intro u; rw [exists_mulVec_eq_iff_forall_transpose_mulVec_eq_zero]
  intro z hz; rw [transpose_transpose] at hz
  have hz0 : z = 0 := hM (by simpa using hz); simp [hz0]

private lemma dotProduct_mul_mul_transpose_mulVec (M : Matrix n' r ℝ) (A : Matrix r r ℝ)
    (v₁ v₂ : n' → ℝ) :
    v₁ ⬝ᵥ ((M * A * Mᵀ) *ᵥ v₂) = (Mᵀ *ᵥ v₁) ⬝ᵥ (A *ᵥ (Mᵀ *ᵥ v₂)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

/-- Rank-one Frobenius inner product pull-back under matrix congruence `M * A * Mᵀ`. -/
theorem frobInner_mul_mul_transpose_vecMulVec_self (M : Matrix n' r ℝ) (A : Matrix r r ℝ)
    (v : n' → ℝ) :
    frobInner (M * A * Mᵀ) (vecMulVec v v) = frobInner A (vecMulVec (Mᵀ *ᵥ v) (Mᵀ *ᵥ v)) := by
  rw [frobInner_vecMulVec_self, frobInner_vecMulVec_self, dotProduct_mul_mul_transpose_mulVec]

/-- Lifting a first-hit vector `u` of `(X, D)` across `X' = M * X * Mᵀ`, `D' = M * D * Mᵀ` via
`Mᵀ *ᵥ v = u`. -/
theorem IsFirstHitVec.of_transpose_mulVec_eq {M : Matrix n' r ℝ} {X D : Matrix r r ℝ}
    {X' D' : Matrix n' n' ℝ} {tStar : ℝ} {u : r → ℝ} {v : n' → ℝ}
    (hu : IsFirstHitVec X D tStar u) (hX' : X' = M * X * Mᵀ) (hD' : D' = M * D * Mᵀ)
    (hv : Mᵀ *ᵥ v = u) : IsFirstHitVec X' D' tStar v := by
  have hpencil : X' + tStar • D' = M * (X + tStar • D) * Mᵀ := by
    rw [hX', hD', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [isFirstHitVec_iff] at hu ⊢
  rwa [hpencil, hD', frobInner_mul_mul_transpose_vecMulVec_self,
    frobInner_mul_mul_transpose_vecMulVec_self, hv]

/-- Existence of a lifted first-hit vector `v` solving `Mᵀ *ᵥ v = u` when `M.mulVec` is
injective. -/
theorem IsFirstHitVec.exists_lift {M : Matrix n' r ℝ} (hM : Function.Injective M.mulVec)
    {X D : Matrix r r ℝ} {X' D' : Matrix n' n' ℝ} {tStar : ℝ} {u : r → ℝ}
    (hu : IsFirstHitVec X D tStar u) (hX' : X' = M * X * Mᵀ) (hD' : D' = M * D * Mᵀ) :
    ∃ v : n' → ℝ, Mᵀ *ᵥ v = u ∧ IsFirstHitVec X' D' tStar v := by
  obtain ⟨v, hv⟩ := surjective_transpose_mulVec_of_injective_mulVec hM u
  exact ⟨v, hv, hu.of_transpose_mulVec_eq hX' hD' hv⟩

end FintypeBoth

section FiniteOuter

variable {r n' : Type*} [Fintype r] [Finite n']

/-- Congruence `A ↦ M * A * Mᵀ` is injective whenever `M.mulVec` is injective. -/
theorem mul_mul_transpose_inj_of_injective_mulVec {M : Matrix n' r ℝ}
    (hM : Function.Injective M.mulVec) {A B : Matrix r r ℝ} (h : M * A * Mᵀ = M * B * Mᵀ) :
    A = B := by
  let _ : Fintype n' := Fintype.ofFinite n'
  refine ext_of_mulVec_eq fun u ↦ ?_
  obtain ⟨v, rfl⟩ := surjective_transpose_mulVec_of_injective_mulVec hM u; apply hM
  calc M *ᵥ (A *ᵥ (Mᵀ *ᵥ v)) = (M * A * Mᵀ) *ᵥ v := by
          rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    _ = M *ᵥ (B *ᵥ (Mᵀ *ᵥ v)) := by rw [h, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]

/-- Under an injective-`mulVec` congruence `M * X * Mᵀ`, symmetry is preserved and reflected. -/
theorem isSymm_mul_mul_transpose_iff {M : Matrix n' r ℝ} (hM : Function.Injective M.mulVec)
    {X : Matrix r r ℝ} : (M * X * Mᵀ).IsSymm ↔ X.IsSymm := by
  refine ⟨fun h ↦ mul_mul_transpose_inj_of_injective_mulVec hM ?_, fun h ↦ ?_⟩
  · simpa [Matrix.transpose_mul, Matrix.mul_assoc] using h.eq
  · simp [IsSymm, Matrix.transpose_mul, Matrix.mul_assoc, h.eq]

/-- Under an injective-`mulVec` congruence `M * X * Mᵀ`, positive semidefiniteness is preserved and
reflected without assuming symmetry of `X` a priori. -/
theorem posSemidef_mul_mul_transpose_iff {M : Matrix n' r ℝ} (hM : Function.Injective M.mulVec)
    {X : Matrix r r ℝ} : (M * X * Mᵀ).PosSemidef ↔ X.PosSemidef := by
  let _ : Fintype n' := Fintype.ofFinite n'
  refine ⟨fun hpsd' ↦ ?_, fun hpsd ↦ ?_⟩
  · have hsymm : X.IsSymm :=
      (isSymm_mul_mul_transpose_iff hM).mp (isHermitian_iff_isSymm.mp hpsd'.isHermitian)
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsymm) fun u ↦ ?_
    obtain ⟨v, rfl⟩ := surjective_transpose_mulVec_of_injective_mulVec hM u
    simpa [star_trivial, dotProduct_mul_mul_transpose_mulVec] using
      hpsd'.dotProduct_mulVec_nonneg v
  · simpa [conjTranspose_eq_transpose_of_trivial] using hpsd.mul_mul_conjTranspose_same M

/-- Two matrices related by `IsCongruentExpansion` have identical positive-semidefinite status. -/
theorem IsCongruentExpansion.posSemidef_iff {X : Matrix r r ℝ} {X' : Matrix n' n' ℝ}
    (h : IsCongruentExpansion X X') : X.PosSemidef ↔ X'.PosSemidef := by
  obtain ⟨M, hM, rfl⟩ := isCongruentExpansion_iff.mp h
  exact (posSemidef_mul_mul_transpose_iff hM).symm

/-- Congruent transformation of `(X, D)` by full-column-rank `M` leaves `sdpRaySet` unchanged. -/
theorem sdpRaySet_eq_of_congruent {M : Matrix n' r ℝ} (hM : Function.Injective M.mulVec)
    {X D : Matrix r r ℝ} {X' D' : Matrix n' n' ℝ}
    (hX' : X' = M * X * Mᵀ) (hD' : D' = M * D * Mᵀ) : sdpRaySet X' D' = sdpRaySet X D := by
  ext t
  have hpencil : X' + t • D' = M * (X + t • D) * Mᵀ := by
    rw [hX', hD', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [mem_sdpRaySet_iff, mem_sdpRaySet_iff, hpencil]; exact posSemidef_mul_mul_transpose_iff hM

/-- Congruent transformation of `(X, D)` by full-column-rank `M` preserves `IsMaxSdpStep`. -/
theorem isMaxSdpStep_iff_of_congruent {M : Matrix n' r ℝ} (hM : Function.Injective M.mulVec)
    {X D : Matrix r r ℝ} {X' D' : Matrix n' n' ℝ}
    (hX' : X' = M * X * Mᵀ) (hD' : D' = M * D * Mᵀ) {tStar : ℝ} :
    IsMaxSdpStep X' D' tStar ↔ IsMaxSdpStep X D tStar := by
  rw [isMaxSdpStep_def, isMaxSdpStep_def, sdpRaySet_eq_of_congruent hM hX' hD']

/-- Congruent transformation of `(X, D)` by full-column-rank `M` preserves `IsUnboundedSdpRay`. -/
theorem isUnboundedSdpRay_iff_of_congruent {M : Matrix n' r ℝ} (hM : Function.Injective M.mulVec)
    {X D : Matrix r r ℝ} {X' D' : Matrix n' n' ℝ}
    (hX' : X' = M * X * Mᵀ) (hD' : D' = M * D * Mᵀ) :
    IsUnboundedSdpRay X' D' ↔ IsUnboundedSdpRay X D := by
  simp only [isUnboundedSdpRay_iff, ← mem_sdpRaySet_iff, sdpRaySet_eq_of_congruent hM hX' hD']

end FiniteOuter

end CongruentExpansion

/-! ### 3. Minimum eigenvalue, identity-base spectral ray projection, and second-hit cuts -/

section SpectralProjection

section GeneralFintype

variable {r : Type*} [Fintype r] [DecidableEq r]

private lemma eigenvectorBasis_dotProduct_self {S : Matrix r r ℝ} (hS : S.IsHermitian) (i : r) :
    (hS.eigenvectorBasis i : r → ℝ) ⬝ᵥ ⇑(hS.eigenvectorBasis i) = 1 := by
  have h : ‖hS.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hS.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [PiLp.norm_sq_eq_of_L2] at h; simpa [dotProduct, sq] using h

private lemma dotProduct_self_eq_spectral_sum {S : Matrix r r ℝ} (hS : S.IsHermitian)
    (w : r → ℝ) :
    w ⬝ᵥ w = ∑ i : r, ((star (hS.eigenvectorUnitary : Matrix r r ℝ) *ᵥ w) i) ^ 2 := by
  have hUs : (star (hS.eigenvectorUnitary : Matrix r r ℝ))ᵀ = hS.eigenvectorUnitary := by
    simp [Matrix.star_eq_conjTranspose]
  have h1 : (star (hS.eigenvectorUnitary : Matrix r r ℝ) *ᵥ w) ⬝ᵥ
      (star (hS.eigenvectorUnitary : Matrix r r ℝ) *ᵥ w) = w ⬝ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hUs, mulVec_mulVec, ← Unitary.coe_star,
      Unitary.coe_mul_star_self, one_mulVec]
  simpa [dotProduct, sq] using h1.symm

private lemma dotProduct_mulVec_eq_spectral_sum {S : Matrix r r ℝ} (hS : S.IsHermitian)
    (w : r → ℝ) :
    w ⬝ᵥ (S *ᵥ w) =
      ∑ i : r, hS.eigenvalues i * ((star (hS.eigenvectorUnitary : Matrix r r ℝ) *ᵥ w) i) ^ 2 := by
  have hspec : S = (hS.eigenvectorUnitary : Matrix r r ℝ) * diagonal hS.eigenvalues *
      star (hS.eigenvectorUnitary : Matrix r r ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using hS.spectral_theorem
  have hUs : (hS.eigenvectorUnitary : Matrix r r ℝ)ᵀ =
      star (hS.eigenvectorUnitary : Matrix r r ℝ) := by simp [Matrix.star_eq_conjTranspose]
  conv_lhs => rw [hspec]
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    hUs]; simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]

/-- Spectral characterization of positive semidefiniteness for `1 + t • D'`. -/
theorem posSemidef_one_add_smul_iff_eigenvalues {D' : Matrix r r ℝ} (hD' : D'.IsHermitian)
    (t : ℝ) : (1 + t • D').PosSemidef ↔ ∀ i : r, 0 ≤ 1 + t * hD'.eigenvalues i := by
  refine ⟨fun hpsd i ↦ ?_, fun heig ↦ ?_⟩
  · let u : r → ℝ := ⇑(hD'.eigenvectorBasis i)
    have hmul : (1 + t • D') *ᵥ u = (1 + t * hD'.eigenvalues i) • u := by
      rw [add_mulVec, one_mulVec, smul_mulVec, hD'.mulVec_eigenvectorBasis, smul_smul, add_smul,
        one_smul]
    have hnn : 0 ≤ u ⬝ᵥ ((1 + t • D') *ᵥ u) := by simpa using hpsd.dotProduct_mulVec_nonneg u
    rwa [hmul, dotProduct_smul, smul_eq_mul, eigenvectorBasis_dotProduct_self hD' i, mul_one] at hnn
  · refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (isSymm_one.add (hD'.isSymm.smul t))) fun w ↦ ?_
    have hexp : star w ⬝ᵥ ((1 + t • D') *ᵥ w) =
        ∑ i : r, (1 + t * hD'.eigenvalues i) *
          ((star (hD'.eigenvectorUnitary : Matrix r r ℝ) *ᵥ w) i) ^ 2 := by
      simp only [star_trivial, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      rw [dotProduct_self_eq_spectral_sum hD' w, dotProduct_mulVec_eq_spectral_sum hD' w,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (heig i) (sq_nonneg _)

/-- Any eigenvector `u` of `D'` with eigenvalue `lam < 0` lies in `ker (1 + (-lam⁻¹) • D')`. -/
theorem one_add_neg_inv_smul_mulVec_eq_zero_of_eigenvector {D' : Matrix r r ℝ} {u : r → ℝ}
    {lam : ℝ} (hlam : lam < 0) (hu_eig : D' *ᵥ u = lam • u) :
    (1 + (-lam⁻¹) • D') *ᵥ u = 0 := by
  have h0 : 1 + (-lam⁻¹) * lam = 0 := by rw [neg_mul, inv_mul_cancel₀ hlam.ne, add_neg_cancel]
  rw [add_mulVec, one_mulVec, smul_mulVec, hu_eig, smul_smul]
  simpa [add_smul, one_smul] using congrArg (· • u) h0

/-- Any unit eigenvector `u` of `D'` with eigenvalue `lam < 0` is a first-hit cut vector for
`(1, D')` at step `-lam⁻¹`. -/
theorem isFirstHitVec_one_of_neg_eigenvector {D' : Matrix r r ℝ} {u : r → ℝ} {lam : ℝ}
    (hlam : lam < 0) (hu_norm : u ⬝ᵥ u = 1) (hu_eig : D' *ᵥ u = lam • u) :
    IsFirstHitVec 1 D' (-lam⁻¹) u := by
  rw [isFirstHitVec_iff, frobInner_vecMulVec_self, frobInner_vecMulVec_self,
    one_add_neg_inv_smul_mulVec_eq_zero_of_eigenvector hlam hu_eig, dotProduct_zero]
  refine ⟨rfl, ?_⟩; rw [hu_eig, dotProduct_smul, smul_eq_mul, hu_norm, mul_one]; exact hlam

/-- Lifting two orthonormal eigenvectors `u₁, u₂` via `Mᵀ *ᵥ v₁ = u₁` and `Mᵀ *ᵥ v₂ = u₂` across
`X = M * 1 * Mᵀ` and `D = M * D' * Mᵀ` produces two linearly independent hit vectors `v₁, v₂`. -/
theorem linearIndependent_first_and_second_hit_of_transpose_mulVec_eq {n' : Type*} [Fintype n']
    {M : Matrix n' r ℝ} {X D : Matrix n' n' ℝ} {D' : Matrix r r ℝ}
    (hX : X = M * (1 : Matrix r r ℝ) * Mᵀ) (hD : D = M * D' * Mᵀ)
    {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ < 0) (hlam₂ : lam₂ < 0)
    {u₁ u₂ : r → ℝ} (hu₁ : u₁ ⬝ᵥ u₁ = 1) (hu₂ : u₂ ⬝ᵥ u₂ = 1) (hu₁₂ : u₁ ⬝ᵥ u₂ = 0)
    (heig₁ : D' *ᵥ u₁ = lam₁ • u₁) (heig₂ : D' *ᵥ u₂ = lam₂ • u₂)
    {v₁ v₂ : n' → ℝ} (hv₁ : Mᵀ *ᵥ v₁ = u₁) (hv₂ : Mᵀ *ᵥ v₂ = u₂) :
    v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ (∀ a b : ℝ, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0) ∧
      frobInner D (vecMulVec v₁ v₁) < 0 ∧ frobInner D (vecMulVec v₂ v₂) < 0 ∧
      IsFirstHitVec X D (-lam₁⁻¹) v₁ ∧ IsFirstHitVec X D (-lam₂⁻¹) v₂ := by
  have hhit₁ := (isFirstHitVec_one_of_neg_eigenvector hlam₁ hu₁ heig₁).of_transpose_mulVec_eq
    hX hD hv₁
  have hhit₂ := (isFirstHitVec_one_of_neg_eigenvector hlam₂ hu₂ heig₂).of_transpose_mulVec_eq
    hX hD hv₂
  refine ⟨hhit₁.ne_zero, hhit₂.ne_zero, fun a b hab ↦ ?_, hhit₁.2, hhit₂.2, hhit₁, hhit₂⟩
  have hMu : a • u₁ + b • u₂ = 0 := by
    rw [← hv₁, ← hv₂, ← mulVec_smul, ← mulVec_smul, ← mulVec_add, hab, mulVec_zero]
  have ha : a = 0 := by
    simpa [dotProduct_add, dotProduct_smul, hu₁, hu₁₂] using congrArg (u₁ ⬝ᵥ ·) hMu
  have hu₂₁ : u₂ ⬝ᵥ u₁ = 0 := by rwa [dotProduct_comm]
  exact ⟨ha, by simpa [dotProduct_add, dotProduct_smul, hu₂₁, hu₂] using congrArg (u₂ ⬝ᵥ ·) hMu⟩

end GeneralFintype

section NonemptyR

variable {r : Type*} [Fintype r] [DecidableEq r] [Nonempty r]

/-- Smallest eigenvalue `λ_min(S) = eigenvalues₀ (card r - 1)` of a Hermitian real matrix. -/
noncomputable def smallestEigenvalue {S : Matrix r r ℝ} (hS : S.IsHermitian) : ℝ :=
  hS.eigenvalues₀ ⟨Fintype.card r - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

theorem smallestEigenvalue_def {S : Matrix r r ℝ} (hS : S.IsHermitian) :
    smallestEigenvalue hS =
      hS.eigenvalues₀ ⟨Fintype.card r - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := rfl

/-- `smallestEigenvalue` bounds every sorted eigenvalue `eigenvalues₀ k` from below. -/
theorem smallestEigenvalue_le_eigenvalues₀ {S : Matrix r r ℝ} (hS : S.IsHermitian)
    (k : Fin (Fintype.card r)) : smallestEigenvalue hS ≤ hS.eigenvalues₀ k :=
  hS.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.le_sub_one_of_lt k.isLt))

/-- `smallestEigenvalue` bounds every indexed eigenvalue `eigenvalues i` from below. -/
theorem smallestEigenvalue_le_eigenvalues {S : Matrix r r ℝ} (hS : S.IsHermitian) (i : r) :
    smallestEigenvalue hS ≤ hS.eigenvalues i := smallestEigenvalue_le_eigenvalues₀ hS _

/-- When `2 ≤ card r`, `smallestEigenvalue` is at most `Matrix.secondSmallestEigenvalue`. -/
theorem smallestEigenvalue_le_secondSmallestEigenvalue {S : Matrix r r ℝ} (hS : S.IsHermitian)
    (hcard : 2 ≤ Fintype.card r) : smallestEigenvalue hS ≤ secondSmallestEigenvalue hS hcard := by
  rw [smallestEigenvalue_def, secondSmallestEigenvalue_def]
  exact hS.eigenvalues₀_antitone
    (Fin.le_def.mpr (show Fintype.card r - 2 ≤ Fintype.card r - 1 by omega))

/-- `smallestEigenvalue` is at most `Matrix.largestEigenvalue`. -/
theorem smallestEigenvalue_le_largestEigenvalue {S : Matrix r r ℝ} (hS : S.IsHermitian) :
    smallestEigenvalue hS ≤ largestEigenvalue hS := by
  rw [largestEigenvalue_def]; exact smallestEigenvalue_le_eigenvalues₀ hS _

/-- Lower Rayleigh quotient inequality `smallestEigenvalue hS * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S *ᵥ w)`. -/
theorem smallestEigenvalue_mul_dotProduct_self_le {S : Matrix r r ℝ} (hS : S.IsHermitian)
    (w : r → ℝ) : smallestEigenvalue hS * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S *ᵥ w) := by
  rw [dotProduct_self_eq_spectral_sum hS w, dotProduct_mulVec_eq_spectral_sum hS w, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (smallestEigenvalue_le_eigenvalues hS i) (sq_nonneg _)

/-- Existence of a unit eigenvector attaining `smallestEigenvalue`. -/
theorem exists_unit_eigenvector_smallestEigenvalue {S : Matrix r r ℝ} (hS : S.IsHermitian) :
    ∃ u : r → ℝ, u ⬝ᵥ u = 1 ∧ S *ᵥ u = smallestEigenvalue hS • u ∧
      u ⬝ᵥ (S *ᵥ u) = smallestEigenvalue hS := by
  let e : Fin (Fintype.card r) ≃ r := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card r))
  let kMin : Fin (Fintype.card r) := ⟨Fintype.card r - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let u : r → ℝ := ⇑(hS.eigenvectorBasis (e kMin))
  have heig : hS.eigenvalues (e kMin) = smallestEigenvalue hS := by
    simp [e, kMin, smallestEigenvalue_def, IsHermitian.eigenvalues]
  have hu1 : u ⬝ᵥ u = 1 := eigenvectorBasis_dotProduct_self hS (e kMin)
  have hu2 : S *ᵥ u = smallestEigenvalue hS • u := by
    simpa [u, heig] using hS.mulVec_eigenvectorBasis (e kMin)
  exact ⟨u, hu1, hu2, by rw [hu2, dotProduct_smul, smul_eq_mul, hu1, mul_one]⟩

/-- `0 ≤ smallestEigenvalue hS` holds if and only if `S` is positive semidefinite. -/
theorem smallestEigenvalue_nonneg_iff {S : Matrix r r ℝ} (hS : S.IsHermitian) :
    0 ≤ smallestEigenvalue hS ↔ S.PosSemidef := by
  refine ⟨fun h0 ↦ PosSemidef.of_dotProduct_mulVec_nonneg hS fun w ↦ ?_, fun hpsd ↦ ?_⟩
  · simpa [star_trivial] using
      (mul_nonneg h0 (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)).trans
        (smallestEigenvalue_mul_dotProduct_self_le hS w)
  · obtain ⟨u, _, _, huq⟩ := exists_unit_eigenvector_smallestEigenvalue hS
    rw [← huq]; simpa using hpsd.dotProduct_mulVec_nonneg u

/-- For `0 ≤ t`, `1 + t • D'` is positive semidefinite iff `0 ≤ 1 + t * smallestEigenvalue hD'`. -/
theorem posSemidef_one_add_smul_iff_smallestEigenvalue {D' : Matrix r r ℝ} (hD' : D'.IsHermitian)
    {t : ℝ} (ht : 0 ≤ t) : (1 + t • D').PosSemidef ↔ 0 ≤ 1 + t * smallestEigenvalue hD' := by
  rw [posSemidef_one_add_smul_iff_eigenvalues hD']
  refine ⟨fun h ↦ ?_, fun h i ↦
    by linarith [mul_le_mul_of_nonneg_left (smallestEigenvalue_le_eigenvalues hD' i) ht]⟩
  let e : Fin (Fintype.card r) ≃ r := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card r))
  let kMin : Fin (Fintype.card r) := ⟨Fintype.card r - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have heig : hD'.eigenvalues (e kMin) = smallestEigenvalue hD' := by
    simp [e, kMin, smallestEigenvalue_def, IsHermitian.eigenvalues]
  simpa [heig] using h (e kMin)

/-- If `0 ≤ smallestEigenvalue hD'`, then `IsUnboundedSdpRay 1 D'`. -/
theorem isUnboundedSdpRay_one_of_smallestEigenvalue_nonneg {D' : Matrix r r ℝ}
    (hD' : D'.IsHermitian) (h0 : 0 ≤ smallestEigenvalue hD') : IsUnboundedSdpRay 1 D' := by
  rw [isUnboundedSdpRay_iff]; intro t ht
  rw [posSemidef_one_add_smul_iff_smallestEigenvalue hD' ht]; positivity

/-- `IsUnboundedSdpRay 1 D'` holds if and only if `0 ≤ smallestEigenvalue hD'`. -/
theorem isUnboundedSdpRay_one_iff {D' : Matrix r r ℝ} (hD' : D'.IsHermitian) :
    IsUnboundedSdpRay 1 D' ↔ 0 ≤ smallestEigenvalue hD' := by
  refine ⟨fun hunb ↦ ?_, isUnboundedSdpRay_one_of_smallestEigenvalue_nonneg hD'⟩
  by_contra hlt; have hneg : smallestEigenvalue hD' < 0 := lt_of_not_ge hlt
  let t : ℝ := -(smallestEigenvalue hD')⁻¹ + 1
  have ht : 0 ≤ t := by linarith [neg_pos.mpr (inv_lt_zero.mpr hneg)]
  have hpsd := (posSemidef_one_add_smul_iff_smallestEigenvalue hD' ht).mp
    ((isUnboundedSdpRay_iff.mp hunb) t ht)
  have hval : 1 + t * smallestEigenvalue hD' = smallestEigenvalue hD' := by
    simp only [t, add_mul, one_mul, neg_mul]; rw [inv_mul_cancel₀ hneg.ne, add_neg_cancel_left]
  linarith

/-- When `smallestEigenvalue hD' < 0`, `-(smallestEigenvalue hD')⁻¹` is strictly positive. -/
theorem neg_inv_smallestEigenvalue_pos {D' : Matrix r r ℝ} {hD' : D'.IsHermitian}
    (hneg : smallestEigenvalue hD' < 0) : 0 < -(smallestEigenvalue hD')⁻¹ :=
  neg_pos.mpr (inv_lt_zero.mpr hneg)

/-- When `smallestEigenvalue hD' < 0`, any unit eigenvector `u` at `smallestEigenvalue hD'`
annihilates `1 + tStar • D'` and satisfies `IsFirstHitVec 1 D' tStar u`. -/
theorem isFirstHitVec_one_of_smallestEigenvalue_neg {D' : Matrix r r ℝ} {hD' : D'.IsHermitian}
    (hneg : smallestEigenvalue hD' < 0) {u : r → ℝ} (hu_norm : u ⬝ᵥ u = 1)
    (hu_eig : D' *ᵥ u = smallestEigenvalue hD' • u) :
    (1 + (-(smallestEigenvalue hD')⁻¹) • D') *ᵥ u = 0 ∧
      IsFirstHitVec 1 D' (-(smallestEigenvalue hD')⁻¹) u :=
  ⟨one_add_neg_inv_smul_mulVec_eq_zero_of_eigenvector hneg hu_eig,
    isFirstHitVec_one_of_neg_eigenvector hneg hu_norm hu_eig⟩

/-- When `smallestEigenvalue hD' < 0`, `-(smallestEigenvalue hD')⁻¹` achieves
`IsMaxSdpStep 1 D'`. -/
theorem isMaxSdpStep_one_of_smallestEigenvalue_neg {D' : Matrix r r ℝ} {hD' : D'.IsHermitian}
    (hneg : smallestEigenvalue hD' < 0) : IsMaxSdpStep 1 D' (-(smallestEigenvalue hD')⁻¹) := by
  have ht_pos : 0 < -(smallestEigenvalue hD')⁻¹ := neg_inv_smallestEigenvalue_pos hneg
  have hpsd : (1 + (-(smallestEigenvalue hD')⁻¹) • D').PosSemidef := by
    rw [posSemidef_one_add_smul_iff_smallestEigenvalue hD' ht_pos.le, neg_mul,
      inv_mul_cancel₀ hneg.ne, add_neg_cancel]
  obtain ⟨u, hu_norm, hu_eig, _⟩ := exists_unit_eigenvector_smallestEigenvalue hD'
  exact (isFirstHitVec_one_of_smallestEigenvalue_neg hneg hu_norm hu_eig).2.isMaxSdpStep hpsd

/-- Lifting a negative-eigenvalue first-hit eigenvector `u` across `X = M * 1 * Mᵀ`,
`D = M * D' * Mᵀ`. -/
theorem firstHit_congruent_one_of_transpose_mulVec_eq {n' : Type*} [Fintype n']
    {M : Matrix n' r ℝ} {X D : Matrix n' n' ℝ} {D' : Matrix r r ℝ} {hD' : D'.IsHermitian}
    (hX : X = M * (1 : Matrix r r ℝ) * Mᵀ) (hD : D = M * D' * Mᵀ)
    (hneg : smallestEigenvalue hD' < 0) {u : r → ℝ} (hu_norm : u ⬝ᵥ u = 1)
    (hu_eig : D' *ᵥ u = smallestEigenvalue hD' • u) {v : n' → ℝ} (hv : Mᵀ *ᵥ v = u) :
    (X + (-(smallestEigenvalue hD')⁻¹) • D) *ᵥ v = 0 ∧
      IsFirstHitVec X D (-(smallestEigenvalue hD')⁻¹) v ∧
      ∀ ε : ℝ, 0 < ε →
        frobInner (X + (-(smallestEigenvalue hD')⁻¹ + ε) • D) (vecMulVec v v) < 0 := by
  obtain ⟨hker_one, hhit_one⟩ := isFirstHitVec_one_of_smallestEigenvalue_neg hneg hu_norm hu_eig
  have hpencil : X + (-(smallestEigenvalue hD')⁻¹) • D =
      M * (1 + (-(smallestEigenvalue hD')⁻¹) • D') * Mᵀ :=
    (congrArg₂ (· + _ • ·) hX hD).trans (by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul])
  have hker : (X + (-(smallestEigenvalue hD')⁻¹) • D) *ᵥ v = 0 := by
    rw [hpencil, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hv, hker_one, mulVec_zero]
  have hhit := hhit_one.of_transpose_mulVec_eq hX hD hv
  exact ⟨hker, hhit, fun _ hε ↦ hhit.frobInner_add_pos_lt_zero hε⟩

/-- When `2 ≤ card r` and `secondSmallestEigenvalue hD' hcard < 0`, there exist two orthonormal
eigenvectors `u₁, u₂` generating ordered first- and second-hit cuts on `(1, D')`. -/
theorem exists_orthonormal_first_and_second_hit_one {D' : Matrix r r ℝ} (hD' : D'.IsHermitian)
    (hcard : 2 ≤ Fintype.card r) (hneg₂ : secondSmallestEigenvalue hD' hcard < 0) :
    ∃ u₁ u₂ : r → ℝ, u₁ ⬝ᵥ u₁ = 1 ∧ u₂ ⬝ᵥ u₂ = 1 ∧ u₁ ⬝ᵥ u₂ = 0 ∧
      D' *ᵥ u₁ = smallestEigenvalue hD' • u₁ ∧
      D' *ᵥ u₂ = secondSmallestEigenvalue hD' hcard • u₂ ∧
      -(smallestEigenvalue hD')⁻¹ ≤ -(secondSmallestEigenvalue hD' hcard)⁻¹ ∧
      IsFirstHitVec 1 D' (-(smallestEigenvalue hD')⁻¹) u₁ ∧
      IsFirstHitVec 1 D' (-(secondSmallestEigenvalue hD' hcard)⁻¹) u₂ := by
  have hle₁₂ := smallestEigenvalue_le_secondSmallestEigenvalue hD' hcard
  have hneg₁ : smallestEigenvalue hD' < 0 := hle₁₂.trans_lt hneg₂
  have hstep_le : -(smallestEigenvalue hD')⁻¹ ≤ -(secondSmallestEigenvalue hD' hcard)⁻¹ := by
    have hpos₂ : 0 < -secondSmallestEigenvalue hD' hcard := neg_pos.mpr hneg₂
    have hle_neg := neg_le_neg hle₁₂
    simpa [inv_neg] using (inv_le_inv₀ (hpos₂.trans_le hle_neg) hpos₂).mpr hle_neg
  let e : Fin (Fintype.card r) ≃ r := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card r))
  let k₁ : Fin (Fintype.card r) := ⟨Fintype.card r - 1, by omega⟩
  let k₂ : Fin (Fintype.card r) := ⟨Fintype.card r - 2, by omega⟩
  have hk_ne : k₁ ≠ k₂ := fun h ↦ by
    have hv : Fintype.card r - 1 = Fintype.card r - 2 := congrArg Fin.val h; omega
  let u₁ : r → ℝ := ⇑(hD'.eigenvectorBasis (e k₁))
  let u₂ : r → ℝ := ⇑(hD'.eigenvectorBasis (e k₂))
  have heig₁ : hD'.eigenvalues (e k₁) = smallestEigenvalue hD' := by
    simp [e, k₁, smallestEigenvalue_def, IsHermitian.eigenvalues]
  have heig₂ : hD'.eigenvalues (e k₂) = secondSmallestEigenvalue hD' hcard := by
    simp [e, k₂, secondSmallestEigenvalue_def, IsHermitian.eigenvalues]
  have hu₁_norm := eigenvectorBasis_dotProduct_self hD' (e k₁)
  have hu₂_norm := eigenvectorBasis_dotProduct_self hD' (e k₂)
  have hu₁₂_orth : u₁ ⬝ᵥ u₂ = 0 := by
    simpa [u₁, u₂, PiLp.inner_apply, dotProduct, mul_comm] using
      hD'.eigenvectorBasis.orthonormal.2 (e.injective.ne hk_ne)
  have hu₁_eig : D' *ᵥ u₁ = smallestEigenvalue hD' • u₁ := by
    simpa [u₁, heig₁] using hD'.mulVec_eigenvectorBasis (e k₁)
  have hu₂_eig : D' *ᵥ u₂ = secondSmallestEigenvalue hD' hcard • u₂ := by
    simpa [u₂, heig₂] using hD'.mulVec_eigenvectorBasis (e k₂)
  exact ⟨u₁, u₂, hu₁_norm, hu₂_norm, hu₁₂_orth, hu₁_eig, hu₂_eig, hstep_le,
    isFirstHitVec_one_of_neg_eigenvector hneg₁ hu₁_norm hu₁_eig,
    isFirstHitVec_one_of_neg_eigenvector hneg₂ hu₂_norm hu₂_eig⟩

/-- Under any full-column-rank congruence `X = M * 1 * Mᵀ`, `D = M * D' * Mᵀ` with `2 ≤ card r`
and `secondSmallestEigenvalue hD' hcard < 0`, there exist orthonormal eigenvectors `u₁, u₂` and
linearly independent lifted hit vectors `v₁, v₂` for `(X, D)`. -/
theorem exists_linearIndependent_first_and_second_hit_congruent {n' : Type*} [Fintype n']
    {M : Matrix n' r ℝ} (hM : Function.Injective M.mulVec)
    {X D : Matrix n' n' ℝ} {D' : Matrix r r ℝ} (hD' : D'.IsHermitian)
    (hcard : 2 ≤ Fintype.card r) (hneg₂ : secondSmallestEigenvalue hD' hcard < 0)
    (hX : X = M * (1 : Matrix r r ℝ) * Mᵀ) (hD : D = M * D' * Mᵀ) :
    ∃ (u₁ u₂ : r → ℝ) (v₁ v₂ : n' → ℝ), u₁ ⬝ᵥ u₁ = 1 ∧ u₂ ⬝ᵥ u₂ = 1 ∧ u₁ ⬝ᵥ u₂ = 0 ∧
      Mᵀ *ᵥ v₁ = u₁ ∧ Mᵀ *ᵥ v₂ = u₂ ∧
      v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ (∀ a b : ℝ, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0) ∧
      -(smallestEigenvalue hD')⁻¹ ≤ -(secondSmallestEigenvalue hD' hcard)⁻¹ ∧
      frobInner D (vecMulVec v₁ v₁) < 0 ∧ frobInner D (vecMulVec v₂ v₂) < 0 ∧
      IsFirstHitVec X D (-(smallestEigenvalue hD')⁻¹) v₁ ∧
      IsFirstHitVec X D (-(secondSmallestEigenvalue hD' hcard)⁻¹) v₂ := by
  obtain ⟨u₁, u₂, hu₁, hu₂, hu₁₂, heig₁, heig₂, hstep, _, _⟩ :=
    exists_orthonormal_first_and_second_hit_one hD' hcard hneg₂
  have hneg₁ := (smallestEigenvalue_le_secondSmallestEigenvalue hD' hcard).trans_lt hneg₂
  obtain ⟨v₁, hv₁⟩ := surjective_transpose_mulVec_of_injective_mulVec hM u₁
  obtain ⟨v₂, hv₂⟩ := surjective_transpose_mulVec_of_injective_mulVec hM u₂
  obtain ⟨hv₁0, hv₂0, hlin, hf₁, hf₂, hhit₁, hhit₂⟩ :=
    linearIndependent_first_and_second_hit_of_transpose_mulVec_eq hX hD hneg₁ hneg₂ hu₁ hu₂ hu₁₂
      heig₁ heig₂ hv₁ hv₂
  exact ⟨u₁, u₂, v₁, v₂, hu₁, hu₂, hu₁₂, hv₁, hv₂, hv₁0, hv₂0, hlin, hstep, hf₁, hf₂,
    hhit₁, hhit₂⟩

end NonemptyR

end SpectralProjection

/-! ### 4. Positive-definite Cholesky ray projection (Case A) -/

section CaseACholesky

variable {n : ℕ}

/-- Lower-triangular positive-diagonal Cholesky factor `K` of a positive-definite `X`. -/
noncomputable def choleskyFactor {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    Matrix (Fin n) (Fin n) ℝ :=
  (TauCeti.cholesky ⟨⟨X, isHermitian_iff_isSelfAdjoint.mp hX.isHermitian⟩, hX⟩).1

theorem choleskyFactor_def {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    choleskyFactor hX =
      (TauCeti.cholesky ⟨⟨X, isHermitian_iff_isSelfAdjoint.mp hX.isHermitian⟩, hX⟩).1 := rfl

/-- `choleskyFactor hX` is lower triangular. -/
theorem isLowerTriangular_choleskyFactor {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    (choleskyFactor hX).IsLowerTriangular :=
  (TauCeti.cholesky ⟨⟨X, isHermitian_iff_isSelfAdjoint.mp hX.isHermitian⟩, hX⟩).2.1

/-- Every diagonal entry of `choleskyFactor hX` is strictly positive. -/
theorem choleskyFactor_diag_pos {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) (i : Fin n) :
    0 < choleskyFactor hX i i :=
  (TauCeti.cholesky ⟨⟨X, isHermitian_iff_isSelfAdjoint.mp hX.isHermitian⟩, hX⟩).2.2 i

/-- The determinant of `choleskyFactor hX` is a unit. -/
theorem isUnit_det_choleskyFactor {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    IsUnit (choleskyFactor hX).det := by
  rw [isUnit_iff_ne_zero, det_of_isLowerTriangular _ (isLowerTriangular_choleskyFactor hX)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (choleskyFactor_diag_pos hX i).ne'

/-- Column multiplication by `choleskyFactor hX` is injective. -/
theorem mulVec_injective_choleskyFactor {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    Function.Injective (choleskyFactor hX).mulVec :=
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_det_choleskyFactor hX))

@[simp] theorem choleskyFactor_mul_transpose {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) : choleskyFactor hX * (choleskyFactor hX)ᵀ = X :=
  TauCeti.cholesky_mul_transpose ⟨⟨X, isHermitian_iff_isSelfAdjoint.mp hX.isHermitian⟩, hX⟩

/-- Uniqueness of the positive-diagonal lower-triangular Cholesky factor of `X`. -/
theorem eq_choleskyFactor_of_mul_transpose_eq {X K' : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hK'_tri : K'.IsLowerTriangular) (hK'_pos : ∀ i, 0 < K' i i)
    (hgram : K' * K'ᵀ = X) : K' = choleskyFactor hX :=
  IsLowerTriangular.eq_of_mul_transpose_self_eq hK'_tri (isLowerTriangular_choleskyFactor hX)
    hK'_pos (choleskyFactor_diag_pos hX) (hgram.trans (choleskyFactor_mul_transpose hX).symm)

/-- Cholesky-reduced direction matrix `K⁻¹ * D * (Kᵀ)⁻¹` associated with `X = K * Kᵀ` and `D`. -/
noncomputable def choleskyReducedDir {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    (D : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (choleskyFactor hX)⁻¹ * D * ((choleskyFactor hX)ᵀ)⁻¹

theorem choleskyReducedDir_def {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    choleskyReducedDir hX D = (choleskyFactor hX)⁻¹ * D * ((choleskyFactor hX)ᵀ)⁻¹ := rfl

@[simp] theorem choleskyFactor_mul_choleskyReducedDir_mul_transpose {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (D : Matrix (Fin n) (Fin n) ℝ) :
    choleskyFactor hX * choleskyReducedDir hX D * (choleskyFactor hX)ᵀ = D := by
  have hK : IsUnit (choleskyFactor hX).det := isUnit_det_choleskyFactor hX
  have hKt : IsUnit (choleskyFactor hX)ᵀ.det := by rwa [det_transpose]
  calc choleskyFactor hX * choleskyReducedDir hX D * (choleskyFactor hX)ᵀ
      = (choleskyFactor hX * (choleskyFactor hX)⁻¹) * D *
          (((choleskyFactor hX)ᵀ)⁻¹ * (choleskyFactor hX)ᵀ) := by
        rw [choleskyReducedDir_def]; simp only [Matrix.mul_assoc]
    _ = D := by rw [mul_nonsing_inv _ hK, nonsing_inv_mul _ hKt, Matrix.one_mul, Matrix.mul_one]

/-- `choleskyReducedDir hX D` is the unique matrix `D'` solving `D = K * D' * Kᵀ`. -/
theorem eq_choleskyFactor_mul_mul_transpose_iff {X D D' : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) :
    D = choleskyFactor hX * D' * (choleskyFactor hX)ᵀ ↔ D' = choleskyReducedDir hX D := by
  refine ⟨fun h ↦ mul_mul_transpose_inj_of_injective_mulVec (mulVec_injective_choleskyFactor hX) ?_,
    fun h ↦ h ▸ (choleskyFactor_mul_choleskyReducedDir_mul_transpose hX D).symm⟩
  rw [← h, choleskyFactor_mul_choleskyReducedDir_mul_transpose]

/-- If `D` is symmetric, then `choleskyReducedDir hX D` is symmetric. -/
theorem isSymm_choleskyReducedDir {X D : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    (hD : D.IsSymm) : (choleskyReducedDir hX D).IsSymm := by
  rw [← isSymm_mul_mul_transpose_iff (mulVec_injective_choleskyFactor hX),
    choleskyFactor_mul_choleskyReducedDir_mul_transpose]; exact hD

/-- If `D` is symmetric, then `choleskyReducedDir hX D` is Hermitian. -/
theorem isHermitian_choleskyReducedDir {X D : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    (hD : D.IsSymm) : (choleskyReducedDir hX D).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_choleskyReducedDir hX hD)

/-- Reduction of `sdpRaySet X D` to `sdpRaySet 1 (choleskyReducedDir hX D)`. -/
theorem sdpRaySet_eq_choleskyReducedDir {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    (D : Matrix (Fin n) (Fin n) ℝ) : sdpRaySet X D = sdpRaySet 1 (choleskyReducedDir hX D) :=
  sdpRaySet_eq_of_congruent (mulVec_injective_choleskyFactor hX)
    (by simp) (choleskyFactor_mul_choleskyReducedDir_mul_transpose hX D).symm

section NeZeroN

variable [NeZero n]

/-- Positive-definite unbounded ray branch when
`0 ≤ smallestEigenvalue (choleskyReducedDir hX D)`. -/
theorem isUnboundedSdpRay_of_posDef_smallestEigenvalue_nonneg {X D : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hD : D.IsSymm)
    (h0 : 0 ≤ smallestEigenvalue (isHermitian_choleskyReducedDir hX hD)) :
    IsUnboundedSdpRay X D := by
  rw [isUnboundedSdpRay_iff_of_congruent (mulVec_injective_choleskyFactor hX)
    (show X = choleskyFactor hX * (1 : Matrix (Fin n) (Fin n) ℝ) * (choleskyFactor hX)ᵀ by simp)
    (choleskyFactor_mul_choleskyReducedDir_mul_transpose hX D).symm]
  exact isUnboundedSdpRay_one_of_smallestEigenvalue_nonneg (isHermitian_choleskyReducedDir hX hD) h0

/-- Positive-definite bounded ray branch when `smallestEigenvalue (choleskyReducedDir hX D) < 0`. -/
theorem isMaxSdpStep_of_posDef_smallestEigenvalue_neg {X D : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hD : D.IsSymm)
    (hneg : smallestEigenvalue (isHermitian_choleskyReducedDir hX hD) < 0) :
    0 < -(smallestEigenvalue (isHermitian_choleskyReducedDir hX hD))⁻¹ ∧
      IsMaxSdpStep X D (-(smallestEigenvalue (isHermitian_choleskyReducedDir hX hD))⁻¹) := by
  refine ⟨neg_inv_smallestEigenvalue_pos hneg, ?_⟩
  rw [isMaxSdpStep_iff_of_congruent (mulVec_injective_choleskyFactor hX)
    (show X = choleskyFactor hX * (1 : Matrix (Fin n) (Fin n) ℝ) * (choleskyFactor hX)ᵀ by simp)
    (choleskyFactor_mul_choleskyReducedDir_mul_transpose hX D).symm]
  exact isMaxSdpStep_one_of_smallestEigenvalue_neg hneg

/-- Back-substitution lift `v = ((choleskyFactor hX)ᵀ)⁻¹ *ᵥ u` for positive-definite `X`. -/
theorem isFirstHitVec_cholesky_lift {X D : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hD : D.IsSymm)
    (hneg : smallestEigenvalue (isHermitian_choleskyReducedDir hX hD) < 0)
    {u : Fin n → ℝ} (hu_norm : u ⬝ᵥ u = 1)
    (hu_eig : choleskyReducedDir hX D *ᵥ u =
      smallestEigenvalue (isHermitian_choleskyReducedDir hX hD) • u) :
    let tStar := -(smallestEigenvalue (isHermitian_choleskyReducedDir hX hD))⁻¹
    let v := ((choleskyFactor hX)ᵀ)⁻¹ *ᵥ u
    (choleskyFactor hX)ᵀ *ᵥ v = u ∧ (X + tStar • D) *ᵥ v = 0 ∧ IsFirstHitVec X D tStar v ∧
      ∀ ε : ℝ, 0 < ε → frobInner (X + (tStar + ε) • D) (vecMulVec v v) < 0 := by
  dsimp only
  have hKt : IsUnit (choleskyFactor hX)ᵀ.det := by
    rw [det_transpose]; exact isUnit_det_choleskyFactor hX
  have hKtv : (choleskyFactor hX)ᵀ *ᵥ (((choleskyFactor hX)ᵀ)⁻¹ *ᵥ u) = u := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hKt, one_mulVec]
  exact ⟨hKtv, firstHit_congruent_one_of_transpose_mulVec_eq (by simp)
    (choleskyFactor_mul_choleskyReducedDir_mul_transpose hX D).symm hneg hu_norm hu_eig hKtv⟩

/-- Existential summary of positive-definite Cholesky ray projection when
`smallestEigenvalue (choleskyReducedDir hX D) < 0`. -/
theorem exists_firstHitVec_cholesky_of_smallestEigenvalue_neg {X D : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hD : D.IsSymm)
    (hneg : smallestEigenvalue (isHermitian_choleskyReducedDir hX hD) < 0) :
    let tStar := -(smallestEigenvalue (isHermitian_choleskyReducedDir hX hD))⁻¹
    0 < tStar ∧ IsMaxSdpStep X D tStar ∧
      ∃ u v : Fin n → ℝ, u ⬝ᵥ u = 1 ∧
        choleskyReducedDir hX D *ᵥ u =
          smallestEigenvalue (isHermitian_choleskyReducedDir hX hD) • u ∧
        v = ((choleskyFactor hX)ᵀ)⁻¹ *ᵥ u ∧ (choleskyFactor hX)ᵀ *ᵥ v = u ∧
        (X + tStar • D) *ᵥ v = 0 ∧ IsFirstHitVec X D tStar v ∧
        ∀ ε : ℝ, 0 < ε → frobInner (X + (tStar + ε) • D) (vecMulVec v v) < 0 := by
  dsimp only
  obtain ⟨ht_pos, hmax⟩ := isMaxSdpStep_of_posDef_smallestEigenvalue_neg hX hD hneg
  obtain ⟨u, hu_norm, hu_eig, _⟩ :=
    exists_unit_eigenvector_smallestEigenvalue (isHermitian_choleskyReducedDir hX hD)
  obtain ⟨hKtv, hker, hhit, hstrict⟩ := isFirstHitVec_cholesky_lift hX hD hneg hu_norm hu_eig
  exact ⟨ht_pos, hmax, u, ((choleskyFactor hX)ᵀ)⁻¹ *ᵥ u, hu_norm, hu_eig, rfl, hKtv, hker, hhit,
    hstrict⟩

end NeZeroN

end CaseACholesky

end Papers.arxiv_2311_09365
