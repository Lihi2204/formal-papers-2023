module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał P. Karpowicz, "The secret life of
   matrix factorizations: how matrix decompositions reveal and keep secrets of linear equations
   and what we can do about it", arXiv:2304.12451, https://arxiv.org/abs/2304.12451. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.CoreEP.CompositeInverses

import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Hidden Projectors, the Projector Equation, and Oblique Sketch Inverses

This module formalizes Sections 4, 5, and 6 of Michał P. Karpowicz's preprint
*The secret life of matrix factorizations: how matrix decompositions reveal and keep secrets of
linear equations and what we can do about it* (`arXiv:2304.12451`), working in Lean with standard
axioms over arbitrary star-ordered fields (covering both `ℝ` and `ℂ`, and instantiating the
worked examples over `ℚ`):

1. **The mixing matrix and hidden projectors**: recovery of the mixing factor
   `G = F.pinv * A * Hᴴ.pinv` for full-rank left and right factors, and substitution of
   `G = Ystar * A * X` into `A = F * G * Hᴴ` to obtain `A = (F * Ystar) * A * (X * Hᴴ)`.
2. **Least-squares orthogonal projection**: the normal equation
   `Fᴴ *ᵥ (b - (F * F.pinv) *ᵥ b) = 0`, the Pythagorean identity and variational least-squares
   optimality of `F.pinv *ᵥ b`, agreement with `(Fᴴ * F)⁻¹ *ᵥ (Fᴴ *ᵥ b)` when `F.mulVec` is
   injective, and idempotence/Hermiticity of `F * F.pinv` (generalizing the motivating Euclidean
   transpose `Fᵀ` in the normal equations of Section 6 to `Fᴴ` over any star-ordered field).
3. **The projector equation**: left and right idempotence from `Ystar * F = 1` and `Hstar * X = 1`,
   and the exact equivalence `Ystar * F = 1 ↔ IsIdempotentElem (F * Ystar) ∧ (F * Ystar).rank = |k|`
   (and symmetrically for `Hstar * X = 1`) over any field `K`.
4. **Oblique sketch generalized inverses**: definitions of `leftSketchInverse B F`
   (`(Bᴴ * F).pinv * Bᴴ`) and `rightSketchInverse H D` (`D * (Hᴴ * D).pinv`), their unconditional
   outer-inverse and idempotence properties, the full-rank identities
   `(Bᴴ * F).pinv * Bᴴ * F = 1` and `Hᴴ * D * (Hᴴ * D).pinv = 1`, the rank-preserving
   inner-inverse theorem (`Theorem:idempotence`), and concrete rational realizations of the
   Section 4 and Section 6 examples (including the rank-deficient case).

## Main declarations

* `Papers.«arxiv-2304.12451».mixingMatrix_eq_pinv_mul_pinv_of_injective`
* `Papers.«arxiv-2304.12451».hidden_projector_reconstruct_of_eq`
* `Papers.«arxiv-2304.12451».orthogonal_projection_normal_eq`
* `Papers.«arxiv-2304.12451».orthogonal_projection_mulVec_eq_of_injective`
* `Papers.«arxiv-2304.12451».orthogonal_projection_least_squares`
* `Papers.«arxiv-2304.12451».isIdempotentElem_mul_pinv`
* `Papers.«arxiv-2304.12451».isIdempotentElem_of_left_projector_eq`
* `Papers.«arxiv-2304.12451».isIdempotentElem_of_right_projector_eq`
* `Papers.«arxiv-2304.12451».projector_eq_iff_isIdempotentElem_and_rank`
* `Papers.«arxiv-2304.12451».right_projector_eq_iff_isIdempotentElem_and_rank`
* `Papers.«arxiv-2304.12451».leftSketchInverse`, `Papers.«arxiv-2304.12451».rightSketchInverse`
* `Papers.«arxiv-2304.12451».leftSketchInverse_mul_self_of_rank_eq_card`
* `Papers.«arxiv-2304.12451».mul_rightSketchInverse_of_rank_eq_card`
* `Papers.«arxiv-2304.12451».isInnerInverse_leftSketchInverse`
* `Papers.«arxiv-2304.12451».isInnerInverse_rightSketchInverse`
* `Papers.«arxiv-2304.12451».theorem_idempotence`

## Source correspondence

* Section `\label{sec:The key in the middle}` (Section 4):
  - Penrose equations and `3 × 1` vector example: `Matrix.isMoorePenroseInverse_iff`,
    `Papers.«arxiv-2304.12451».sectionFour_column_pinv_example`.
  - Equation `\label{eq:Gfactorization}`:
    `Papers.«arxiv-2304.12451».mixingMatrix_eq_pinv_mul_pinv_of_injective`,
    `Papers.«arxiv-2304.12451».mixingMatrix_eq_pinv_mul_pinv_of_rank_eq_card`.
* Section `\label{sec:Hidden projectors}` (Section 5), Equation `\label{eq:motivation}`:
  - `Papers.«arxiv-2304.12451».hidden_projector_reconstruct_of_eq`.
* Section `\label{sec:The projection equation}` (Section 6):
  - Least-squares orthogonal projection (normal equations, full-column-rank closed form,
    idempotence and Hermiticity of `F * F.pinv`):
    `Papers.«arxiv-2304.12451».orthogonal_projection_normal_eq`,
    `Papers.«arxiv-2304.12451».orthogonal_projection_normal_eq_iff`,
    `Papers.«arxiv-2304.12451».orthogonal_projection_mulVec_eq_of_injective`,
    `Papers.«arxiv-2304.12451».orthogonal_projection_eq_of_injective`,
    `Papers.«arxiv-2304.12451».orthogonal_projection_pythagorean`,
    `Papers.«arxiv-2304.12451».orthogonal_projection_least_squares`,
    `Papers.«arxiv-2304.12451».isIdempotentElem_mul_pinv`,
    `Papers.«arxiv-2304.12451».isIdempotentElem_and_isHermitian_mul_pinv`.
  - Projector equation `\label{eq:projector-eq}`:
    `Papers.«arxiv-2304.12451».isIdempotentElem_of_left_projector_eq`,
    `Papers.«arxiv-2304.12451».isIdempotentElem_of_right_projector_eq`,
    `Papers.«arxiv-2304.12451».projector_eq_iff_isIdempotentElem_and_rank`,
    `Papers.«arxiv-2304.12451».right_projector_eq_iff_isIdempotentElem_and_rank`.
  - Oblique sketch generalized inverses `\label{eq:YX-projector}`, full-rank case, and
    Theorem `\label{Theorem:idempotence}`:
    `Papers.«arxiv-2304.12451».leftSketchInverse`,
    `Papers.«arxiv-2304.12451».rightSketchInverse`,
    `Papers.«arxiv-2304.12451».leftSketchInverse_mul_self_of_rank_eq_card`,
    `Papers.«arxiv-2304.12451».mul_rightSketchInverse_of_rank_eq_card`,
    `Papers.«arxiv-2304.12451».isInnerInverse_leftSketchInverse`,
    `Papers.«arxiv-2304.12451».isInnerInverse_rightSketchInverse`,
    `Papers.«arxiv-2304.12451».theorem_idempotence`,
    `Papers.«arxiv-2304.12451».theorem_idempotence_projectors`.
  - Numerical examples in Section 6 (full-rank `3 × 2` and rank-deficient `2 × 3`):
    `Papers.«arxiv-2304.12451».sectionSix_fullRank_example`,
    `Papers.«arxiv-2304.12451».sectionSix_rankDeficient_example`.
-/

@[expose] public section

namespace Papers.arxiv_2304_12451

open scoped Matrix

/-! ### 1. The mixing matrix and hidden projectors -/

section HiddenProjectorForm

/-- Over a star-ordered field `R`, if `A = F * G * Hᴴ` where both `F.mulVec` and `H.mulVec` are
injective, then the mixing matrix is uniquely recovered by `G = F.pinv * A * Hᴴ.pinv`. -/
theorem mixingMatrix_eq_pinv_mul_pinv_of_injective {R m n k q : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype k] [Fintype q]
    {A : Matrix m n R} {F : Matrix m k R} {G : Matrix k q R} {H : Matrix n q R}
    (hA : A = F * G * Hᴴ) (hF : Function.Injective F.mulVec)
    (hH : Function.Injective H.mulVec) :
    G = F.pinv * A * Hᴴ.pinv := by
  classical
  have hFp : F.pinv * F = 1 := by
    rw [Matrix.pinv_eq_of_mulVec_injective hF, Matrix.mul_assoc]
    have hdet : IsUnit (Fᴴ * F).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective F).mpr hF)
    exact Matrix.nonsing_inv_mul _ hdet
  have hHp : Hᴴ * Hᴴ.pinv = 1 := by
    have hHpinv : H.pinv * H = 1 := by
      rw [Matrix.pinv_eq_of_mulVec_injective hH, Matrix.mul_assoc]
      have hdet : IsUnit (Hᴴ * H).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp
          ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective H).mpr hH)
      exact Matrix.nonsing_inv_mul _ hdet
    have hct := congrArg Matrix.conjTranspose hHpinv
    simpa only [Matrix.conjTranspose_mul, Matrix.pinv_conjTranspose,
      Matrix.conjTranspose_one] using hct
  calc G = (1 : Matrix k k R) * G * (1 : Matrix q q R) := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (F.pinv * F) * G * (Hᴴ * Hᴴ.pinv) := by rw [hFp, hHp]
    _ = F.pinv * (F * G * Hᴴ) * Hᴴ.pinv := by simp only [Matrix.mul_assoc]
    _ = F.pinv * A * Hᴴ.pinv := by rw [← hA]

/-- Over a star-ordered field `R`, if `A = F * G * Hᴴ` where `F` has full column rank
`Fintype.card k` and `H` has full column rank `Fintype.card q`, then
`G = F.pinv * A * Hᴴ.pinv`. -/
theorem mixingMatrix_eq_pinv_mul_pinv_of_rank_eq_card {R m n k q : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype k] [Fintype q]
    {A : Matrix m n R} {F : Matrix m k R} {G : Matrix k q R} {H : Matrix n q R}
    (hA : A = F * G * Hᴴ) (hF : F.rank = Fintype.card k) (hH : H.rank = Fintype.card q) :
    G = F.pinv * A * Hᴴ.pinv :=
  mixingMatrix_eq_pinv_mul_pinv_of_injective hA
    (Matrix.rank_eq_card_iff_mulVec_injective F |>.mp hF)
    (Matrix.rank_eq_card_iff_mulVec_injective H |>.mp hH)

/-- **Hidden-projector reconstruction identity.** Over any star-semiring `R`, if `A = F * G * Hᴴ`
and `G = Ystar * A * X`, then `A = (F * Ystar) * A * (X * Hᴴ)`. -/
theorem hidden_projector_reconstruct_of_eq {R m n k q : Type*} [Semiring R] [StarRing R]
    [Fintype m] [Fintype n] [Fintype k] [Fintype q] {A : Matrix m n R} {F : Matrix m k R}
    {G : Matrix k q R} {H : Matrix n q R} {Ystar : Matrix k m R} {X : Matrix n q R}
    (hA : A = F * G * Hᴴ) (hG : G = Ystar * A * X) :
    A = (F * Ystar) * A * (X * Hᴴ) :=
  calc A = F * G * Hᴴ := hA
    _ = F * (Ystar * A * X) * Hᴴ := by rw [hG]
    _ = (F * Ystar) * A * (X * Hᴴ) := by simp only [Matrix.mul_assoc]

end HiddenProjectorForm

/-! ### 2. Least-squares orthogonal projection -/

section OrthogonalProjection

variable {R m r : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype r]

/-- **Normal equation for the orthogonal projection.** Over a star-ordered field `R`, for any
`F : Matrix m r R` and `b : m → R`, the residual `b - (F * F.pinv) *ᵥ b` is orthogonal to every
column of `F`: `Fᴴ *ᵥ (b - (F * F.pinv) *ᵥ b) = 0`. -/
theorem orthogonal_projection_normal_eq (F : Matrix m r R) (b : m → R) :
    Fᴴ *ᵥ (b - (F * F.pinv) *ᵥ b) = 0 := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    Matrix.conjTranspose_mul_self_mul_pinv, sub_self]

omit [PartialOrder R] [StarOrderedRing R] in
/-- **Normal-equation equivalence.** A vector `g : r → R` satisfies the orthogonality condition
`Fᴴ *ᵥ (b - F *ᵥ g) = 0` if and only if `(Fᴴ * F) *ᵥ g = Fᴴ *ᵥ b`. -/
theorem orthogonal_projection_normal_eq_iff (F : Matrix m r R) (b : m → R) (g : r → R) :
    Fᴴ *ᵥ (b - F *ᵥ g) = 0 ↔ (Fᴴ * F) *ᵥ g = Fᴴ *ᵥ b := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_eq_zero, eq_comm]

/-- **Full-column-rank normal-equation solution.** Over a star-ordered field `R`, if `F.mulVec` is
injective, then `(Fᴴ * F)⁻¹ *ᵥ (Fᴴ *ᵥ b) = F.pinv *ᵥ b`. -/
theorem orthogonal_projection_mulVec_eq_of_injective [DecidableEq r] {F : Matrix m r R}
    (hF : Function.Injective F.mulVec) (b : m → R) :
    (Fᴴ * F)⁻¹ *ᵥ (Fᴴ *ᵥ b) = F.pinv *ᵥ b := by
  rw [Matrix.pinv_eq_of_mulVec_injective hF, Matrix.mulVec_mulVec]

/-- **Full-column-rank orthogonal projector identity.** Over a star-ordered field `R`, if `F.mulVec`
is injective, then `F * ((Fᴴ * F)⁻¹ * Fᴴ) = F * F.pinv`. -/
theorem orthogonal_projection_eq_of_injective [DecidableEq r] {F : Matrix m r R}
    (hF : Function.Injective F.mulVec) :
    F * ((Fᴴ * F)⁻¹ * Fᴴ) = F * F.pinv := by
  rw [Matrix.pinv_eq_of_mulVec_injective hF]

/-- **Pythagorean identity for the orthogonal projection.** Over a star-ordered field `R`, the
squared residual norm of any linear combination `F *ᵥ g` decomposes orthogonally around
`p = (F * F.pinv) *ᵥ b`. -/
theorem orthogonal_projection_pythagorean (F : Matrix m r R) (b : m → R) (g : r → R) :
    star (b - F *ᵥ g) ⬝ᵥ (b - F *ᵥ g) =
      star (b - (F * F.pinv) *ᵥ b) ⬝ᵥ (b - (F * F.pinv) *ᵥ b) +
        star ((F * F.pinv) *ᵥ b - F *ᵥ g) ⬝ᵥ ((F * F.pinv) *ᵥ b - F *ᵥ g) := by
  let e : m → R := b - (F * F.pinv) *ᵥ b
  let d : m → R := (F * F.pinv) *ᵥ b - F *ᵥ g
  have hsum : b - F *ᵥ g = e + d := by
    dsimp [e, d]
    abel
  have hde : star d ⬝ᵥ e = 0 := by
    have hd : d = F *ᵥ (F.pinv *ᵥ b - g) := by
      dsimp [d]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    rw [hd, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, orthogonal_projection_normal_eq,
      dotProduct_zero]
  have hed : star e ⬝ᵥ d = 0 := by
    rw [Matrix.star_dotProduct, hde, star_zero]
  rw [hsum, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
    hed, hde, add_zero, zero_add]

/-- **Least-squares optimality of the Moore–Penrose projection.** Over a star-ordered field `R`,
`g = F.pinv *ᵥ b` minimizes the squared Euclidean/Hermitian residual error among all `g : r → R`. -/
theorem orthogonal_projection_least_squares (F : Matrix m r R) (b : m → R) (g : r → R) :
    star (b - (F * F.pinv) *ᵥ b) ⬝ᵥ (b - (F * F.pinv) *ᵥ b) ≤
      star (b - F *ᵥ g) ⬝ᵥ (b - F *ᵥ g) := by
  rw [orthogonal_projection_pythagorean F b g]
  exact le_add_of_nonneg_right (dotProduct_star_self_nonneg _)

/-- **Equality case of least-squares optimality.** Over a star-ordered field `R`, a linear
combination `F *ᵥ g` achieves the minimal residual error if and only if
`F *ᵥ g = (F * F.pinv) *ᵥ b`. -/
theorem orthogonal_projection_least_squares_eq_iff (F : Matrix m r R) (b : m → R) (g : r → R) :
    star (b - (F * F.pinv) *ᵥ b) ⬝ᵥ (b - (F * F.pinv) *ᵥ b) =
        star (b - F *ᵥ g) ⬝ᵥ (b - F *ᵥ g) ↔
      F *ᵥ g = (F * F.pinv) *ᵥ b := by
  rw [orthogonal_projection_pythagorean F b g, eq_comm, add_eq_left,
    dotProduct_star_self_eq_zero, sub_eq_zero, eq_comm]

/-- Over a star-ordered field `R`, the column-space orthogonal projection matrix `F * F.pinv` is
idempotent. -/
theorem isIdempotentElem_mul_pinv (F : Matrix m r R) : IsIdempotentElem (F * F.pinv) :=
  (Matrix.isReflexiveInverse_pinv F).isInnerInverse.isIdempotentElem_mul_left

/-- Over a star-ordered field `R`, the row-space orthogonal projection matrix `F.pinv * F` is
idempotent. -/
theorem isIdempotentElem_pinv_mul (F : Matrix m r R) : IsIdempotentElem (F.pinv * F) :=
  (Matrix.isReflexiveInverse_pinv F).isInnerInverse.isIdempotentElem_mul_right

/-- Over a star-ordered field `R`, `F * F.pinv` is an orthogonal projector: it is both idempotent
and Hermitian. -/
theorem isIdempotentElem_and_isHermitian_mul_pinv (F : Matrix m r R) :
    IsIdempotentElem (F * F.pinv) ∧ (F * F.pinv).IsHermitian :=
  ⟨isIdempotentElem_mul_pinv F, Matrix.isHermitian_mul_pinv F⟩

end OrthogonalProjection

/-! ### 3. The projector equation -/

section ProjectorEquation

/-- Over any semiring `R`, if `Ystar * F = 1`, then `F * Ystar` is idempotent. -/
theorem isIdempotentElem_of_left_projector_eq {R m k : Type*} [Semiring R] [Fintype m]
    [Fintype k] [DecidableEq k] {F : Matrix m k R} {Ystar : Matrix k m R}
    (h : Ystar * F = 1) : IsIdempotentElem (F * Ystar) := by
  rw [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc Ystar F Ystar, h, Matrix.one_mul]

/-- Over any semiring `R`, if `Hstar * X = 1`, then `X * Hstar` is idempotent. -/
theorem isIdempotentElem_of_right_projector_eq {R n k : Type*} [Semiring R] [Fintype n]
    [Fintype k] [DecidableEq k] {X : Matrix n k R} {Hstar : Matrix k n R}
    (h : Hstar * X = 1) : IsIdempotentElem (X * Hstar) :=
  isIdempotentElem_of_left_projector_eq h

/-- **Left projector equation equivalence.** Over any field `K`, for `F : Matrix m k K` and
`Ystar : Matrix k m K`, `Ystar * F = 1` holds if and only if `F * Ystar` is idempotent of rank
`Fintype.card k`. -/
theorem projector_eq_iff_isIdempotentElem_and_rank {K m k : Type*} [Field K] [Fintype m]
    [Fintype k] [DecidableEq k] {F : Matrix m k K} {Ystar : Matrix k m K} :
    Ystar * F = 1 ↔ IsIdempotentElem (F * Ystar) ∧ (F * Ystar).rank = Fintype.card k := by
  refine ⟨fun h ↦ ⟨isIdempotentElem_of_left_projector_eq h, ?_⟩, fun ⟨hidem, hrank⟩ ↦ ?_⟩
  · refine le_antisymm ((Matrix.rank_mul_le_left F Ystar).trans F.rank_le_card_width) ?_
    calc Fintype.card k = (1 : Matrix k k K).rank := Matrix.rank_one.symm
      _ = (Ystar * (F * Ystar) * F).rank := by
            rw [← Matrix.mul_assoc Ystar F Ystar, h, Matrix.one_mul, h]
      _ ≤ (Ystar * (F * Ystar)).rank := Matrix.rank_mul_le_left _ F
      _ ≤ (F * Ystar).rank := Matrix.rank_mul_le_right Ystar _
  · have hF_rank : F.rank = Fintype.card k :=
      le_antisymm F.rank_le_card_width (hrank ▸ Matrix.rank_mul_le_left F Ystar)
    have hY_rank : Ystar.rank = Fintype.card k :=
      le_antisymm Ystar.rank_le_card_height (hrank ▸ Matrix.rank_mul_le_right F Ystar)
    have hF_inj : Function.Injective F.mulVec :=
      (Matrix.rank_eq_card_iff_mulVec_injective F).mp hF_rank
    have hY_vec_inj : Function.Injective Ystar.vecMul :=
      (Matrix.rank_eq_card_iff_vecMul_injective Ystar).mp hY_rank
    have hY_t_inj : Function.Injective Ystarᵀ.mulVec := by
      intro u v huv
      apply hY_vec_inj
      simpa only [Matrix.mulVec_transpose] using huv
    have hcancelF : F * (Ystar * F * Ystar) = F * ((1 : Matrix k k K) * Ystar) := by
      rw [Matrix.one_mul]
      calc F * (Ystar * F * Ystar)
          = (F * Ystar) * (F * Ystar) := by simp only [Matrix.mul_assoc]
        _ = F * Ystar := hidem
    have hYF : Ystar * F * Ystar = (1 : Matrix k k K) * Ystar :=
      Matrix.mul_left_cancel_of_mulVec_injective hF_inj hcancelF
    have hT : Ystarᵀ * (Ystar * F)ᵀ = Ystarᵀ * (1 : Matrix k k K)ᵀ := by
      rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hYF]
    have hT' : (Ystar * F)ᵀ = (1 : Matrix k k K)ᵀ :=
      Matrix.mul_left_cancel_of_mulVec_injective hY_t_inj hT
    exact Matrix.transpose_inj.mp hT'

/-- **Right projector equation equivalence.** Over any field `K`, for `X : Matrix n k K` and
`Hstar : Matrix k n K`, `Hstar * X = 1` holds if and only if `X * Hstar` is idempotent of rank
`Fintype.card k`. -/
theorem right_projector_eq_iff_isIdempotentElem_and_rank {K n k : Type*} [Field K] [Fintype n]
    [Fintype k] [DecidableEq k] {X : Matrix n k K} {Hstar : Matrix k n K} :
    Hstar * X = 1 ↔ IsIdempotentElem (X * Hstar) ∧ (X * Hstar).rank = Fintype.card k := by
  classical
  have h := projector_eq_iff_isIdempotentElem_and_rank (F := Hstarᵀ) (Ystar := Xᵀ)
  rw [← Matrix.transpose_mul, Matrix.transpose_eq_one] at h
  have hidem : IsIdempotentElem (Hstarᵀ * Xᵀ) ↔ IsIdempotentElem (X * Hstar) := by
    rw [IsIdempotentElem, IsIdempotentElem, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
      Matrix.transpose_inj]
  have hrank : (Hstarᵀ * Xᵀ).rank = (X * Hstar).rank := by
    rw [← Matrix.transpose_mul, Matrix.rank_transpose]
  simpa only [hidem, hrank] using h

end ProjectorEquation

/-! ### 4. Oblique sketch generalized inverses and idempotence theorem -/

section ObliqueSketchInverses

variable {R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- Left oblique sketch generalized inverse `(Bᴴ * F).pinv * Bᴴ` associated with a column factor
`F : Matrix m r R` and a sketch matrix `B : Matrix m s R`. -/
noncomputable def leftSketchInverse {m r s : Type*} [Fintype m] [Fintype r] [Fintype s]
    (B : Matrix m s R) (F : Matrix m r R) : Matrix r m R :=
  (Bᴴ * F).pinv * Bᴴ

/-- Right oblique sketch generalized inverse `D * (Hᴴ * D).pinv` associated with a row factor
`H : Matrix n q R` and a sketch matrix `D : Matrix n t R`. -/
noncomputable def rightSketchInverse {n q t : Type*} [Fintype n] [Fintype q] [Fintype t]
    (H : Matrix n q R) (D : Matrix n t R) : Matrix n q R :=
  D * (Hᴴ * D).pinv

/-- Definitional unfolding of `leftSketchInverse`. -/
theorem leftSketchInverse_def {m r s : Type*} [Fintype m] [Fintype r] [Fintype s]
    (B : Matrix m s R) (F : Matrix m r R) :
    leftSketchInverse B F = (Bᴴ * F).pinv * Bᴴ := rfl

/-- Definitional unfolding of `rightSketchInverse`. -/
theorem rightSketchInverse_def {n q t : Type*} [Fintype n] [Fintype q] [Fintype t]
    (H : Matrix n q R) (D : Matrix n t R) :
    rightSketchInverse H D = D * (Hᴴ * D).pinv := rfl

/-- `leftSketchInverse (0 : Matrix m s R) F = 0`. -/
@[simp, grind =] theorem leftSketchInverse_zero_left {m r s : Type*} [Fintype m] [Fintype r]
    [Fintype s] (F : Matrix m r R) :
    leftSketchInverse (0 : Matrix m s R) F = 0 := by
  simp [leftSketchInverse_def]

/-- `leftSketchInverse B (0 : Matrix m r R) = 0`. -/
@[simp, grind =] theorem leftSketchInverse_zero_right {m r s : Type*} [Fintype m] [Fintype r]
    [Fintype s] (B : Matrix m s R) :
    leftSketchInverse B (0 : Matrix m r R) = 0 := by
  simp [leftSketchInverse_def]

/-- `rightSketchInverse (0 : Matrix n q R) D = 0`. -/
@[simp, grind =] theorem rightSketchInverse_zero_left {n q t : Type*} [Fintype n] [Fintype q]
    [Fintype t] (D : Matrix n t R) :
    rightSketchInverse (0 : Matrix n q R) D = 0 := by
  simp [rightSketchInverse_def]

/-- `rightSketchInverse H (0 : Matrix n t R) = 0`. -/
@[simp, grind =] theorem rightSketchInverse_zero_right {n q t : Type*} [Fintype n] [Fintype q]
    [Fintype t] (H : Matrix n q R) :
    rightSketchInverse H (0 : Matrix n t R) = 0 := by
  simp [rightSketchInverse_def]

/-- Taking `B = 1` reduces `leftSketchInverse 1 F` to the Moore–Penrose pseudoinverse `F.pinv`. -/
@[simp, grind =] theorem leftSketchInverse_one_left {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq m] (F : Matrix m r R) :
    leftSketchInverse (1 : Matrix m m R) F = F.pinv := by
  simp [leftSketchInverse_def]

/-- Taking `D = 1` reduces `rightSketchInverse H 1` to the Moore–Penrose pseudoinverse
`Hᴴ.pinv`. -/
@[simp, grind =] theorem rightSketchInverse_one_right {n q : Type*} [Fintype n] [Fintype q]
    [DecidableEq n] (H : Matrix n q R) :
    rightSketchInverse H (1 : Matrix n n R) = Hᴴ.pinv := by
  simp [rightSketchInverse_def]

/-- Conjugate-transpose duality `(leftSketchInverse B F)ᴴ = rightSketchInverse F B`. -/
@[simp, grind =] theorem conjTranspose_leftSketchInverse {m r s : Type*} [Fintype m] [Fintype r]
    [Fintype s] (B : Matrix m s R) (F : Matrix m r R) :
    (leftSketchInverse B F)ᴴ = rightSketchInverse F B := by
  rw [leftSketchInverse_def, rightSketchInverse_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, ← Matrix.pinv_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

/-- Conjugate-transpose duality `(rightSketchInverse H D)ᴴ = leftSketchInverse D H`. -/
@[simp, grind =] theorem conjTranspose_rightSketchInverse {n q t : Type*} [Fintype n] [Fintype q]
    [Fintype t] (H : Matrix n q R) (D : Matrix n t R) :
    (rightSketchInverse H D)ᴴ = leftSketchInverse D H := by
  simpa only [Matrix.conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose (conjTranspose_leftSketchInverse D H).symm

/-- Unconditionally, `leftSketchInverse B F` is an outer `{2}`-inverse of `F`. -/
theorem isOuterInverse_leftSketchInverse {m r s : Type*} [Fintype m] [Fintype r] [Fintype s]
    (B : Matrix m s R) (F : Matrix m r R) :
    Matrix.IsOuterInverse F (leftSketchInverse B F) := by
  rw [Matrix.isOuterInverse_iff, leftSketchInverse_def]
  calc (Bᴴ * F).pinv * Bᴴ * F * ((Bᴴ * F).pinv * Bᴴ)
      = ((Bᴴ * F).pinv * (Bᴴ * F) * (Bᴴ * F).pinv) * Bᴴ := by simp only [Matrix.mul_assoc]
    _ = (Bᴴ * F).pinv * Bᴴ := by rw [Matrix.pinv_mul_self_mul_pinv]

/-- Unconditionally, `rightSketchInverse H D` is an outer `{2}`-inverse of `Hᴴ`. -/
theorem isOuterInverse_rightSketchInverse {n q t : Type*} [Fintype n] [Fintype q] [Fintype t]
    (H : Matrix n q R) (D : Matrix n t R) :
    Matrix.IsOuterInverse Hᴴ (rightSketchInverse H D) := by
  rw [← Matrix.isOuterInverse_conjTranspose_iff, Matrix.conjTranspose_conjTranspose,
    conjTranspose_rightSketchInverse]
  exact isOuterInverse_leftSketchInverse D H

/-- Unconditionally, the left oblique matrix `F * leftSketchInverse B F` is idempotent. -/
theorem isIdempotentElem_mul_leftSketchInverse {m r s : Type*} [Fintype m] [Fintype r]
    [Fintype s] (B : Matrix m s R) (F : Matrix m r R) :
    IsIdempotentElem (F * leftSketchInverse B F) :=
  (isOuterInverse_leftSketchInverse B F).isIdempotentElem_mul_left

/-- Unconditionally, `leftSketchInverse B F * F` is idempotent. -/
theorem isIdempotentElem_leftSketchInverse_mul {m r s : Type*} [Fintype m] [Fintype r]
    [Fintype s] (B : Matrix m s R) (F : Matrix m r R) :
    IsIdempotentElem (leftSketchInverse B F * F) :=
  (isOuterInverse_leftSketchInverse B F).isIdempotentElem_mul_right

/-- Unconditionally, the right oblique matrix `rightSketchInverse H D * Hᴴ` is idempotent. -/
theorem isIdempotentElem_rightSketchInverse_mul {n q t : Type*} [Fintype n] [Fintype q]
    [Fintype t] (H : Matrix n q R) (D : Matrix n t R) :
    IsIdempotentElem (rightSketchInverse H D * Hᴴ) :=
  (isOuterInverse_rightSketchInverse H D).isIdempotentElem_mul_right

/-- Unconditionally, `Hᴴ * rightSketchInverse H D` is idempotent. -/
theorem isIdempotentElem_mul_rightSketchInverse {n q t : Type*} [Fintype n] [Fintype q]
    [Fintype t] (H : Matrix n q R) (D : Matrix n t R) :
    IsIdempotentElem (Hᴴ * rightSketchInverse H D) :=
  (isOuterInverse_rightSketchInverse H D).isIdempotentElem_mul_left

/-- The rank of `leftSketchInverse B F` always equals `(Bᴴ * F).rank`. -/
theorem rank_leftSketchInverse_eq_sketch {m r s : Type*} [Fintype m] [Fintype r] [Fintype s]
    (B : Matrix m s R) (F : Matrix m r R) :
    (leftSketchInverse B F).rank = (Bᴴ * F).rank := by
  refine le_antisymm ?_ ?_
  · rw [leftSketchInverse_def, ← Matrix.rank_pinv (Bᴴ * F)]
    exact Matrix.rank_mul_le_left _ Bᴴ
  · calc (Bᴴ * F).rank
        = ((Bᴴ * F).pinv * (Bᴴ * F)).rank :=
            (Matrix.isReflexiveInverse_pinv (Bᴴ * F)).isInnerInverse.rank_mul_right.symm
      _ = (leftSketchInverse B F * F).rank := by
            rw [leftSketchInverse_def, Matrix.mul_assoc]
      _ ≤ (leftSketchInverse B F).rank := Matrix.rank_mul_le_left _ F

/-- The rank of `rightSketchInverse H D` always equals `(Hᴴ * D).rank`. -/
theorem rank_rightSketchInverse_eq_sketch {n q t : Type*} [Fintype n] [Fintype q] [Fintype t]
    (H : Matrix n q R) (D : Matrix n t R) :
    (rightSketchInverse H D).rank = (Hᴴ * D).rank := by
  have h := rank_leftSketchInverse_eq_sketch D H
  rw [← conjTranspose_rightSketchInverse, Matrix.rank_conjTranspose] at h
  calc (rightSketchInverse H D).rank = (Dᴴ * H).rank := h
    _ = ((Dᴴ * H)ᴴ).rank := (Matrix.rank_conjTranspose _).symm
    _ = (Hᴴ * D).rank := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- The rank of the left oblique projector `F * leftSketchInverse B F` equals `(Bᴴ * F).rank`. -/
theorem rank_mul_leftSketchInverse_eq_sketch {m r s : Type*} [Fintype m] [Fintype r] [Fintype s]
    (B : Matrix m s R) (F : Matrix m r R) :
    (F * leftSketchInverse B F).rank = (Bᴴ * F).rank := by
  refine le_antisymm ?_ ?_
  · rw [← rank_leftSketchInverse_eq_sketch B F]
    exact Matrix.rank_mul_le_right F _
  · calc (Bᴴ * F).rank
        = ((Bᴴ * F) * (Bᴴ * F).pinv * (Bᴴ * F)).rank := by
            rw [Matrix.mul_pinv_mul_self]
      _ = (Bᴴ * (F * leftSketchInverse B F) * F).rank := by
            rw [leftSketchInverse_def]; simp only [Matrix.mul_assoc]
      _ ≤ (Bᴴ * (F * leftSketchInverse B F)).rank := Matrix.rank_mul_le_left _ F
      _ ≤ (F * leftSketchInverse B F).rank := Matrix.rank_mul_le_right Bᴴ _

/-- The rank of the right oblique projector `rightSketchInverse H D * Hᴴ` equals
`(Hᴴ * D).rank`. -/
theorem rank_rightSketchInverse_mul_eq_sketch {n q t : Type*} [Fintype n] [Fintype q] [Fintype t]
    (H : Matrix n q R) (D : Matrix n t R) :
    (rightSketchInverse H D * Hᴴ).rank = (Hᴴ * D).rank := by
  have h := rank_mul_leftSketchInverse_eq_sketch D H
  have hct : (H * leftSketchInverse D H)ᴴ = rightSketchInverse H D * Hᴴ := by
    rw [Matrix.conjTranspose_mul, conjTranspose_leftSketchInverse]
  calc (rightSketchInverse H D * Hᴴ).rank
      = ((H * leftSketchInverse D H)ᴴ).rank := by rw [hct]
    _ = (H * leftSketchInverse D H).rank := Matrix.rank_conjTranspose _
    _ = (Dᴴ * H).rank := h
    _ = ((Dᴴ * H)ᴴ).rank := (Matrix.rank_conjTranspose _).symm
    _ = (Hᴴ * D).rank := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

omit [PartialOrder R] [StarOrderedRing R] in
private lemma isUnit_conjTranspose_mul_of_rank_eq_card {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq k] {B F : Matrix m k R} (h : (Bᴴ * F).rank = Fintype.card k) :
    IsUnit (Bᴴ * F) :=
  Matrix.mulVec_injective_iff_isUnit.mp
    ((Matrix.rank_eq_card_iff_mulVec_injective (Bᴴ * F)).mp h)

/-- In the square full-rank case `B F : Matrix m k R` with `(Bᴴ * F).rank = Fintype.card k`,
`leftSketchInverse B F` solves the left projector equation: `leftSketchInverse B F * F = 1`. -/
theorem leftSketchInverse_mul_self_of_rank_eq_card {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq k] {B F : Matrix m k R} (h : (Bᴴ * F).rank = Fintype.card k) :
    leftSketchInverse B F * F = 1 := by
  have hunit : IsUnit (Bᴴ * F) := isUnit_conjTranspose_mul_of_rank_eq_card h
  have hdet : IsUnit (Bᴴ * F).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [leftSketchInverse_def, Matrix.mul_assoc, Matrix.IsUnit.pinv_eq_inv hunit,
    Matrix.nonsing_inv_mul _ hdet]

/-- Expanded full-rank left projector identity `(Bᴴ * F).pinv * Bᴴ * F = 1` when
`(Bᴴ * F).rank = Fintype.card k`. -/
theorem pinv_conjTranspose_mul_self_mul_eq_one {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq k] {B F : Matrix m k R} (h : (Bᴴ * F).rank = Fintype.card k) :
    (Bᴴ * F).pinv * Bᴴ * F = 1 :=
  leftSketchInverse_mul_self_of_rank_eq_card h

/-- In the square full-rank case `H D : Matrix n k R` with `(Hᴴ * D).rank = Fintype.card k`,
`rightSketchInverse H D` solves the right projector equation:
`Hᴴ * rightSketchInverse H D = 1`. -/
theorem mul_rightSketchInverse_of_rank_eq_card {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {H D : Matrix n k R} (h : (Hᴴ * D).rank = Fintype.card k) :
    Hᴴ * rightSketchInverse H D = 1 := by
  have hunit : IsUnit (Hᴴ * D) := isUnit_conjTranspose_mul_of_rank_eq_card h
  have hdet : IsUnit (Hᴴ * D).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [rightSketchInverse_def, ← Matrix.mul_assoc, Matrix.IsUnit.pinv_eq_inv hunit,
    Matrix.mul_nonsing_inv _ hdet]

/-- Expanded full-rank right projector identity `Hᴴ * D * (Hᴴ * D).pinv = 1` when
`(Hᴴ * D).rank = Fintype.card k`. -/
theorem conjTranspose_mul_right_mul_pinv_eq_one {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {H D : Matrix n k R} (h : (Hᴴ * D).rank = Fintype.card k) :
    Hᴴ * D * (Hᴴ * D).pinv = 1 := by
  simpa only [rightSketchInverse_def, Matrix.mul_assoc] using
    mul_rightSketchInverse_of_rank_eq_card h

/-- **Left oblique sketch inner inverse.** Over a star-ordered field `R`, for any
`F : Matrix m r R` and `B : Matrix m s R` satisfying the rank-preserving condition
`(Bᴴ * F).rank = F.rank`, the matrix `leftSketchInverse B F = (Bᴴ * F).pinv * Bᴴ` is an inner
`{1}`-inverse of `F`. -/
theorem isInnerInverse_leftSketchInverse {m r s : Type*} [Fintype m] [Fintype r] [Fintype s]
    {F : Matrix m r R} {B : Matrix m s R} (h : (Bᴴ * F).rank = F.rank) :
    Matrix.IsInnerInverse F (leftSketchInverse B F) := by
  have hle : LinearMap.ker F.mulVecLin ≤ LinearMap.ker (Bᴴ * F).mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hrF := F.mulVecLin.finrank_range_add_finrank_ker
  have hrBF := (Bᴴ * F).mulVecLin.finrank_range_add_finrank_ker
  change F.rank + Module.finrank R (LinearMap.ker F.mulVecLin) =
    Module.finrank R (r → R) at hrF
  change (Bᴴ * F).rank + Module.finrank R (LinearMap.ker (Bᴴ * F).mulVecLin) =
    Module.finrank R (r → R) at hrBF
  have hker_dim :
      Module.finrank R (LinearMap.ker F.mulVecLin) =
        Module.finrank R (LinearMap.ker (Bᴴ * F).mulVecLin) := by
    omega
  have hker_eq : LinearMap.ker F.mulVecLin = LinearMap.ker (Bᴴ * F).mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle hker_dim
  have hmulVec : ∀ v : r → R, (F * ((Bᴴ * F).pinv * (Bᴴ * F))) *ᵥ v = F *ᵥ v := by
    intro v
    have hv_ker : v - (Bᴴ * F).pinv *ᵥ ((Bᴴ * F) *ᵥ v) ∈ LinearMap.ker (Bᴴ * F).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self, sub_self]
    rw [← hker_eq, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
      sub_eq_zero] at hv_ker
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hv_ker]
  have hmul : F * ((Bᴴ * F).pinv * (Bᴴ * F)) = F := by
    classical
    ext i j
    have hv := congrFun (hmulVec (Pi.single j 1)) i
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hv
  rw [Matrix.isInnerInverse_iff, leftSketchInverse_def]
  simpa only [Matrix.mul_assoc] using hmul

/-- When `(Bᴴ * F).rank = F.rank`, `leftSketchInverse B F` is a reflexive `{1,2}`-inverse of
`F`. -/
theorem isReflexiveInverse_leftSketchInverse {m r s : Type*} [Fintype m] [Fintype r] [Fintype s]
    {F : Matrix m r R} {B : Matrix m s R} (h : (Bᴴ * F).rank = F.rank) :
    Matrix.IsReflexiveInverse F (leftSketchInverse B F) :=
  ⟨isInnerInverse_leftSketchInverse h, isOuterInverse_leftSketchInverse B F⟩

/-- When `(Bᴴ * F).rank = F.rank`, `leftSketchInverse B F` has the same rank as `F`. -/
theorem rank_leftSketchInverse_eq {m r s : Type*} [Fintype m] [Fintype r] [Fintype s]
    {F : Matrix m r R} {B : Matrix m s R} (h : (Bᴴ * F).rank = F.rank) :
    (leftSketchInverse B F).rank = F.rank :=
  (isReflexiveInverse_leftSketchInverse h).rank_eq

/-- When `(Bᴴ * F).rank = F.rank`, the oblique projector `F * leftSketchInverse B F` has the same
rank as `F`. -/
theorem rank_mul_leftSketchInverse_eq {m r s : Type*} [Fintype m] [Fintype r] [Fintype s]
    {F : Matrix m r R} {B : Matrix m s R} (h : (Bᴴ * F).rank = F.rank) :
    (F * leftSketchInverse B F).rank = F.rank :=
  (isInnerInverse_leftSketchInverse h).rank_mul_left

/-- **Right oblique sketch inner inverse.** Over a star-ordered field `R`, for any
`H : Matrix n q R` and `D : Matrix n t R` satisfying the rank-preserving condition
`(Hᴴ * D).rank = H.rank`, the matrix `rightSketchInverse H D = D * (Hᴴ * D).pinv` is an inner
`{1}`-inverse of `Hᴴ`. -/
theorem isInnerInverse_rightSketchInverse {n q t : Type*} [Fintype n] [Fintype q] [Fintype t]
    {H : Matrix n q R} {D : Matrix n t R} (h : (Hᴴ * D).rank = H.rank) :
    Matrix.IsInnerInverse Hᴴ (rightSketchInverse H D) := by
  have hDH : (Dᴴ * H).rank = H.rank := by
    calc (Dᴴ * H).rank = ((Dᴴ * H)ᴴ).rank := (Matrix.rank_conjTranspose _).symm
      _ = (Hᴴ * D).rank := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = H.rank := h
  simpa only [conjTranspose_leftSketchInverse] using
    (isInnerInverse_leftSketchInverse hDH).conjTranspose

/-- When `(Hᴴ * D).rank = H.rank`, `rightSketchInverse H D` is a reflexive `{1,2}`-inverse of
`Hᴴ`. -/
theorem isReflexiveInverse_rightSketchInverse {n q t : Type*} [Fintype n] [Fintype q] [Fintype t]
    {H : Matrix n q R} {D : Matrix n t R} (h : (Hᴴ * D).rank = H.rank) :
    Matrix.IsReflexiveInverse Hᴴ (rightSketchInverse H D) :=
  ⟨isInnerInverse_rightSketchInverse h, isOuterInverse_rightSketchInverse H D⟩

/-- When `(Hᴴ * D).rank = H.rank`, `rightSketchInverse H D` has the same rank as `H`. -/
theorem rank_rightSketchInverse_eq {n q t : Type*} [Fintype n] [Fintype q] [Fintype t]
    {H : Matrix n q R} {D : Matrix n t R} (h : (Hᴴ * D).rank = H.rank) :
    (rightSketchInverse H D).rank = H.rank :=
  (rank_rightSketchInverse_eq_sketch H D).trans h

/-- When `(Hᴴ * D).rank = H.rank`, the oblique projector `rightSketchInverse H D * Hᴴ` has the
same rank as `H`. -/
theorem rank_rightSketchInverse_mul_eq {n q t : Type*} [Fintype n] [Fintype q] [Fintype t]
    {H : Matrix n q R} {D : Matrix n t R} (h : (Hᴴ * D).rank = H.rank) :
    (rightSketchInverse H D * Hᴴ).rank = H.rank :=
  (rank_rightSketchInverse_mul_eq_sketch H D).trans h

/-- **Rank-preserving oblique sketch generalized inverse theorem.** Over a star-ordered field `R`,
if `B` and `D` satisfy `(Bᴴ * F).rank = (Hᴴ * D).rank = F.rank = H.rank = k`, then
`leftSketchInverse B F = (Bᴴ * F).pinv * Bᴴ` is an inner `{1}`-inverse of `F` and
`rightSketchInverse H D = D * (Hᴴ * D).pinv` is an inner `{1}`-inverse of `Hᴴ`. -/
theorem theorem_idempotence {m n r q s t : Type*} [Fintype m] [Fintype n] [Fintype r]
    [Fintype q] [Fintype s] [Fintype t] {F : Matrix m r R} {B : Matrix m s R}
    {H : Matrix n q R} {D : Matrix n t R} {k : ℕ} (hBF : (Bᴴ * F).rank = k)
    (hHD : (Hᴴ * D).rank = k) (hF : F.rank = k) (hH : H.rank = k) :
    Matrix.IsInnerInverse F (leftSketchInverse B F) ∧
      Matrix.IsInnerInverse Hᴴ (rightSketchInverse H D) :=
  ⟨isInnerInverse_leftSketchInverse (hBF.trans hF.symm),
    isInnerInverse_rightSketchInverse (hHD.trans hH.symm)⟩

/-- Corollary of `theorem_idempotence`: under the rank-preserving conditions
`(Bᴴ * F).rank = (Hᴴ * D).rank = F.rank = H.rank = k`, `leftSketchInverse B F` and
`rightSketchInverse H D` are reflexive `{1,2}`-inverses of `F` and `Hᴴ`, and the corresponding
oblique matrices `F * leftSketchInverse B F` and `rightSketchInverse H D * Hᴴ` are idempotent
projectors of rank `k`. -/
theorem theorem_idempotence_projectors {m n r q s t : Type*} [Fintype m] [Fintype n] [Fintype r]
    [Fintype q] [Fintype s] [Fintype t] {F : Matrix m r R} {B : Matrix m s R}
    {H : Matrix n q R} {D : Matrix n t R} {k : ℕ} (hBF : (Bᴴ * F).rank = k)
    (hHD : (Hᴴ * D).rank = k) (hF : F.rank = k) (hH : H.rank = k) :
    Matrix.IsReflexiveInverse F (leftSketchInverse B F) ∧
      Matrix.IsReflexiveInverse Hᴴ (rightSketchInverse H D) ∧
      IsIdempotentElem (F * leftSketchInverse B F) ∧ (F * leftSketchInverse B F).rank = k ∧
      IsIdempotentElem (rightSketchInverse H D * Hᴴ) ∧ (rightSketchInverse H D * Hᴴ).rank = k :=
  ⟨isReflexiveInverse_leftSketchInverse (hBF.trans hF.symm),
    isReflexiveInverse_rightSketchInverse (hHD.trans hH.symm),
    isIdempotentElem_mul_leftSketchInverse B F,
    (rank_mul_leftSketchInverse_eq_sketch B F).trans hBF,
    isIdempotentElem_rightSketchInverse_mul H D,
    (rank_rightSketchInverse_mul_eq_sketch H D).trans hHD⟩

end ObliqueSketchInverses

/-! ### 5. Concrete rational examples from Sections 4 and 6 -/

section Examples

private lemma rank_eq_one_of_mul_ne_zero {m n : Type*} [Fintype n]
    {M : Matrix m n ℚ} (L : Matrix m (Fin 1) ℚ) (R₀ : Matrix (Fin 1) n ℚ)
    (hfac : M = L * R₀) (i : m) (j : n) (hij : M i j ≠ 0) :
    M.rank = 1 := by
  classical
  have hle : M.rank ≤ 1 := by
    calc M.rank = (L * R₀).rank := by rw [hfac]
      _ ≤ L.rank := Matrix.rank_mul_le_left L R₀
      _ ≤ Fintype.card (Fin 1) := L.rank_le_card_width
      _ = 1 := Fintype.card_fin 1
  have hne : M.rank ≠ 0 := by
    intro h0
    change Module.finrank ℚ (LinearMap.range M.mulVecLin) = 0 at h0
    have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hcol : M.mulVecLin (Pi.single j 1) = 0 := by
      rw [← Submodule.mem_bot ℚ, ← hbot]
      exact LinearMap.mem_range_self M.mulVecLin (Pi.single j 1)
    have hval := congrFun hcol i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
      Pi.zero_apply] at hval
    exact hij hval
  omega

/-- Verification of the `3 × 1` column-vector Penrose example from Section 4 over `ℚ`: for
`F = ![![1], ![0], ![1]]`, `F.pinv = ![![1/2, 0, 1/2]]`. -/
theorem sectionFour_column_pinv_example :
    let F : Matrix (Fin 3) (Fin 1) ℚ := Matrix.of ![![1], ![0], ![1]]
    let G : Matrix (Fin 1) (Fin 3) ℚ := Matrix.of ![![1 / 2, 0, 1 / 2]]
    F.pinv = G ∧ Matrix.IsMoorePenroseInverse F G := by
  intro F G
  have hFG : F * G = Matrix.of ![![1 / 2, 0, 1 / 2], ![0, 0, 0], ![1 / 2, 0, 1 / 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [F, G, Matrix.mul_apply, Fin.sum_univ_one]
  have hGF : G * F = 1 := by
    ext i j
    fin_cases i; fin_cases j
    norm_num [F, G, Matrix.mul_apply, Fin.sum_univ_three]
  have hMP : Matrix.IsMoorePenroseInverse F G := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc, hGF, Matrix.mul_one]
    · rw [hGF, Matrix.one_mul]
    · rw [hFG]
      refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> norm_num
    · rw [hGF]
      exact Matrix.isHermitian_one
  exact ⟨(Matrix.pinv_eq_iff_isMoorePenroseInverse).mpr hMP, hMP⟩

/-- Verification of the full-rank `3 × 2` oblique sketch example from Section 6 over `ℚ`:
`Bᴴ * F` and `Hᴴ * D` both have rank `2`, `leftSketchInverse B F * F = 1`, and
`Hᴴ * rightSketchInverse H D = 1`, matching the explicit matrices in Section 6. -/
theorem sectionSix_fullRank_example :
    let F : Matrix (Fin 3) (Fin 2) ℚ := Matrix.of ![![0, 1], ![1, 2], ![2, 7]]
    let H : Matrix (Fin 3) (Fin 2) ℚ := (Matrix.of ![![0, 1, 1 / 2], ![1, 2, 3 / 2]])ᴴ
    let B : Matrix (Fin 3) (Fin 2) ℚ := Matrix.of ![![1, 0], ![0, 1], ![1, 1]]
    let D : Matrix (Fin 3) (Fin 2) ℚ := Matrix.of ![![1, 0], ![0, 1], ![0, 1]]
    (Bᴴ * F).rank = 2 ∧ (Hᴴ * D).rank = 2 ∧
      leftSketchInverse B F * F = 1 ∧ Hᴴ * rightSketchInverse H D = 1 ∧
      leftSketchInverse B F = Matrix.of ![![-3 / 2, 4 / 3, -1 / 6], ![1 / 2, -1 / 3, 1 / 6]] ∧
      rightSketchInverse H D = Matrix.of ![![-7 / 3, 1], ![2 / 3, 0], ![2 / 3, 0]] := by
  intro F H B D
  let invBF : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![-3 / 2, 4 / 3], ![1 / 2, -1 / 3]]
  let invHD : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![-7 / 3, 1], ![2 / 3, 0]]
  have hBF_mul : invBF * (Bᴴ * F) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [invBF, B, F, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  have hBF_mul' : (Bᴴ * F) * invBF = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [invBF, B, F, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  have hHD_mul : invHD * (Hᴴ * D) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [invHD, H, D, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  have hHD_mul' : (Hᴴ * D) * invHD = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [invHD, H, D, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  have hBF_unit : IsUnit (Bᴴ * F) :=
    ⟨⟨Bᴴ * F, invBF, hBF_mul', hBF_mul⟩, rfl⟩
  have hHD_unit : IsUnit (Hᴴ * D) :=
    ⟨⟨Hᴴ * D, invHD, hHD_mul', hHD_mul⟩, rfl⟩
  have hBF_rank : (Bᴴ * F).rank = 2 := by
    simpa only [Fintype.card_fin] using
      (Matrix.rank_eq_card_iff_mulVec_injective (Bᴴ * F)).mpr
        (Matrix.mulVec_injective_iff_isUnit.mpr hBF_unit)
  have hHD_rank : (Hᴴ * D).rank = 2 := by
    simpa only [Fintype.card_fin] using
      (Matrix.rank_eq_card_iff_mulVec_injective (Hᴴ * D)).mpr
        (Matrix.mulVec_injective_iff_isUnit.mpr hHD_unit)
  have hBF_pinv : (Bᴴ * F).pinv = invBF := by
    rw [Matrix.IsUnit.pinv_eq_inv hBF_unit]
    exact Matrix.inv_eq_left_inv hBF_mul
  have hHD_pinv : (Hᴴ * D).pinv = invHD := by
    rw [Matrix.IsUnit.pinv_eq_inv hHD_unit]
    exact Matrix.inv_eq_left_inv hHD_mul
  have hY : leftSketchInverse B F =
      Matrix.of ![![-3 / 2, 4 / 3, -1 / 6], ![1 / 2, -1 / 3, 1 / 6]] := by
    rw [leftSketchInverse_def, hBF_pinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [invBF, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hX : rightSketchInverse H D = Matrix.of ![![-7 / 3, 1], ![2 / 3, 0], ![2 / 3, 0]] := by
    rw [rightSketchInverse_def, hHD_pinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [invHD, D, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hBF_rank, hHD_rank,
    leftSketchInverse_mul_self_of_rank_eq_card (by simpa only [Fintype.card_fin] using hBF_rank),
    mul_rightSketchInverse_of_rank_eq_card (by simpa only [Fintype.card_fin] using hHD_rank),
    hY, hX⟩

/-- Verification of the rank-deficient `2 × 3` oblique sketch example from Section 6 over `ℚ`:
all four matrices `F`, `H`, `Bᴴ * F`, and `Hᴴ * D` have rank `1` (strictly less than the ambient
dimensions), demonstrating joint non-vacuity of `theorem_idempotence` on genuine rank-deficient
factors and verifying the explicit oblique projectors. -/
theorem sectionSix_rankDeficient_example :
    let F : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![0, 1, 1 / 2], ![0, 2, 1]]
    let H : Matrix (Fin 3) (Fin 2) ℚ := Fᴴ
    let B : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![1, 0, 1], ![2, 0, 2]]
    let D : Matrix (Fin 3) (Fin 2) ℚ := Matrix.of ![![1, 1], ![0, 0], ![1, 1]]
    F.rank = 1 ∧ H.rank = 1 ∧ (Bᴴ * F).rank = 1 ∧ (Hᴴ * D).rank = 1 ∧
      Matrix.IsInnerInverse F (leftSketchInverse B F) ∧
      Matrix.IsInnerInverse Hᴴ (rightSketchInverse H D) ∧
      IsIdempotentElem (F * leftSketchInverse B F) ∧
      IsIdempotentElem (rightSketchInverse H D * Hᴴ) ∧
      leftSketchInverse B F = Matrix.of ![![0, 0], ![4 / 25, 8 / 25], ![2 / 25, 4 / 25]] ∧
      rightSketchInverse H D = Matrix.of ![![2 / 5, 4 / 5], ![0, 0], ![2 / 5, 4 / 5]] := by
  intro F H B D
  have hF_fac : F =
      (Matrix.of ![![1], ![2]] : Matrix (Fin 2) (Fin 1) ℚ) *
        (Matrix.of ![![0, 1, 1 / 2]] : Matrix (Fin 1) (Fin 3) ℚ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [F, Matrix.mul_apply, Fin.sum_univ_one]
  have hF_rank : F.rank = 1 :=
    rank_eq_one_of_mul_ne_zero _ _ hF_fac 0 1 (by norm_num [F])
  have hH_rank : H.rank = 1 := by
    simpa only [H, Matrix.rank_conjTranspose] using hF_rank
  have hBF_fac : Bᴴ * F =
      (Matrix.of ![![5], ![0], ![5]] : Matrix (Fin 3) (Fin 1) ℚ) *
        (Matrix.of ![![0, 1, 1 / 2]] : Matrix (Fin 1) (Fin 3) ℚ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, F, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_two]
  have hBF_rank : (Bᴴ * F).rank = 1 :=
    rank_eq_one_of_mul_ne_zero _ _ hBF_fac 0 1
      (by norm_num [B, F, Matrix.mul_apply, Fin.sum_univ_two])
  have hHD_fac : Hᴴ * D =
      (Matrix.of ![![1], ![2]] : Matrix (Fin 2) (Fin 1) ℚ) *
        (Matrix.of ![![1 / 2, 1 / 2]] : Matrix (Fin 1) (Fin 2) ℚ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H, F, D, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_three]
  have hHD_rank : (Hᴴ * D).rank = 1 :=
    rank_eq_one_of_mul_ne_zero _ _ hHD_fac 0 0
      (by norm_num [H, F, D, Matrix.mul_apply, Fin.sum_univ_three])
  obtain ⟨hInF, hInH⟩ := theorem_idempotence hBF_rank hHD_rank hF_rank hH_rank
  let GBF : Matrix (Fin 3) (Fin 3) ℚ :=
    Matrix.of ![![0, 0, 0], ![2 / 25, 0, 2 / 25], ![1 / 25, 0, 1 / 25]]
  let GHD : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of ![![1 / 5, 2 / 5], ![1 / 5, 2 / 5]]
  have hBF_pinv : (Bᴴ * F).pinv = GBF := by
    have hBF_eq : Bᴴ * F = Matrix.of ![![0, 5, 5 / 2], ![0, 0, 0], ![0, 5, 5 / 2]] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [B, F, Matrix.mul_apply, Fin.sum_univ_two]
    have h1 : (Bᴴ * F) * GBF =
        Matrix.of ![![1 / 2, 0, 1 / 2], ![0, 0, 0], ![1 / 2, 0, 1 / 2]] := by
      rw [hBF_eq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [GBF, Matrix.mul_apply, Fin.sum_univ_three]
    have h2 : GBF * (Bᴴ * F) =
        Matrix.of ![![0, 0, 0], ![0, 4 / 5, 2 / 5], ![0, 2 / 5, 1 / 5]] := by
      rw [hBF_eq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [GBF, Matrix.mul_apply, Fin.sum_univ_three]
    refine (Matrix.pinv_eq_iff_isMoorePenroseInverse).mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [h1, hBF_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]
    · rw [h2]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [GBF, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [h1]
      refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> norm_num
    · rw [h2]
      refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> norm_num
  have hHD_pinv : (Hᴴ * D).pinv = GHD := by
    have hHD_eq : Hᴴ * D = Matrix.of ![![1 / 2, 1 / 2], ![1, 1]] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [H, F, D, Matrix.mul_apply, Fin.sum_univ_three]
    have h1 : (Hᴴ * D) * GHD = Matrix.of ![![1 / 5, 2 / 5], ![2 / 5, 4 / 5]] := by
      rw [hHD_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [GHD, Matrix.mul_apply, Fin.sum_univ_two]
    have h2 : GHD * (Hᴴ * D) = Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]] := by
      rw [hHD_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [GHD, Matrix.mul_apply, Fin.sum_univ_two]
    refine (Matrix.pinv_eq_iff_isMoorePenroseInverse).mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [h1, hHD_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [h2]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [GHD, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [h1]
      refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> norm_num
    · rw [h2]
      refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> norm_num
  have hY : leftSketchInverse B F =
      Matrix.of ![![0, 0], ![4 / 25, 8 / 25], ![2 / 25, 4 / 25]] := by
    rw [leftSketchInverse_def, hBF_pinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [GBF, B, Matrix.mul_apply, Fin.sum_univ_three]
  have hX : rightSketchInverse H D = Matrix.of ![![2 / 5, 4 / 5], ![0, 0], ![2 / 5, 4 / 5]] := by
    rw [rightSketchInverse_def, hHD_pinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [GHD, D, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hF_rank, hH_rank, hBF_rank, hHD_rank, hInF, hInH,
    isIdempotentElem_mul_leftSketchInverse B F,
    isIdempotentElem_rightSketchInverse_mul H D, hY, hX⟩

end Examples

end Papers.arxiv_2304_12451
