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

public import Papers.arxiv_2304_12451.Projectors

import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Matrix Decompositions as Solutions of Linear Matrix Equations

This module formalizes Sections 2 and 7 of Michał P. Karpowicz's preprint
*The secret life of matrix factorizations: how matrix decompositions reveal and keep secrets of
linear equations and what we can do about it* (`arXiv:2304.12451`), working in Lean with standard
axioms over arbitrary rings, commutative rings, and star-ordered fields:

1. **Vector linear systems via generalized inverses**: consistency criteria and affine solution
   parametrizations `g = F.pinv *ᵥ a + (1 - F.pinv * F) *ᵥ y` and
   `g = Ystar *ᵥ a + (1 - Ystar * F) *ᵥ w` for any inner `{1}`-inverse `Ystar` of `F`.
2. **Penrose linear matrix equation theorem**: solvability equivalence
   `(∃ G, F * G * Hᴴ = A) ↔ F * Ystar * A * X * Hᴴ = A` and exact general solution
   `G = Ystar * A * X + W - Ystar * F * W * Hᴴ * X` for inner `{1}`-inverses `Ystar` of `F`
   and `X` of `Hᴴ`.
3. **Main reconstruction theorem for possibly rank-deficient factorizations**: sharp and
   rank-indexed reconstruction `F * G * Hᴴ = A` from `range A.mulVecLin ≤ range F.mulVecLin`,
   `range Aᴴ.mulVecLin ≤ range H.mulVecLin`, and the sketch rank-preservation conditions
   `(Bᴴ * F).rank = F.rank` and `(Hᴴ * D).rank = H.rank` using `leftSketchInverse B F` and
   `rightSketchInverse H D`.
4. **Counterexample and joint non-vacuity**: explicit `2 × 2` real counterexample refuting the
   Section 7 statement when the factor-rank hypotheses `F.rank = k` and `H.rank = k` are omitted,
   and joint non-vacuity of the main theorem on the `2 × 3` rank-`1` example over `ℚ`.

## Main declarations

* `Papers.«arxiv-2304.12451».exists_mulVec_eq_iff_innerInverse`
* `Papers.«arxiv-2304.12451».mulVec_eq_iff_exists_innerInverse`
* `Papers.«arxiv-2304.12451».vec_general_solution_innerInverse`
* `Papers.«arxiv-2304.12451».vec_general_solution_pinv`
* `Papers.«arxiv-2304.12451».lmeGeneralSolution`
* `Papers.«arxiv-2304.12451».penrose_lme_solvable_iff`
* `Papers.«arxiv-2304.12451».penrose_lme_general_solution`
* `Papers.«arxiv-2304.12451».penrose_lme_solution_iff`
* `Papers.«arxiv-2304.12451».penrose_lme_theorem`
* `Papers.«arxiv-2304.12451».mft_lme_reconstruct`
* `Papers.«arxiv-2304.12451».mft_lme_reconstruct_of_rank`
* `Papers.«arxiv-2304.12451».mft_lme_main_theorem`
* `Papers.«arxiv-2304.12451».thm_MFT_LME_counterexample_without_rank_FH`
* `Papers.«arxiv-2304.12451».mft_lme_rank_one_nonvacuity`

## Source correspondence

* Section 2 (*Main result*): `Papers.«arxiv-2304.12451».rank_bounds_of_rank_eq`,
  `Papers.«arxiv-2304.12451».mft_lme_main_theorem`.
* Section `\label{sec:Matrix decompositions}` (Section 7):
  - Vector systems `Fg = a` and affine solutions:
    `Papers.«arxiv-2304.12451».exists_mulVec_eq_iff_innerInverse`,
    `Papers.«arxiv-2304.12451».mulVec_eq_iff_exists_innerInverse`,
    `Papers.«arxiv-2304.12451».vec_general_solution_innerInverse`,
    `Papers.«arxiv-2304.12451».vec_general_solution_innerInverse_of_mem_range`,
    `Papers.«arxiv-2304.12451».mulVec_eq_iff_exists_pinv`,
    `Papers.«arxiv-2304.12451».vec_general_solution_pinv`,
    `Papers.«arxiv-2304.12451».vec_general_solution_leftSketchInverse`.
  - Theorem `\label{thm:Penrose}` and Equations `\label{eq:PenroseLME-oblique}`,
    `\label{eq:PenroseNSC-oblique}`, `\label{eq:PenroseProj-oblique}`:
    `Papers.«arxiv-2304.12451».lmeGeneralSolution`,
    `Papers.«arxiv-2304.12451».penrose_lme_solvable_iff`,
    `Papers.«arxiv-2304.12451».penrose_lme_homogeneous`,
    `Papers.«arxiv-2304.12451».penrose_lme_general_solution`,
    `Papers.«arxiv-2304.12451».penrose_lme_solution_iff`,
    `Papers.«arxiv-2304.12451».penrose_lme_theorem`.
  - Theorem `\label{thm:MFT-LME}` and Equations `\label{eq:YandX}`, `\label{eq:MF-LME}`,
    `\label{eq:MF-LME-solution}`:
    `Papers.«arxiv-2304.12451».mul_innerInverse_mul_of_range_le`,
    `Papers.«arxiv-2304.12451».mul_innerInverse_mul_conjTranspose_of_range_le`,
    `Papers.«arxiv-2304.12451».mul_leftSketchInverse_mul_of_range_le`,
    `Papers.«arxiv-2304.12451».mul_rightSketchInverse_mul_conjTranspose_of_range_le`,
    `Papers.«arxiv-2304.12451».sketch_penrose_compatibility`,
    `Papers.«arxiv-2304.12451».mft_lme_reconstruct`,
    `Papers.«arxiv-2304.12451».mft_lme_solution_iff`,
    `Papers.«arxiv-2304.12451».mft_lme_reconstruct_of_rank`.
* Section `\label{sec:Making it all work}` (Section 8) rank-`1` benchmark:
  `Papers.«arxiv-2304.12451».mft_lme_rank_one_nonvacuity`.

## Formalization notes

1. Both Section 2 and Section 7 (`\label{thm:MFT-LME}`) write `H ∈ 𝕂^{m×q}` in place of
   `H ∈ 𝕂^{n×q}`, whereas the range inclusion `C(A^*) ⊂ C(H)` for `A ∈ 𝕂^{m×n}` and the
   products `H^* D` (with `D ∈ 𝕂^{n×q}`) and `F G H^*` require `H ∈ 𝕂^{n×q}` (as also displayed
   later in Section 7 and used in Sections 6 and 8).
2. Section 7 (`\label{thm:MFT-LME}`) omits the rank conditions `rank(F) = k` and `rank(H) = k`
   stated in Section 2. Without them (or `(B^* F).rank = F.rank` and `(H^* D).rank = H.rank`),
   `Y^*` and `X` need not be inner `{1}`-inverses of `F` and `H^*`, and the reconstruction claim
   fails; see `Papers.«arxiv-2304.12451».thm_MFT_LME_counterexample_without_rank_FH`.
-/

@[expose] public section

namespace Papers.arxiv_2304_12451

open scoped Matrix

/-! ### 1. Vector linear systems via generalized inverses -/

section VectorLinearSystems

/-- Over any semiring `R`, if `Ystar` is an inner `{1}`-inverse of `F`, then the linear system
`F *ᵥ g = a` admits a solution if and only if `Ystar *ᵥ a` is a solution. -/
theorem exists_mulVec_eq_iff_innerInverse {R m r : Type*} [Semiring R] [Fintype m] [Fintype r]
    {F : Matrix m r R} {Ystar : Matrix r m R} (hY : Matrix.IsInnerInverse F Ystar) (a : m → R) :
    (∃ g : r → R, F *ᵥ g = a) ↔ F *ᵥ (Ystar *ᵥ a) = a :=
  hY.exists_mulVec_eq_iff

/-- Over any ring `R`, if `Ystar` is an inner `{1}`-inverse of `F` and `F *ᵥ (Ystar *ᵥ a) = a`,
then `F *ᵥ g = a` holds if and only if `g = Ystar *ᵥ a + (1 - Ystar * F) *ᵥ w` for some
`w : r → R`. -/
theorem mulVec_eq_iff_exists_innerInverse {R m r : Type*} [Ring R] [Fintype m] [Fintype r]
    [DecidableEq r] {F : Matrix m r R} {Ystar : Matrix r m R}
    (hY : Matrix.IsInnerInverse F Ystar) {a : m → R} (ha : F *ᵥ (Ystar *ᵥ a) = a) (g : r → R) :
    F *ᵥ g = a ↔ ∃ w : r → R, g = Ystar *ᵥ a + (1 - Ystar * F) *ᵥ w := by
  have hsub (w : r → R) : w - Ystar *ᵥ (F *ᵥ w) = (1 - Ystar * F) *ᵥ w := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  simpa only [hsub] using hY.mulVec_eq_iff_exists ha

/-- Over any ring `R`, if `Ystar` is an inner `{1}`-inverse of `F` and `F *ᵥ g = a` is solvable,
then for every `w : r → R`, the affine combination `Ystar *ᵥ a + (1 - Ystar * F) *ᵥ w` solves
`F *ᵥ g = a`. -/
theorem vec_general_solution_innerInverse {R m r : Type*} [Ring R] [Fintype m] [Fintype r]
    [DecidableEq r] {F : Matrix m r R} {Ystar : Matrix r m R}
    (hY : Matrix.IsInnerInverse F Ystar) {a : m → R} (ha : ∃ g₀ : r → R, F *ᵥ g₀ = a)
    (w : r → R) :
    F *ᵥ (Ystar *ᵥ a + (1 - Ystar * F) *ᵥ w) = a :=
  (mulVec_eq_iff_exists_innerInverse hY (hY.exists_mulVec_eq_iff.mp ha) _).mpr ⟨w, rfl⟩

/-- Over any commutative ring `R`, if `Ystar` is an inner `{1}`-inverse of `F` and `a` lies in
`LinearMap.range F.mulVecLin`, then `Ystar *ᵥ a + (1 - Ystar * F) *ᵥ w` solves `F *ᵥ g = a`
for every `w : r → R`. -/
theorem vec_general_solution_innerInverse_of_mem_range {R m r : Type*} [CommRing R] [Fintype m]
    [Fintype r] [DecidableEq r] {F : Matrix m r R} {Ystar : Matrix r m R}
    (hY : Matrix.IsInnerInverse F Ystar) {a : m → R} (ha : a ∈ LinearMap.range F.mulVecLin)
    (w : r → R) :
    F *ᵥ (Ystar *ᵥ a + (1 - Ystar * F) *ᵥ w) = a :=
  vec_general_solution_innerInverse hY ha w

/-- Over a star-ordered field `R`, if `a ∈ LinearMap.range F.mulVecLin`, then `F *ᵥ g = a` holds
if and only if `g = F.pinv *ᵥ a + (1 - F.pinv * F) *ᵥ y` for some `y : r → R`. -/
theorem mulVec_eq_iff_exists_pinv {R m r : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m] [Fintype r] [DecidableEq r] {F : Matrix m r R}
    {a : m → R} (ha : a ∈ LinearMap.range F.mulVecLin) (g : r → R) :
    F *ᵥ g = a ↔ ∃ y : r → R, g = F.pinv *ᵥ a + (1 - F.pinv * F) *ᵥ y :=
  mulVec_eq_iff_exists_innerInverse (Matrix.isReflexiveInverse_pinv F).isInnerInverse
    ((Matrix.isReflexiveInverse_pinv F).isInnerInverse.exists_mulVec_eq_iff.mp ha) g

/-- Over a star-ordered field `R`, if `a ∈ LinearMap.range F.mulVecLin`, then for every
`y : r → R`, the Moore–Penrose affine combination `F.pinv *ᵥ a + (1 - F.pinv * F) *ᵥ y` solves
`F *ᵥ g = a`. -/
theorem vec_general_solution_pinv {R m r : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m] [Fintype r] [DecidableEq r] {F : Matrix m r R}
    {a : m → R} (ha : a ∈ LinearMap.range F.mulVecLin) (y : r → R) :
    F *ᵥ (F.pinv *ᵥ a + (1 - F.pinv * F) *ᵥ y) = a :=
  (mulVec_eq_iff_exists_pinv ha _).mpr ⟨y, rfl⟩

/-- Over a star-ordered field `R`, if `(Bᴴ * F).rank = F.rank` and
`a ∈ LinearMap.range F.mulVecLin`, then `Ystar *ᵥ a + (1 - Ystar * F) *ᵥ w` with
`Ystar = leftSketchInverse B F` solves `F *ᵥ g = a` for every `w : r → R`. -/
theorem vec_general_solution_leftSketchInverse {R m r s : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype r] [Fintype s] [DecidableEq r]
    {F : Matrix m r R} {B : Matrix m s R} (hBF : (Bᴴ * F).rank = F.rank)
    {a : m → R} (ha : a ∈ LinearMap.range F.mulVecLin) (w : r → R) :
    F *ᵥ (leftSketchInverse B F *ᵥ a + (1 - leftSketchInverse B F * F) *ᵥ w) = a :=
  vec_general_solution_innerInverse (isInnerInverse_leftSketchInverse hBF) ha w

end VectorLinearSystems

/-! ### 2. Penrose linear matrix equation theorem -/

section PenroseLME

/-- Affine general solution `Ystar * A * X + W - Ystar * F * W * Hᴴ * X` to the linear matrix
equation `F * G * Hᴴ = A` associated with generalized inverses `Ystar` and `X` and an arbitrary
parameter matrix `W`. -/
def lmeGeneralSolution {R m n r q : Type*} [Ring R] [StarRing R]
    [Fintype m] [Fintype n] [Fintype r] [Fintype q]
    (Ystar : Matrix r m R) (F : Matrix m r R) (A : Matrix m n R)
    (H : Matrix n q R) (X : Matrix n q R) (W : Matrix r q R) : Matrix r q R :=
  Ystar * A * X + W - Ystar * F * W * Hᴴ * X

/-- Definitional unfolding of `lmeGeneralSolution`. -/
theorem lmeGeneralSolution_def {R m n r q : Type*} [Ring R] [StarRing R]
    [Fintype m] [Fintype n] [Fintype r] [Fintype q]
    (Ystar : Matrix r m R) (F : Matrix m r R) (A : Matrix m n R)
    (H : Matrix n q R) (X : Matrix n q R) (W : Matrix r q R) :
    lmeGeneralSolution Ystar F A H X W = Ystar * A * X + W - Ystar * F * W * Hᴴ * X := rfl

/-- Evaluating `lmeGeneralSolution` at `W = 0` yields the particular solution `Ystar * A * X`. -/
@[simp, grind =] theorem lmeGeneralSolution_zero {R m n r q : Type*} [Ring R] [StarRing R]
    [Fintype m] [Fintype n] [Fintype r] [Fintype q]
    (Ystar : Matrix r m R) (F : Matrix m r R) (A : Matrix m n R)
    (H : Matrix n q R) (X : Matrix n q R) :
    lmeGeneralSolution Ystar F A H X 0 = Ystar * A * X := by
  simp [lmeGeneralSolution_def]

/-- **Penrose solvability criterion.** Over any star-ring `R`, if `Ystar` is an inner
`{1}`-inverse of `F` and `X` is an inner `{1}`-inverse of `Hᴴ`, then the linear matrix equation
`F * G * Hᴴ = A` has a solution `G` if and only if `F * Ystar * A * X * Hᴴ = A`. -/
theorem penrose_lme_solvable_iff {R m n r q : Type*} [Ring R] [StarRing R]
    [Fintype m] [Fintype n] [Fintype r] [Fintype q]
    {F : Matrix m r R} {H : Matrix n q R} {A : Matrix m n R}
    {Ystar : Matrix r m R} {X : Matrix n q R}
    (hY : Matrix.IsInnerInverse F Ystar) (hX : Matrix.IsInnerInverse Hᴴ X) :
    (∃ G : Matrix r q R, F * G * Hᴴ = A) ↔ F * Ystar * A * X * Hᴴ = A := by
  refine ⟨?_, fun hsol ↦ ⟨Ystar * A * X, by simpa only [Matrix.mul_assoc] using hsol⟩⟩
  rintro ⟨G, rfl⟩
  calc F * Ystar * (F * G * Hᴴ) * X * Hᴴ
      = (F * Ystar * F) * G * (Hᴴ * X * Hᴴ) := by simp only [Matrix.mul_assoc]
    _ = F * G * Hᴴ := by rw [hY.mul_mul_eq_self, hX.mul_mul_eq_self]

/-- **Homogeneous linear matrix equation.** Over any star-ring `R`, if `Ystar` is an inner
`{1}`-inverse of `F` and `X` is an inner `{1}`-inverse of `Hᴴ`, then `W - Ystar * F * W * Hᴴ * X`
solves the homogeneous equation `F * G * Hᴴ = 0` for every `W : Matrix r q R`. -/
theorem penrose_lme_homogeneous {R m n r q : Type*} [Ring R] [StarRing R]
    [Fintype m] [Fintype n] [Fintype r] [Fintype q]
    {F : Matrix m r R} {H : Matrix n q R}
    {Ystar : Matrix r m R} {X : Matrix n q R}
    (hY : Matrix.IsInnerInverse F Ystar) (hX : Matrix.IsInnerInverse Hᴴ X)
    (W : Matrix r q R) :
    F * (W - Ystar * F * W * Hᴴ * X) * Hᴴ = 0 := by
  calc F * (W - Ystar * F * W * Hᴴ * X) * Hᴴ
      = F * W * Hᴴ - (F * Ystar * F) * W * (Hᴴ * X * Hᴴ) := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
    _ = F * W * Hᴴ - F * W * Hᴴ := by rw [hY.mul_mul_eq_self, hX.mul_mul_eq_self]
    _ = 0 := sub_self _

/-- **Penrose general solution formula.** Over any star-ring `R`, if `Ystar` is an inner
`{1}`-inverse of `F`, `X` is an inner `{1}`-inverse of `Hᴴ`, and `F * Ystar * A * X * Hᴴ = A`,
then `G = Ystar * A * X + W - Ystar * F * W * Hᴴ * X` solves `F * G * Hᴴ = A` for every
`W : Matrix r q R`. -/
theorem penrose_lme_general_solution {R m n r q : Type*} [Ring R] [StarRing R]
    [Fintype m] [Fintype n] [Fintype r] [Fintype q]
    {F : Matrix m r R} {H : Matrix n q R} {A : Matrix m n R}
    {Ystar : Matrix r m R} {X : Matrix n q R}
    (hY : Matrix.IsInnerInverse F Ystar) (hX : Matrix.IsInnerInverse Hᴴ X)
    (hsol : F * Ystar * A * X * Hᴴ = A) (W : Matrix r q R) :
    F * (Ystar * A * X + W - Ystar * F * W * Hᴴ * X) * Hᴴ = A := by
  have hsplit :
      Ystar * A * X + W - Ystar * F * W * Hᴴ * X =
        Ystar * A * X + (W - Ystar * F * W * Hᴴ * X) :=
    add_sub_assoc _ _ _
  rw [hsplit, Matrix.mul_add, Matrix.add_mul, penrose_lme_homogeneous hY hX W, add_zero]
  simpa only [Matrix.mul_assoc] using hsol

/-- Bundled-operator form of `penrose_lme_general_solution` for `lmeGeneralSolution`. -/
theorem mul_lmeGeneralSolution_mul_conjTranspose {R m n r q : Type*} [Ring R] [StarRing R]
    [Fintype m] [Fintype n] [Fintype r] [Fintype q]
    {F : Matrix m r R} {H : Matrix n q R} {A : Matrix m n R}
    {Ystar : Matrix r m R} {X : Matrix n q R}
    (hY : Matrix.IsInnerInverse F Ystar) (hX : Matrix.IsInnerInverse Hᴴ X)
    (hsol : F * Ystar * A * X * Hᴴ = A) (W : Matrix r q R) :
    F * lmeGeneralSolution Ystar F A H X W * Hᴴ = A :=
  penrose_lme_general_solution hY hX hsol W

/-- **Penrose solution-set characterization.** Over any star-ring `R`, if `Ystar` is an inner
`{1}`-inverse of `F`, `X` is an inner `{1}`-inverse of `Hᴴ`, and `F * Ystar * A * X * Hᴴ = A`,
then `F * G * Hᴴ = A` holds if and only if `G = Ystar * A * X + W - Ystar * F * W * Hᴴ * X`
for some `W : Matrix r q R`. -/
theorem penrose_lme_solution_iff {R m n r q : Type*} [Ring R] [StarRing R]
    [Fintype m] [Fintype n] [Fintype r] [Fintype q]
    {F : Matrix m r R} {H : Matrix n q R} {A : Matrix m n R}
    {Ystar : Matrix r m R} {X : Matrix n q R}
    (hY : Matrix.IsInnerInverse F Ystar) (hX : Matrix.IsInnerInverse Hᴴ X)
    (hsol : F * Ystar * A * X * Hᴴ = A) (G : Matrix r q R) :
    F * G * Hᴴ = A ↔ ∃ W : Matrix r q R, G = Ystar * A * X + W - Ystar * F * W * Hᴴ * X := by
  refine ⟨fun hG ↦ ⟨G, ?_⟩, ?_⟩
  · have hYAX : Ystar * F * G * Hᴴ * X = Ystar * A * X := by
      calc Ystar * F * G * Hᴴ * X
          = Ystar * (F * G * Hᴴ) * X := by simp only [Matrix.mul_assoc]
        _ = Ystar * A * X := by rw [hG]
    rw [hYAX, add_sub_cancel_left]
  · rintro ⟨W, rfl⟩
    exact penrose_lme_general_solution hY hX hsol W

/-- **Penrose linear matrix equation theorem.** Combines the solvability criterion
`penrose_lme_solvable_iff` and the complete solution-set characterization
`penrose_lme_solution_iff`. -/
theorem penrose_lme_theorem {R m n r q : Type*} [Ring R] [StarRing R]
    [Fintype m] [Fintype n] [Fintype r] [Fintype q]
    {F : Matrix m r R} {H : Matrix n q R} {A : Matrix m n R}
    {Ystar : Matrix r m R} {X : Matrix n q R}
    (hY : Matrix.IsInnerInverse F Ystar) (hX : Matrix.IsInnerInverse Hᴴ X) :
    ((∃ G : Matrix r q R, F * G * Hᴴ = A) ↔ F * Ystar * A * X * Hᴴ = A) ∧
      (F * Ystar * A * X * Hᴴ = A → ∀ G : Matrix r q R, F * G * Hᴴ = A ↔
        ∃ W : Matrix r q R, G = Ystar * A * X + W - Ystar * F * W * Hᴴ * X) :=
  ⟨penrose_lme_solvable_iff hY hX, fun hsol G ↦ penrose_lme_solution_iff hY hX hsol G⟩

end PenroseLME

/-! ### 3. Range-inclusion absorption and main factorization reconstruction theorem -/

section MainReconstruction

/-- Over any commutative ring `R`, if `Ystar` is an inner `{1}`-inverse of `F` and the column
space of `A` lies in the column space of `F`, then `F * Ystar * A = A`. -/
theorem mul_innerInverse_mul_of_range_le {R m n r : Type*} [CommRing R] [Fintype m] [Fintype n]
    [Fintype r] {A : Matrix m n R} {F : Matrix m r R} {Ystar : Matrix r m R}
    (hY : Matrix.IsInnerInverse F Ystar)
    (hAF : LinearMap.range A.mulVecLin ≤ LinearMap.range F.mulVecLin) :
    F * Ystar * A = A := by
  obtain ⟨U, hU⟩ := Matrix.exists_mul_eq_of_range_le fun j ↦
    hAF (Matrix.col_mem_range_mulVecLin A j)
  calc F * Ystar * A
      = F * Ystar * (F * U) := by rw [hU]
    _ = (F * Ystar * F) * U := by simp only [Matrix.mul_assoc]
    _ = F * U := by rw [hY.mul_mul_eq_self]
    _ = A := hU

/-- Over any commutative star-ring `R`, if `X` is an inner `{1}`-inverse of `Hᴴ` and the column
space of `Aᴴ` lies in the column space of `H`, then `A * X * Hᴴ = A`. -/
theorem mul_innerInverse_mul_conjTranspose_of_range_le {R m n q : Type*} [CommRing R]
    [StarRing R] [Fintype m] [Fintype n] [Fintype q]
    {A : Matrix m n R} {H : Matrix n q R} {X : Matrix n q R}
    (hX : Matrix.IsInnerInverse Hᴴ X)
    (hAH : LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.range H.mulVecLin) :
    A * X * Hᴴ = A := by
  obtain ⟨V, hV⟩ := Matrix.exists_mul_eq_of_range_le fun i ↦
    hAH (Matrix.col_mem_range_mulVecLin Aᴴ i)
  have hVH : Vᴴ * Hᴴ = A := by
    calc Vᴴ * Hᴴ = (H * V)ᴴ := (Matrix.conjTranspose_mul H V).symm
      _ = (Aᴴ)ᴴ := by rw [hV]
      _ = A := Matrix.conjTranspose_conjTranspose A
  calc A * X * Hᴴ
      = (Vᴴ * Hᴴ) * X * Hᴴ := by rw [hVH]
    _ = Vᴴ * (Hᴴ * X * Hᴴ) := by simp only [Matrix.mul_assoc]
    _ = Vᴴ * Hᴴ := by rw [hX.mul_mul_eq_self]
    _ = A := hVH

/-- Over a star-ordered field `R`, if `(Bᴴ * F).rank = F.rank` and
`LinearMap.range A.mulVecLin ≤ LinearMap.range F.mulVecLin`, then the oblique column projector
reproduces `A`: `F * leftSketchInverse B F * A = A`. -/
theorem mul_leftSketchInverse_mul_of_range_le {R m n r s : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype r] [Fintype s]
    {A : Matrix m n R} {F : Matrix m r R} {B : Matrix m s R}
    (hBF : (Bᴴ * F).rank = F.rank)
    (hAF : LinearMap.range A.mulVecLin ≤ LinearMap.range F.mulVecLin) :
    F * leftSketchInverse B F * A = A :=
  mul_innerInverse_mul_of_range_le (isInnerInverse_leftSketchInverse hBF) hAF

/-- Over a star-ordered field `R`, if `(Hᴴ * D).rank = H.rank` and
`LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.range H.mulVecLin`, then the oblique row projector
reproduces `A`: `A * rightSketchInverse H D * Hᴴ = A`. -/
theorem mul_rightSketchInverse_mul_conjTranspose_of_range_le {R m n q t : Type*} [Field R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype q]
    [Fintype t] {A : Matrix m n R} {H : Matrix n q R} {D : Matrix n t R}
    (hHD : (Hᴴ * D).rank = H.rank)
    (hAH : LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.range H.mulVecLin) :
    A * rightSketchInverse H D * Hᴴ = A :=
  mul_innerInverse_mul_conjTranspose_of_range_le (isInnerInverse_rightSketchInverse hHD) hAH

/-- Over a star-ordered field `R`, under the range-inclusion and sketch rank-preservation
hypotheses, the Penrose compatibility condition
`F * leftSketchInverse B F * A * rightSketchInverse H D * Hᴴ = A` holds. -/
theorem sketch_penrose_compatibility {R m n r q s t : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype r] [Fintype q]
    [Fintype s] [Fintype t] {A : Matrix m n R} {F : Matrix m r R} {H : Matrix n q R}
    {B : Matrix m s R} {D : Matrix n t R}
    (hAF : LinearMap.range A.mulVecLin ≤ LinearMap.range F.mulVecLin)
    (hAH : LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.range H.mulVecLin)
    (hBF : (Bᴴ * F).rank = F.rank) (hHD : (Hᴴ * D).rank = H.rank) :
    F * leftSketchInverse B F * A * rightSketchInverse H D * Hᴴ = A := by
  rw [mul_leftSketchInverse_mul_of_range_le hBF hAF,
    mul_rightSketchInverse_mul_conjTranspose_of_range_le hHD hAH]

/-- **Sharp matrix-factorization reconstruction theorem.** Over a star-ordered field `R`, whenever
`LinearMap.range A.mulVecLin ≤ LinearMap.range F.mulVecLin`,
`LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.range H.mulVecLin`, `(Bᴴ * F).rank = F.rank`, and
`(Hᴴ * D).rank = H.rank`, the matrix `A` factors as `F * G * Hᴴ = A` for
`G = Ystar * A * X + W - Ystar * F * W * Hᴴ * X` with `Ystar = leftSketchInverse B F`,
`X = rightSketchInverse H D`, and arbitrary `W : Matrix r q R`. -/
theorem mft_lme_reconstruct {R m n r q s t : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype r] [Fintype q] [Fintype s] [Fintype t]
    {A : Matrix m n R} {F : Matrix m r R} {H : Matrix n q R}
    {B : Matrix m s R} {D : Matrix n t R}
    (hAF : LinearMap.range A.mulVecLin ≤ LinearMap.range F.mulVecLin)
    (hAH : LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.range H.mulVecLin)
    (hBF : (Bᴴ * F).rank = F.rank) (hHD : (Hᴴ * D).rank = H.rank)
    (W : Matrix r q R) :
    F * (leftSketchInverse B F * A * rightSketchInverse H D + W -
        leftSketchInverse B F * F * W * Hᴴ * rightSketchInverse H D) * Hᴴ = A :=
  penrose_lme_general_solution
    (isInnerInverse_leftSketchInverse hBF)
    (isInnerInverse_rightSketchInverse hHD)
    (sketch_penrose_compatibility hAF hAH hBF hHD)
    W

/-- Exact characterization of all mixing matrices `G : Matrix r q R` satisfying `F * G * Hᴴ = A`
under the hypotheses of `mft_lme_reconstruct`. -/
theorem mft_lme_solution_iff {R m n r q s t : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype r] [Fintype q] [Fintype s] [Fintype t]
    {A : Matrix m n R} {F : Matrix m r R} {H : Matrix n q R}
    {B : Matrix m s R} {D : Matrix n t R}
    (hAF : LinearMap.range A.mulVecLin ≤ LinearMap.range F.mulVecLin)
    (hAH : LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.range H.mulVecLin)
    (hBF : (Bᴴ * F).rank = F.rank) (hHD : (Hᴴ * D).rank = H.rank)
    (G : Matrix r q R) :
    F * G * Hᴴ = A ↔
      ∃ W : Matrix r q R,
        G = leftSketchInverse B F * A * rightSketchInverse H D + W -
          leftSketchInverse B F * F * W * Hᴴ * rightSketchInverse H D :=
  penrose_lme_solution_iff
    (isInnerInverse_leftSketchInverse hBF)
    (isInnerInverse_rightSketchInverse hHD)
    (sketch_penrose_compatibility hAF hAH hBF hHD)
    G

/-- **Repaired rank-`k` reconstruction theorem.** Over a star-ordered field `R`, if `F` and `H`
have rank `k`, `LinearMap.range A.mulVecLin ≤ LinearMap.range F.mulVecLin`,
`LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.range H.mulVecLin`, and `(Bᴴ * F).rank = k` and
`(Hᴴ * D).rank = k`, then `A = F * G * Hᴴ` for
`G = leftSketchInverse B F * A * rightSketchInverse H D + W -`
`leftSketchInverse B F * F * W * Hᴴ * rightSketchInverse H D` and arbitrary `W : Matrix r q R`. -/
theorem mft_lme_reconstruct_of_rank {R m n r q s t : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype r] [Fintype q]
    [Fintype s] [Fintype t] {A : Matrix m n R} {F : Matrix m r R} {H : Matrix n q R}
    {B : Matrix m s R} {D : Matrix n t R} {k : ℕ}
    (hF : F.rank = k) (hH : H.rank = k)
    (hAF : LinearMap.range A.mulVecLin ≤ LinearMap.range F.mulVecLin)
    (hAH : LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.range H.mulVecLin)
    (hBF : (Bᴴ * F).rank = k) (hHD : (Hᴴ * D).rank = k)
    (W : Matrix r q R) :
    F * (leftSketchInverse B F * A * rightSketchInverse H D + W -
        leftSketchInverse B F * F * W * Hᴴ * rightSketchInverse H D) * Hᴴ = A :=
  mft_lme_reconstruct hAF hAH (hBF.trans hF.symm) (hHD.trans hH.symm) W

/-- Automatic dimension inequalities `k ≤ min |m| |n|`, `k ≤ |r|`, and `k ≤ |q|` satisfied by
rank-`k` matrices `A : Matrix m n K`, `F : Matrix m r K`, and `H : Matrix n q K`. -/
theorem rank_bounds_of_rank_eq {K m n r q : Type*} [Field K] [Fintype m] [Fintype n]
    [Fintype r] [Fintype q] {A : Matrix m n K} {F : Matrix m r K} {H : Matrix n q K} {k : ℕ}
    (hA : A.rank = k) (hF : F.rank = k) (hH : H.rank = k) :
    k ≤ min (Fintype.card m) (Fintype.card n) ∧ k ≤ Fintype.card r ∧ k ≤ Fintype.card q :=
  ⟨le_min (hA ▸ A.rank_le_card_height) (hA ▸ A.rank_le_card_width),
    hF ▸ F.rank_le_card_width, hH ▸ H.rank_le_card_width⟩

/-- **Main factorization reconstruction theorem.** Over a star-ordered field `R`, for rank-`k`
matrices `A : Matrix m n R`, `F : Matrix m r R`, and `H : Matrix n q R` satisfying
`LinearMap.range A.mulVecLin ≤ LinearMap.range F.mulVecLin`,
`LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.range H.mulVecLin`, `(Bᴴ * F).rank = k`, and
`(Hᴴ * D).rank = k`, and any `W : Matrix r q R`, the oblique mixing matrix
`G = leftSketchInverse B F * A * rightSketchInverse H D + W -`
`leftSketchInverse B F * F * W * Hᴴ * rightSketchInverse H D` satisfies `F * G * Hᴴ = A` and
`(F * G * Hᴴ).rank = k`. -/
theorem mft_lme_main_theorem {R m n r q : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype r] [Fintype q]
    {A : Matrix m n R} {F : Matrix m r R} {H : Matrix n q R}
    {B : Matrix m r R} {D : Matrix n q R} {k : ℕ}
    (hA : A.rank = k) (hF : F.rank = k) (hH : H.rank = k)
    (hAF : LinearMap.range A.mulVecLin ≤ LinearMap.range F.mulVecLin)
    (hAH : LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.range H.mulVecLin)
    (hBF : (Bᴴ * F).rank = k) (hHD : (Hᴴ * D).rank = k)
    (W : Matrix r q R) :
    F * (leftSketchInverse B F * A * rightSketchInverse H D + W -
        leftSketchInverse B F * F * W * Hᴴ * rightSketchInverse H D) * Hᴴ = A ∧
      (F * (leftSketchInverse B F * A * rightSketchInverse H D + W -
        leftSketchInverse B F * F * W * Hᴴ * rightSketchInverse H D) * Hᴴ).rank = k := by
  have hrec := mft_lme_reconstruct_of_rank hF hH hAF hAH hBF hHD W
  exact ⟨hrec, (congrArg Matrix.rank hrec).trans hA⟩

end MainReconstruction

/-! ### 4. Counterexample without factor-rank hypotheses and rank-1 non-vacuity -/

section CounterexampleAndWitness

private lemma rank_eq_one_of_mul_ne_zero {R m n : Type*} [Field R] [Fintype n]
    {M : Matrix m n R} (L : Matrix m (Fin 1) R) (R₀ : Matrix (Fin 1) n R)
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
    change Module.finrank R (LinearMap.range M.mulVecLin) = 0 at h0
    have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hcol : M.mulVecLin (Pi.single j 1) = 0 := by
      rw [← Submodule.mem_bot R, ← hbot]
      exact LinearMap.mem_range_self M.mulVecLin (Pi.single j 1)
    have hval := congrFun hcol i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
      Pi.zero_apply] at hval
    exact hij hval
  omega

/-- Field-parametric `2 × 2` counterexample showing that without the factor-rank hypotheses
`F.rank = k` and `H.rank = k`, all other hypotheses of the main reconstruction theorem can hold
while the sketch reconstruction fails at `W = 0`. -/
theorem thm_MFT_LME_counterexample_without_rank_FH_field {R : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] :
    let A : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 0], ![0, 0]]
    let F : Matrix (Fin 2) (Fin 2) R := 1
    let H : Matrix (Fin 2) (Fin 2) R := 1
    let B : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, 0], ![0, 1]]
    let D : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, 0], ![0, 1]]
    let W : Matrix (Fin 2) (Fin 2) R := 0
    A.rank = 1 ∧ 1 ≤ Fintype.card (Fin 2) ∧
      LinearMap.range A.mulVecLin ≤ LinearMap.range F.mulVecLin ∧
      LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.range H.mulVecLin ∧
      (Bᴴ * F).rank = 1 ∧ (Hᴴ * D).rank = 1 ∧
      F * (leftSketchInverse B F * A * rightSketchInverse H D + W -
        leftSketchInverse B F * F * W * Hᴴ * rightSketchInverse H D) * Hᴴ ≠ A := by
  intro A F H B D W
  have hA_fac : A =
      (Matrix.of ![![1], ![0]] : Matrix (Fin 2) (Fin 1) R) *
        (Matrix.of ![![1, 0]] : Matrix (Fin 1) (Fin 2) R) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have hA_rank : A.rank = 1 :=
    rank_eq_one_of_mul_ne_zero _ _ hA_fac 0 0 (by simp [A])
  have hB_fac : B =
      (Matrix.of ![![0], ![1]] : Matrix (Fin 2) (Fin 1) R) *
        (Matrix.of ![![0, 1]] : Matrix (Fin 1) (Fin 2) R) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]
  have hB_rank : B.rank = 1 :=
    rank_eq_one_of_mul_ne_zero _ _ hB_fac 1 1 (by simp [B])
  have hBF_rank : (Bᴴ * F).rank = 1 := by
    simpa only [F, Matrix.mul_one, Matrix.rank_conjTranspose] using hB_rank
  have hHD_rank : (Hᴴ * D).rank = 1 := by
    simpa only [H, D, Matrix.conjTranspose_one, Matrix.one_mul] using hB_rank
  have hAF : LinearMap.range A.mulVecLin ≤ LinearMap.range F.mulVecLin := by
    rintro y ⟨x, rfl⟩
    exact ⟨A *ᵥ x, by simp [F]⟩
  have hAH : LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.range H.mulVecLin := by
    rintro y ⟨x, rfl⟩
    exact ⟨Aᴴ *ᵥ x, by simp [H]⟩
  have hBH : Bᴴ = B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hBB : B * B = B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hB_herm : B.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [B]
  have hB_pinv : B.pinv = B := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [hBB, hBB]
    · rw [hBB, hBB]
    · rw [hBB]; exact hB_herm
    · rw [hBB]; exact hB_herm
  have hY : leftSketchInverse B F = B := by
    dsimp only [F]
    rw [leftSketchInverse_def, Matrix.mul_one, hBH, hB_pinv, hBB]
  have hX : rightSketchInverse H D = B := by
    dsimp only [H, D]
    rw [rightSketchInverse_def, Matrix.conjTranspose_one, Matrix.one_mul, hB_pinv, hBB]
  have hneq :
      F * (leftSketchInverse B F * A * rightSketchInverse H D + W -
        leftSketchInverse B F * F * W * Hᴴ * rightSketchInverse H D) * Hᴴ ≠ A := by
    rw [hY, hX]
    dsimp only [F, H, W]
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, add_zero, sub_zero]
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0) h
    simp [B, A, Matrix.mul_apply] at h00
  exact ⟨hA_rank, by simp, hAF, hAH, hBF_rank, hHD_rank, hneq⟩

/-- Explicit `2 × 2` real counterexample refuting the main reconstruction claim when the hypotheses
`F.rank = k` and `H.rank = k` are omitted: `A = diag(1, 0)` has rank `1`, `F = H = 1` have
rank `2`, `B = D = diag(0, 1)` satisfy `(Bᴴ * F).rank = (Hᴴ * D).rank = 1`, and at `W = 0` the
formula evaluates to `0 ≠ A`. -/
theorem thm_MFT_LME_counterexample_without_rank_FH :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let F : Matrix (Fin 2) (Fin 2) ℝ := 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
    let W : Matrix (Fin 2) (Fin 2) ℝ := 0
    A.rank = 1 ∧ 1 ≤ Fintype.card (Fin 2) ∧
      LinearMap.range A.mulVecLin ≤ LinearMap.range F.mulVecLin ∧
      LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.range H.mulVecLin ∧
      (Bᴴ * F).rank = 1 ∧ (Hᴴ * D).rank = 1 ∧
      F * (leftSketchInverse B F * A * rightSketchInverse H D + W -
        leftSketchInverse B F * F * W * Hᴴ * rightSketchInverse H D) * Hᴴ ≠ A :=
  thm_MFT_LME_counterexample_without_rank_FH_field

/-- Joint non-vacuity witness for `mft_lme_main_theorem` on the `2 × 3` rank-`1` example over `ℚ`:
all rank, dimension, range-inclusion, and sketch rank-preservation hypotheses hold simultaneously
on genuinely rank-deficient factors, and `F * G * Hᴴ = A` holds for every mixing parameter
`W : Matrix (Fin 3) (Fin 2) ℚ`. -/
theorem mft_lme_rank_one_nonvacuity :
    let A : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![0, 1, 1 / 2], ![0, 2, 1]]
    let F : Matrix (Fin 2) (Fin 3) ℚ := A
    let H : Matrix (Fin 3) (Fin 2) ℚ := Aᴴ
    let B : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![1, 0, 1], ![2, 0, 2]]
    let D : Matrix (Fin 3) (Fin 2) ℚ := Matrix.of ![![1, 1], ![0, 0], ![1, 1]]
    A.rank = 1 ∧ F.rank = 1 ∧ H.rank = 1 ∧
      1 ≤ min (Fintype.card (Fin 2)) (Fintype.card (Fin 3)) ∧
      1 ≤ Fintype.card (Fin 3) ∧ 1 ≤ Fintype.card (Fin 2) ∧
      LinearMap.range A.mulVecLin ≤ LinearMap.range F.mulVecLin ∧
      LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.range H.mulVecLin ∧
      (Bᴴ * F).rank = 1 ∧ (Hᴴ * D).rank = 1 ∧
      leftSketchInverse B F * A * rightSketchInverse H D =
        Matrix.of ![![0, 0], ![4 / 25, 8 / 25], ![2 / 25, 4 / 25]] ∧
      ∀ W : Matrix (Fin 3) (Fin 2) ℚ,
        F * (leftSketchInverse B F * A * rightSketchInverse H D + W -
          leftSketchInverse B F * F * W * Hᴴ * rightSketchInverse H D) * Hᴴ = A := by
  intro A F H B D
  obtain ⟨hF_rank, hH_rank, hBF_rank, hHD_rank, _, _, _, _, hY, hX⟩ :=
    sectionSix_rankDeficient_example
  have hA_rank : A.rank = 1 := hF_rank
  have hAF : LinearMap.range A.mulVecLin ≤ LinearMap.range F.mulVecLin := le_rfl
  have hAH : LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.range H.mulVecLin := le_rfl
  obtain ⟨hmn, hr, hq⟩ := rank_bounds_of_rank_eq hA_rank hF_rank hH_rank
  have hYAX :
      leftSketchInverse B F * A * rightSketchInverse H D =
        Matrix.of ![![0, 0], ![4 / 25, 8 / 25], ![2 / 25, 4 / 25]] := by
    rw [hY, hX]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  exact ⟨hA_rank, hF_rank, hH_rank, hmn, hr, hq, hAF, hAH, hBF_rank, hHD_rank, hYAX,
    fun W ↦ (mft_lme_main_theorem hA_rank hF_rank hH_rank hAF hAH hBF_rank hHD_rank W).1⟩

end CounterexampleAndWitness

end Papers.arxiv_2304_12451
