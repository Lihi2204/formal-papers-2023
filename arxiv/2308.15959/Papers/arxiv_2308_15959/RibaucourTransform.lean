module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Doliwa, "B\"{a}cklund transformations
   as integrable discretization. The geometric approach", arXiv:2308.15959 (v3),
   https://arxiv.org/abs/2308.15959v3, DOI: https://doi.org/10.46298/ocnmp.12215. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15959.FundamentalTransform

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orthogonal Conjugate Nets and the Vectorial Ribaucour Transformation

This module formalizes the first part of Section 4 of Adam Doliwa, *"Bäcklund transformations as
integrable discretization. The geometric approach"*, `arXiv:2308.15959v3`, under standard Lean
axioms.

## Main declarations

* `IsOrthogonalConjugateNetOn`, `ribaucourHalfNormSq`, `ribaucourPosProj`,
  `isConjugateNetOn_ribaucourHalfNormSq_iff`, `isOrthogonalConjugateNetOn_iff_halfNormSq`,
  `linearSol_ribaucourPosProj_iff`: orthogonal conjugate nets and characterizations via `ρ` and
  `X^\circ`.
* `ribaucourDualSol`, `IsRibaucourMatrixConstraintOn`, `IsRibaucourColConstraintOn`,
  `ribaucourDualSol_linear`, `exists_ribaucourMatrixPotential_on_box`,
  `isColPotentialOn_ribaucourSub`, `exists_ribaucourColAndPosPotentials_on_box`: Ribaucour
  reduction and box existence of constrained potentials.
* `ribaucourHalfNormSq_transform`, `inner_ribaucourTransformX`, `ribaucourTransformX_orthogonal`,
  `ribaucourPosProj_transform`, `coordPartial_ribaucourHalfNormSq_transform`,
  `ribaucourTransform_isOrthogonalConjugateNetOn`: vectorial Ribaucour transformation preserving
  orthogonality and transforming `ρ` and `X^\circ`.

## Source correspondence

Corresponds to `OCNMP_Special_1_Doliwa.tex` (Section 4, lines
824–869): lines 834–847 (Section 1), lines 850–860 (Section 2), and lines 861–868 (Section 3,
Eq. (4.5)).
(See `RibaucourPermutability.lean` and `RibaucourConcircularity.lean` for lines 870–911.)

## Formalization Notes

None.
-/

public section

open Filter Function Matrix Set
open scoped ContDiff RealInnerProductSpace Topology Matrix.Norms.Operator

namespace Papers.arxiv_2308_15959

open CoordPartial

section Helpers

private lemma dAt {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {n : WithTop ℕ∞} (hn : 1 ≤ n) {f : (Fin N → ℝ) → F}
    (hf : ContDiffOn ℝ n f U) {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N) :
    DifferentiableAt ℝ (fun t ↦ f (Function.update x i t)) (x i) :=
  hf.differentiableAt_update hU hn hx i

private lemma coordPartial_inner_gen {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F G : (Fin N → ℝ) → E} {i : Fin N} {x : Fin N → ℝ}
    (hF : DifferentiableAt ℝ (fun t ↦ F (Function.update x i t)) (x i))
    (hG : DifferentiableAt ℝ (fun t ↦ G (Function.update x i t)) (x i)) :
    coordPartial (fun y ↦ ⟪F y, G y⟫) i x =
      ⟪coordPartial F i x, G x⟫ + ⟪F x, coordPartial G i x⟫ := by
  rw [coordPartial_def, deriv_inner_apply (𝕜 := ℝ) hF hG, add_comm]; simp [coordPartial_def]

private lemma cp_inner_loc {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {F G : (Fin N → ℝ) → E} (hF : ContDiffOn ℝ 1 F U)
    (hG : ContDiffOn ℝ 1 G U) {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N) :
    coordPartial (fun y ↦ ⟪F y, G y⟫) i x =
      ⟪coordPartial F i x, G x⟫ + ⟪F x, coordPartial G i x⟫ :=
  coordPartial_inner_gen (dAt hU le_rfl hF hx i) (dAt hU le_rfl hG hx i)

private lemma cp_sub_loc {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {f g : (Fin N → ℝ) → F} (hf : ContDiffOn ℝ 1 f U)
    (hg : ContDiffOn ℝ 1 g U) {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N) :
    coordPartial (fun y ↦ f y - g y) i x = coordPartial f i x - coordPartial g i x :=
  coordPartial_sub (dAt hU le_rfl hf hx i) (dAt hU le_rfl hg hx i)

private lemma cp_add_loc {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {f g : (Fin N → ℝ) → F} (hf : ContDiffOn ℝ 1 f U)
    (hg : ContDiffOn ℝ 1 g U) {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N) :
    coordPartial (fun y ↦ f y + g y) i x = coordPartial f i x + coordPartial g i x :=
  coordPartial_add (dAt hU le_rfl hf hx i) (dAt hU le_rfl hg hx i)

private noncomputable def matEntryCLM_loc {K L : Type*} [Fintype K] [Fintype L] (p : K)
    (q : L) : Matrix K L ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M p q, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by change ‖M p q‖ ≤ 1 * ‖M‖; simpa using Matrix.norm_apply_le_linfty_opNorm M p q

private lemma contDiffOn_matrix_of_loc {N : ℕ} {K L : Type*} [Fintype K] [Fintype L]
    {n : WithTop ℕ∞} {U : Set (Fin N → ℝ)} {F : (Fin N → ℝ) → K → L → ℝ}
    (hF : ∀ p q, ContDiffOn ℝ n (fun y ↦ F y p q) U) :
    ContDiffOn ℝ n (fun y ↦ Matrix.of (F y)) U := by
  let matOf : (K → L → ℝ) →L[ℝ] Matrix K L ℝ := LinearMap.mkContinuous
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (Fintype.card L) fun f ↦ by
      have hsup : ((Finset.univ : Finset K).sup fun k ↦ ∑ l : L, ‖f k l‖₊) ≤
          (Fintype.card L : NNReal) * ‖f‖₊ := Finset.sup_le fun k _ ↦ (Finset.sum_le_sum
        fun l _ ↦ (nnNorm_le_pi_nnNorm (f k) l).trans (nnNorm_le_pi_nnNorm f k)).trans (by simp)
      change ‖Matrix.of f‖ ≤ (Fintype.card L : ℝ) * ‖f‖
      rw [Matrix.linfty_opNorm_def]; exact_mod_cast hsup
  exact matOf.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun p ↦ contDiffOn_pi.mpr fun q ↦ hF p q)

private lemma contDiffOn_matrix_entry_loc {N : ℕ} {K L : Type*} [Fintype K] [Fintype L]
    {n : WithTop ℕ∞} {U : Set (Fin N → ℝ)} {B : (Fin N → ℝ) → Matrix K L ℝ}
    (hB : ContDiffOn ℝ n B U) (p : K) (q : L) : ContDiffOn ℝ n (fun y ↦ B y p q) U :=
  (matEntryCLM_loc p q).contDiff.comp_contDiffOn hB

private lemma coordPartial_matrix_apply_loc {N : ℕ} {K L : Type*} [Fintype K] [Fintype L]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {B : (Fin N → ℝ) → Matrix K L ℝ}
    (hB : ContDiffOn ℝ 1 B U) {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N) (p : K) (q : L) :
    coordPartial (fun y ↦ B y p q) i x = coordPartial B i x p q := by
  rw [coordPartial_def, coordPartial_def]
  exact ((matEntryCLM_loc p q).hasFDerivAt.comp_hasDerivAt (x i)
    (dAt hU le_rfl hB hx i).hasDerivAt).deriv

private lemma contDiffOn_matrix_det_loc {N : ℕ} {K : Type*} [Fintype K] [DecidableEq K]
    {n : WithTop ℕ∞} {U : Set (Fin N → ℝ)} {B : (Fin N → ℝ) → Matrix K K ℝ}
    (hB : ContDiffOn ℝ n B U) : ContDiffOn ℝ n (fun y ↦ (B y).det) U := by
  rw [show (fun y ↦ (B y).det) =
      fun y ↦ ∑ σ : Equiv.Perm K, (Equiv.Perm.sign σ : ℝ) * ∏ p : K, B y (σ p) p by
    ext y; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul
    (contDiffOn_prod fun p _ ↦ contDiffOn_matrix_entry_loc hB (σ p) p)

private lemma contDiffOn_matrix_inv_loc {N : ℕ} {K : Type*} [Fintype K] [DecidableEq K]
    {n : WithTop ℕ∞} {U : Set (Fin N → ℝ)} {B : (Fin N → ℝ) → Matrix K K ℝ}
    (hB : ContDiffOn ℝ n B U) (hunit : ∀ y ∈ U, IsUnit (B y)) :
    ContDiffOn ℝ n (fun y ↦ (B y)⁻¹) U := by
  have hadj : ContDiffOn ℝ n (fun y ↦ (B y).adjugate) U :=
    contDiffOn_matrix_of_loc (F := fun y p q ↦ (B y).adjugate p q) fun p q ↦ by
      have heq : (fun y ↦ (B y).adjugate p q) = fun y ↦ (Matrix.of fun r s ↦
          if r = q then (Pi.single p (1 : ℝ) : K → ℝ) s else B y r s).det := by
        ext y; rw [Matrix.adjugate_apply]; congr 1; ext r s; by_cases hrq : r = q <;> simp [hrq]
      change ContDiffOn ℝ n (fun y ↦ (B y).adjugate p q) U; rw [heq]
      refine contDiffOn_matrix_det_loc (contDiffOn_matrix_of_loc fun r s ↦ ?_)
      by_cases hrq : r = q
      · simpa [hrq] using (contDiffOn_const : ContDiffOn ℝ n
          (fun _ : Fin N → ℝ ↦ (Pi.single p (1 : ℝ) : K → ℝ) s) U)
      · simpa [hrq] using contDiffOn_matrix_entry_loc hB r s
  exact (((contDiffOn_matrix_det_loc hB).inv fun y hy ↦
    ((Matrix.isUnit_iff_isUnit_det (B y)).mp (hunit y hy)).ne_zero).smul hadj).congr fun y _ ↦ by
    change (B y)⁻¹ = (B y).det⁻¹ • (B y).adjugate; rw [Matrix.inv_def, Ring.inverse_eq_inv']

private lemma contDiffOn_mulVec_apply_loc {N : ℕ} {K L : Type*} [Fintype K] [Fintype L]
    {n : WithTop ℕ∞} {U : Set (Fin N → ℝ)} {B : (Fin N → ℝ) → Matrix K L ℝ}
    {v : (Fin N → ℝ) → L → ℝ} (hB : ContDiffOn ℝ n B U)
    (hv : ∀ l, ContDiffOn ℝ n (fun y ↦ v y l) U) (p : K) :
    ContDiffOn ℝ n (fun y ↦ (B y *ᵥ v y) p) U :=
  ContDiffOn.sum fun l _ ↦ (contDiffOn_matrix_entry_loc hB p l).mul (hv l)

private lemma mulVec_inv_mulVec_cancel {K : Type*} [Fintype K] [DecidableEq K]
    {M : Matrix K K ℝ} (hM : IsUnit M) (v : K → ℝ) : M *ᵥ (M⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
    Matrix.one_mulVec]

private lemma inner_sum_omega_eq {K E : Type*} [Fintype K] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : K → E} {Θ : Matrix K K ℝ}
    (hΘ : ∀ p q : K, Θ q p + Θ p q = ⟪Ω p, Ω q⟫) (u v : K → ℝ) :
    ⟪∑ p : K, u p • Ω p, ∑ q : K, v q • Ω q⟫ = dotProduct v (Θ *ᵥ u) + dotProduct u (Θ *ᵥ v) := by
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (f := fun p q ↦ u p * (Θ p q * v q)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [← hΘ p q]; ring

end Helpers

/-! ### 1. Orthogonal Conjugate Nets and the `ρ = (1/2) ⟪r, r⟫` Characterization -/

section OrthogonalConjugateNets

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An `N`-dimensional orthogonal conjugate net: a conjugate net `r` on an open set `U` whose
coordinate tangent vectors `∂_i r` and `∂_j r` are pairwise orthogonal on `U` for `i ≠ j`. -/
def IsOrthogonalConjugateNetOn (r : (Fin N → ℝ) → E) (U : Set (Fin N → ℝ))
    (a : Fin N → Fin N → (Fin N → ℝ) → ℝ) : Prop :=
  IsConjugateNetOn r U a ∧
    ∀ i j : Fin N, i ≠ j → ∀ x ∈ U, ⟪coordPartial r i x, coordPartial r j x⟫ = 0

/-- Definitional unfolding of `IsOrthogonalConjugateNetOn`. -/
theorem isOrthogonalConjugateNetOn_def (r : (Fin N → ℝ) → E) (U : Set (Fin N → ℝ))
    (a : Fin N → Fin N → (Fin N → ℝ) → ℝ) : IsOrthogonalConjugateNetOn r U a ↔
      IsConjugateNetOn r U a ∧
        ∀ i j : Fin N, i ≠ j → ∀ x ∈ U, ⟪coordPartial r i x, coordPartial r j x⟫ = 0 := by rfl

/-- Pointwise characterization of `IsOrthogonalConjugateNetOn`. -/
@[simp, grind =]
theorem isOrthogonalConjugateNetOn_iff (r : (Fin N → ℝ) → E) (U : Set (Fin N → ℝ))
    (a : Fin N → Fin N → (Fin N → ℝ) → ℝ) : IsOrthogonalConjugateNetOn r U a ↔
      IsConjugateNetOn r U a ∧
        ∀ i j : Fin N, i ≠ j → ∀ x ∈ U, ⟪coordPartial r i x, coordPartial r j x⟫ = 0 := by rfl

/-- Underlying conjugate net of an orthogonal conjugate net. -/
theorem IsOrthogonalConjugateNetOn.isConjugateNetOn {r : (Fin N → ℝ) → E} {U : Set (Fin N → ℝ)}
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ} (h : IsOrthogonalConjugateNetOn r U a) :
    IsConjugateNetOn r U a := h.1

/-- Orthogonality of distinct coordinate tangent vectors of an orthogonal conjugate net. -/
theorem IsOrthogonalConjugateNetOn.orth {r : (Fin N → ℝ) → E} {U : Set (Fin N → ℝ)}
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ} (h : IsOrthogonalConjugateNetOn r U a)
    {i j : Fin N} (hij : i ≠ j) {x : Fin N → ℝ} (hx : x ∈ U) :
    ⟪coordPartial r i x, coordPartial r j x⟫ = 0 := h.2 i j hij x hx

/-- Half squared norm `ρ(x) = (1 / 2) ⟪r(x), r(x)⟫` associated with a map `r`. -/
noncomputable def ribaucourHalfNormSq (r : (Fin N → ℝ) → E) (x : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ⟪r x, r x⟫

/-- Definitional unfolding of `ribaucourHalfNormSq`. -/
theorem ribaucourHalfNormSq_def (r : (Fin N → ℝ) → E) (x : Fin N → ℝ) :
    ribaucourHalfNormSq r x = (1 / 2 : ℝ) * ⟪r x, r x⟫ := by rfl

/-- Pointwise evaluation of `ribaucourHalfNormSq`. -/
@[simp, grind =]
theorem ribaucourHalfNormSq_apply (r : (Fin N → ℝ) → E) (x : Fin N → ℝ) :
    ribaucourHalfNormSq r x = (1 / 2 : ℝ) * ⟪r x, r x⟫ := by rfl

/-- Projection `X^\circ_i(x) = ⟪r(x), X_i(x)⟫` of the position vector onto `X_i`. -/
noncomputable def ribaucourPosProj (r : (Fin N → ℝ) → E) (X : Fin N → (Fin N → ℝ) → E)
    (i : Fin N) (x : Fin N → ℝ) : ℝ := ⟪r x, X i x⟫

/-- Definitional unfolding of `ribaucourPosProj`. -/
theorem ribaucourPosProj_def (r : (Fin N → ℝ) → E) (X : Fin N → (Fin N → ℝ) → E)
    (i : Fin N) (x : Fin N → ℝ) : ribaucourPosProj r X i x = ⟪r x, X i x⟫ := by rfl

/-- Pointwise evaluation of `ribaucourPosProj`. -/
@[simp, grind =]
theorem ribaucourPosProj_apply (r : (Fin N → ℝ) → E) (X : Fin N → (Fin N → ℝ) → E)
    (i : Fin N) (x : Fin N → ℝ) : ribaucourPosProj r X i x = ⟪r x, X i x⟫ := by rfl

/-- First coordinate partial derivative of `ρ = (1 / 2) ⟪r, r⟫`: `∂_i ρ = ⟪r, ∂_i r⟫`. -/
theorem coordPartial_ribaucourHalfNormSq {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {r : (Fin N → ℝ) → E} (hr : ContDiffOn ℝ 1 r U) (i : Fin N) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (ribaucourHalfNormSq r) i x = ⟪r x, coordPartial r i x⟫ := by
  rw [show ribaucourHalfNormSq r = fun y ↦ (1 / 2 : ℝ) • ⟪r y, r y⟫ by
      ext y; simp [ribaucourHalfNormSq_apply],
    coordPartial_const_smul, cp_inner_loc hU hr hr hx i,
    real_inner_comm (coordPartial r i x) (r x), smul_eq_mul]; ring

/-- Identification `∂_i ρ = X^\circ_i * h_i` under the Darboux scaling `∂_i r = h_i • X_i`. -/
theorem coordPartial_ribaucourHalfNormSq_eq_posProj {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {r : (Fin N → ℝ) → E} {X : Fin N → (Fin N → ℝ) → E} {h : Fin N → (Fin N → ℝ) → ℝ}
    (hr : ContDiffOn ℝ 1 r U) {i : Fin N} {x : Fin N → ℝ} (hx : x ∈ U)
    (hrX : coordPartial r i x = h i x • X i x) :
    coordPartial (ribaucourHalfNormSq r) i x = ribaucourPosProj r X i x * h i x := by
  rw [coordPartial_ribaucourHalfNormSq hU hr i hx, hrX, real_inner_smul_right,
    ribaucourPosProj_apply, mul_comm]

/-- Second mixed coordinate partial derivative of `ρ = (1 / 2) ⟪r, r⟫` along a conjugate net. -/
theorem coordPartial_coordPartial_ribaucourHalfNormSq {U : Set (Fin N → ℝ)}
    {r : (Fin N → ℝ) → E} {a : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    (hr : IsConjugateNetOn r U a) {i j : Fin N} (hij : i ≠ j) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (coordPartial (ribaucourHalfNormSq r) i) j x =
      ⟪coordPartial r i x, coordPartial r j x⟫ + a i j x * coordPartial (ribaucourHalfNormSq r) i x
        + a j i x * coordPartial (ribaucourHalfNormSq r) j x := by
  have hU := hr.isOpen; have hr1 : ContDiffOn ℝ 1 r U := hr.contDiffOn.of_le (by norm_num)
  have hri : ContDiffOn ℝ 1 (coordPartial r i) U :=
    ((hr.contDiffOn.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).coordPartial hU i).of_le le_rfl
  rw [coordPartial_congrOn hU hx fun y hy ↦ coordPartial_ribaucourHalfNormSq hU hr1 i hy,
    cp_inner_loc hU hr1 hri hx j, hr.laplace_eq hij x hx, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm (coordPartial r j x) (coordPartial r i x),
    coordPartial_ribaucourHalfNormSq hU hr1 i hx,
    coordPartial_ribaucourHalfNormSq hU hr1 j hx]; ring

/-- Derivative identity for `X^\circ_i = ⟪r, X_i⟫`:
`∂_j X^\circ_i = h_j ⟪X_i, X_j⟫ + β_{ij} X^\circ_j`. -/
theorem coordPartial_ribaucourPosProj {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {r : (Fin N → ℝ) → E} {X : Fin N → (Fin N → ℝ) → E} {h : Fin N → (Fin N → ℝ) → ℝ}
    {β : Fin N → Fin N → (Fin N → ℝ) → ℝ} (hr : ContDiffOn ℝ 1 r U)
    (hX : ∀ m, ContDiffOn ℝ 1 (X m) U) {i j : Fin N} {x : Fin N → ℝ} (hx : x ∈ U)
    (hrX : coordPartial r j x = h j x • X j x)
    (hX_eq : coordPartial (X i) j x = β i j x • X j x) :
    coordPartial (ribaucourPosProj r X i) j x =
      h j x * ⟪X i x, X j x⟫ + β i j x * ribaucourPosProj r X j x := by
  rw [show ribaucourPosProj r X i = fun y ↦ ⟪r y, X i y⟫ by ext y; rw [ribaucourPosProj_apply],
    cp_inner_loc hU hr (hX i) hx j, hrX, hX_eq, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (X j x) (X i x), ribaucourPosProj_apply]

/-- **Bidirectional orthogonality equivalence via `ρ = (1 / 2) ⟪r, r⟫`**:
a conjugate net `r` on `U` is orthogonal if and only if `ρ = (1 / 2) ⟪r, r⟫` solves the same
Laplace system on `U`. -/
theorem isConjugateNetOn_ribaucourHalfNormSq_iff {U : Set (Fin N → ℝ)}
    {r : (Fin N → ℝ) → E} {a : Fin N → Fin N → (Fin N → ℝ) → ℝ} (hr : IsConjugateNetOn r U a) :
    IsConjugateNetOn (ribaucourHalfNormSq r) U a ↔
      ∀ i j : Fin N, i ≠ j → ∀ x ∈ U, ⟪coordPartial r i x, coordPartial r j x⟫ = 0 := by
  refine ⟨fun hρ i j hij x hx ↦ ?_, fun horth ↦
    ⟨hr.isOpen, contDiffOn_const.mul (hr.contDiffOn.inner ℝ hr.contDiffOn), fun {i j} hij x hx ↦ by
      rw [coordPartial_coordPartial_ribaucourHalfNormSq hr hij hx, horth i j hij x hx, zero_add,
        smul_eq_mul, smul_eq_mul]⟩⟩
  have hlap := hρ.laplace_eq hij x hx
  rw [coordPartial_coordPartial_ribaucourHalfNormSq hr hij hx, smul_eq_mul, smul_eq_mul] at hlap
  linarith

/-- Characterization of orthogonal conjugate nets in terms of `ribaucourHalfNormSq`. -/
theorem isOrthogonalConjugateNetOn_iff_halfNormSq {U : Set (Fin N → ℝ)}
    {r : (Fin N → ℝ) → E} {a : Fin N → Fin N → (Fin N → ℝ) → ℝ} :
    IsOrthogonalConjugateNetOn r U a ↔
      IsConjugateNetOn r U a ∧ IsConjugateNetOn (ribaucourHalfNormSq r) U a :=
  ⟨fun h ↦ ⟨h.1, (isConjugateNetOn_ribaucourHalfNormSq_iff h.1).2 h.2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, (isConjugateNetOn_ribaucourHalfNormSq_iff h1).1 h2⟩⟩

/-- **Bidirectional orthogonality equivalence via `X^\circ_i = ⟪r, X_i⟫`**:
under Darboux scaling `(X, h, β)` with `h_i ≠ 0`, `X^\circ` satisfies the linear system
`∂_j X^\circ_i = β_{ij} X^\circ_j` if and only if `r` is orthogonal on `U`. -/
theorem linearSol_ribaucourPosProj_iff {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {r : (Fin N → ℝ) → E} {X : Fin N → (Fin N → ℝ) → E} {h : Fin N → (Fin N → ℝ) → ℝ}
    {β : Fin N → Fin N → (Fin N → ℝ) → ℝ} (hr : ContDiffOn ℝ 1 r U)
    (hX : ∀ m, ContDiffOn ℝ 1 (X m) U) (hrX : ∀ m, ∀ y ∈ U, coordPartial r m y = h m y • X m y)
    (hX_eq : ∀ i j, i ≠ j → ∀ y ∈ U, coordPartial (X i) j y = β i j y • X j y)
    (hh_ne : ∀ m, ∀ y ∈ U, h m y ≠ 0) :
    (∀ i j : Fin N, i ≠ j → ∀ x ∈ U,
        coordPartial (ribaucourPosProj r X i) j x = β i j x * ribaucourPosProj r X j x) ↔
      ∀ i j : Fin N, i ≠ j → ∀ x ∈ U, ⟪coordPartial r i x, coordPartial r j x⟫ = 0 := by
  have hpt : ∀ i j : Fin N, i ≠ j → ∀ x ∈ U,
      (coordPartial (ribaucourPosProj r X i) j x = β i j x * ribaucourPosProj r X j x) ↔
        ⟪coordPartial r i x, coordPartial r j x⟫ = 0 := fun i j hij x hx ↦ by
    rw [coordPartial_ribaucourPosProj hU hr hX hx (hrX j x hx) (hX_eq i j hij x hx),
      hrX i x hx, hrX j x hx, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
    refine ⟨fun heq ↦ ?_, fun horth ↦ ?_⟩
    · have h0 : h j x * ⟪X i x, X j x⟫ = 0 := by linarith
      rw [(mul_eq_zero.mp h0).resolve_left (hh_ne j x hx), mul_zero]
    · rw [(mul_eq_zero.mp horth).resolve_left (mul_ne_zero (hh_ne i x hx) (hh_ne j x hx)),
        mul_zero, zero_add]
  exact ⟨fun H i j hij x hx ↦ (hpt i j hij x hx).1 (H i j hij x hx),
    fun H i j hij x hx ↦ (hpt i j hij x hx).2 (H i j hij x hx)⟩

end OrthogonalConjugateNets

/-! ### 2. Ribaucour Reduction Lemma -/

section RibaucourReduction

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Dual linear eigenfunction `Y_i p = ⟪Ω_p, X_i⟫` associated with `Ω = Θ[X, Y^*]`. -/
noncomputable def ribaucourDualSol {K : Type*} (Ω : (Fin N → ℝ) → K → E)
    (X : Fin N → (Fin N → ℝ) → E) (i : Fin N) (x : Fin N → ℝ) (p : K) : ℝ := ⟪Ω x p, X i x⟫

/-- Definitional unfolding of `ribaucourDualSol`. -/
theorem ribaucourDualSol_def {K : Type*} (Ω : (Fin N → ℝ) → K → E) (X : Fin N → (Fin N → ℝ) → E)
    (i : Fin N) (x : Fin N → ℝ) (p : K) : ribaucourDualSol Ω X i x p = ⟪Ω x p, X i x⟫ := by rfl

/-- Pointwise evaluation of `ribaucourDualSol`. -/
@[simp, grind =]
theorem ribaucourDualSol_apply {K : Type*} (Ω : (Fin N → ℝ) → K → E) (X : Fin N → (Fin N → ℝ) → E)
    (i : Fin N) (x : Fin N → ℝ) (p : K) : ribaucourDualSol Ω X i x p = ⟪Ω x p, X i x⟫ := by rfl

/-- Quadratic Ribaucour matrix constraint on `U`:
`Θ_{qp} + Θ_{pq} = ⟪Ω_p, Ω_q⟫` for all `p, q` and `x ∈ U`. -/
def IsRibaucourMatrixConstraintOn {K : Type*} (U : Set (Fin N → ℝ))
    (Ω : (Fin N → ℝ) → K → E) (Θ : (Fin N → ℝ) → Matrix K K ℝ) : Prop :=
  ∀ p q : K, ∀ x ∈ U, Θ x q p + Θ x p q = ⟪Ω x p, Ω x q⟫

/-- Definitional unfolding of `IsRibaucourMatrixConstraintOn`. -/
theorem isRibaucourMatrixConstraintOn_def {K : Type*} (U : Set (Fin N → ℝ))
    (Ω : (Fin N → ℝ) → K → E) (Θ : (Fin N → ℝ) → Matrix K K ℝ) :
    IsRibaucourMatrixConstraintOn U Ω Θ ↔
      ∀ p q : K, ∀ x ∈ U, Θ x q p + Θ x p q = ⟪Ω x p, Ω x q⟫ := by rfl

/-- Pointwise characterization of `IsRibaucourMatrixConstraintOn`. -/
@[simp, grind =]
theorem isRibaucourMatrixConstraintOn_iff {K : Type*} (U : Set (Fin N → ℝ))
    (Ω : (Fin N → ℝ) → K → E) (Θ : (Fin N → ℝ) → Matrix K K ℝ) :
    IsRibaucourMatrixConstraintOn U Ω Θ ↔
      ∀ p q : K, ∀ x ∈ U, Θ x q p + Θ x p q = ⟪Ω x p, Ω x q⟫ := by rfl

/-- Linear Ribaucour column-potential constraint on `U`:
`φ_p = ⟪Ω_p, r⟫ - χ_p` for all `p` and `x ∈ U`. -/
def IsRibaucourColConstraintOn {K : Type*} (U : Set (Fin N → ℝ)) (r : (Fin N → ℝ) → E)
    (Ω : (Fin N → ℝ) → K → E) (φ χ : (Fin N → ℝ) → K → ℝ) : Prop :=
  ∀ p : K, ∀ x ∈ U, φ x p = ⟪Ω x p, r x⟫ - χ x p

/-- Definitional unfolding of `IsRibaucourColConstraintOn`. -/
theorem isRibaucourColConstraintOn_def {K : Type*} (U : Set (Fin N → ℝ)) (r : (Fin N → ℝ) → E)
    (Ω : (Fin N → ℝ) → K → E) (φ χ : (Fin N → ℝ) → K → ℝ) :
    IsRibaucourColConstraintOn U r Ω φ χ ↔ ∀ p : K, ∀ x ∈ U, φ x p = ⟪Ω x p, r x⟫ - χ x p := by rfl

/-- Pointwise characterization of `IsRibaucourColConstraintOn`. -/
@[simp, grind =]
theorem isRibaucourColConstraintOn_iff {K : Type*} (U : Set (Fin N → ℝ)) (r : (Fin N → ℝ) → E)
    (Ω : (Fin N → ℝ) → K → E) (φ χ : (Fin N → ℝ) → K → ℝ) :
    IsRibaucourColConstraintOn U r Ω φ χ ↔ ∀ p : K, ∀ x ∈ U, φ x p = ⟪Ω x p, r x⟫ - χ x p := by rfl

/-- Linear system for `ribaucourDualSol Ω X` given orthogonal scaled tangents `X`. -/
theorem ribaucourDualSol_linear_of_orthX {K : Type*} {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {X : Fin N → (Fin N → ℝ) → E} {Ystar : Fin N → (Fin N → ℝ) → K → ℝ}
    {Ω : (Fin N → ℝ) → K → E} {β : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    (hΩ_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ Ω y p) U) (hX_cd : ∀ m, ContDiffOn ℝ 1 (X m) U)
    (hΩ : IsVecPotentialOn U X Ystar Ω)
    (hX_eq : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (X m) n y = β m n y • X n y)
    (hX_orth : ∀ m n, m ≠ n → ∀ y ∈ U, ⟪X m y, X n y⟫ = 0)
    {i j : Fin N} (hij : i ≠ j) (p : K) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (fun y ↦ ribaucourDualSol Ω X i y p) j x =
      β i j x * ribaucourDualSol Ω X j x p := by
  rw [show (fun y ↦ ribaucourDualSol Ω X i y p) = fun y ↦ ⟪Ω y p, X i y⟫ by
      ext y; rw [ribaucourDualSol_apply],
    cp_inner_loc hU (hΩ_cd p) (hX_cd i) hx j, (isVecPotentialOn_def U X Ystar Ω).mp hΩ j p x hx,
    hX_eq i j hij x hx, real_inner_smul_left, real_inner_smul_right, hX_orth j i hij.symm x hx,
    mul_zero, zero_add, ribaucourDualSol_apply]

/-- **Ribaucour reduction (linear eigenfunction)**: when `r` is orthogonal with `∂_m r = h_m • X_m`,
`h_m ≠ 0`, `Ω = Θ[X, Y^*]`, and `∂_j X_i = β_{ij} • X_j`, `ribaucourDualSol Ω X` solves the
linear Darboux system `∂_j (Y_i p) = β_{ij} * Y_j p`. -/
theorem ribaucourDualSol_linear {K : Type*} {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {r : (Fin N → ℝ) → E} {X : Fin N → (Fin N → ℝ) → E} {h : Fin N → (Fin N → ℝ) → ℝ}
    {Ystar : Fin N → (Fin N → ℝ) → K → ℝ} {Ω : (Fin N → ℝ) → K → E}
    {β : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    (hΩ_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ Ω y p) U) (hX_cd : ∀ m, ContDiffOn ℝ 1 (X m) U)
    (hrX : ∀ m, ∀ y ∈ U, coordPartial r m y = h m y • X m y) (hh_ne : ∀ m, ∀ y ∈ U, h m y ≠ 0)
    (horth : ∀ m n, m ≠ n → ∀ y ∈ U, ⟪coordPartial r m y, coordPartial r n y⟫ = 0)
    (hΩ : IsVecPotentialOn U X Ystar Ω)
    (hX_eq : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (X m) n y = β m n y • X n y)
    {i j : Fin N} (hij : i ≠ j) (p : K) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (fun y ↦ ribaucourDualSol Ω X i y p) j x =
      β i j x * ribaucourDualSol Ω X j x p := by
  refine ribaucourDualSol_linear_of_orthX hU hΩ_cd hX_cd hΩ hX_eq (fun m n hmn y hy ↦ ?_) hij p hx
  have h0 := horth m n hmn y hy
  rw [hrX m y hy, hrX n y hy, real_inner_smul_left, real_inner_smul_right, ← mul_assoc] at h0
  exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (hh_ne m y hy) (hh_ne n y hy))

/-- Constancy differential identity for the quadratic matrix constraint residual:
`∂_i (Θ_{qp} + Θ_{pq} - ⟪Ω_p, Ω_q⟫) = 0`. -/
theorem coordPartial_ribaucourMatrixConstraint_residual {K : Type*} [Fintype K]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {X : Fin N → (Fin N → ℝ) → E}
    {Ystar : Fin N → (Fin N → ℝ) → K → ℝ} {Ω : (Fin N → ℝ) → K → E}
    {Θ : (Fin N → ℝ) → Matrix K K ℝ} (hΩ_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ Ω y p) U)
    (hΘ_cd : ContDiffOn ℝ 1 Θ U) (hΩ : IsVecPotentialOn U X Ystar Ω)
    (hΘ : IsMatrixPotentialOn U (ribaucourDualSol Ω X) Ystar Θ) (i : Fin N) (p q : K)
    {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (fun y ↦ Θ y q p + Θ y p q - ⟪Ω y p, Ω y q⟫) i x = 0 := by
  have hΘqp := contDiffOn_matrix_entry_loc hΘ_cd q p
  have hΘpq := contDiffOn_matrix_entry_loc hΘ_cd p q
  rw [cp_sub_loc hU (hΘqp.add hΘpq) ((hΩ_cd p).inner ℝ (hΩ_cd q)) hx i,
    cp_add_loc hU hΘqp hΘpq hx i, coordPartial_matrix_apply_loc hU hΘ_cd hx i q p,
    coordPartial_matrix_apply_loc hU hΘ_cd hx i p q, cp_inner_loc hU (hΩ_cd p) (hΩ_cd q) hx i,
    (isMatrixPotentialOn_def U (ribaucourDualSol Ω X) Ystar Θ).mp hΘ i x hx,
    (isVecPotentialOn_def U X Ystar Ω).mp hΩ i p x hx,
    (isVecPotentialOn_def U X Ystar Ω).mp hΩ i q x hx]
  simp only [Matrix.of_apply, ribaucourDualSol_apply, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (X i x) (Ω x q)]; ring

/-- **Box existence for the Ribaucour matrix potential**: on an open convex box `Set.univ.pi I`,
there exists a `C²` matrix potential `Θ` satisfying both `IsMatrixPotentialOn` and the quadratic
constraint `IsRibaucourMatrixConstraintOn`. -/
theorem exists_ribaucourMatrixPotential_on_box {K : Type*} [Fintype K]
    {I : Fin N → Set ℝ} (hI : ∀ i : Fin N, IsOpen (I i) ∧ Convex ℝ (I i))
    {X : Fin N → (Fin N → ℝ) → E} {Ystar : Fin N → (Fin N → ℝ) → K → ℝ}
    {Ω : (Fin N → ℝ) → K → E} {β : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    (hΩ_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ Ω y p) (Set.univ.pi I))
    (hX_cd : ∀ m, ContDiffOn ℝ 1 (X m) (Set.univ.pi I))
    (hYs_cd : ∀ m q, ContDiffOn ℝ 1 (fun y ↦ Ystar m y q) (Set.univ.pi I))
    (hΩ : IsVecPotentialOn (Set.univ.pi I) X Ystar Ω)
    (hX_eq : ∀ m n, m ≠ n → ∀ y ∈ Set.univ.pi I, coordPartial (X m) n y = β m n y • X n y)
    (hYs_eq : ∀ m n, m ≠ n → ∀ q, ∀ y ∈ Set.univ.pi I,
      coordPartial (fun z ↦ Ystar n z q) m y = β m n y * Ystar m y q)
    (hX_orth : ∀ m n, m ≠ n → ∀ y ∈ Set.univ.pi I, ⟪X m y, X n y⟫ = 0) :
    ∃ Θ : (Fin N → ℝ) → Matrix K K ℝ, ContDiffOn ℝ 2 Θ (Set.univ.pi I) ∧
      IsMatrixPotentialOn (Set.univ.pi I) (ribaucourDualSol Ω X) Ystar Θ ∧
      IsRibaucourMatrixConstraintOn (Set.univ.pi I) Ω Θ := by
  classical
  let U := Set.univ.pi I; have hU : IsOpen U := isOpen_set_pi Set.finite_univ fun m _ ↦ (hI m).1
  rcases U.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · refine ⟨fun _ ↦ 0, contDiffOn_const, (isMatrixPotentialOn_def _ _ _ _).mpr fun _ _ hx ↦ ?_,
      fun _ _ _ hx ↦ ?_⟩ <;> simp [U, hemp] at hx
  · have hY_cd : ∀ i p, ContDiffOn ℝ 1 (fun y ↦ ribaucourDualSol Ω X i y p) U := fun i p ↦
      ((hΩ_cd p).inner ℝ (hX_cd i)).congr fun y _ ↦ by rw [ribaucourDualSol_apply]
    have hY_eq : ∀ i j, i ≠ j → ∀ p, ∀ y ∈ U, coordPartial (fun z ↦ ribaucourDualSol Ω X i z p) j y
        = β i j y * ribaucourDualSol Ω X j y p :=
      fun i j hij p y hy ↦ ribaucourDualSol_linear_of_orthX hU hΩ_cd hX_cd hΩ hX_eq hX_orth hij p hy
    let c₀ : Matrix K K ℝ := Matrix.of fun p q ↦ (1 / 2 : ℝ) * ⟪Ω x₀ p, Ω x₀ q⟫
    obtain ⟨Θ, hΘ_cd, hΘ_x₀, hΘ_pot⟩ :=
      exists_matrixPotential_on_box hI hx₀ c₀ hY_cd hYs_cd hY_eq hYs_eq
    refine ⟨Θ, hΘ_cd, hΘ_pot, fun p q x hx ↦ ?_⟩
    let res : (Fin N → ℝ) → ℝ := fun y ↦ Θ y q p + Θ y p q - ⟪Ω y p, Ω y q⟫
    have hconst := eq_const_of_forall_coordPartial_eq_zero hI
      (((contDiffOn_matrix_entry_loc (hΘ_cd.of_le (by norm_num)) q p).add
        (contDiffOn_matrix_entry_loc (hΘ_cd.of_le (by norm_num)) p q)).sub
        ((hΩ_cd p).inner ℝ (hΩ_cd q)))
      (fun m y hy ↦ coordPartial_ribaucourMatrixConstraint_residual hU hΩ_cd
        (hΘ_cd.of_le (by norm_num)) hΩ hΘ_pot m p q hy) hx hx₀
    have h0 : res x₀ = 0 := by
      dsimp only [res]; rw [hΘ_x₀]; simp only [c₀, Matrix.of_apply, real_inner_comm (Ω x₀ q)]; ring
    linarith [hconst]

/-- **Ribaucour reduction (column potential)**: whenever `χ` satisfies
`∂_i (χ p) = X^\circ_i * Y^*_{i,p}`, `φ x p := ⟪Ω x p, r x⟫ - χ x p` satisfies both
`IsColPotentialOn U (ribaucourDualSol Ω X) h φ` and `IsRibaucourColConstraintOn U r Ω φ χ`. -/
theorem isColPotentialOn_ribaucourSub {K : Type*} {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {r : (Fin N → ℝ) → E} {X : Fin N → (Fin N → ℝ) → E} {h : Fin N → (Fin N → ℝ) → ℝ}
    {Ystar : Fin N → (Fin N → ℝ) → K → ℝ} {Ω : (Fin N → ℝ) → K → E} {χ : (Fin N → ℝ) → K → ℝ}
    (hr_cd : ContDiffOn ℝ 1 r U) (hΩ_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ Ω y p) U)
    (hχ_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ χ y p) U)
    (hrX : ∀ i, ∀ x ∈ U, coordPartial r i x = h i x • X i x) (hΩ : IsVecPotentialOn U X Ystar Ω)
    (hχ : ∀ i p, ∀ x ∈ U,
      coordPartial (fun y ↦ χ y p) i x = ribaucourPosProj r X i x * Ystar i x p) :
    let φ : (Fin N → ℝ) → K → ℝ := fun y p ↦ ⟪Ω y p, r y⟫ - χ y p
    IsColPotentialOn U (ribaucourDualSol Ω X) h φ ∧ IsRibaucourColConstraintOn U r Ω φ χ := by
  refine ⟨(isColPotentialOn_def _ _ _ _).mpr fun i p x hx ↦ ?_, fun _ _ _ ↦ rfl⟩
  rw [cp_sub_loc hU ((hΩ_cd p).inner ℝ hr_cd) (hχ_cd p) hx i, cp_inner_loc hU (hΩ_cd p) hr_cd hx i,
    (isVecPotentialOn_def U X Ystar Ω).mp hΩ i p x hx, hrX i x hx, hχ i p x hx,
    real_inner_smul_left, real_inner_smul_right, ribaucourPosProj_apply, ribaucourDualSol_apply,
    real_inner_comm (X i x) (r x)]; ring

/-- **Box existence for the Ribaucour column and position-projection potentials**:
on an open convex box `Set.univ.pi I` for an orthogonal conjugate-net system, there exist `C²`
potentials `(φ, χ)` satisfying `∂_i (χ p) = X^\circ_i * Y^*_{i,p}`,
`IsColPotentialOn U (ribaucourDualSol Ω X) h φ`, and `IsRibaucourColConstraintOn U r Ω φ χ`. -/
theorem exists_ribaucourColAndPosPotentials_on_box {K : Type*} {I : Fin N → Set ℝ}
    (hI : ∀ i : Fin N, IsOpen (I i) ∧ Convex ℝ (I i))
    {r : (Fin N → ℝ) → E} {X : Fin N → (Fin N → ℝ) → E} {h : Fin N → (Fin N → ℝ) → ℝ}
    {Ystar : Fin N → (Fin N → ℝ) → K → ℝ} {Ω : (Fin N → ℝ) → K → E}
    {β : Fin N → Fin N → (Fin N → ℝ) → ℝ} (hr_cd : ContDiffOn ℝ 2 r (Set.univ.pi I))
    (hX_cd : ∀ m, ContDiffOn ℝ 1 (X m) (Set.univ.pi I))
    (hYs_cd : ∀ m p, ContDiffOn ℝ 1 (fun y ↦ Ystar m y p) (Set.univ.pi I))
    (hΩ_cd : ∀ p, ContDiffOn ℝ 2 (fun y ↦ Ω y p) (Set.univ.pi I))
    (hrX : ∀ m, ∀ y ∈ Set.univ.pi I, coordPartial r m y = h m y • X m y)
    (hh_ne : ∀ m, ∀ y ∈ Set.univ.pi I, h m y ≠ 0)
    (horth : ∀ m n, m ≠ n → ∀ y ∈ Set.univ.pi I, ⟪coordPartial r m y, coordPartial r n y⟫ = 0)
    (hX_eq : ∀ m n, m ≠ n → ∀ y ∈ Set.univ.pi I, coordPartial (X m) n y = β m n y • X n y)
    (hYs_eq : ∀ m n, m ≠ n → ∀ p, ∀ y ∈ Set.univ.pi I,
      coordPartial (fun z ↦ Ystar n z p) m y = β m n y * Ystar m y p)
    (hΩ : IsVecPotentialOn (Set.univ.pi I) X Ystar Ω) :
    ∃ φ χ : (Fin N → ℝ) → K → ℝ, (∀ p, ContDiffOn ℝ 2 (fun y ↦ φ y p) (Set.univ.pi I)) ∧
      (∀ p, ContDiffOn ℝ 2 (fun y ↦ χ y p) (Set.univ.pi I)) ∧
      (∀ i p, ∀ x ∈ Set.univ.pi I,
        coordPartial (fun y ↦ χ y p) i x = ribaucourPosProj r X i x * Ystar i x p) ∧
      IsColPotentialOn (Set.univ.pi I) (ribaucourDualSol Ω X) h φ ∧
      IsRibaucourColConstraintOn (Set.univ.pi I) r Ω φ χ := by
  let U := Set.univ.pi I; have hU : IsOpen U := isOpen_set_pi Set.finite_univ fun m _ ↦ (hI m).1
  rcases U.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ contDiffOn_const, fun _ ↦ contDiffOn_const,
      fun _ _ _ hx ↦ ?_, (isColPotentialOn_def _ _ _ _).mpr fun _ _ _ hx ↦ ?_,
      fun _ _ hx ↦ ?_⟩ <;> simp [U, hemp] at hx
  · have hr1 := hr_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hXcirc_cd : ∀ i, ContDiffOn ℝ 1 (ribaucourPosProj r X i) U := fun i ↦
      (hr1.inner ℝ (hX_cd i)).congr fun y _ ↦ by rw [ribaucourPosProj_apply]
    have hXcirc_eq : ∀ i j, i ≠ j → ∀ x ∈ U,
        coordPartial (ribaucourPosProj r X i) j x = β i j x * ribaucourPosProj r X j x :=
      (linearSol_ribaucourPosProj_iff hU hr1 hX_cd hrX hX_eq hh_ne).mpr horth
    have hex := fun p : K ↦ exists_potential_of_closed_box hI hx₀ (0 : ℝ)
      (fun i ↦ (hXcirc_cd i).mul (hYs_cd i p)) fun i j x hx ↦ by
        by_cases hij : i = j
        · subst hij; rfl
        · rw [coordPartial_mul (dAt hU le_rfl (hXcirc_cd i) hx j) (dAt hU le_rfl (hYs_cd i p) hx j),
            coordPartial_mul (dAt hU le_rfl (hXcirc_cd j) hx i) (dAt hU le_rfl (hYs_cd j p) hx i),
            hXcirc_eq i j hij x hx, hYs_eq j i (Ne.symm hij) p x hx,
            hXcirc_eq j i (Ne.symm hij) x hx, hYs_eq i j hij p x hx]; ring
    let χ : (Fin N → ℝ) → K → ℝ := fun y p ↦ (hex p).choose y
    have hχ_cd : ∀ p, ContDiffOn ℝ 2 (fun y ↦ χ y p) U := fun p ↦ (hex p).choose_spec.1
    have hχ_eq : ∀ i p, ∀ x ∈ U,
        coordPartial (fun y ↦ χ y p) i x = ribaucourPosProj r X i x * Ystar i x p :=
      fun i p x hx ↦ (hex p).choose_spec.2.2 i x hx
    have hsub := isColPotentialOn_ribaucourSub hU hr1 (fun p ↦ (hΩ_cd p).of_le (by norm_num))
      (fun p ↦ (hχ_cd p).of_le (by norm_num)) hrX hΩ hχ_eq
    exact ⟨fun y p ↦ ⟪Ω y p, r y⟫ - χ y p, χ, fun p ↦ ((hΩ_cd p).inner ℝ hr_cd).sub (hχ_cd p),
      hχ_cd, hχ_eq, hsub.1, hsub.2⟩

end RibaucourReduction

/-! ### 3. The Vectorial Ribaucour Transformation Theorem -/

section VectorialRibaucour

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Type*} [Fintype K] [DecidableEq K]

private lemma contDiffOn_fundR_loc {U : Set (Fin N → ℝ)} {n : WithTop ℕ∞}
    {r : (Fin N → ℝ) → E} {Ω : (Fin N → ℝ) → K → E} {Θ : (Fin N → ℝ) → Matrix K K ℝ}
    {φ : (Fin N → ℝ) → K → ℝ} (hr : ContDiffOn ℝ n r U) (hΩ : ∀ p, ContDiffOn ℝ n (fun y ↦ Ω y p) U)
    (hΘ : ContDiffOn ℝ n Θ U) (hΘu : ∀ y ∈ U, IsUnit (Θ y))
    (hφ : ∀ p, ContDiffOn ℝ n (fun y ↦ φ y p) U) :
    ContDiffOn ℝ n (fundamentalTransformR r Ω Θ φ) U :=
  (hr.sub (ContDiffOn.sum fun p _ ↦
    (contDiffOn_mulVec_apply_loc (contDiffOn_matrix_inv_loc hΘ hΘu) hφ p).smul (hΩ p))).congr
    fun y _ ↦ by rw [fundamentalTransformR_apply]; rfl

/-- **Transformed half squared norm `ρ̂ = ρ - χᵀ Θ⁻¹ φ`**:
under the Ribaucour matrix and column constraints,
`(1/2) ⟪r̂, r̂⟫ = (1/2) ⟪r, r⟫ - χ · (Θ⁻¹ φ)`. -/
theorem ribaucourHalfNormSq_transform {r : (Fin N → ℝ) → E} {Ω : (Fin N → ℝ) → K → E}
    {Θ : (Fin N → ℝ) → Matrix K K ℝ} {φ χ : (Fin N → ℝ) → K → ℝ} {x : Fin N → ℝ}
    (hΘ_unit : IsUnit (Θ x)) (hΘ_constr : ∀ p q : K, Θ x q p + Θ x p q = ⟪Ω x p, Ω x q⟫)
    (hφ_constr : ∀ p : K, φ x p = ⟪Ω x p, r x⟫ - χ x p) :
    ribaucourHalfNormSq (fundamentalTransformR r Ω Θ φ) x =
      ribaucourHalfNormSq r x - dotProduct (χ x) ((Θ x)⁻¹ *ᵥ φ x) := by
  let u : K → ℝ := (Θ x)⁻¹ *ᵥ φ x; let S : E := ∑ p : K, u p • Ω x p
  have hSr : ⟪r x, S⟫ = dotProduct u (φ x) + dotProduct (χ x) u := by
    simp only [S, inner_sum, real_inner_smul_right, dotProduct, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [real_inner_comm (Ω x p) (r x), hφ_constr p]; ring
  have hSS : ⟪S, S⟫ = 2 * dotProduct u (φ x) := by
    rw [inner_sum_omega_eq hΘ_constr u u, mulVec_inv_mulVec_cancel hΘ_unit (φ x)]; ring
  rw [ribaucourHalfNormSq_apply, fundamentalTransformR_apply, ribaucourHalfNormSq_apply]
  change (1 / 2 : ℝ) * ⟪r x - S, r x - S⟫ = (1 / 2 : ℝ) * ⟪r x, r x⟫ - dotProduct (χ x) u
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (r x) S, hSr, hSS]; ring

/-- Inner-product preservation for transformed scaled tangents `X̂_i` under the quadratic
Ribaucour constraint `Θ_{qp} + Θ_{pq} = ⟪Ω_p, Ω_q⟫`. -/
theorem inner_ribaucourTransformX {X : Fin N → (Fin N → ℝ) → E} {Ω : (Fin N → ℝ) → K → E}
    {Θ : (Fin N → ℝ) → Matrix K K ℝ} {i j : Fin N} {x : Fin N → ℝ} (hΘ_unit : IsUnit (Θ x))
    (hΘ_constr : ∀ p q : K, Θ x q p + Θ x p q = ⟪Ω x p, Ω x q⟫) :
    ⟪fundamentalTransformX X Ω Θ (ribaucourDualSol Ω X) i x,
        fundamentalTransformX X Ω Θ (ribaucourDualSol Ω X) j x⟫ = ⟪X i x, X j x⟫ := by
  let Y := ribaucourDualSol Ω X
  let u : K → ℝ := (Θ x)⁻¹ *ᵥ Y i x; let v : K → ℝ := (Θ x)⁻¹ *ᵥ Y j x
  let Si : E := ∑ p : K, u p • Ω x p; let Sj : E := ∑ q : K, v q • Ω x q
  have hSi : ⟪Si, X j x⟫ = dotProduct u (Θ x *ᵥ v) := by
    rw [mulVec_inv_mulVec_cancel hΘ_unit (Y j x)]
    simp only [Si, sum_inner, real_inner_smul_left, dotProduct, Y, ribaucourDualSol_apply]
  have hSj : ⟪X i x, Sj⟫ = dotProduct v (Θ x *ᵥ u) := by
    rw [mulVec_inv_mulVec_cancel hΘ_unit (Y i x)]
    simp only [Sj, inner_sum, real_inner_smul_right, dotProduct, Y, ribaucourDualSol_apply]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [real_inner_comm (X i x), mul_comm]
  rw [fundamentalTransformX_apply, fundamentalTransformX_apply]
  change ⟪X i x - Si, X j x - Sj⟫ = ⟪X i x, X j x⟫
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hSi, hSj,
    inner_sum_omega_eq hΘ_constr u v]; ring

/-- Orthogonality preservation for transformed scaled tangents `X̂_i`:
`⟪X̂_i, X̂_j⟫ = 0` for `i ≠ j` whenever `⟪X_i, X_j⟫ = 0`. -/
theorem ribaucourTransformX_orthogonal {X : Fin N → (Fin N → ℝ) → E} {Ω : (Fin N → ℝ) → K → E}
    {Θ : (Fin N → ℝ) → Matrix K K ℝ} {i j : Fin N} (hij : i ≠ j) {x : Fin N → ℝ}
    (hΘ_unit : IsUnit (Θ x)) (hΘ_constr : ∀ p q : K, Θ x q p + Θ x p q = ⟪Ω x p, Ω x q⟫)
    (hX_orth : i ≠ j → ⟪X i x, X j x⟫ = 0) :
    ⟪fundamentalTransformX X Ω Θ (ribaucourDualSol Ω X) i x,
        fundamentalTransformX X Ω Θ (ribaucourDualSol Ω X) j x⟫ = 0 := by
  rw [inner_ribaucourTransformX hΘ_unit hΘ_constr, hX_orth hij]

/-- Transformation of the position projection `X̂^\circ_i = X^\circ_i - χ · (Θ⁻¹ Y_i)`. -/
theorem ribaucourPosProj_transform {r : (Fin N → ℝ) → E} {X : Fin N → (Fin N → ℝ) → E}
    {Ω : (Fin N → ℝ) → K → E} {Θ : (Fin N → ℝ) → Matrix K K ℝ} {φ χ : (Fin N → ℝ) → K → ℝ}
    (i : Fin N) {x : Fin N → ℝ} (hΘ_unit : IsUnit (Θ x))
    (hΘ_constr : ∀ p q : K, Θ x q p + Θ x p q = ⟪Ω x p, Ω x q⟫)
    (hφ_constr : ∀ p : K, φ x p = ⟪Ω x p, r x⟫ - χ x p) :
    ribaucourPosProj (fundamentalTransformR r Ω Θ φ)
        (fundamentalTransformX X Ω Θ (ribaucourDualSol Ω X)) i x =
      ribaucourPosProj r X i x - dotProduct (χ x) ((Θ x)⁻¹ *ᵥ ribaucourDualSol Ω X i x) := by
  let Y := ribaucourDualSol Ω X
  let u : K → ℝ := (Θ x)⁻¹ *ᵥ φ x; let v : K → ℝ := (Θ x)⁻¹ *ᵥ Y i x
  let Sr : E := ∑ p : K, u p • Ω x p; let SX : E := ∑ q : K, v q • Ω x q
  have hSrX : ⟪Sr, X i x⟫ = dotProduct u (Θ x *ᵥ v) := by
    rw [mulVec_inv_mulVec_cancel hΘ_unit (Y i x)]
    simp only [Sr, sum_inner, real_inner_smul_left, dotProduct, Y, ribaucourDualSol_apply]
  have hrSX : ⟪r x, SX⟫ = dotProduct v (φ x) + dotProduct (χ x) v := by
    simp only [SX, inner_sum, real_inner_smul_right, dotProduct, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [real_inner_comm (Ω x q) (r x), hφ_constr q]; ring
  rw [ribaucourPosProj_apply, fundamentalTransformR_apply, fundamentalTransformX_apply,
    ribaucourPosProj_apply]
  change ⟪r x - Sr, X i x - SX⟫ = ⟪r x, X i x⟫ - dotProduct (χ x) v
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hSrX, hrSX,
    inner_sum_omega_eq hΘ_constr u v, mulVec_inv_mulVec_cancel hΘ_unit (φ x)]; ring

/-- Derivative of the transformed half squared norm: `∂_i ρ̂ = ĥ_i * X̂^\circ_i`. -/
theorem coordPartial_ribaucourHalfNormSq_transform {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {r : (Fin N → ℝ) → E} {X : Fin N → (Fin N → ℝ) → E} {h : Fin N → (Fin N → ℝ) → ℝ}
    {Ystar : Fin N → (Fin N → ℝ) → K → ℝ} {Ω : (Fin N → ℝ) → K → E}
    {Θ : (Fin N → ℝ) → Matrix K K ℝ} {φ : (Fin N → ℝ) → K → ℝ} (hr : ContDiffOn ℝ 1 r U)
    (hΩ_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ Ω y p) U) (hΘ_cd : ContDiffOn ℝ 1 Θ U)
    (hΘ_unit : ∀ y ∈ U, IsUnit (Θ y)) (hφ_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ φ y p) U)
    (hrX : ∀ m, ∀ y ∈ U, coordPartial r m y = h m y • X m y) (hΩ : IsVecPotentialOn U X Ystar Ω)
    (hΘ : IsMatrixPotentialOn U (ribaucourDualSol Ω X) Ystar Θ)
    (hφ : IsColPotentialOn U (ribaucourDualSol Ω X) h φ) (i : Fin N) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (ribaucourHalfNormSq (fundamentalTransformR r Ω Θ φ)) i x =
      fundamentalTransformH h Ystar Θ φ i x *
        ribaucourPosProj (fundamentalTransformR r Ω Θ φ)
          (fundamentalTransformX X Ω Θ (ribaucourDualSol Ω X)) i x := by
  rw [coordPartial_ribaucourHalfNormSq_eq_posProj hU
      (contDiffOn_fundR_loc hr hΩ_cd hΘ_cd hΘ_unit hφ_cd) hx
      (coordPartial_fundamentalTransformR hU hr hΩ_cd hΘ_cd hΘ_unit hφ_cd hrX hΩ hΘ hφ i hx),
    mul_comm]

/-- **Vectorial Ribaucour transformation theorem**:
the vectorial fundamental transform `r̂` of an orthogonal conjugate net `r` constructed from
Ribaucour data `(Y^*, Ω, Θ, φ, χ)` satisfying the quadratic and linear reduction constraints is
again an orthogonal conjugate net on `U`, and `ρ̂ = (1/2) ⟪r̂, r̂⟫` satisfies the Laplace system
of `r̂` with `∂_i ρ̂ = ĥ_i * X̂^\circ_i`. -/
theorem ribaucourTransform_isOrthogonalConjugateNetOn {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {r : (Fin N → ℝ) → E} {X : Fin N → (Fin N → ℝ) → E} {h : Fin N → (Fin N → ℝ) → ℝ}
    {β : Fin N → Fin N → (Fin N → ℝ) → ℝ} {Ystar : Fin N → (Fin N → ℝ) → K → ℝ}
    {Ω : (Fin N → ℝ) → K → E} {Θ : (Fin N → ℝ) → Matrix K K ℝ} {φ : (Fin N → ℝ) → K → ℝ}
    (hr : ContDiffOn ℝ 3 r U) (hX : ∀ m, ContDiffOn ℝ 1 (X m) U) (hh : ∀ m, ContDiffOn ℝ 2 (h m) U)
    (hβ : ∀ m n, m ≠ n → ContDiffOn ℝ 1 (β m n) U)
    (hYs : ∀ m p, ContDiffOn ℝ 2 (fun y ↦ Ystar m y p) U)
    (hΩ_cd : ∀ p, ContDiffOn ℝ 3 (fun y ↦ Ω y p) U) (hΘ_cd : ContDiffOn ℝ 3 Θ U)
    (hΘ_unit : ∀ y ∈ U, IsUnit (Θ y)) (hφ_cd : ∀ p, ContDiffOn ℝ 3 (fun y ↦ φ y p) U)
    (hrX : ∀ m, ∀ y ∈ U, coordPartial r m y = h m y • X m y)
    (hX_eq : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (X m) n y = β m n y • X n y)
    (hh_eq : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (h n) m y = β m n y * h m y)
    (hβ_eq : ∀ m n s, m ≠ n → n ≠ s → m ≠ s → ∀ y ∈ U,
      coordPartial (β m n) s y = β m s y * β s n y)
    (hYs_eq : ∀ m n, m ≠ n → ∀ p, ∀ y ∈ U,
      coordPartial (fun z ↦ Ystar n z p) m y = β m n y * Ystar m y p)
    (hh_ne : ∀ m, ∀ y ∈ U, h m y ≠ 0)
    (horth : ∀ m n, m ≠ n → ∀ y ∈ U, ⟪coordPartial r m y, coordPartial r n y⟫ = 0)
    (hΩ : IsVecPotentialOn U X Ystar Ω) (hΘ : IsMatrixPotentialOn U (ribaucourDualSol Ω X) Ystar Θ)
    (hφ : IsColPotentialOn U (ribaucourDualSol Ω X) h φ)
    (hΘ_constr : IsRibaucourMatrixConstraintOn U Ω Θ)
    (hhhat_ne : ∀ m, ∀ y ∈ U, fundamentalTransformH h Ystar Θ φ m y ≠ 0) :
    let Y := ribaucourDualSol Ω X; let rhat := fundamentalTransformR r Ω Θ φ
    let hhat := fundamentalTransformH h Ystar Θ φ; let Xhat := fundamentalTransformX X Ω Θ Y
    let βhat := fundRotationCoeff β Y Ystar Θ
    let ahat := fun i j x ↦ coordPartial (hhat i) j x / hhat i x
    IsOrthogonalConjugateNetOn rhat U ahat ∧ IsConjugateNetOn (ribaucourHalfNormSq rhat) U ahat ∧
    (∀ i, ∀ x ∈ U, coordPartial (ribaucourHalfNormSq rhat) i x =
      hhat i x * ribaucourPosProj rhat Xhat i x) ∧
    (∀ i, ∀ x ∈ U, coordPartial rhat i x = hhat i x • Xhat i x) ∧
    (∀ i j, i ≠ j → ∀ x ∈ U, coordPartial (Xhat i) j x = βhat i j x • Xhat j x) ∧
    (∀ i j, i ≠ j → ∀ x ∈ U, coordPartial (hhat j) i x = βhat i j x * hhat i x) ∧
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ x ∈ U,
      coordPartial (βhat i j) k x = βhat i k x * βhat k j x) := by
  dsimp only; have hΩ1 := fun p ↦ (hΩ_cd p).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  obtain ⟨hnet, hrhat_part, hXhat_part, hhhat_part, hβhat_part⟩ :=
    fundamentalTransform_isConjugateNetOn hU hr hX hh hβ
      (fun m p ↦ ((hΩ1 p).inner ℝ (hX m)).congr fun y _ ↦ by rw [ribaucourDualSol_apply])
      hYs hΩ_cd hΘ_cd hΘ_unit hφ_cd hrX hX_eq hh_eq hβ_eq
      (fun m n hmn p y hy ↦ ribaucourDualSol_linear hU hΩ1 hX hrX hh_ne horth hΩ hX_eq hmn p hy)
      hYs_eq hΩ hΘ hφ hhhat_ne
  have hrhat_orth : ∀ i j : Fin N, i ≠ j → ∀ x ∈ U, ⟪coordPartial (fundamentalTransformR r Ω Θ φ)
      i x, coordPartial (fundamentalTransformR r Ω Θ φ) j x⟫ = 0 := fun i j hij x hx ↦ by
    rw [hrhat_part i x hx, hrhat_part j x hx, real_inner_smul_left, real_inner_smul_right]
    have hXorth : ⟪X i x, X j x⟫ = 0 := by
      have h0 := horth i j hij x hx
      rw [hrX i x hx, hrX j x hx, real_inner_smul_left, real_inner_smul_right, ← mul_assoc] at h0
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (hh_ne i x hx) (hh_ne j x hx))
    rw [ribaucourTransformX_orthogonal hij (hΘ_unit x hx) (fun p q ↦ hΘ_constr p q x hx)
      (fun _ ↦ hXorth), mul_zero, mul_zero]
  exact ⟨⟨hnet, hrhat_orth⟩, (isConjugateNetOn_ribaucourHalfNormSq_iff hnet).2 hrhat_orth,
    fun i x hx ↦ coordPartial_ribaucourHalfNormSq_transform hU (hr.of_le (by norm_num)) hΩ1
      (hΘ_cd.of_le (by norm_num)) hΘ_unit (fun p ↦ (hφ_cd p).of_le (by norm_num))
      hrX hΩ hΘ hφ i hx, hrhat_part, hXhat_part, hhhat_part, hβhat_part⟩

end VectorialRibaucour

end Papers.arxiv_2308_15959
