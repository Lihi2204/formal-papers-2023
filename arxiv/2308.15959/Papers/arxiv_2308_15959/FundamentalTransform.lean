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

public import Papers.arxiv_2308_15959.ConjugateNetsAndDarboux

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vectorial Fundamental (Binary Darboux), Combescure, Lévy, and Adjoint Lévy Transformations

This module formalizes Section 3.3 of Adam Doliwa, *"Bäcklund transformations as integrable
discretization. The geometric approach"*, `arXiv:2308.15959v3`, under standard Lean axioms.

## Main declarations

* `IsMatrixPotentialOn`, `IsVecPotentialOn`, `IsColPotentialOn`, `matrixPotential_closed`,
  `exists_matrixPotential_on_box`, `vecPotential_closed`, `exists_vecPotential_on_box`,
  `colPotential_closed`, `exists_colPotential_on_box`: potentials `Θ[Y, Y^*]`, `Θ[X, Y^*]`,
  `Θ[Y, h]`, closedness, and box existence.
* `fundRotationCoeff`, `fundRotationCoeff_darboux`, `fundLinearSol`, `fundAdjointSol`,
  `fundLinearSol_eq`, `fundAdjointSol_eq`, `coordPartial_neg_inv_eq_outer`,
  `fundPotential_eq_const_sub_inv`: vectorial fundamental transformation of Darboux data.
* `isVecPotentialOn_self_of_lame`, `fundamentalTransformR`, `fundamentalTransformH`,
  `fundamentalTransformX`, `coordPartial_fundamentalTransformR`,
  `coordPartial_fundamentalTransformX`, `coordPartial_fundamentalTransformH`,
  `fundamentalTransform_isConjugateNetOn`: identification `r = Θ[X, h]` and conjugate-net closure.
* `scalarPotential_isConjugateNetOn`, `combescureTransform_isConjugateNetOn`,
  `scalarFundamentalTransformR`, `scalarFundamentalTransformR_eq_vectorial`, `levyTransformND`,
  `levyTransformND_eq_scaledTangent`, `levyTransformND_eq_fundamental_tangent`,
  `levyTransformND_isConjugateNetOn`, `adjointLevyTransformND`,
  `coordPartial_adjointLevyTransformND_focal`, `adjointLevyTransformND_isConjugateNetOn`,
  `fundWitnessDomain`, `fundWitnessTheta`, `fundWitnessR`, `fundWitness_vectorial`: scalar,
  Combescure, Lévy, adjoint Lévy transforms, and 3D `K = Fin 2` witness.

## Source correspondence

Corresponds to `OCNMP_Special_1_Doliwa.tex` (Section 3.3,
lines 623–680): Lemma 3.1 (`\label{lem:vect-fund}`, Eqs. (3.18)–(3.21)), Remark (lines 648–650),
Theorem 3.2 (`\label{eq:vect-fund}`, Eqs. (3.22)–(3.23)), and scalar/Combescure/Lévy/adjoint Lévy
transforms (lines 666–680, Eqs. (3.24)–(3.26)).

## Formalization Notes

None.
-/

public section

open Filter Function Matrix Set
open scoped ContDiff Matrix.Norms.Operator Topology

namespace Papers.arxiv_2308_15959

open CoordPartial

/-! ### 1. Bilinear Potentials and the Vectorial Fundamental Transformation of Darboux Data -/

section VectorialLemma

variable {N : ℕ}

private noncomputable def matEntryCLM {K L : Type*} [Fintype K] [Fintype L]
    (p : K) (q : L) : Matrix K L ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M p q, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    fun M ↦ by change ‖M p q‖ ≤ 1 * ‖M‖; simpa using Matrix.norm_apply_le_linfty_opNorm M p q

private lemma coordPartial_matrix_apply {K L : Type*} [Fintype K] [Fintype L]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {B : (Fin N → ℝ) → Matrix K L ℝ}
    (hB : ContDiffOn ℝ 1 B U) {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N) (p : K) (q : L) :
    coordPartial (fun y ↦ B y p q) i x = coordPartial B i x p q := by
  rw [coordPartial_def, coordPartial_def]
  exact ((matEntryCLM p q).hasFDerivAt.comp_hasDerivAt (x i)
    (hB.differentiableAt_update hU le_rfl hx i).hasDerivAt).deriv
private lemma contDiffOn_matrix_of {K L : Type*} [Fintype K] [Fintype L] {n : WithTop ℕ∞}
    {U : Set (Fin N → ℝ)} {F : (Fin N → ℝ) → K → L → ℝ}
    (hF : ∀ p q, ContDiffOn ℝ n (fun y ↦ F y p q) U) :
    ContDiffOn ℝ n (fun y ↦ Matrix.of (F y)) U := by
  let matOf : (K → L → ℝ) →L[ℝ] Matrix K L ℝ := LinearMap.mkContinuous
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (Fintype.card L) fun f ↦ by
      have hsup : ((Finset.univ : Finset K).sup fun k ↦ ∑ l : L, ‖f k l‖₊) ≤
          (Fintype.card L : NNReal) * ‖f‖₊ :=
        Finset.sup_le fun k _ ↦ (Finset.sum_le_sum fun l _ ↦
          (nnNorm_le_pi_nnNorm (f k) l).trans (nnNorm_le_pi_nnNorm f k)).trans (by simp)
      change ‖Matrix.of f‖ ≤ (Fintype.card L : ℝ) * ‖f‖
      rw [Matrix.linfty_opNorm_def]; exact_mod_cast hsup
  exact matOf.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun p ↦ contDiffOn_pi.mpr fun q ↦ hF p q)
private lemma contDiffOn_matrix_entry {K L : Type*} [Fintype K] [Fintype L] {n : WithTop ℕ∞}
    {U : Set (Fin N → ℝ)} {B : (Fin N → ℝ) → Matrix K L ℝ}
    (hB : ContDiffOn ℝ n B U) (p : K) (q : L) : ContDiffOn ℝ n (fun y ↦ B y p q) U :=
  (matEntryCLM p q).contDiff.comp_contDiffOn hB
private lemma contDiffOn_finset_prod {ι : Type*} {n : WithTop ℕ∞}
    {U : Set (Fin N → ℝ)} (s : Finset ι) {f : ι → (Fin N → ℝ) → ℝ}
    (hf : ∀ a ∈ s, ContDiffOn ℝ n (f a) U) : ContDiffOn ℝ n (fun y ↦ ∏ a ∈ s, f a y) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffOn_const : ContDiffOn ℝ n (fun _ : Fin N → ℝ ↦ (1 : ℝ)) U)
  | insert a s ha ih =>
    simpa only [Finset.prod_insert ha] using (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
private lemma contDiffOn_matrix_det {K : Type*} [Fintype K] [DecidableEq K] {n : WithTop ℕ∞}
    {U : Set (Fin N → ℝ)} {B : (Fin N → ℝ) → Matrix K K ℝ} (hB : ContDiffOn ℝ n B U) :
    ContDiffOn ℝ n (fun y ↦ (B y).det) U := by
  rw [show (fun y ↦ (B y).det) =
      fun y ↦ ∑ σ : Equiv.Perm K, (Equiv.Perm.sign σ : ℝ) * ∏ p : K, B y (σ p) p
    from funext fun y ↦ by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul
    (contDiffOn_finset_prod Finset.univ fun p _ ↦ contDiffOn_matrix_entry hB (σ p) p)
private lemma contDiffOn_matrix_inv {K : Type*} [Fintype K] [DecidableEq K] {n : WithTop ℕ∞}
    {U : Set (Fin N → ℝ)} {B : (Fin N → ℝ) → Matrix K K ℝ}
    (hB : ContDiffOn ℝ n B U) (hunit : ∀ y ∈ U, IsUnit (B y)) :
    ContDiffOn ℝ n (fun y ↦ (B y)⁻¹) U := by
  have hdet_ne : ∀ y ∈ U, (B y).det ≠ 0 :=
    fun y hy ↦ ((Matrix.isUnit_iff_isUnit_det (B y)).mp (hunit y hy)).ne_zero
  have hadj : ContDiffOn ℝ n (fun y ↦ (B y).adjugate) U := by
    refine contDiffOn_matrix_of fun p q ↦ ?_
    have heq : (fun y ↦ (B y).adjugate p q) = fun y ↦ (Matrix.of fun r s ↦
        if r = q then (Pi.single p (1 : ℝ) : K → ℝ) s else B y r s).det := by
      ext y; rw [Matrix.adjugate_apply]; congr 1; ext r s; by_cases hrq : r = q <;> simp [hrq]
    change ContDiffOn ℝ n (fun y ↦ (B y).adjugate p q) U; rw [heq]
    refine contDiffOn_matrix_det (contDiffOn_matrix_of fun r s ↦ ?_)
    by_cases hrq : r = q
    · simpa [hrq] using (contDiffOn_const :
        ContDiffOn ℝ n (fun _ : Fin N → ℝ ↦ (Pi.single p (1 : ℝ) : K → ℝ) s) U)
    · simpa [hrq] using contDiffOn_matrix_entry hB r s
  exact (((contDiffOn_matrix_det hB).inv hdet_ne).smul hadj).congr fun y _ ↦ by
    change (B y)⁻¹ = (B y).det⁻¹ • (B y).adjugate; rw [Matrix.inv_def, Ring.inverse_eq_inv']
private lemma contDiffOn_mulVec_apply {K L : Type*} [Fintype K] [Fintype L] {n : WithTop ℕ∞}
    {U : Set (Fin N → ℝ)} {B : (Fin N → ℝ) → Matrix K L ℝ} {v : (Fin N → ℝ) → L → ℝ}
    (hB : ContDiffOn ℝ n B U) (hv : ∀ l, ContDiffOn ℝ n (fun y ↦ v y l) U) (p : K) :
    ContDiffOn ℝ n (fun y ↦ (B y *ᵥ v y) p) U :=
  ContDiffOn.sum fun l _ ↦ (contDiffOn_matrix_entry hB p l).mul (hv l)
private lemma contDiffOn_dotProduct {K : Type*} [Fintype K] {n : WithTop ℕ∞}
    {U : Set (Fin N → ℝ)} {u v : (Fin N → ℝ) → K → ℝ}
    (hu : ∀ p, ContDiffOn ℝ n (fun y ↦ u y p) U) (hv : ∀ p, ContDiffOn ℝ n (fun y ↦ v y p) U) :
    ContDiffOn ℝ n (fun y ↦ dotProduct (u y) (v y)) U :=
  ContDiffOn.sum fun p _ ↦ (hu p).mul (hv p)
private lemma hasDerivAt_dotProduct_update {K : Type*} [Fintype K] {U : Set (Fin N → ℝ)}
    (hU : IsOpen U) {u v : (Fin N → ℝ) → K → ℝ} (hu : ∀ p, ContDiffOn ℝ 1 (fun y ↦ u y p) U)
    (hv : ∀ p, ContDiffOn ℝ 1 (fun y ↦ v y p) U) {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N) :
    HasDerivAt (fun t ↦ dotProduct (u (Function.update x i t)) (v (Function.update x i t)))
      (∑ p : K, (coordPartial (fun y ↦ u y p) i x * v x p +
        u x p * coordPartial (fun y ↦ v y p) i x)) (x i) := by
  refine HasDerivAt.fun_sum fun p _ ↦ ?_
  have h1 : HasDerivAt (fun t ↦ u (Function.update x i t) p)
      (coordPartial (fun y ↦ u y p) i x) (x i) := by
    rw [coordPartial_def]; exact ((hu p).differentiableAt_update hU le_rfl hx i).hasDerivAt
  have h2 : HasDerivAt (fun t ↦ v (Function.update x i t) p)
      (coordPartial (fun y ↦ v y p) i x) (x i) := by
    rw [coordPartial_def]; exact ((hv p).differentiableAt_update hU le_rfl hx i).hasDerivAt
  simpa [Function.update_eq_self] using h1.fun_mul h2
private lemma coordPartial_mulVec_apply {K L : Type*} [Fintype K] [Fintype L]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {B : (Fin N → ℝ) → Matrix K L ℝ}
    {v : (Fin N → ℝ) → L → ℝ} (hB : ContDiffOn ℝ 1 B U)
    (hv : ∀ l, ContDiffOn ℝ 1 (fun y ↦ v y l) U) {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N) (p : K) :
    coordPartial (fun y ↦ (B y *ᵥ v y) p) i x =
      (coordPartial B i x *ᵥ v x) p + (B x *ᵥ fun l ↦ coordPartial (fun y ↦ v y l) i x) p := by
  have hd := hasDerivAt_dotProduct_update hU (fun l ↦ contDiffOn_matrix_entry hB p l) hv hx i
  rw [coordPartial_def]
  change deriv (fun t ↦ dotProduct (fun l ↦ B (Function.update x i t) p l)
      (v (Function.update x i t))) (x i) = _
  rw [hd.deriv, Finset.sum_add_distrib]
  exact congrArg (· + _) (Finset.sum_congr rfl fun l _ ↦
    by rw [coordPartial_matrix_apply hU hB hx i p l])
private lemma coordPartial_vecMul_apply {K L : Type*} [Fintype K] [Fintype L]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {w : (Fin N → ℝ) → K → ℝ}
    {B : (Fin N → ℝ) → Matrix K L ℝ} (hw : ∀ k, ContDiffOn ℝ 1 (fun y ↦ w y k) U)
    (hB : ContDiffOn ℝ 1 B U) {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N) (q : L) :
    coordPartial (fun y ↦ (w y ᵥ* B y) q) i x =
      ((fun k ↦ coordPartial (fun y ↦ w y k) i x) ᵥ* B x) q + (w x ᵥ* coordPartial B i x) q := by
  have hd := hasDerivAt_dotProduct_update hU hw (fun k ↦ contDiffOn_matrix_entry hB k q) hx i
  rw [coordPartial_def]
  change deriv (fun t ↦ dotProduct (w (Function.update x i t))
      (fun k ↦ B (Function.update x i t) k q)) (x i) = _
  rw [hd.deriv, Finset.sum_add_distrib]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦
    by rw [coordPartial_matrix_apply hU hB hx i k q])
private lemma coordPartial_sum_smul {K : Type*} [Fintype K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {c : (Fin N → ℝ) → K → ℝ} {v : (Fin N → ℝ) → K → E}
    (hc : ∀ p, ContDiffOn ℝ 1 (fun y ↦ c y p) U) (hv : ∀ p, ContDiffOn ℝ 1 (fun y ↦ v y p) U)
    {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N) :
    coordPartial (fun y ↦ ∑ p : K, c y p • v y p) i x =
      ∑ p : K, (coordPartial (fun y ↦ c y p) i x • v x p +
        c x p • coordPartial (fun y ↦ v y p) i x) := by
  rw [coordPartial_def]; refine (HasDerivAt.fun_sum fun p _ ↦ ?_).deriv
  have hcp : HasDerivAt (fun t ↦ c (Function.update x i t) p)
      (coordPartial (fun y ↦ c y p) i x) (x i) := by
    rw [coordPartial_def]; exact ((hc p).differentiableAt_update hU le_rfl hx i).hasDerivAt
  have hvp : HasDerivAt (fun t ↦ v (Function.update x i t) p)
      (coordPartial (fun y ↦ v y p) i x) (x i) := by
    rw [coordPartial_def]; exact ((hv p).differentiableAt_update hU le_rfl hx i).hasDerivAt
  simpa [Function.update_eq_self, add_comm] using hcp.fun_smul hvp

/-- Predicate stating that `Θ` is a matrix potential `Θ[Y, Y^*]` on `U`: `∂_i Θ = Y_i ⊗ Y^*_i`. -/
def IsMatrixPotentialOn {K L : Type*} [Fintype K] [Fintype L] (U : Set (Fin N → ℝ))
    (Y : Fin N → (Fin N → ℝ) → K → ℝ) (Ystar : Fin N → (Fin N → ℝ) → L → ℝ)
    (Θ : (Fin N → ℝ) → Matrix K L ℝ) : Prop :=
  ∀ i, ∀ x ∈ U, coordPartial Θ i x = Matrix.of fun p q ↦ Y i x p * Ystar i x q
/-- Definitional unfolding of `IsMatrixPotentialOn`. -/
theorem isMatrixPotentialOn_def {K L : Type*} [Fintype K] [Fintype L] (U : Set (Fin N → ℝ))
    (Y : Fin N → (Fin N → ℝ) → K → ℝ) (Ystar : Fin N → (Fin N → ℝ) → L → ℝ)
    (Θ : (Fin N → ℝ) → Matrix K L ℝ) : IsMatrixPotentialOn U Y Ystar Θ ↔
      ∀ i, ∀ x ∈ U, coordPartial Θ i x = Matrix.of fun p q ↦ Y i x p * Ystar i x q := by rfl

/-- Predicate that `Ω` is a vector potential `Θ[X, Y^*]` on `U`: `∂_i Ω_p = Y^*_{i,p} X_i`. -/
def IsVecPotentialOn {K E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set (Fin N → ℝ))
    (X : Fin N → (Fin N → ℝ) → E) (Ystar : Fin N → (Fin N → ℝ) → K → ℝ)
    (Ω : (Fin N → ℝ) → K → E) : Prop :=
  ∀ i p, ∀ x ∈ U, coordPartial (fun y ↦ Ω y p) i x = Ystar i x p • X i x
/-- Definitional unfolding of `IsVecPotentialOn`. -/
theorem isVecPotentialOn_def {K E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set (Fin N → ℝ)) (X : Fin N → (Fin N → ℝ) → E) (Ystar : Fin N → (Fin N → ℝ) → K → ℝ)
    (Ω : (Fin N → ℝ) → K → E) : IsVecPotentialOn U X Ystar Ω ↔
      ∀ i p, ∀ x ∈ U, coordPartial (fun y ↦ Ω y p) i x = Ystar i x p • X i x := by rfl

/-- Predicate that `φ` is a column potential `Θ[Y, h]` on `U`: `∂_i φ_p = Y_{i,p} h_i`. -/
def IsColPotentialOn {K : Type*} (U : Set (Fin N → ℝ)) (Y : Fin N → (Fin N → ℝ) → K → ℝ)
    (h : Fin N → (Fin N → ℝ) → ℝ) (φ : (Fin N → ℝ) → K → ℝ) : Prop :=
  ∀ i p, ∀ x ∈ U, coordPartial (fun y ↦ φ y p) i x = Y i x p * h i x
/-- Definitional unfolding of `IsColPotentialOn`. -/
theorem isColPotentialOn_def {K : Type*} (U : Set (Fin N → ℝ)) (Y : Fin N → (Fin N → ℝ) → K → ℝ)
    (h : Fin N → (Fin N → ℝ) → ℝ) (φ : (Fin N → ℝ) → K → ℝ) : IsColPotentialOn U Y h φ ↔
      ∀ i p, ∀ x ∈ U, coordPartial (fun y ↦ φ y p) i x = Y i x p * h i x := by rfl

/-- Closedness of `F_i = Y_i ⊗ Y^*_i` under the linear and adjoint linear Darboux systems. -/
theorem matrixPotential_closed {K L : Type*} [Fintype K] [Fintype L] {U : Set (Fin N → ℝ)}
    (hU : IsOpen U) {β : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    {Y : Fin N → (Fin N → ℝ) → K → ℝ} {Ystar : Fin N → (Fin N → ℝ) → L → ℝ}
    (hY : ∀ i p, ContDiffOn ℝ 1 (fun y ↦ Y i y p) U)
    (hYs : ∀ i q, ContDiffOn ℝ 1 (fun y ↦ Ystar i y q) U)
    (hY_eq : ∀ i j, i ≠ j → ∀ p, ∀ x ∈ U, coordPartial (fun y ↦ Y i y p) j x = β i j x * Y j x p)
    (hYs_eq : ∀ i j, i ≠ j → ∀ q, ∀ x ∈ U,
      coordPartial (fun y ↦ Ystar j y q) i x = β i j x * Ystar i x q)
    (i j : Fin N) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (fun y ↦ Matrix.of fun p q ↦ Y i y p * Ystar i y q) j x =
      coordPartial (fun y ↦ Matrix.of fun p q ↦ Y j y p * Ystar j y q) i x := by
  by_cases hij : i = j
  · subst hij; rfl
  · ext p q
    rw [← coordPartial_matrix_apply hU (contDiffOn_matrix_of fun a b ↦ (hY i a).mul (hYs i b))
          hx j p q,
      ← coordPartial_matrix_apply hU (contDiffOn_matrix_of fun a b ↦ (hY j a).mul (hYs j b))
          hx i p q]
    change coordPartial (fun y ↦ Y i y p * Ystar i y q) j x =
      coordPartial (fun y ↦ Y j y p * Ystar j y q) i x
    rw [coordPartial_mul ((hY i p).differentiableAt_update hU le_rfl hx j)
        ((hYs i q).differentiableAt_update hU le_rfl hx j),
      coordPartial_mul ((hY j p).differentiableAt_update hU le_rfl hx i)
        ((hYs j q).differentiableAt_update hU le_rfl hx i),
      hY_eq i j hij p x hx, hYs_eq j i (Ne.symm hij) q x hx,
      hY_eq j i (Ne.symm hij) p x hx, hYs_eq i j hij q x hx]; ring

/-- **Existence of the matrix potential `Θ[Y, Y^*]`** on an open convex box `Set.univ.pi I`. -/
theorem exists_matrixPotential_on_box {K L : Type*} [Fintype K] [Fintype L] {I : Fin N → Set ℝ}
    (hI : ∀ i : Fin N, IsOpen (I i) ∧ Convex ℝ (I i)) {x₀ : Fin N → ℝ} (hx₀ : x₀ ∈ Set.univ.pi I)
    (c₀ : Matrix K L ℝ) {β : Fin N → Fin N → (Fin N → ℝ) → ℝ} {Y : Fin N → (Fin N → ℝ) → K → ℝ}
    {Ystar : Fin N → (Fin N → ℝ) → L → ℝ}
    (hY : ∀ i p, ContDiffOn ℝ 1 (fun y ↦ Y i y p) (Set.univ.pi I))
    (hYs : ∀ i q, ContDiffOn ℝ 1 (fun y ↦ Ystar i y q) (Set.univ.pi I))
    (hY_eq : ∀ i j, i ≠ j → ∀ p, ∀ x ∈ Set.univ.pi I,
      coordPartial (fun y ↦ Y i y p) j x = β i j x * Y j x p)
    (hYs_eq : ∀ i j, i ≠ j → ∀ q, ∀ x ∈ Set.univ.pi I,
      coordPartial (fun y ↦ Ystar j y q) i x = β i j x * Ystar i x q) :
    ∃ Θ : (Fin N → ℝ) → Matrix K L ℝ, ContDiffOn ℝ 2 Θ (Set.univ.pi I) ∧
      Θ x₀ = c₀ ∧ IsMatrixPotentialOn (Set.univ.pi I) Y Ystar Θ :=
  exists_potential_of_closed_box hI hx₀ c₀
    (fun i ↦ contDiffOn_matrix_of fun p q ↦ (hY i p).mul (hYs i q)) fun i j _ hx ↦
    matrixPotential_closed (isOpen_set_pi Set.finite_univ fun m _ ↦ (hI m).1) hY hYs hY_eq hYs_eq
      i j hx

/-- Closedness of `Y^*_i p • X_i` under the linear and adjoint linear Darboux systems. -/
theorem vecPotential_closed {K E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {β : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    {X : Fin N → (Fin N → ℝ) → E} {Ystar : Fin N → (Fin N → ℝ) → K → ℝ}
    (hX : ∀ i, ContDiffOn ℝ 1 (X i) U) (hYs : ∀ i p, ContDiffOn ℝ 1 (fun y ↦ Ystar i y p) U)
    (hX_eq : ∀ i j, i ≠ j → ∀ x ∈ U, coordPartial (X i) j x = β i j x • X j x)
    (hYs_eq : ∀ i j, i ≠ j → ∀ p, ∀ x ∈ U,
      coordPartial (fun y ↦ Ystar j y p) i x = β i j x * Ystar i x p)
    (p : K) (i j : Fin N) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (fun y ↦ Ystar i y p • X i y) j x =
      coordPartial (fun y ↦ Ystar j y p • X j y) i x := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [coordPartial_smul ((hYs i p).differentiableAt_update hU le_rfl hx j)
        ((hX i).differentiableAt_update hU le_rfl hx j),
      coordPartial_smul ((hYs j p).differentiableAt_update hU le_rfl hx i)
        ((hX j).differentiableAt_update hU le_rfl hx i),
      hX_eq i j hij x hx, hX_eq j i (Ne.symm hij) x hx, hYs_eq j i (Ne.symm hij) p x hx,
      hYs_eq i j hij p x hx, smul_smul, smul_smul, mul_comm (Ystar i x p),
      mul_comm (Ystar j x p), add_comm]

/-- Existence of the vector-valued potential `Θ[X, Y^*]` on an open convex box `Set.univ.pi I`. -/
theorem exists_vecPotential_on_box {K E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {I : Fin N → Set ℝ} (hI : ∀ i : Fin N, IsOpen (I i) ∧ Convex ℝ (I i))
    {x₀ : Fin N → ℝ} (hx₀ : x₀ ∈ Set.univ.pi I) (c₀ : K → E) {β : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    {X : Fin N → (Fin N → ℝ) → E} {Ystar : Fin N → (Fin N → ℝ) → K → ℝ}
    (hX : ∀ i, ContDiffOn ℝ 1 (X i) (Set.univ.pi I))
    (hYs : ∀ i p, ContDiffOn ℝ 1 (fun y ↦ Ystar i y p) (Set.univ.pi I))
    (hX_eq : ∀ i j, i ≠ j → ∀ x ∈ Set.univ.pi I, coordPartial (X i) j x = β i j x • X j x)
    (hYs_eq : ∀ i j, i ≠ j → ∀ p, ∀ x ∈ Set.univ.pi I,
      coordPartial (fun y ↦ Ystar j y p) i x = β i j x * Ystar i x p) :
    ∃ Ω : (Fin N → ℝ) → K → E, (∀ p, ContDiffOn ℝ 2 (fun y ↦ Ω y p) (Set.univ.pi I)) ∧
      Ω x₀ = c₀ ∧ IsVecPotentialOn (Set.univ.pi I) X Ystar Ω := by
  have hex := fun p : K ↦ exists_potential_of_closed_box hI hx₀ (c₀ p)
    (fun i ↦ (hYs i p).smul (hX i)) fun i j _ hx ↦ vecPotential_closed
      (isOpen_set_pi Set.finite_univ fun m _ ↦ (hI m).1) hX hYs hX_eq hYs_eq p i j hx
  exact ⟨fun y p ↦ (hex p).choose y, fun p ↦ (hex p).choose_spec.1,
    funext fun p ↦ (hex p).choose_spec.2.1, fun i p x hx ↦ (hex p).choose_spec.2.2 i x hx⟩

/-- Closedness of `Y_i p * h_i` under the linear and adjoint linear Darboux systems. -/
theorem colPotential_closed {K : Type*} {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {β : Fin N → Fin N → (Fin N → ℝ) → ℝ} {Y : Fin N → (Fin N → ℝ) → K → ℝ}
    {h : Fin N → (Fin N → ℝ) → ℝ} (hY : ∀ i p, ContDiffOn ℝ 1 (fun y ↦ Y i y p) U)
    (hh : ∀ i, ContDiffOn ℝ 1 (h i) U)
    (hY_eq : ∀ i j, i ≠ j → ∀ p, ∀ x ∈ U, coordPartial (fun y ↦ Y i y p) j x = β i j x * Y j x p)
    (hh_eq : ∀ i j, i ≠ j → ∀ x ∈ U, coordPartial (h j) i x = β i j x * h i x)
    (p : K) (i j : Fin N) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (fun y ↦ Y i y p * h i y) j x = coordPartial (fun y ↦ Y j y p * h j y) i x := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [coordPartial_mul ((hY i p).differentiableAt_update hU le_rfl hx j)
        ((hh i).differentiableAt_update hU le_rfl hx j),
      coordPartial_mul ((hY j p).differentiableAt_update hU le_rfl hx i)
        ((hh j).differentiableAt_update hU le_rfl hx i),
      hY_eq i j hij p x hx, hY_eq j i (Ne.symm hij) p x hx,
      hh_eq j i (Ne.symm hij) x hx, hh_eq i j hij x hx]; ring

/-- Existence of the column-vector potential `Θ[Y, h]` on an open convex box `Set.univ.pi I`. -/
theorem exists_colPotential_on_box {K : Type*} {I : Fin N → Set ℝ}
    (hI : ∀ i : Fin N, IsOpen (I i) ∧ Convex ℝ (I i)) {x₀ : Fin N → ℝ} (hx₀ : x₀ ∈ Set.univ.pi I)
    (c₀ : K → ℝ) {β : Fin N → Fin N → (Fin N → ℝ) → ℝ} {Y : Fin N → (Fin N → ℝ) → K → ℝ}
    {h : Fin N → (Fin N → ℝ) → ℝ} (hY : ∀ i p, ContDiffOn ℝ 1 (fun y ↦ Y i y p) (Set.univ.pi I))
    (hh : ∀ i, ContDiffOn ℝ 1 (h i) (Set.univ.pi I))
    (hY_eq : ∀ i j, i ≠ j → ∀ p, ∀ x ∈ Set.univ.pi I,
      coordPartial (fun y ↦ Y i y p) j x = β i j x * Y j x p)
    (hh_eq : ∀ i j, i ≠ j → ∀ x ∈ Set.univ.pi I, coordPartial (h j) i x = β i j x * h i x) :
    ∃ φ : (Fin N → ℝ) → K → ℝ, (∀ p, ContDiffOn ℝ 2 (fun y ↦ φ y p) (Set.univ.pi I)) ∧
      φ x₀ = c₀ ∧ IsColPotentialOn (Set.univ.pi I) Y h φ := by
  have hex := fun p : K ↦ exists_potential_of_closed_box hI hx₀ (c₀ p)
    (fun i ↦ (hY i p).mul (hh i)) fun i j _ hx ↦ colPotential_closed
      (isOpen_set_pi Set.finite_univ fun m _ ↦ (hI m).1) hY hh hY_eq hh_eq p i j hx
  exact ⟨fun y p ↦ (hex p).choose y, fun p ↦ (hex p).choose_spec.1,
    funext fun p ↦ (hex p).choose_spec.2.1, fun i p x hx ↦ (hex p).choose_spec.2.2 i x hx⟩

variable {K : Type*} [Fintype K]

private lemma outer_mulVec (u v w : K → ℝ) :
    (Matrix.of fun p q ↦ u p * v q) *ᵥ w = dotProduct v w • u := by
  ext p; simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecMul_outer (w u v : K → ℝ) :
    w ᵥ* (Matrix.of fun p q ↦ u p * v q) = dotProduct w u • v := by
  ext q; simp only [Matrix.vecMul, Matrix.of_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inv_mul_outer_mul_inv (M : Matrix K K ℝ) (u v : K → ℝ) :
    M * (Matrix.of fun p q ↦ u p * v q) * M = Matrix.of fun p q ↦ (M *ᵥ u) p * (v ᵥ* M) q := by
  ext p q; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

variable [DecidableEq K]

/-- Transformed rotation coefficients `β̂_{ij} = β_{ij} - Y^*_j · (Θ⁻¹ Y_i)`. -/
noncomputable def fundRotationCoeff (β : Fin N → Fin N → (Fin N → ℝ) → ℝ)
    (Y Ystar : Fin N → (Fin N → ℝ) → K → ℝ) (Θ : (Fin N → ℝ) → Matrix K K ℝ)
    (i j : Fin N) (x : Fin N → ℝ) : ℝ := β i j x - dotProduct (Ystar j x) ((Θ x)⁻¹ *ᵥ Y i x)
/-- Definitional unfolding of `fundRotationCoeff`. -/
theorem fundRotationCoeff_def (β : Fin N → Fin N → (Fin N → ℝ) → ℝ)
    (Y Ystar : Fin N → (Fin N → ℝ) → K → ℝ) (Θ : (Fin N → ℝ) → Matrix K K ℝ)
    (i j : Fin N) (x : Fin N → ℝ) :
    fundRotationCoeff β Y Ystar Θ i j x = β i j x - dotProduct (Ystar j x) ((Θ x)⁻¹ *ᵥ Y i x) := by
  rfl
/-- Pointwise evaluation of `fundRotationCoeff`. -/
@[simp, grind =] theorem fundRotationCoeff_apply (β : Fin N → Fin N → (Fin N → ℝ) → ℝ)
    (Y Ystar : Fin N → (Fin N → ℝ) → K → ℝ) (Θ : (Fin N → ℝ) → Matrix K K ℝ)
    (i j : Fin N) (x : Fin N → ℝ) :
    fundRotationCoeff β Y Ystar Θ i j x = β i j x - dotProduct (Ystar j x) ((Θ x)⁻¹ *ᵥ Y i x) := by
  rfl

/-- Transformed column eigenfunctions `Ŷ_i = Θ⁻¹ Y_i`. -/
noncomputable def fundLinearSol (Θ : (Fin N → ℝ) → Matrix K K ℝ)
    (Y : Fin N → (Fin N → ℝ) → K → ℝ) (i : Fin N) (x : Fin N → ℝ) : K → ℝ := (Θ x)⁻¹ *ᵥ Y i x
/-- Definitional unfolding of `fundLinearSol`. -/
theorem fundLinearSol_def (Θ : (Fin N → ℝ) → Matrix K K ℝ) (Y : Fin N → (Fin N → ℝ) → K → ℝ)
    (i : Fin N) (x : Fin N → ℝ) : fundLinearSol Θ Y i x = (Θ x)⁻¹ *ᵥ Y i x := by rfl
/-- Pointwise evaluation of `fundLinearSol`. -/
@[simp, grind =] theorem fundLinearSol_apply (Θ : (Fin N → ℝ) → Matrix K K ℝ)
    (Y : Fin N → (Fin N → ℝ) → K → ℝ) (i : Fin N) (x : Fin N → ℝ) :
    fundLinearSol Θ Y i x = (Θ x)⁻¹ *ᵥ Y i x := by rfl

/-- Transformed adjoint row eigenfunctions `Ŷ^*_i = Y^*_i Θ⁻¹`. -/
noncomputable def fundAdjointSol (Ystar : Fin N → (Fin N → ℝ) → K → ℝ)
    (Θ : (Fin N → ℝ) → Matrix K K ℝ) (i : Fin N) (x : Fin N → ℝ) : K → ℝ := Ystar i x ᵥ* (Θ x)⁻¹
/-- Definitional unfolding of `fundAdjointSol`. -/
theorem fundAdjointSol_def (Ystar : Fin N → (Fin N → ℝ) → K → ℝ)
    (Θ : (Fin N → ℝ) → Matrix K K ℝ) (i : Fin N) (x : Fin N → ℝ) :
    fundAdjointSol Ystar Θ i x = Ystar i x ᵥ* (Θ x)⁻¹ := by rfl
/-- Pointwise evaluation of `fundAdjointSol`. -/
@[simp, grind =] theorem fundAdjointSol_apply (Ystar : Fin N → (Fin N → ℝ) → K → ℝ)
    (Θ : (Fin N → ℝ) → Matrix K K ℝ) (i : Fin N) (x : Fin N → ℝ) :
    fundAdjointSol Ystar Θ i x = Ystar i x ᵥ* (Θ x)⁻¹ := by rfl

/-- **Linear system for transformed eigenfunctions `Ŷ_i = Θ⁻¹ Y_i`**: for `i ≠ j`,
`∂_j (Ŷ_i p) = β̂_{ij} * Ŷ_j p`. -/
theorem fundLinearSol_eq {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {β : Fin N → Fin N → (Fin N → ℝ) → ℝ} {Y Ystar : Fin N → (Fin N → ℝ) → K → ℝ}
    {Θ : (Fin N → ℝ) → Matrix K K ℝ} (hY : ∀ m p, ContDiffOn ℝ 1 (fun y ↦ Y m y p) U)
    (hΘ_cd : ContDiffOn ℝ 1 Θ U) (hΘ_unit : ∀ y ∈ U, IsUnit (Θ y))
    (hΘ : IsMatrixPotentialOn U Y Ystar Θ)
    (hY_eq : ∀ m n, m ≠ n → ∀ p, ∀ y ∈ U, coordPartial (fun z ↦ Y m z p) n y = β m n y * Y n y p)
    {i j : Fin N} (hij : i ≠ j) (p : K) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (fun y ↦ fundLinearSol Θ Y i y p) j x =
      fundRotationCoeff β Y Ystar Θ i j x * fundLinearSol Θ Y j x p := by
  have hYj : (fun l ↦ coordPartial (fun y ↦ Y i y l) j x) = β i j x • Y j x :=
    funext fun l ↦ hY_eq i j hij l x hx
  simp only [fundLinearSol_apply, fundRotationCoeff_apply]
  rw [coordPartial_mulVec_apply hU (contDiffOn_matrix_inv hΘ_cd hΘ_unit) (hY i) hx j p,
    coordPartial_matrix_inv hU hΘ_cd hx (hΘ_unit x hx) j, hΘ j x hx, hYj, Matrix.mulVec_smul,
    Pi.smul_apply, smul_eq_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mulVec, Pi.neg_apply,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, outer_mulVec,
    Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- **Adjoint linear system for transformed row eigenfunctions `Ŷ^*_j = Y^*_j Θ⁻¹`**: for `i ≠ j`,
`∂_i (Ŷ^*_j q) = β̂_{ij} * Ŷ^*_i q`. -/
theorem fundAdjointSol_eq {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {β : Fin N → Fin N → (Fin N → ℝ) → ℝ} {Y Ystar : Fin N → (Fin N → ℝ) → K → ℝ}
    {Θ : (Fin N → ℝ) → Matrix K K ℝ} (hYs : ∀ m q, ContDiffOn ℝ 1 (fun y ↦ Ystar m y q) U)
    (hΘ_cd : ContDiffOn ℝ 1 Θ U) (hΘ_unit : ∀ y ∈ U, IsUnit (Θ y))
    (hΘ : IsMatrixPotentialOn U Y Ystar Θ) (hYs_eq : ∀ m n, m ≠ n → ∀ q, ∀ y ∈ U,
      coordPartial (fun z ↦ Ystar n z q) m y = β m n y * Ystar m y q)
    {i j : Fin N} (hij : i ≠ j) (q : K) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (fun y ↦ fundAdjointSol Ystar Θ j y q) i x =
      fundRotationCoeff β Y Ystar Θ i j x * fundAdjointSol Ystar Θ i x q := by
  have hYsi : (fun l ↦ coordPartial (fun y ↦ Ystar j y l) i x) = β i j x • Ystar i x :=
    funext fun l ↦ hYs_eq i j hij l x hx
  simp only [fundAdjointSol_apply, fundRotationCoeff_apply]
  rw [coordPartial_vecMul_apply hU (hYs j) (contDiffOn_matrix_inv hΘ_cd hΘ_unit) hx i q,
    coordPartial_matrix_inv hU hΘ_cd hx (hΘ_unit x hx) i, hΘ i x hx, hYsi, Matrix.smul_vecMul,
    Pi.smul_apply, smul_eq_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.vecMul_neg, Pi.neg_apply,
    ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, vecMul_outer, Matrix.smul_vecMul,
    Pi.smul_apply, smul_eq_mul, Matrix.dotProduct_mulVec]; ring

/-- **Vectorial fundamental transformation of the Darboux equations**: `β̂_{ij}` solves
`∂_k β̂_{ij} = β̂_{ik} β̂_{kj}` for distinct `i, j, k` on open `U` where `Θ` is invertible. -/
theorem fundRotationCoeff_darboux {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {β : Fin N → Fin N → (Fin N → ℝ) → ℝ} {Y Ystar : Fin N → (Fin N → ℝ) → K → ℝ}
    {Θ : (Fin N → ℝ) → Matrix K K ℝ} (hβ : ∀ m n, m ≠ n → ContDiffOn ℝ 1 (β m n) U)
    (hY : ∀ m p, ContDiffOn ℝ 1 (fun y ↦ Y m y p) U)
    (hYs : ∀ m q, ContDiffOn ℝ 1 (fun y ↦ Ystar m y q) U) (hΘ_cd : ContDiffOn ℝ 1 Θ U)
    (hΘ_unit : ∀ y ∈ U, IsUnit (Θ y)) (hΘ : IsMatrixPotentialOn U Y Ystar Θ)
    (hβ_eq : ∀ m n s, m ≠ n → n ≠ s → m ≠ s → ∀ y ∈ U, coordPartial (β m n) s y = β m s y * β s n y)
    (hY_eq : ∀ m n, m ≠ n → ∀ p, ∀ y ∈ U, coordPartial (fun z ↦ Y m z p) n y = β m n y * Y n y p)
    (hYs_eq : ∀ m n, m ≠ n → ∀ q, ∀ y ∈ U,
      coordPartial (fun z ↦ Ystar n z q) m y = β m n y * Ystar m y q)
    {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (fundRotationCoeff β Y Ystar Θ i j) k x =
      fundRotationCoeff β Y Ystar Θ i k x * fundRotationCoeff β Y Ystar Θ k j x := by
  have hsol_cd := contDiffOn_mulVec_apply (contDiffOn_matrix_inv hΘ_cd hΘ_unit) (hY i)
  have hdot_hd := hasDerivAt_dotProduct_update hU (hYs j) hsol_cd hx k
  nth_rw 1 [show fundRotationCoeff β Y Ystar Θ i j =
      fun y ↦ β i j y - dotProduct (Ystar j y) (fundLinearSol Θ Y i y) from rfl]
  rw [coordPartial_sub ((hβ i j hij).differentiableAt_update hU le_rfl hx k)
      hdot_hd.differentiableAt, hβ_eq i j k hij hjk hik x hx]
  have hdot_val : coordPartial (fun y ↦ dotProduct (Ystar j y) (fundLinearSol Θ Y i y)) k x =
      β k j x * dotProduct (Ystar k x) ((Θ x)⁻¹ *ᵥ Y i x) +
        fundRotationCoeff β Y Ystar Θ i k x * dotProduct (Ystar j x) ((Θ x)⁻¹ *ᵥ Y k x) := by
    simp only [fundLinearSol_apply]; rw [coordPartial_def, hdot_hd.deriv, Finset.sum_add_distrib]
    have hA : ∑ p : K, coordPartial (fun y ↦ Ystar j y p) k x * ((Θ x)⁻¹ *ᵥ Y i x) p =
        β k j x * dotProduct (Ystar k x) ((Θ x)⁻¹ *ᵥ Y i x) := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hYs_eq k j (Ne.symm hjk) p x hx, mul_assoc]
    have hB : ∑ p : K, Ystar j x p * coordPartial (fun y ↦ ((Θ y)⁻¹ *ᵥ Y i y) p) k x =
        fundRotationCoeff β Y Ystar Θ i k x * dotProduct (Ystar j x) ((Θ x)⁻¹ *ᵥ Y k x) := by
      simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hsol := fundLinearSol_eq hU hY hΘ_cd hΘ_unit hΘ hY_eq hik p hx
      simp only [fundLinearSol_apply] at hsol
      rw [hsol]; ring
    rw [hA, hB]
  rw [hdot_val]; simp only [fundRotationCoeff_apply]; ring

/-- Derivative of the negated inverse matrix potential `-(Θ⁻¹)`: `∂_i (-Θ⁻¹) = Ŷ_i ⊗ Ŷ^*_i`. -/
theorem coordPartial_neg_inv_eq_outer {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {Y Ystar : Fin N → (Fin N → ℝ) → K → ℝ} {Θ : (Fin N → ℝ) → Matrix K K ℝ}
    (hΘ_cd : ContDiffOn ℝ 1 Θ U) (hΘ_unit : ∀ y ∈ U, IsUnit (Θ y))
    (hΘ : IsMatrixPotentialOn U Y Ystar Θ) (i : Fin N) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (fun y ↦ -(Θ y)⁻¹) i x =
      Matrix.of fun p q ↦ fundLinearSol Θ Y i x p * fundAdjointSol Ystar Θ i x q := by
  rw [coordPartial_neg, coordPartial_matrix_inv hU hΘ_cd hx (hΘ_unit x hx) i, hΘ i x hx,
    Matrix.neg_mul, Matrix.neg_mul, neg_neg, inv_mul_outer_mul_inv]; rfl

/-- **Transformed matrix potential on an open convex box**: any `C¹` potential `Θ̂` of `(Ŷ, Ŷ^*)`
on `Set.univ.pi I` differs from `-Θ⁻¹` by a constant matrix `C`. -/
theorem fundPotential_eq_const_sub_inv {I : Fin N → Set ℝ}
    (hI : ∀ i : Fin N, IsOpen (I i) ∧ Convex ℝ (I i)) {Y Ystar : Fin N → (Fin N → ℝ) → K → ℝ}
    {Θ Θhat : (Fin N → ℝ) → Matrix K K ℝ} (hΘ_cd : ContDiffOn ℝ 1 Θ (Set.univ.pi I))
    (hΘ_unit : ∀ y ∈ Set.univ.pi I, IsUnit (Θ y))
    (hΘ : IsMatrixPotentialOn (Set.univ.pi I) Y Ystar Θ)
    (hΘhat_cd : ContDiffOn ℝ 1 Θhat (Set.univ.pi I))
    (hΘhat : IsMatrixPotentialOn (Set.univ.pi I) (fundLinearSol Θ Y) (fundAdjointSol Ystar Θ)
      Θhat) : ∃ C : Matrix K K ℝ, ∀ x ∈ Set.univ.pi I, Θhat x = C - (Θ x)⁻¹ := by
  rcases (Set.univ.pi I).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx ↦ by simp [hemp] at hx⟩
  · have hU : IsOpen (Set.univ.pi I) := isOpen_set_pi Set.finite_univ fun i _ ↦ (hI i).1
    have hinv_cd := contDiffOn_matrix_inv hΘ_cd hΘ_unit
    have hzero : ∀ i, ∀ x ∈ Set.univ.pi I, coordPartial (fun y ↦ Θhat y + (Θ y)⁻¹) i x = 0 := by
      intro i x hx
      rw [coordPartial_add (hΘhat_cd.differentiableAt_update hU le_rfl hx i)
          (hinv_cd.differentiableAt_update hU le_rfl hx i), hΘhat i x hx]
      have hneg := coordPartial_neg_inv_eq_outer hU hΘ_cd hΘ_unit hΘ i hx
      rw [coordPartial_neg] at hneg; rw [← hneg, neg_add_cancel]
    exact ⟨Θhat x₀ + (Θ x₀)⁻¹, fun x hx ↦ eq_sub_of_add_eq
      (eq_const_of_forall_coordPartial_eq_zero hI (hΘhat_cd.add hinv_cd) hzero hx hx₀)⟩

end VectorialLemma

/-! ### 2. The Vectorial Fundamental Transformation of Conjugate Nets -/

section VectorialTheorem

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Remark: any map `r` satisfying `∂_i r = h_i • X_i` is the potential `Θ[X, h]` (`K = Fin 1`). -/
theorem isVecPotentialOn_self_of_lame {U : Set (Fin N → ℝ)} {r : (Fin N → ℝ) → E}
    {X : Fin N → (Fin N → ℝ) → E} {h : Fin N → (Fin N → ℝ) → ℝ}
    (hrX : ∀ i, ∀ x ∈ U, coordPartial r i x = h i x • X i x) :
    IsVecPotentialOn U X (fun i x (_ : Fin 1) ↦ h i x) (fun x (_ : Fin 1) ↦ r x) :=
  fun i _ x hx ↦ hrX i x hx

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Vectorial fundamental transform `r̂ = r - Θ[X, Y^*] Θ[Y, Y^*]⁻¹ Θ[Y, h]` of a conjugate net. -/
noncomputable def fundamentalTransformR (r : (Fin N → ℝ) → E) (ΩX : (Fin N → ℝ) → K → E)
    (Θ : (Fin N → ℝ) → Matrix K K ℝ) (φh : (Fin N → ℝ) → K → ℝ) (x : Fin N → ℝ) : E :=
  r x - ∑ p : K, ((Θ x)⁻¹ *ᵥ φh x) p • ΩX x p
/-- Definitional unfolding of `fundamentalTransformR`. -/
theorem fundamentalTransformR_def (r : (Fin N → ℝ) → E) (ΩX : (Fin N → ℝ) → K → E)
    (Θ : (Fin N → ℝ) → Matrix K K ℝ) (φh : (Fin N → ℝ) → K → ℝ) (x : Fin N → ℝ) :
    fundamentalTransformR r ΩX Θ φh x = r x - ∑ p : K, ((Θ x)⁻¹ *ᵥ φh x) p • ΩX x p := by rfl
/-- Pointwise evaluation of `fundamentalTransformR`. -/
@[simp, grind =] theorem fundamentalTransformR_apply (r : (Fin N → ℝ) → E)
    (ΩX : (Fin N → ℝ) → K → E) (Θ : (Fin N → ℝ) → Matrix K K ℝ) (φh : (Fin N → ℝ) → K → ℝ)
    (x : Fin N → ℝ) :
    fundamentalTransformR r ΩX Θ φh x = r x - ∑ p : K, ((Θ x)⁻¹ *ᵥ φh x) p • ΩX x p := by rfl

/-- Transformed Lamé coefficients `ĥ_i = h_i - Y^*_i · (Θ⁻¹ Θ[Y, h])`. -/
noncomputable def fundamentalTransformH (h : Fin N → (Fin N → ℝ) → ℝ)
    (Ystar : Fin N → (Fin N → ℝ) → K → ℝ) (Θ : (Fin N → ℝ) → Matrix K K ℝ)
    (φh : (Fin N → ℝ) → K → ℝ) (i : Fin N) (x : Fin N → ℝ) : ℝ :=
  h i x - dotProduct (Ystar i x) ((Θ x)⁻¹ *ᵥ φh x)
/-- Definitional unfolding of `fundamentalTransformH`. -/
theorem fundamentalTransformH_def (h : Fin N → (Fin N → ℝ) → ℝ)
    (Ystar : Fin N → (Fin N → ℝ) → K → ℝ) (Θ : (Fin N → ℝ) → Matrix K K ℝ)
    (φh : (Fin N → ℝ) → K → ℝ) (i : Fin N) (x : Fin N → ℝ) :
    fundamentalTransformH h Ystar Θ φh i x = h i x - dotProduct (Ystar i x) ((Θ x)⁻¹ *ᵥ φh x) := by
  rfl
/-- Pointwise evaluation of `fundamentalTransformH`. -/
@[simp, grind =] theorem fundamentalTransformH_apply (h : Fin N → (Fin N → ℝ) → ℝ)
    (Ystar : Fin N → (Fin N → ℝ) → K → ℝ) (Θ : (Fin N → ℝ) → Matrix K K ℝ)
    (φh : (Fin N → ℝ) → K → ℝ) (i : Fin N) (x : Fin N → ℝ) :
    fundamentalTransformH h Ystar Θ φh i x = h i x - dotProduct (Ystar i x) ((Θ x)⁻¹ *ᵥ φh x) := by
  rfl

/-- Transformed normalized tangent vectors `X̂_i = X_i - Θ[X, Y^*] Θ⁻¹ Y_i`. -/
noncomputable def fundamentalTransformX (X : Fin N → (Fin N → ℝ) → E) (ΩX : (Fin N → ℝ) → K → E)
    (Θ : (Fin N → ℝ) → Matrix K K ℝ) (Y : Fin N → (Fin N → ℝ) → K → ℝ)
    (i : Fin N) (x : Fin N → ℝ) : E := X i x - ∑ p : K, ((Θ x)⁻¹ *ᵥ Y i x) p • ΩX x p
/-- Definitional unfolding of `fundamentalTransformX`. -/
theorem fundamentalTransformX_def (X : Fin N → (Fin N → ℝ) → E) (ΩX : (Fin N → ℝ) → K → E)
    (Θ : (Fin N → ℝ) → Matrix K K ℝ) (Y : Fin N → (Fin N → ℝ) → K → ℝ) (i : Fin N)
    (x : Fin N → ℝ) :
    fundamentalTransformX X ΩX Θ Y i x = X i x - ∑ p : K, ((Θ x)⁻¹ *ᵥ Y i x) p • ΩX x p := by rfl
/-- Pointwise evaluation of `fundamentalTransformX`. -/
@[simp, grind =] theorem fundamentalTransformX_apply (X : Fin N → (Fin N → ℝ) → E)
    (ΩX : (Fin N → ℝ) → K → E) (Θ : (Fin N → ℝ) → Matrix K K ℝ)
    (Y : Fin N → (Fin N → ℝ) → K → ℝ) (i : Fin N) (x : Fin N → ℝ) :
    fundamentalTransformX X ΩX Θ Y i x = X i x - ∑ p : K, ((Θ x)⁻¹ *ᵥ Y i x) p • ΩX x p := by rfl

private lemma coordPartial_inv_mulVec_phi {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {Y Ystar : Fin N → (Fin N → ℝ) → K → ℝ} {h : Fin N → (Fin N → ℝ) → ℝ}
    {Θ : (Fin N → ℝ) → Matrix K K ℝ} {φh : (Fin N → ℝ) → K → ℝ}
    (hΘ_cd : ContDiffOn ℝ 1 Θ U) (hΘ_unit : ∀ y ∈ U, IsUnit (Θ y))
    (hφ_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ φh y p) U) (hΘ : IsMatrixPotentialOn U Y Ystar Θ)
    (hφ : IsColPotentialOn U Y h φh) (i : Fin N) (p : K) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (fun y ↦ ((Θ y)⁻¹ *ᵥ φh y) p) i x =
      fundamentalTransformH h Ystar Θ φh i x * ((Θ x)⁻¹ *ᵥ Y i x) p := by
  have hφ_i : (fun l ↦ coordPartial (fun y ↦ φh y l) i x) = h i x • Y i x := by
    ext l; rw [hφ i l x hx, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [coordPartial_mulVec_apply hU (contDiffOn_matrix_inv hΘ_cd hΘ_unit) hφ_cd hx i p,
    coordPartial_matrix_inv hU hΘ_cd hx (hΘ_unit x hx) i, hΘ i x hx, hφ_i, Matrix.mulVec_smul,
    Pi.smul_apply, smul_eq_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mulVec, Pi.neg_apply,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, outer_mulVec,
    Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, fundamentalTransformH_apply]; ring

/-- First-order coordinate partial derivative of `r̂`: `∂_i r̂ = ĥ_i • X̂_i`. -/
theorem coordPartial_fundamentalTransformR {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {r : (Fin N → ℝ) → E} {X : Fin N → (Fin N → ℝ) → E} {h : Fin N → (Fin N → ℝ) → ℝ}
    {Y Ystar : Fin N → (Fin N → ℝ) → K → ℝ} {ΩX : (Fin N → ℝ) → K → E}
    {Θ : (Fin N → ℝ) → Matrix K K ℝ} {φh : (Fin N → ℝ) → K → ℝ}
    (hr : ContDiffOn ℝ 1 r U) (hΩ_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ ΩX y p) U)
    (hΘ_cd : ContDiffOn ℝ 1 Θ U) (hΘ_unit : ∀ y ∈ U, IsUnit (Θ y))
    (hφ_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ φh y p) U)
    (hrX : ∀ m, ∀ y ∈ U, coordPartial r m y = h m y • X m y) (hΩ : IsVecPotentialOn U X Ystar ΩX)
    (hΘ : IsMatrixPotentialOn U Y Ystar Θ) (hφ : IsColPotentialOn U Y h φh)
    (i : Fin N) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (fundamentalTransformR r ΩX Θ φh) i x =
      fundamentalTransformH h Ystar Θ φh i x • fundamentalTransformX X ΩX Θ Y i x := by
  have hc_cd := contDiffOn_mulVec_apply (contDiffOn_matrix_inv hΘ_cd hΘ_unit) hφ_cd
  have hsum_cd : ContDiffOn ℝ 1 (fun y ↦ ∑ p : K, ((Θ y)⁻¹ *ᵥ φh y) p • ΩX y p) U :=
    ContDiffOn.sum fun p _ ↦ (hc_cd p).smul (hΩ_cd p)
  nth_rw 1 [show fundamentalTransformR r ΩX Θ φh =
      fun y ↦ r y - ∑ p : K, ((Θ y)⁻¹ *ᵥ φh y) p • ΩX y p from rfl]
  rw [coordPartial_sub (hr.differentiableAt_update hU le_rfl hx i)
      (hsum_cd.differentiableAt_update hU le_rfl hx i),
    coordPartial_sum_smul hU hc_cd hΩ_cd hx i, hrX i x hx, Finset.sum_add_distrib]
  have h1 : ∑ p : K, coordPartial (fun y ↦ ((Θ y)⁻¹ *ᵥ φh y) p) i x • ΩX x p =
      fundamentalTransformH h Ystar Θ φh i x • ∑ p : K, ((Θ x)⁻¹ *ᵥ Y i x) p • ΩX x p := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coordPartial_inv_mulVec_phi hU hΘ_cd hΘ_unit hφ_cd hΘ hφ i p hx, smul_smul]
  have h2 : ∑ p : K, ((Θ x)⁻¹ *ᵥ φh x) p • coordPartial (fun y ↦ ΩX y p) i x =
      dotProduct (Ystar i x) ((Θ x)⁻¹ *ᵥ φh x) • X i x := by
    simp only [dotProduct, Finset.sum_smul]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hΩ i p x hx, smul_smul, mul_comm]
  rw [h1, h2, fundamentalTransformH_apply, fundamentalTransformX_apply]; module

/-- Linear Darboux system for transformed scaled tangents `X̂_i`: `∂_j X̂_i = β̂_{ij} • X̂_j`. -/
theorem coordPartial_fundamentalTransformX {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {β : Fin N → Fin N → (Fin N → ℝ) → ℝ} {X : Fin N → (Fin N → ℝ) → E}
    {Y Ystar : Fin N → (Fin N → ℝ) → K → ℝ} {ΩX : (Fin N → ℝ) → K → E}
    {Θ : (Fin N → ℝ) → Matrix K K ℝ} (hX : ∀ m, ContDiffOn ℝ 1 (X m) U)
    (hY : ∀ m p, ContDiffOn ℝ 1 (fun y ↦ Y m y p) U)
    (hΩ_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ ΩX y p) U) (hΘ_cd : ContDiffOn ℝ 1 Θ U)
    (hΘ_unit : ∀ y ∈ U, IsUnit (Θ y))
    (hX_eq : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (X m) n y = β m n y • X n y)
    (hY_eq : ∀ m n, m ≠ n → ∀ p, ∀ y ∈ U, coordPartial (fun z ↦ Y m z p) n y = β m n y * Y n y p)
    (hΩ : IsVecPotentialOn U X Ystar ΩX) (hΘ : IsMatrixPotentialOn U Y Ystar Θ)
    {i j : Fin N} (hij : i ≠ j) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (fundamentalTransformX X ΩX Θ Y i) j x =
      fundRotationCoeff β Y Ystar Θ i j x • fundamentalTransformX X ΩX Θ Y j x := by
  have hc_cd := contDiffOn_mulVec_apply (contDiffOn_matrix_inv hΘ_cd hΘ_unit) (hY i)
  have hsum_cd : ContDiffOn ℝ 1 (fun y ↦ ∑ p : K, ((Θ y)⁻¹ *ᵥ Y i y) p • ΩX y p) U :=
    ContDiffOn.sum fun p _ ↦ (hc_cd p).smul (hΩ_cd p)
  nth_rw 1 [show fundamentalTransformX X ΩX Θ Y i =
      fun y ↦ X i y - ∑ p : K, ((Θ y)⁻¹ *ᵥ Y i y) p • ΩX y p from rfl]
  rw [coordPartial_sub ((hX i).differentiableAt_update hU le_rfl hx j)
      (hsum_cd.differentiableAt_update hU le_rfl hx j),
    coordPartial_sum_smul hU hc_cd hΩ_cd hx j, hX_eq i j hij x hx, Finset.sum_add_distrib]
  have h1 : ∑ p : K, coordPartial (fun y ↦ ((Θ y)⁻¹ *ᵥ Y i y) p) j x • ΩX x p =
      fundRotationCoeff β Y Ystar Θ i j x • ∑ p : K, ((Θ x)⁻¹ *ᵥ Y j x) p • ΩX x p := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsol := fundLinearSol_eq hU hY hΘ_cd hΘ_unit hΘ hY_eq hij p hx
    simp only [fundLinearSol_apply] at hsol; rw [hsol, smul_smul]
  have h2 : ∑ p : K, ((Θ x)⁻¹ *ᵥ Y i x) p • coordPartial (fun y ↦ ΩX y p) j x =
      dotProduct (Ystar j x) ((Θ x)⁻¹ *ᵥ Y i x) • X j x := by
    simp only [dotProduct, Finset.sum_smul]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hΩ j p x hx, smul_smul, mul_comm]
  rw [h1, h2, fundRotationCoeff_apply, fundamentalTransformX_apply]; module

/-- Adjoint Darboux system for transformed Lamé coefficients `ĥ_j`: `∂_i ĥ_j = β̂_{ij} ĥ_i`. -/
theorem coordPartial_fundamentalTransformH {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {β : Fin N → Fin N → (Fin N → ℝ) → ℝ} {h : Fin N → (Fin N → ℝ) → ℝ}
    {Y Ystar : Fin N → (Fin N → ℝ) → K → ℝ} {Θ : (Fin N → ℝ) → Matrix K K ℝ}
    {φh : (Fin N → ℝ) → K → ℝ} (hh : ∀ m, ContDiffOn ℝ 1 (h m) U)
    (hYs : ∀ m p, ContDiffOn ℝ 1 (fun y ↦ Ystar m y p) U) (hΘ_cd : ContDiffOn ℝ 1 Θ U)
    (hΘ_unit : ∀ y ∈ U, IsUnit (Θ y)) (hφ_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ φh y p) U)
    (hh_eq : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (h n) m y = β m n y * h m y)
    (hYs_eq : ∀ m n, m ≠ n → ∀ p, ∀ y ∈ U,
      coordPartial (fun z ↦ Ystar n z p) m y = β m n y * Ystar m y p)
    (hΘ : IsMatrixPotentialOn U Y Ystar Θ) (hφ : IsColPotentialOn U Y h φh)
    {i j : Fin N} (hij : i ≠ j) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (fundamentalTransformH h Ystar Θ φh j) i x =
      fundRotationCoeff β Y Ystar Θ i j x * fundamentalTransformH h Ystar Θ φh i x := by
  have hc_cd := contDiffOn_mulVec_apply (contDiffOn_matrix_inv hΘ_cd hΘ_unit) hφ_cd
  have hdot_hd := hasDerivAt_dotProduct_update hU (hYs j) hc_cd hx i
  nth_rw 1 [show fundamentalTransformH h Ystar Θ φh j =
      fun y ↦ h j y - dotProduct (Ystar j y) ((Θ y)⁻¹ *ᵥ φh y) from rfl]
  rw [coordPartial_sub ((hh j).differentiableAt_update hU le_rfl hx i) hdot_hd.differentiableAt,
    hh_eq i j hij x hx]
  have hdot_val : coordPartial (fun y ↦ dotProduct (Ystar j y) ((Θ y)⁻¹ *ᵥ φh y)) i x =
      β i j x * dotProduct (Ystar i x) ((Θ x)⁻¹ *ᵥ φh x) +
        fundamentalTransformH h Ystar Θ φh i x * dotProduct (Ystar j x) ((Θ x)⁻¹ *ᵥ Y i x) := by
    rw [coordPartial_def, hdot_hd.deriv, Finset.sum_add_distrib]
    have hA : ∑ p : K, coordPartial (fun y ↦ Ystar j y p) i x * ((Θ x)⁻¹ *ᵥ φh x) p =
        β i j x * dotProduct (Ystar i x) ((Θ x)⁻¹ *ᵥ φh x) := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hYs_eq i j hij p x hx, mul_assoc]
    have hB : ∑ p : K, Ystar j x p * coordPartial (fun y ↦ ((Θ y)⁻¹ *ᵥ φh y) p) i x =
        fundamentalTransformH h Ystar Θ φh i x * dotProduct (Ystar j x) ((Θ x)⁻¹ *ᵥ Y i x) := by
      simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [coordPartial_inv_mulVec_phi hU hΘ_cd hΘ_unit hφ_cd hΘ hφ i p hx]; ring
    rw [hA, hB]
  rw [hdot_val]; simp only [fundRotationCoeff_apply, fundamentalTransformH_apply]; ring

/-- **Vectorial fundamental transformation of multidimensional conjugate nets**: on an open set `U`
where `Θ = Θ[Y, Y^*]` is invertible and `ĥ_i ≠ 0`, `r̂ = r - Θ[X, Y^*] Θ⁻¹ Θ[Y, h]` is a conjugate
net with Lamé coefficients `ĥ_i`, scaled tangents `X̂_i`, and rotation coefficients `β̂_{ij}`. -/
theorem fundamentalTransform_isConjugateNetOn {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {r : (Fin N → ℝ) → E} {X : Fin N → (Fin N → ℝ) → E} {h : Fin N → (Fin N → ℝ) → ℝ}
    {β : Fin N → Fin N → (Fin N → ℝ) → ℝ} {Y Ystar : Fin N → (Fin N → ℝ) → K → ℝ}
    {ΩX : (Fin N → ℝ) → K → E} {Θ : (Fin N → ℝ) → Matrix K K ℝ} {φh : (Fin N → ℝ) → K → ℝ}
    (hr : ContDiffOn ℝ 3 r U) (hX : ∀ m, ContDiffOn ℝ 1 (X m) U) (hh : ∀ m, ContDiffOn ℝ 2 (h m) U)
    (hβ : ∀ m n, m ≠ n → ContDiffOn ℝ 1 (β m n) U) (hY : ∀ m p, ContDiffOn ℝ 1 (fun y ↦ Y m y p) U)
    (hYs : ∀ m p, ContDiffOn ℝ 2 (fun y ↦ Ystar m y p) U)
    (hΩ_cd : ∀ p, ContDiffOn ℝ 3 (fun y ↦ ΩX y p) U) (hΘ_cd : ContDiffOn ℝ 3 Θ U)
    (hΘ_unit : ∀ y ∈ U, IsUnit (Θ y)) (hφ_cd : ∀ p, ContDiffOn ℝ 3 (fun y ↦ φh y p) U)
    (hrX : ∀ m, ∀ y ∈ U, coordPartial r m y = h m y • X m y)
    (hX_eq : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (X m) n y = β m n y • X n y)
    (hh_eq : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (h n) m y = β m n y * h m y)
    (hβ_eq : ∀ m n s, m ≠ n → n ≠ s → m ≠ s → ∀ y ∈ U, coordPartial (β m n) s y = β m s y * β s n y)
    (hY_eq : ∀ m n, m ≠ n → ∀ p, ∀ y ∈ U, coordPartial (fun z ↦ Y m z p) n y = β m n y * Y n y p)
    (hYs_eq : ∀ m n, m ≠ n → ∀ p, ∀ y ∈ U,
      coordPartial (fun z ↦ Ystar n z p) m y = β m n y * Ystar m y p)
    (hΩ : IsVecPotentialOn U X Ystar ΩX) (hΘ : IsMatrixPotentialOn U Y Ystar Θ)
    (hφ : IsColPotentialOn U Y h φh)
    (hhhat_ne : ∀ m, ∀ y ∈ U, fundamentalTransformH h Ystar Θ φh m y ≠ 0) :
    let rhat := fundamentalTransformR r ΩX Θ φh
    let hhat := fundamentalTransformH h Ystar Θ φh
    let Xhat := fundamentalTransformX X ΩX Θ Y
    let βhat := fundRotationCoeff β Y Ystar Θ
    IsConjugateNetOn rhat U (fun i j x ↦ coordPartial (hhat i) j x / hhat i x) ∧
    (∀ i, ∀ x ∈ U, coordPartial rhat i x = hhat i x • Xhat i x) ∧
    (∀ i j, i ≠ j → ∀ x ∈ U, coordPartial (Xhat i) j x = βhat i j x • Xhat j x) ∧
    (∀ i j, i ≠ j → ∀ x ∈ U, coordPartial (hhat j) i x = βhat i j x * hhat i x) ∧
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ x ∈ U,
      coordPartial (βhat i j) k x = βhat i k x * βhat k j x) := by
  dsimp only
  have hΘ1 := hΘ_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hΩ1 := fun p ↦ (hΩ_cd p).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hφ1 := fun p ↦ (hφ_cd p).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hYs1 := fun m p ↦ (hYs m p).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hinv3 := contDiffOn_matrix_inv hΘ_cd hΘ_unit
  have hinv1 := hinv3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hrhat_part := fun i x (hx : x ∈ U) ↦ coordPartial_fundamentalTransformR hU
    (hr.of_le (by norm_num)) hΩ1 hΘ1 hΘ_unit hφ1 hrX hΩ hΘ hφ i hx
  have hXhat_part := fun i j (hij : i ≠ j) x (hx : x ∈ U) ↦
    coordPartial_fundamentalTransformX hU hX hY hΩ1 hΘ1 hΘ_unit hX_eq hY_eq hΩ hΘ hij hx
  have hhhat_part := fun i j (hij : i ≠ j) x (hx : x ∈ U) ↦ coordPartial_fundamentalTransformH hU
    (fun m ↦ (hh m).of_le (by norm_num)) hYs1 hΘ1 hΘ_unit hφ1 hh_eq hYs_eq hΘ hφ hij hx
  have hβhat_part := fun i j k (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) x (hx : x ∈ U) ↦
    fundRotationCoeff_darboux hU hβ hY hYs1 hΘ1 hΘ_unit hΘ hβ_eq hY_eq hYs_eq hij hjk hik hx
  exact ⟨(isConjugateNetOn_of_scaledTangents_and_rotationCoeffs hU
      (hr.sub (ContDiffOn.sum fun p _ ↦ (contDiffOn_mulVec_apply hinv3 hφ_cd p).smul (hΩ_cd p)))
      (fun m ↦ (hX m).sub (ContDiffOn.sum fun p _ ↦
        (contDiffOn_mulVec_apply hinv1 (hY m) p).smul (hΩ1 p)))
      (fun m ↦ (hh m).sub (contDiffOn_dotProduct (hYs m) (contDiffOn_mulVec_apply
        (hinv3.of_le (by norm_num)) fun l ↦ (hφ_cd l).of_le (by norm_num)))) hhhat_ne
      (fun m n hmn ↦ (hβ m n hmn).sub
        (contDiffOn_dotProduct (hYs1 n) (contDiffOn_mulVec_apply hinv1 (hY m))))
      hrhat_part hXhat_part hhhat_part hβhat_part).1,
    hrhat_part, hXhat_part, hhhat_part, hβhat_part⟩

end VectorialTheorem

/-! ### 3. Scalar Specialization, Combescure, Lévy, and Adjoint Lévy Transforms -/

section ScalarAndLevy

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scalar potential `θ = Θ[Y, h]` solves the Laplace equation of `r`. -/
theorem scalarPotential_isConjugateNetOn {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {h Y : Fin N → (Fin N → ℝ) → ℝ} {β : Fin N → Fin N → (Fin N → ℝ) → ℝ} {θ : (Fin N → ℝ) → ℝ}
    (hθ_cd : ContDiffOn ℝ 3 θ U) (hh : ∀ m, ContDiffOn ℝ 1 (h m) U)
    (hY : ∀ m, ContDiffOn ℝ 1 (Y m) U) (hh_ne : ∀ m, ∀ y ∈ U, h m y ≠ 0)
    (hh_eq : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (h n) m y = β m n y * h m y)
    (hY_eq : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (Y m) n y = β m n y * Y n y)
    (hθ : ∀ m, ∀ y ∈ U, coordPartial θ m y = Y m y * h m y) :
    IsConjugateNetOn θ U (fun i j x ↦ coordPartial (h i) j x / h i x) := by
  refine ⟨hU, hθ_cd, fun {i j} hij x hx ↦ ?_⟩
  rw [coordPartial_congrOn hU hx (fun y hy ↦ hθ i y hy),
    coordPartial_mul ((hY i).differentiableAt_update hU le_rfl hx j)
      ((hh i).differentiableAt_update hU le_rfl hx j),
    hY_eq i j hij x hx, hh_eq j i hij.symm x hx, hθ i x hx, hθ j x hx, hh_eq i j hij x hx]
  have := hh_ne i x hx; have := hh_ne j x hx; simp only [smul_eq_mul]; field_simp; ring

/-- **Combescure transform `X' = Θ[X, Y^*]`**: `X'` is a conjugate net on `U` with Lamé
coefficients `Y^*_i` and scaled tangents `X_i`, and `θ' = Θ[Y, Y^*]` solves its Laplace equation. -/
theorem combescureTransform_isConjugateNetOn {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {X : Fin N → (Fin N → ℝ) → E} {Y Ystar : Fin N → (Fin N → ℝ) → ℝ}
    {β : Fin N → Fin N → (Fin N → ℝ) → ℝ} {X' : (Fin N → ℝ) → E} {θ' : (Fin N → ℝ) → ℝ}
    (hX' : ContDiffOn ℝ 3 X' U) (hθ' : ContDiffOn ℝ 3 θ' U)
    (hX : ∀ m, ContDiffOn ℝ 1 (X m) U) (hY : ∀ m, ContDiffOn ℝ 1 (Y m) U)
    (hYs : ∀ m, ContDiffOn ℝ 2 (Ystar m) U) (hYs_ne : ∀ m, ∀ y ∈ U, Ystar m y ≠ 0)
    (hβ : ∀ m n, m ≠ n → ContDiffOn ℝ 1 (β m n) U)
    (hX_eq : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (X m) n y = β m n y • X n y)
    (hY_eq : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (Y m) n y = β m n y * Y n y)
    (hYs_eq : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (Ystar n) m y = β m n y * Ystar m y)
    (hβ_eq : ∀ m n s, m ≠ n → n ≠ s → m ≠ s → ∀ y ∈ U, coordPartial (β m n) s y = β m s y * β s n y)
    (hX'_part : ∀ m, ∀ y ∈ U, coordPartial X' m y = Ystar m y • X m y)
    (hθ'_part : ∀ m, ∀ y ∈ U, coordPartial θ' m y = Y m y * Ystar m y) :
    IsConjugateNetOn X' U (fun i j x ↦ coordPartial (Ystar i) j x / Ystar i x) ∧
    (∀ i, ∀ x ∈ U, scaledTangent Ystar X' i x = X i x) ∧
    IsConjugateNetOn θ' U (fun i j x ↦ coordPartial (Ystar i) j x / Ystar i x) := by
  have hnet := isConjugateNetOn_of_scaledTangents_and_rotationCoeffs hU hX' hX hYs hYs_ne hβ
    hX'_part hX_eq hYs_eq hβ_eq
  exact ⟨hnet.1, fun i x hx ↦ (hnet.2.1 i x hx).symm, scalarPotential_isConjugateNetOn hU hθ'
    (fun m ↦ (hYs m).of_le (by norm_num)) hY hYs_ne hYs_eq hY_eq hθ'_part⟩

/-- Scalar fundamental transform `r̂ = r - (θ / θ') • X'` of a conjugate net `r`. -/
noncomputable def scalarFundamentalTransformR (r X' : (Fin N → ℝ) → E)
    (θ θ' : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : E := r x - (θ x / θ' x) • X' x
/-- Definitional unfolding of `scalarFundamentalTransformR`. -/
theorem scalarFundamentalTransformR_def (r X' : (Fin N → ℝ) → E) (θ θ' : (Fin N → ℝ) → ℝ)
    (x : Fin N → ℝ) : scalarFundamentalTransformR r X' θ θ' x = r x - (θ x / θ' x) • X' x := by rfl
/-- Pointwise evaluation of `scalarFundamentalTransformR`. -/
@[simp, grind =] theorem scalarFundamentalTransformR_apply (r X' : (Fin N → ℝ) → E)
    (θ θ' : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    scalarFundamentalTransformR r X' θ θ' x = r x - (θ x / θ' x) • X' x := by rfl

private lemma fin1_matrix_inv_mulVec (a b : ℝ) :
    ((Matrix.of fun (_ _ : Fin 1) ↦ a)⁻¹ *ᵥ fun _ ↦ b) = fun _ ↦ b / a := by
  ext p; rw [Subsingleton.elim p 0]
  simp [Matrix.mulVec, dotProduct, Ring.inverse_eq_inv', div_eq_inv_mul]

/-- The scalar fundamental transform agrees with the `K = Fin 1` specialization of
`fundamentalTransformR`. -/
theorem scalarFundamentalTransformR_eq_vectorial (r X' : (Fin N → ℝ) → E)
    (θ θ' : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    scalarFundamentalTransformR r X' θ θ' x =
      fundamentalTransformR r (fun y (_ : Fin 1) ↦ X' y)
        (fun y ↦ Matrix.of fun (_ _ : Fin 1) ↦ θ' y) (fun y (_ : Fin 1) ↦ θ y) x := by
  rw [scalarFundamentalTransformR_apply, fundamentalTransformR_apply, fin1_matrix_inv_mulVec,
    Finset.univ_unique, Finset.sum_singleton]

/-- Multidimensional `i`-th Lévy transform `r^{(i)} = r - (θ / ∂_i θ) • ∂_i r`. -/
noncomputable def levyTransformND (r : (Fin N → ℝ) → E) (θ : (Fin N → ℝ) → ℝ)
    (i : Fin N) (x : Fin N → ℝ) : E := r x - (θ x / coordPartial θ i x) • coordPartial r i x
/-- Definitional unfolding of `levyTransformND`. -/
theorem levyTransformND_def (r : (Fin N → ℝ) → E) (θ : (Fin N → ℝ) → ℝ) (i : Fin N)
    (x : Fin N → ℝ) :
    levyTransformND r θ i x = r x - (θ x / coordPartial θ i x) • coordPartial r i x := by rfl
/-- Pointwise evaluation of `levyTransformND`. -/
@[simp, grind =] theorem levyTransformND_apply (r : (Fin N → ℝ) → E) (θ : (Fin N → ℝ) → ℝ)
    (i : Fin N) (x : Fin N → ℝ) :
    levyTransformND r θ i x = r x - (θ x / coordPartial θ i x) • coordPartial r i x := by rfl

/-- Scaled-tangent form of the `i`-th Lévy transform: `r^{(i)} = r - (θ / Y_i) • X_i`. -/
theorem levyTransformND_eq_scaledTangent {r : (Fin N → ℝ) → E} {X : Fin N → (Fin N → ℝ) → E}
    {h Y : Fin N → (Fin N → ℝ) → ℝ} {θ : (Fin N → ℝ) → ℝ} {i : Fin N} {x : Fin N → ℝ}
    (hrX : coordPartial r i x = h i x • X i x) (hθ : coordPartial θ i x = Y i x * h i x)
    (hh_ne : h i x ≠ 0) : levyTransformND r θ i x = r x - (θ x / Y i x) • X i x := by
  rw [levyTransformND_apply, hrX, hθ, smul_smul, div_mul_eq_div_div, div_mul_cancel₀ _ hh_ne]

/-- **Intersection of `i`-tangents of `r` and `r̂` at `r^{(i)}`**: `r^{(i)}` equals
`r̂ - (θ / Y_i) • X̂_i` as well as `r - (θ / Y_i) • X_i`. -/
theorem levyTransformND_eq_fundamental_tangent {r X' : (Fin N → ℝ) → E}
    {X : Fin N → (Fin N → ℝ) → E} {h Y : Fin N → (Fin N → ℝ) → ℝ} {θ θ' : (Fin N → ℝ) → ℝ}
    {i : Fin N} {x : Fin N → ℝ} (hrX : coordPartial r i x = h i x • X i x)
    (hθ : coordPartial θ i x = Y i x * h i x) (hh_ne : h i x ≠ 0) (hY_ne : Y i x ≠ 0)
    (hθ'_ne : θ' x ≠ 0) :
    let rhat := scalarFundamentalTransformR r X' θ θ' x
    let Xhat := fundamentalTransformX X (fun y (_ : Fin 1) ↦ X' y)
      (fun y ↦ Matrix.of fun (_ _ : Fin 1) ↦ θ' y) (fun m y (_ : Fin 1) ↦ Y m y) i x
    levyTransformND r θ i x = rhat - (θ x / Y i x) • Xhat := by
  dsimp only
  rw [levyTransformND_eq_scaledTangent hrX hθ hh_ne, scalarFundamentalTransformR_apply,
    fundamentalTransformX_apply, fin1_matrix_inv_mulVec, Finset.univ_unique, Finset.sum_singleton,
    smul_sub, smul_smul, show θ x / Y i x * (Y i x / θ' x) = θ x / θ' x by field_simp]; abel

private lemma eqOn_coordPartial_of_eqOn {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {r g : (Fin N → ℝ) → E} {a : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    (hEq : EqOn g r U) (hg : IsConjugateNetOn g U a) : IsConjugateNetOn r U a := by
  refine ⟨hU, hg.contDiffOn.congr hEq.symm, fun {p q} hpq x hx ↦ ?_⟩
  rw [coordPartial_congrOn hU hx (fun y hy ↦ coordPartial_congrOn hU hy hEq.symm),
    coordPartial_congrOn hU hx hEq.symm, coordPartial_congrOn hU hx hEq.symm]
  exact hg.laplace_eq hpq x hx

private lemma isConjugateNetOn_of_factorization {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {r : (Fin N → ℝ) → E} (hr : ContDiffOn ℝ 3 r U) {X : Fin N → (Fin N → ℝ) → E}
    (hX : ∀ m, ContDiffOn ℝ 1 (X m) U) {h : Fin N → (Fin N → ℝ) → ℝ}
    (hh : ∀ m, ContDiffOn ℝ 1 (h m) U) (hh_ne : ∀ m, ∀ y ∈ U, h m y ≠ 0)
    {β : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    (hrX : ∀ m, ∀ y ∈ U, coordPartial r m y = h m y • X m y)
    (hXj : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (X m) n y = β m n y • X n y)
    (hhβ : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (h n) m y = β m n y * h m y) :
    IsConjugateNetOn r U (fun p q x ↦ coordPartial (h p) q x / h p x) := by
  refine ⟨hU, hr, fun {p q} hpq x hx ↦ ?_⟩
  rw [coordPartial_congrOn hU hx (fun y hy ↦ hrX p y hy),
    coordPartial_smul ((hh p).differentiableAt_update hU le_rfl hx q)
      ((hX p).differentiableAt_update hU le_rfl hx q),
    hXj p q hpq x hx, hrX p x hx, hrX q x hx, hhβ p q hpq x hx]
  have hxp := hh_ne p x hx; have hxq := hh_ne q x hx
  rw [smul_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hxp,
    show β p q x * h p x / h q x * h q x = h p x * β p q x by field_simp]

private lemma coordPartial_sub_div_smul {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {A B : (Fin N → ℝ) → E} {u v : (Fin N → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A U)
    (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U) (hB : ContDiffOn ℝ 1 B U)
    {x : Fin N → ℝ} (hx : x ∈ U) (hv_ne : v x ≠ 0) (m : Fin N) :
    coordPartial (fun y ↦ A y - (u y / v y) • B y) m x =
      coordPartial A m x - ((coordPartial u m x * v x - u x * coordPartial v m x) / v x ^ 2) • B x -
        (u x / v x) • coordPartial B m x := by
  have hu_d := hu.differentiableAt_update hU le_rfl hx m
  have hv_d := hv.differentiableAt_update hU le_rfl hx m
  have hq_d := hu_d.div hv_d (by simpa using hv_ne)
  have hB_d := hB.differentiableAt_update hU le_rfl hx m
  rw [coordPartial_sub (hA.differentiableAt_update hU le_rfl hx m) (hq_d.smul hB_d),
    coordPartial_smul hq_d hB_d, coordPartial_div hu_d hv_d hv_ne, sub_add_eq_sub_sub]

private lemma coordPartial_sub_mul_div {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {a u v w : (Fin N → ℝ) → ℝ} (ha : ContDiffOn ℝ 1 a U) (hu : ContDiffOn ℝ 1 u U)
    (hv : ContDiffOn ℝ 1 v U) (hw : ContDiffOn ℝ 1 w U) {x : Fin N → ℝ} (hx : x ∈ U)
    (hw_ne : w x ≠ 0) (m : Fin N) :
    coordPartial (fun y ↦ a y - u y * v y / w y) m x = coordPartial a m x -
      ((coordPartial u m x * v x + u x * coordPartial v m x) * w x -
        u x * v x * coordPartial w m x) / w x ^ 2 := by
  have hu_d := hu.differentiableAt_update hU le_rfl hx m
  have hv_d := hv.differentiableAt_update hU le_rfl hx m
  have hw_d := hw.differentiableAt_update hU le_rfl hx m
  have hnum_d : DifferentiableAt ℝ (fun t ↦ (fun y ↦ u y * v y) (update x m t)) (x m) :=
    hu_d.mul hv_d
  rw [coordPartial_sub (ha.differentiableAt_update hU le_rfl hx m)
      (hnum_d.div hw_d (by simpa using hw_ne)),
    coordPartial_div (F := fun y ↦ u y * v y) hnum_d hw_d hw_ne, coordPartial_mul hu_d hv_d]

/-- **Conjugate-net closure of the `i`-th Lévy transform**: when `Y_i`, `-θ / Y_i`, and
`h_k - θ β_{ik} / Y_i` (`k ≠ i`) are nonvanishing on `U`, `r^{(i)}` forms a conjugate net. -/
theorem levyTransformND_isConjugateNetOn {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {r : (Fin N → ℝ) → E} {X : Fin N → (Fin N → ℝ) → E} {h Y : Fin N → (Fin N → ℝ) → ℝ}
    {β : Fin N → Fin N → (Fin N → ℝ) → ℝ} {θ : (Fin N → ℝ) → ℝ} (i : Fin N)
    (hr : ContDiffOn ℝ 3 r U) (hX : ∀ m, ContDiffOn ℝ 3 (X m) U) (hh : ∀ m, ContDiffOn ℝ 1 (h m) U)
    (hY : ∀ m, ContDiffOn ℝ 3 (Y m) U) (hβ : ∀ m n, m ≠ n → ContDiffOn ℝ 1 (β m n) U)
    (hθ_cd : ContDiffOn ℝ 3 θ U) (hrX : ∀ m, ∀ y ∈ U, coordPartial r m y = h m y • X m y)
    (hX_eq : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (X m) n y = β m n y • X n y)
    (hh_eq : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (h n) m y = β m n y * h m y)
    (hY_eq : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (Y m) n y = β m n y * Y n y)
    (hβ_eq : ∀ m n s, m ≠ n → n ≠ s → m ≠ s → ∀ y ∈ U, coordPartial (β m n) s y = β m s y * β s n y)
    (hθ : ∀ m, ∀ y ∈ U, coordPartial θ m y = Y m y * h m y)
    (hh_ne : ∀ y ∈ U, h i y ≠ 0) (hYi_ne : ∀ y ∈ U, Y i y ≠ 0) (hhL_i : ∀ y ∈ U, -θ y / Y i y ≠ 0)
    (hhL_k : ∀ k, k ≠ i → ∀ y ∈ U, h k y - θ y * β i k y / Y i y ≠ 0) :
    let hL : Fin N → (Fin N → ℝ) → ℝ := fun m x ↦
      if m = i then -θ x / Y i x else h m x - θ x * β i m x / Y i x
    IsConjugateNetOn (levyTransformND r θ i) U (fun p q x ↦ coordPartial (hL p) q x / hL p x) := by
  dsimp only
  let hL : Fin N → (Fin N → ℝ) → ℝ := fun m x ↦
    if m = i then -θ x / Y i x else h m x - θ x * β i m x / Y i x
  let XL : Fin N → (Fin N → ℝ) → E := fun m x ↦
    if m = i then coordPartial (X i) i x - (coordPartial (Y i) i x / Y i x) • X i x
    else X m x - (Y m x / Y i x) • X i x
  let βL : Fin N → Fin N → (Fin N → ℝ) → ℝ := fun m n x ↦
    if m = i then if n = i then 0 else coordPartial (β i n) i x -
      β i n x * (coordPartial (Y i) i x / Y i x)
    else if n = i then -(Y m x / Y i x) else β m n x - (Y m x / Y i x) * β i n x
  have hY1 := fun m ↦ (hY m).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hX1 := fun m ↦ (hX m).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hθ1 := hθ_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hhL_cd : ∀ m, ContDiffOn ℝ 1 (hL m) U := fun m ↦ by
    by_cases hmi : m = i
    · subst hmi; have hcd : ContDiffOn ℝ 1 (fun x ↦ -θ x / Y m x) U := hθ1.neg.div (hY1 m) hYi_ne
      simpa [hL] using hcd
    · simpa [hL, hmi] using (hh m).sub ((hθ1.mul (hβ i m (Ne.symm hmi))).div (hY1 i) hYi_ne)
  have hXL_cd : ∀ m, ContDiffOn ℝ 1 (XL m) U := fun m ↦ by
    by_cases hmi : m = i
    · subst hmi
      simpa [XL] using (((hX m).of_le (by norm_num)).coordPartial (n := 1) hU m).sub
        (((((hY m).of_le (by norm_num)).coordPartial (n := 1) hU m).div (hY1 m) hYi_ne).smul
          (hX1 m))
    · simpa [XL, hmi] using (hX1 m).sub (((hY1 m).div (hY1 i) hYi_ne).smul (hX1 i))
  have hhL_ne : ∀ m, ∀ y ∈ U, hL m y ≠ 0 := fun m y hy ↦ by
    by_cases hmi : m = i <;>
      [simpa [hL, hmi] using hhL_i y hy; simpa [hL, hmi] using hhL_k m hmi y hy]
  have hg_part : ∀ m, ∀ x ∈ U,
      coordPartial (fun y ↦ r y - (θ y / Y i y) • X i y) m x = hL m x • XL m x := fun m x hx ↦ by
    have hYi := hYi_ne x hx
    rw [coordPartial_sub_div_smul hU (hr.of_le (by norm_num)) hθ1 (hY1 i) (hX1 i) hx hYi m,
      hrX m x hx, hθ m x hx]
    by_cases hmi : m = i
    · subst hmi; simp only [hL, XL, ↓reduceIte]
      rw [show (Y m x * h m x * Y m x - θ x * coordPartial (Y m) m x) / Y m x ^ 2 =
          h m x + (-θ x / Y m x) * (coordPartial (Y m) m x / Y m x)
        from by rw [div_eq_iff (pow_ne_zero 2 hYi)]; field_simp; ring]; module
    · simp only [hL, XL, hmi, ↓reduceIte]
      rw [hY_eq i m (Ne.symm hmi) x hx, hX_eq i m (Ne.symm hmi) x hx,
        show (Y m x * h m x * Y i x - θ x * (β i m x * Y m x)) / Y i x ^ 2 =
          (h m x - θ x * β i m x / Y i x) * (Y m x / Y i x) by field_simp]; module
  have hXL_part : ∀ m n, m ≠ n → ∀ x ∈ U, coordPartial (XL m) n x = βL m n x • XL n x := by
    intro m n hmn x hx; have hYi := hYi_ne x hx
    by_cases hmi : m = i
    · subst hmi; have hnm := hmn.symm
      have hβ_d := (hβ m n hmn).differentiableAt_update hU le_rfl hx m
      nth_rw 1 [show XL m =
          fun y ↦ coordPartial (X m) m y - (coordPartial (Y m) m y / Y m y) • X m y
        by ext y; simp [XL]]
      rw [coordPartial_sub_div_smul hU (((hX m).of_le (by norm_num)).coordPartial (n := 1) hU m)
          (((hY m).of_le (by norm_num)).coordPartial (n := 1) hU m) (hY1 m) (hX1 m) hx hYi n,
        coordPartial_comm hU ((hX m).of_le (by norm_num)) hx m n,
        coordPartial_comm hU ((hY m).of_le (by norm_num)) hx m n,
        coordPartial_congrOn hU hx (fun y hy ↦ hX_eq m n hmn y hy),
        coordPartial_congrOn hU hx (fun y hy ↦ hY_eq m n hmn y hy),
        coordPartial_smul hβ_d ((hX1 n).differentiableAt_update hU le_rfl hx m),
        coordPartial_mul hβ_d ((hY1 n).differentiableAt_update hU le_rfl hx m),
        hX_eq m n hmn x hx, hX_eq n m hnm x hx, hY_eq m n hmn x hx, hY_eq n m hnm x hx]
      simp only [βL, XL, ↓reduceIte, hnm]
      rw [show ((coordPartial (β m n) m x * Y n x + β m n x * (β n m x * Y m x)) * Y m x -
            coordPartial (Y m) m x * (β m n x * Y n x)) / Y m x ^ 2 =
          (coordPartial (β m n) m x - β m n x * (coordPartial (Y m) m x / Y m x)) *
            (Y n x / Y m x) + β m n x * β n m x
        from by rw [div_eq_iff (pow_ne_zero 2 hYi)]; field_simp; ring]; module
    · nth_rw 1 [show XL m = fun y ↦ X m y - (Y m y / Y i y) • X i y by ext y; simp [XL, hmi]]
      rw [coordPartial_sub_div_smul hU (hX1 m) (hY1 m) (hY1 i) (hX1 i) hx hYi n,
        hX_eq m n hmn x hx, hY_eq m n hmn x hx]
      by_cases hni : n = i
      · subst hni; simp only [βL, XL, hmi, ↓reduceIte]
        rw [show (β m n x * Y n x * Y n x - Y m x * coordPartial (Y n) n x) / Y n x ^ 2 =
            β m n x - (Y m x / Y n x) * (coordPartial (Y n) n x / Y n x) by field_simp]; module
      · simp only [βL, XL, hmi, hni, ↓reduceIte]
        rw [hY_eq i n (Ne.symm hni) x hx, hX_eq i n (Ne.symm hni) x hx,
          show (β m n x * Y n x * Y i x - Y m x * (β i n x * Y n x)) / Y i x ^ 2 =
            (β m n x - Y m x / Y i x * β i n x) * (Y n x / Y i x) by field_simp]; module
  have hhL_part : ∀ m n, m ≠ n → ∀ x ∈ U, coordPartial (hL n) m x = βL m n x * hL m x := by
    intro m n hmn x hx; have hYi := hYi_ne x hx
    by_cases hni : n = i
    · subst hni; nth_rw 1 [show hL n = fun y ↦ -θ y / Y n y by ext y; simp [hL]]
      rw [coordPartial_div ((hθ1.differentiableAt_update hU le_rfl hx m).neg)
          ((hY1 n).differentiableAt_update hU le_rfl hx m) hYi,
        coordPartial_neg, hθ m x hx, hY_eq n m hmn.symm x hx]
      simp only [βL, hL, hmn, ↓reduceIte]; field_simp; ring
    · nth_rw 1 [show hL n = fun y ↦ h n y - θ y * β i n y / Y i y by ext y; simp [hL, hni]]
      rw [coordPartial_sub_mul_div hU (hh n) hθ1 (hβ i n (Ne.symm hni)) (hY1 i) hx hYi m,
        hh_eq m n hmn x hx, hθ m x hx]
      by_cases hmi : m = i
      · subst hmi; simp only [βL, hL, ↓reduceIte, hni]; field_simp; ring
      · simp only [βL, hL, hmi, hni, ↓reduceIte]
        rw [hβ_eq i n m (Ne.symm hni) hmn.symm (Ne.symm hmi) x hx, hY_eq i m (Ne.symm hmi) x hx]
        field_simp; ring
  exact eqOn_coordPartial_of_eqOn hU
    (fun y hy ↦ (levyTransformND_eq_scaledTangent (hrX i y hy) (hθ i y hy) (hh_ne y hy)).symm)
    (isConjugateNetOn_of_factorization hU (hr.sub ((hθ_cd.div (hY i) hYi_ne).smul (hX i)))
      hXL_cd hhL_cd hhL_ne hg_part hXL_part hhL_part)

/-- Multidimensional `i`-th adjoint Lévy transform `r_{(i)} = r - (h_i / Y^*_i) • X'`. -/
noncomputable def adjointLevyTransformND (r : (Fin N → ℝ) → E)
    (h Ystar : Fin N → (Fin N → ℝ) → ℝ) (X' : (Fin N → ℝ) → E) (i : Fin N) (x : Fin N → ℝ) : E :=
  r x - (h i x / Ystar i x) • X' x
/-- Definitional unfolding of `adjointLevyTransformND`. -/
theorem adjointLevyTransformND_def (r : (Fin N → ℝ) → E) (h Ystar : Fin N → (Fin N → ℝ) → ℝ)
    (X' : (Fin N → ℝ) → E) (i : Fin N) (x : Fin N → ℝ) :
    adjointLevyTransformND r h Ystar X' i x = r x - (h i x / Ystar i x) • X' x := by rfl
/-- Pointwise evaluation of `adjointLevyTransformND`. -/
@[simp, grind =] theorem adjointLevyTransformND_apply (r : (Fin N → ℝ) → E)
    (h Ystar : Fin N → (Fin N → ℝ) → ℝ) (X' : (Fin N → ℝ) → E) (i : Fin N) (x : Fin N → ℝ) :
    adjointLevyTransformND r h Ystar X' i x = r x - (h i x / Ystar i x) • X' x := by rfl

/-- **Congruence tangency of the `i`-th adjoint Lévy transform**: `∂_i r_{(i)}` equals
`-∂_i (h_i / Y^*_i) • X'`, parallel to the transformation congruence `r̂ - r`. -/
theorem coordPartial_adjointLevyTransformND_focal {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {r X' : (Fin N → ℝ) → E} {X : Fin N → (Fin N → ℝ) → E} {h Ystar : Fin N → (Fin N → ℝ) → ℝ}
    (i : Fin N) (hr : ContDiffOn ℝ 1 r U) (hX' : ContDiffOn ℝ 1 X' U)
    (hh : ContDiffOn ℝ 1 (h i) U) (hYs : ContDiffOn ℝ 1 (Ystar i) U)
    (hYs_ne : ∀ y ∈ U, Ystar i y ≠ 0) (hrX : ∀ y ∈ U, coordPartial r i y = h i y • X i y)
    (hX'_part : ∀ y ∈ U, coordPartial X' i y = Ystar i y • X i y) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (adjointLevyTransformND r h Ystar X' i) i x =
      -coordPartial (fun y ↦ h i y / Ystar i y) i x • X' x := by
  have hq_d := (hh.differentiableAt_update hU le_rfl hx i).div
    (hYs.differentiableAt_update hU le_rfl hx i) (by simpa using hYs_ne x hx)
  have hX'_d := hX'.differentiableAt_update hU le_rfl hx i
  nth_rw 1 [show adjointLevyTransformND r h Ystar X' i = fun y ↦ r y - (h i y / Ystar i y) • X' y
    from rfl]
  rw [coordPartial_sub (hr.differentiableAt_update hU le_rfl hx i) (hq_d.smul hX'_d),
    coordPartial_smul hq_d hX'_d, hrX x hx, hX'_part x hx, smul_smul,
    div_mul_cancel₀ _ (hYs_ne x hx)]; module

/-- **Conjugate-net closure of the `i`-th adjoint Lévy transform**: when `Y^*_i`,
`-Y^*_i ∂_i (h_i / Y^*_i)`, and `h_k - h_i Y^*_k / Y^*_i` (`k ≠ i`) are nonvanishing on `U`,
`r_{(i)}` forms a conjugate net. -/
theorem adjointLevyTransformND_isConjugateNetOn {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {r X' : (Fin N → ℝ) → E} {X : Fin N → (Fin N → ℝ) → E} {h Ystar : Fin N → (Fin N → ℝ) → ℝ}
    {β : Fin N → Fin N → (Fin N → ℝ) → ℝ} (i : Fin N) (hr : ContDiffOn ℝ 3 r U)
    (hX' : ContDiffOn ℝ 3 X' U) (hX : ∀ m, ContDiffOn ℝ 1 (X m) U)
    (hh : ∀ m, ContDiffOn ℝ 3 (h m) U) (hYs : ∀ m, ContDiffOn ℝ 3 (Ystar m) U)
    (hβ : ∀ m n, m ≠ n → ContDiffOn ℝ 2 (β m n) U)
    (hrX : ∀ m, ∀ y ∈ U, coordPartial r m y = h m y • X m y)
    (hX'_part : ∀ m, ∀ y ∈ U, coordPartial X' m y = Ystar m y • X m y)
    (hX_eq : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (X m) n y = β m n y • X n y)
    (hh_eq : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (h n) m y = β m n y * h m y)
    (hYs_eq : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (Ystar n) m y = β m n y * Ystar m y)
    (hβ_eq : ∀ m n s, m ≠ n → n ≠ s → m ≠ s → ∀ y ∈ U, coordPartial (β m n) s y = β m s y * β s n y)
    (hYs_ne : ∀ y ∈ U, Ystar i y ≠ 0)
    (hhA_i : ∀ y ∈ U, -Ystar i y * coordPartial (fun z ↦ h i z / Ystar i z) i y ≠ 0)
    (hhA_k : ∀ k, k ≠ i → ∀ y ∈ U, h k y - h i y * Ystar k y / Ystar i y ≠ 0) :
    let hA : Fin N → (Fin N → ℝ) → ℝ := fun m x ↦
      if m = i then -Ystar i x * coordPartial (fun z ↦ h i z / Ystar i z) i x
      else h m x - h i x * Ystar m x / Ystar i x
    IsConjugateNetOn (adjointLevyTransformND r h Ystar X' i) U
      (fun p q x ↦ coordPartial (hA p) q x / hA p x) := by
  dsimp only
  let qf : (Fin N → ℝ) → ℝ := fun z ↦ h i z / Ystar i z
  let hA : Fin N → (Fin N → ℝ) → ℝ := fun m x ↦
    if m = i then -Ystar i x * coordPartial qf i x else h m x - h i x * Ystar m x / Ystar i x
  let XA : Fin N → (Fin N → ℝ) → E := fun m x ↦
    if m = i then (Ystar i x)⁻¹ • X' x else X m x - (β m i x / Ystar i x) • X' x
  let βA : Fin N → Fin N → (Fin N → ℝ) → ℝ := fun m n x ↦
    if m = i then Ystar n x / Ystar i x else if n = i then -(coordPartial (β m i) i x -
      β m i x * (coordPartial (Ystar i) i x / Ystar i x))
    else β m n x - β m i x * (Ystar n x / Ystar i x)
  have hqf3 : ContDiffOn ℝ 3 qf U := (hh i).div (hYs i) hYs_ne
  have hh1 := fun m ↦ (hh m).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hYs1 := fun m ↦ (hYs m).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hβ1 := fun m n (hmn : m ≠ n) ↦ (hβ m n hmn).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hX'1 := hX'.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hhA_cd : ∀ m, ContDiffOn ℝ 1 (hA m) U := fun m ↦ by
    by_cases hmi : m = i
    · subst hmi
      simpa [hA] using (hYs1 m).neg.mul ((hqf3.coordPartial (n := 2) hU m).of_le (by norm_num))
    · simpa [hA, hmi] using (hh1 m).sub (((hh1 i).mul (hYs1 m)).div (hYs1 i) hYs_ne)
  have hXA_cd : ∀ m, ContDiffOn ℝ 1 (XA m) U := fun m ↦ by
    by_cases hmi : m = i
    · subst hmi; have hcd : ContDiffOn ℝ 1 (fun x ↦ (Ystar m x)⁻¹ • X' x) U :=
        ((hYs1 m).inv hYs_ne).smul hX'1
      simpa [XA] using hcd
    · simpa [XA, hmi] using (hX m).sub (((hβ1 m i hmi).div (hYs1 i) hYs_ne).smul hX'1)
  have hhA_ne : ∀ m, ∀ y ∈ U, hA m y ≠ 0 := fun m y hy ↦ by
    by_cases hmi : m = i <;>
      [simpa [hA, qf, hmi] using hhA_i y hy; simpa [hA, hmi] using hhA_k m hmi y hy]
  have hqf_ne : ∀ m, m ≠ i → ∀ x ∈ U,
      coordPartial qf m x = (β m i x / Ystar i x) * (h m x - h i x * Ystar m x / Ystar i x) := by
    intro m hmi x hx
    rw [coordPartial_div ((hh1 i).differentiableAt_update hU le_rfl hx m)
        ((hYs1 i).differentiableAt_update hU le_rfl hx m) (hYs_ne x hx),
      hh_eq m i hmi x hx, hYs_eq m i hmi x hx]
    have := hYs_ne x hx; field_simp
  have hrA_part : ∀ m, ∀ x ∈ U,
      coordPartial (adjointLevyTransformND r h Ystar X' i) m x = hA m x • XA m x := fun m x hx ↦ by
    have hYsi := hYs_ne x hx
    by_cases hmi : m = i
    · subst hmi; simp only [hA, XA, ↓reduceIte, smul_smul]
      rw [show -Ystar m x * coordPartial qf m x * (Ystar m x)⁻¹ = -coordPartial qf m x
        by field_simp, neg_smul]
      simpa [qf] using coordPartial_adjointLevyTransformND_focal hU m
        (hr.of_le (by norm_num)) hX'1 (hh1 m) (hYs1 m) hYs_ne (hrX m) (hX'_part m) hx
    · nth_rw 1 [show adjointLevyTransformND r h Ystar X' i =
        fun y ↦ r y - (h i y / Ystar i y) • X' y from rfl]
      rw [coordPartial_sub_div_smul hU (hr.of_le (by norm_num)) (hh1 i) (hYs1 i) hX'1 hx hYsi m,
        hh_eq m i hmi x hx, hYs_eq m i hmi x hx, hrX m x hx, hX'_part m x hx]
      simp only [hA, XA, hmi, ↓reduceIte]
      rw [show (β m i x * h m x * Ystar i x - h i x * (β m i x * Ystar m x)) / Ystar i x ^ 2 =
        (h m x - h i x * Ystar m x / Ystar i x) * (β m i x / Ystar i x) by field_simp,
        smul_smul, ← mul_div_right_comm]; module
  have hXA_part : ∀ m n, m ≠ n → ∀ x ∈ U, coordPartial (XA m) n x = βA m n x • XA n x := by
    intro m n hmn x hx; have hYsi := hYs_ne x hx
    by_cases hmi : m = i
    · subst hmi; have hnm := hmn.symm; have hYs_d := (hYs1 m).differentiableAt_update hU le_rfl hx n
      nth_rw 1 [show XA m = fun y ↦ (Ystar m y)⁻¹ • X' y by ext y; simp [XA]]
      rw [coordPartial_smul (hYs_d.inv (by simpa using hYsi))
          (hX'1.differentiableAt_update hU le_rfl hx n),
        coordPartial_inv hYs_d hYsi, hYs_eq n m hnm x hx, hX'_part n x hx]
      simp only [βA, XA, ↓reduceIte, hnm]
      rw [show -(β n m x * Ystar n x) / Ystar m x ^ 2 =
        -(Ystar n x / Ystar m x * (β n m x / Ystar m x)) by field_simp,
        smul_smul, inv_mul_eq_div]; module
    · nth_rw 1 [show XA m = fun y ↦ X m y - (β m i y / Ystar i y) • X' y by ext y; simp [XA, hmi]]
      rw [coordPartial_sub_div_smul hU (hX m) (hβ1 m i hmi) (hYs1 i) hX'1 hx hYsi n,
        hX_eq m n hmn x hx, hX'_part n x hx]
      by_cases hni : n = i
      · subst hni; simp only [βA, XA, hmi, ↓reduceIte]
        rw [show (coordPartial (β m n) n x * Ystar n x - β m n x * coordPartial (Ystar n) n x) /
            Ystar n x ^ 2 = (coordPartial (β m n) n x -
            β m n x * (coordPartial (Ystar n) n x / Ystar n x)) * (Ystar n x)⁻¹ by field_simp,
          smul_smul, div_mul_cancel₀ _ hYsi]; module
      · simp only [βA, XA, hmi, hni, ↓reduceIte]
        rw [hβ_eq m i n hmi (Ne.symm hni) hmn x hx, hYs_eq n i hni x hx,
          show (β m n x * β n i x * Ystar i x - β m i x * (β n i x * Ystar n x)) / Ystar i x ^ 2 =
            (β m n x - β m i x * (Ystar n x / Ystar i x)) * (β n i x / Ystar i x) by field_simp,
          smul_smul, div_mul_eq_mul_div, mul_div_assoc]; module
  have hhA_part : ∀ m n, m ≠ n → ∀ x ∈ U, coordPartial (hA n) m x = βA m n x * hA m x := by
    intro m n hmn x hx; have hYsi := hYs_ne x hx
    by_cases hni : n = i
    · subst hni; nth_rw 1 [show hA n = fun y ↦ -Ystar n y * coordPartial qf n y by ext y; simp [hA]]
      rw [coordPartial_mul (((hYs1 n).differentiableAt_update hU le_rfl hx m).neg)
          (((hqf3.coordPartial (n := 2) hU n).of_le (by norm_num)).differentiableAt_update
            hU le_rfl hx m),
        coordPartial_neg, hYs_eq m n hmn x hx,
        coordPartial_comm hU (hqf3.of_le (by norm_num)) hx n m,
        coordPartial_congrOn hU hx (fun y hy ↦ hqf_ne m hmn y hy)]
      have hβ_d := (hβ1 m n hmn).differentiableAt_update hU le_rfl hx n
      have hYsn_d := (hYs1 n).differentiableAt_update hU le_rfl hx n
      have hhn_d := (hh1 n).differentiableAt_update hU le_rfl hx n
      rw [coordPartial_mul (hβ_d.div hYsn_d (by simpa using hYsi))
          (((hh1 m).differentiableAt_update hU le_rfl hx n).sub
            ((hhn_d.mul ((hYs1 m).differentiableAt_update hU le_rfl hx n)).div hYsn_d
              (by simpa using hYsi))),
        coordPartial_div hβ_d hYsn_d hYsi,
        coordPartial_sub_mul_div hU (hh1 m) (hh1 n) (hYs1 m) (hYs1 n) hx hYsi n,
        hh_eq n m hmn.symm x hx, hYs_eq n m hmn.symm x hx, coordPartial_div hhn_d hYsn_d hYsi]
      simp only [βA, hA, hmn, ↓reduceIte]; field_simp; ring
    · nth_rw 1 [show hA n = fun y ↦ h n y - h i y * Ystar n y / Ystar i y by ext y; simp [hA, hni]]
      rw [coordPartial_sub_mul_div hU (hh1 n) (hh1 i) (hYs1 n) (hYs1 i) hx hYsi m,
        hh_eq m n hmn x hx, hYs_eq m n hmn x hx]
      by_cases hmi : m = i
      · subst hmi
        rw [show βA m n x = Ystar n x / Ystar m x by simp [βA],
          show hA m x = -Ystar m x * coordPartial qf m x by simp [hA],
          coordPartial_div ((hh1 m).differentiableAt_update hU le_rfl hx m)
            ((hYs1 m).differentiableAt_update hU le_rfl hx m) hYsi]; field_simp; ring
      · simp only [βA, hA, hmi, hni, ↓reduceIte]
        rw [hh_eq m i hmi x hx, hYs_eq m i hmi x hx]; field_simp; ring
  exact isConjugateNetOn_of_factorization hU (hr.sub (hqf3.smul hX')) hXA_cd hhA_cd hhA_ne
    hrA_part hXA_part hhA_part
end ScalarAndLevy
/-! ### 4. Concrete 3D `K = Fin 2` Vectorial Fundamental Transformation Witness -/
section Witness3DVectorial
/-- Open unit-cube parameter domain `(0, 1)³` for the 3D rank-2 vectorial witness. -/
def fundWitnessDomain : Set (Fin 3 → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1
/-- Definitional unfolding of `fundWitnessDomain`. -/
theorem fundWitnessDomain_def : fundWitnessDomain = Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1 := by rfl
private noncomputable def witnessLinAntideriv (a b t : ℝ) : ℝ := a * t ^ 2 / 2 + b * t

private lemma witnessLinAntideriv_bounds {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 < t) (ht1 : t < 1) :
    0 ≤ witnessLinAntideriv a b t ∧ witnessLinAntideriv a b t ≤ a / 2 + b := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  unfold witnessLinAntideriv
  exact ⟨by nlinarith [sq_nonneg t, mul_nonneg ha (sq_nonneg t), mul_nonneg hb ht0.le],
    by nlinarith [mul_le_mul_of_nonneg_left ht2 ha, mul_le_mul_of_nonneg_left ht1.le hb]⟩

private lemma hasDerivAt_witnessLinAntideriv (a b t : ℝ) :
    HasDerivAt (witnessLinAntideriv a b) (a * t + b) t :=
  ((by convert ((hasDerivAt_pow 2 t).const_mul a).div_const 2 using 1; ring :
      HasDerivAt (fun s : ℝ ↦ a * s ^ 2 / 2) (a * t) t)).fun_add
    (by simpa using (hasDerivAt_id t).const_mul b)
private lemma coordPartial_sum_lin (c₀ : ℝ) (a b : Fin 3 → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) :
    coordPartial (fun y ↦ c₀ + ∑ m : Fin 3, witnessLinAntideriv (a m) (b m) (y m)) i x =
      a i * x i + b i := by
  have hsum : HasDerivAt
      (fun t ↦ ∑ m : Fin 3, witnessLinAntideriv (a m) (b m) (Function.update x i t m))
      (∑ m : Fin 3, if m = i then a i * x i + b i else 0) (x i) := by
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    by_cases hmi : m = i
    · subst hmi; simpa using hasDerivAt_witnessLinAntideriv (a m) (b m) (x m)
    · rw [show (fun t ↦ witnessLinAntideriv (a m) (b m) (Function.update x i t m)) =
          fun _ ↦ witnessLinAntideriv (a m) (b m) (x m) from
        funext fun t ↦ by simp [Function.update_of_ne hmi]]
      simpa [hmi] using hasDerivAt_const (x i) _
  rw [coordPartial_def]; simpa using ((hasDerivAt_const (x i) c₀).fun_add hsum).deriv
private lemma coordPartial_lin_vec (b : Fin 3 → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) :
    coordPartial (fun y ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm fun m ↦ b m * y m) i x =
      b i • (EuclideanSpace.equiv (Fin 3) ℝ).symm (Pi.single i (1 : ℝ)) := by
  let L := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  have hpi : HasDerivAt (fun t ↦ fun m : Fin 3 ↦ b m * Function.update x i t m)
      (b i • Pi.single i (1 : ℝ)) (x i) := by
    rw [hasDerivAt_pi]; intro m; by_cases hmi : m = i
    · subst hmi; simpa using (hasDerivAt_id (x m)).const_mul (b m)
    · rw [show (fun t ↦ b m * Function.update x i t m) = fun _ ↦ b m * x m
        from funext fun t ↦ by simp [Function.update_of_ne hmi]]
      simpa [Pi.single_eq_of_ne hmi] using hasDerivAt_const (x i) _
  rw [coordPartial_def]
  simpa [L, map_smul, Function.comp_def] using (L.hasFDerivAt.comp_hasDerivAt (x i) hpi).deriv
private def witnessY (i : Fin 3) (x : Fin 3 → ℝ) : Fin 2 → ℝ :=
  fun p ↦ if p = 0 then 1 else x i + (i.1 : ℝ) + 1
private def witnessYstar (i : Fin 3) (_x : Fin 3 → ℝ) : Fin 2 → ℝ :=
  fun q ↦ if q = 0 then 1 else 2 * (i.1 : ℝ) + 1
private def witnessH (_i : Fin 3) (_x : Fin 3 → ℝ) : ℝ := 10
private noncomputable def witnessX (i : Fin 3) (_x : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (Pi.single i (1 : ℝ))
private noncomputable def witnessOmegaX (x : Fin 3 → ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
  fun p ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm fun m ↦
    (if p = 0 then 1 else 2 * (m.1 : ℝ) + 1) * x m
private noncomputable def witnessPhih (x : Fin 3 → ℝ) : Fin 2 → ℝ :=
  fun p ↦ 0 + ∑ m : Fin 3, witnessLinAntideriv (if p = 0 then 0 else 10)
    (if p = 0 then 10 else 10 * ((m.1 : ℝ) + 1)) (x m)

/-- Concrete `2 × 2` matrix potential `Θ = Θ[Y, Y^*]` on `(0, 1)³` with positive determinant. -/
noncomputable def fundWitnessTheta (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun p q ↦ (if p = q then (200 : ℝ) else 0) + ∑ m : Fin 3,
    witnessLinAntideriv (if p = 0 then 0 else if q = 0 then 1 else 2 * (m.1 : ℝ) + 1)
      ((if p = 0 then 1 else (m.1 : ℝ) + 1) * (if q = 0 then 1 else 2 * (m.1 : ℝ) + 1)) (x m)
/-- Concrete base 3D conjugate net `r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)` for the rank-2
vectorial fundamental transformation witness. -/
noncomputable def fundWitnessR (x : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm fun m ↦ 10 * x m

private lemma witness_sum_lin_bounds {c₀ : ℝ} {a b : Fin 3 → ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ fundWitnessDomain) (ha : ∀ m, 0 ≤ a m) (hb : ∀ m, 0 ≤ b m) :
    c₀ ≤ c₀ + ∑ m : Fin 3, witnessLinAntideriv (a m) (b m) (x m) ∧
      c₀ + ∑ m : Fin 3, witnessLinAntideriv (a m) (b m) (x m) ≤
        c₀ + ∑ m : Fin 3, (a m / 2 + b m) := by
  have ht := fun m : Fin 3 ↦ witnessLinAntideriv_bounds (ha m) (hb m)
    (hx m (Set.mem_univ m)).1 (hx m (Set.mem_univ m)).2
  exact ⟨by rw [Fin.sum_univ_three]; linarith [(ht 0).1, (ht 1).1, (ht 2).1],
    by rw [Fin.sum_univ_three, Fin.sum_univ_three]; linarith [(ht 0).2, (ht 1).2, (ht 2).2]⟩

private lemma fundWitnessTheta_bounds {x : Fin 3 → ℝ} (hx : x ∈ fundWitnessDomain) :
    200 ≤ fundWitnessTheta x 0 0 ∧ fundWitnessTheta x 0 0 ≤ 203 ∧
    200 ≤ fundWitnessTheta x 1 1 ∧ fundWitnessTheta x 1 1 ≤ 229 ∧
    0 ≤ fundWitnessTheta x 0 1 ∧ fundWitnessTheta x 0 1 ≤ 9 ∧
    0 ≤ fundWitnessTheta x 1 0 ∧ fundWitnessTheta x 1 0 ≤ 8 ∧
    39900 ≤ (fundWitnessTheta x).det := by
  have q00 := witness_sum_lin_bounds (c₀ := 200) (a := fun _ ↦ 0) (b := fun _ ↦ 1) hx
    (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
  have q11 := witness_sum_lin_bounds (c₀ := 200) (a := fun m ↦ 2 * (m.1 : ℝ) + 1)
    (b := fun m ↦ ((m.1 : ℝ) + 1) * (2 * (m.1 : ℝ) + 1)) hx (fun _ ↦ by positivity)
    (fun _ ↦ by positivity)
  have q01 := witness_sum_lin_bounds (c₀ := 0) (a := fun _ ↦ 0) (b := fun m ↦ 2 * (m.1 : ℝ) + 1)
    hx (fun _ ↦ le_rfl) (fun _ ↦ by positivity)
  have q10 := witness_sum_lin_bounds (c₀ := 0) (a := fun _ ↦ 1) (b := fun m ↦ (m.1 : ℝ) + 1) hx
    (fun _ ↦ by norm_num) (fun _ ↦ by positivity)
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    at q00 q11 q01 q10; norm_num at q00 q11 q01 q10
  have h00 : 200 ≤ fundWitnessTheta x 0 0 ∧ fundWitnessTheta x 0 0 ≤ 203 := by
    simp only [fundWitnessTheta, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
      Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; exact q00
  have h11 : 200 ≤ fundWitnessTheta x 1 1 ∧ fundWitnessTheta x 1 1 ≤ 229 := by
    simp only [fundWitnessTheta, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num
    exact ⟨q11.1, q11.2.trans (by norm_num)⟩
  have h01 : 0 ≤ fundWitnessTheta x 0 1 ∧ fundWitnessTheta x 0 1 ≤ 9 := by
    simp only [fundWitnessTheta, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
      zero_ne_one, zero_add, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; exact q01
  have h10 : 0 ≤ fundWitnessTheta x 1 0 ∧ fundWitnessTheta x 1 0 ≤ 8 := by
    simp only [fundWitnessTheta, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
      one_ne_zero, zero_add, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num
    exact ⟨q10.1, q10.2.trans (by norm_num)⟩
  exact ⟨h00.1, h00.2, h11.1, h11.2, h01.1, h01.2, h10.1, h10.2,
    by rw [Matrix.det_fin_two]; nlinarith⟩

private lemma fundWitnessHhat_pos (m : Fin 3) {x : Fin 3 → ℝ} (hx : x ∈ fundWitnessDomain) :
    0 < fundamentalTransformH witnessH witnessYstar fundWitnessTheta witnessPhih m x := by
  obtain ⟨_, h00b, _, h11b, h01a, _, h10a, _, hdet⟩ := fundWitnessTheta_bounds hx
  have p0 := witness_sum_lin_bounds (c₀ := 0) (a := fun _ ↦ 0) (b := fun _ ↦ 10) hx
    (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
  have p1 := witness_sum_lin_bounds (c₀ := 0) (a := fun _ ↦ 10) (b := fun k ↦ 10 * ((k.1 : ℝ) + 1))
    hx (fun _ ↦ by norm_num) (fun _ ↦ by positivity)
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at p0 p1
  norm_num at p0 p1
  have hφ0 : 0 ≤ witnessPhih x 0 ∧ witnessPhih x 0 ≤ 30 := by
    simp only [witnessPhih, Fin.sum_univ_three, Fin.isValue, ↓reduceIte, zero_add]; exact p0
  have hφ1 : 0 ≤ witnessPhih x 1 ∧ witnessPhih x 1 ≤ 75 := by
    simp only [witnessPhih, Fin.sum_univ_three, Fin.isValue, one_ne_zero, ↓reduceIte, zero_add,
      Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; exact p1
  have hdet_pos : 0 < (fundWitnessTheta x).det := by linarith
  have hm_le : (m.1 : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ m.2
  have hYs1_pos : 0 ≤ witnessYstar m x 1 := by
    simp only [witnessYstar, Fin.isValue, one_ne_zero, ↓reduceIte]; positivity
  have hYs1_le : witnessYstar m x 1 ≤ 5 := by
    simp only [witnessYstar, Fin.isValue, one_ne_zero, ↓reduceIte]; linarith
  let T := fundWitnessTheta x; let φ := witnessPhih x; let ys1 := witnessYstar m x 1
  have h5 : -T 1 0 * φ 0 + T 0 0 * φ 1 ≤ 203 * 75 := by
    nlinarith [mul_le_mul h00b hφ1.2 hφ1.1 (by linarith), mul_nonneg h10a hφ0.1]
  have h6 : ys1 * (-T 1 0 * φ 0 + T 0 0 * φ 1) ≤ 5 * (203 * 75) := by
    by_cases hs : 0 ≤ -T 1 0 * φ 0 + T 0 0 * φ 1
    · exact mul_le_mul hYs1_le h5 hs (by linarith)
    · exact (mul_nonpos_of_nonneg_of_nonpos hYs1_pos (le_of_not_ge hs)).trans (by norm_num)
  rw [fundamentalTransformH_apply, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two]
  simp only [witnessH, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, smul_eq_mul, show witnessYstar m x 0 = 1 from rfl]
  rw [show (10 : ℝ) - (1 * (T.det⁻¹ * T 1 1 * φ 0 + T.det⁻¹ * -T 0 1 * φ 1) +
        ys1 * (T.det⁻¹ * -T 1 0 * φ 0 + T.det⁻¹ * T 0 0 * φ 1)) =
      10 - (T 1 1 * φ 0 - T 0 1 * φ 1 + ys1 * (-T 1 0 * φ 0 + T 0 0 * φ 1)) / T.det
    from by have := hdet_pos.ne'; field_simp; ring, sub_pos, div_lt_iff₀ hdet_pos]
  nlinarith [mul_le_mul h11b hφ0.2 hφ0.1 (by linarith), mul_nonneg h01a hφ1.1]

/-- **Joint 3D `K = Fin 2` vectorial fundamental transformation witness**: on `(0, 1)³`,
there exist smooth rank-2 transformation data `(Y, Y^*, ΩX, φh)` and base Darboux data `(X, h)` of
`fundWitnessR` such that `fundWitnessTheta = Θ[Y, Y^*]` is invertible with non-diagonal entries,
`ĥ_i > 0`, `r̂` is a genuine 3D conjugate net distinct from `fundWitnessR`, and `β̂_{01} ≠ 0`. -/
theorem fundWitness_vectorial :
    let x₀ : Fin 3 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    x₀ ∈ fundWitnessDomain ∧ (∀ x ∈ fundWitnessDomain, IsUnit (fundWitnessTheta x)) ∧
    fundWitnessTheta x₀ 0 1 ≠ 0 ∧
    ∃ (X : Fin 3 → (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3))
      (h : Fin 3 → (Fin 3 → ℝ) → ℝ) (Y Ystar : Fin 3 → (Fin 3 → ℝ) → Fin 2 → ℝ)
      (ΩX : (Fin 3 → ℝ) → Fin 2 → EuclideanSpace ℝ (Fin 3)) (φh : (Fin 3 → ℝ) → Fin 2 → ℝ),
      let rhat := fundamentalTransformR fundWitnessR ΩX fundWitnessTheta φh
      let hhat := fundamentalTransformH h Ystar fundWitnessTheta φh
      let βhat := fundRotationCoeff (fun _ _ _ ↦ 0) Y Ystar fundWitnessTheta
      (∀ m, ∀ x ∈ fundWitnessDomain, coordPartial fundWitnessR m x = h m x • X m x) ∧
      IsVecPotentialOn fundWitnessDomain X Ystar ΩX ∧
      IsMatrixPotentialOn fundWitnessDomain Y Ystar fundWitnessTheta ∧
      IsColPotentialOn fundWitnessDomain Y h φh ∧
      (∀ m, ∀ x ∈ fundWitnessDomain, 0 < hhat m x) ∧
      IsConjugateNetOn rhat fundWitnessDomain (fun i j x ↦ coordPartial (hhat i) j x / hhat i x) ∧
      βhat 0 1 x₀ ≠ 0 ∧ rhat x₀ ≠ fundWitnessR x₀ := by
  dsimp only
  let L := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  let x₀ : Fin 3 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hx₀ : x₀ ∈ fundWitnessDomain := fun _ _ ↦ by norm_num
  have hU : IsOpen fundWitnessDomain := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hΘ_unit : ∀ y ∈ fundWitnessDomain, IsUnit (fundWitnessTheta y) := fun y hy ↦
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (by linarith [(fundWitnessTheta_bounds hy).2.2.2.2.2.2.2.2] :
        0 < (fundWitnessTheta y).det).ne'.isUnit
  have hΘ_cd3 : ContDiffOn ℝ 3 fundWitnessTheta fundWitnessDomain :=
    contDiffOn_matrix_of fun _ _ ↦ by dsimp [fundWitnessTheta, witnessLinAntideriv]; fun_prop
  have hΘ_pot : IsMatrixPotentialOn fundWitnessDomain witnessY witnessYstar fundWitnessTheta := by
    intro i x hx; ext p q
    rw [← coordPartial_matrix_apply hU (hΘ_cd3.of_le (by norm_num)) hx i p q]
    change coordPartial (fun y ↦ (if p = q then (200 : ℝ) else 0) + ∑ m : Fin 3,
      witnessLinAntideriv _ _ (y m)) i x = _
    rw [coordPartial_sum_lin]
    fin_cases p <;> fin_cases q <;> simp [witnessY, witnessYstar] <;> ring
  have hΩ_pot : IsVecPotentialOn fundWitnessDomain witnessX witnessYstar witnessOmegaX :=
    fun i p x _ ↦ by
      dsimp only [witnessOmegaX, witnessYstar, witnessX]
      simpa using coordPartial_lin_vec (fun m ↦ if p = 0 then 1 else 2 * (m.1 : ℝ) + 1) i x
  have hφ_pot : IsColPotentialOn fundWitnessDomain witnessY witnessH witnessPhih := fun i p x _ ↦ by
    dsimp only [witnessPhih]; rw [coordPartial_sum_lin]
    fin_cases p
    · change (0 : ℝ) * x i + 10 = 1 * 10; norm_num
    · change 10 * x i + 10 * ((i.1 : ℝ) + 1) = (x i + (i.1 : ℝ) + 1) * 10; ring
  have hr_part : ∀ m, ∀ y ∈ fundWitnessDomain,
      coordPartial fundWitnessR m y = witnessH m y • witnessX m y := fun m x _ ↦ by
    rw [show fundWitnessR = fun y ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm fun k ↦ 10 * y k from rfl]
    dsimp only [witnessH, witnessX]; simpa using coordPartial_lin_vec (fun _ ↦ 10) m x
  have hr_cd : ContDiffOn ℝ 3 fundWitnessR fundWitnessDomain :=
    L.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun _ ↦ by fun_prop)
  have hΩ_cd : ∀ p, ContDiffOn ℝ 3 (fun y ↦ witnessOmegaX y p) fundWitnessDomain := fun _ ↦
    L.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun _ ↦ by fun_prop)
  have hφ_cd : ∀ p, ContDiffOn ℝ 3 (fun y ↦ witnessPhih y p) fundWitnessDomain := fun _ ↦ by
    dsimp only [witnessPhih, witnessLinAntideriv]; fun_prop
  have hY_cd : ∀ m p, ContDiffOn ℝ 1 (fun y ↦ witnessY m y p) fundWitnessDomain := fun _ _ ↦ by
    dsimp only [witnessY]; split_ifs <;> fun_prop
  have hY_eq : ∀ m n, m ≠ n → ∀ p, ∀ y ∈ fundWitnessDomain,
      coordPartial (fun z ↦ witnessY m z p) n y = 0 * witnessY n y p := fun m n hmn p y _ ↦ by
    rw [coordPartial_def, show (fun t ↦ witnessY m (Function.update y n t) p) =
      fun _ ↦ witnessY m y p from funext fun t ↦ by simp [witnessY, Function.update_of_ne hmn],
      deriv_const, zero_mul]
  have hnet := (fundamentalTransform_isConjugateNetOn hU (r := fundWitnessR)
    (X := witnessX) (h := witnessH) (β := fun _ _ _ ↦ 0) (Y := witnessY) (Ystar := witnessYstar)
    (ΩX := witnessOmegaX) (Θ := fundWitnessTheta) (φh := witnessPhih) hr_cd
    (fun _ ↦ contDiffOn_const) (fun _ ↦ contDiffOn_const) (fun _ _ _ ↦ contDiffOn_const) hY_cd
    (fun _ _ ↦ contDiffOn_const) hΩ_cd hΘ_cd3 hΘ_unit hφ_cd hr_part
    (fun _ _ _ y _ ↦ by rw [zero_smul, coordPartial_def]; exact deriv_const (y _) _)
    (fun _ _ _ y _ ↦ by rw [zero_mul, coordPartial_def]; exact deriv_const (y _) _)
    (fun _ _ _ _ _ _ _ _ ↦ by simp) hY_eq
    (fun _ _ _ _ y _ ↦ by rw [zero_mul, coordPartial_def]; exact deriv_const (y _) _)
    hΩ_pot hΘ_pot hφ_pot (fun m y hy ↦ (fundWitnessHhat_pos m hy).ne')).1
  have hΘ_x₀ : fundWitnessTheta x₀ 0 0 = 403 / 2 ∧ fundWitnessTheta x₀ 0 1 = 9 / 2 ∧
      fundWitnessTheta x₀ 1 0 = 27 / 8 ∧ fundWitnessTheta x₀ 1 1 = 1697 / 8 := by
    simp only [fundWitnessTheta, witnessLinAntideriv, Matrix.of_apply, Fin.sum_univ_three,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, Fin.val_zero, Fin.val_one, Fin.val_two,
      x₀]; norm_num
  have hdet0 : (fundWitnessTheta x₀).det = 42728 := by
    rw [Matrix.det_fin_two, hΘ_x₀.1, hΘ_x₀.2.1, hΘ_x₀.2.2.1, hΘ_x₀.2.2.2]; norm_num
  have hinv0 : (fundWitnessTheta x₀)⁻¹ = (fundWitnessTheta x₀).det⁻¹ • !![fundWitnessTheta x₀ 1 1,
      -fundWitnessTheta x₀ 0 1; -fundWitnessTheta x₀ 1 0, fundWitnessTheta x₀ 0 0] := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two]
  have hβ01_ne : fundRotationCoeff (fun _ _ _ ↦ 0) witnessY witnessYstar fundWitnessTheta 0 1 x₀ ≠
      0 := by
    rw [fundRotationCoeff_apply, hinv0, hdet0, hΘ_x₀.1, hΘ_x₀.2.1, hΘ_x₀.2.2.1, hΘ_x₀.2.2.2]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, witnessY, witnessYstar, x₀]; norm_num
  have hrhat_ne : fundamentalTransformR fundWitnessR witnessOmegaX fundWitnessTheta witnessPhih x₀ ≠
      fundWitnessR x₀ := by
    rw [fundamentalTransformR_apply, ne_eq, sub_eq_self]; intro hsum0
    have h := congrArg (fun v ↦ (EuclideanSpace.equiv (Fin 3) ℝ v) 0) hsum0
    have hφ : witnessPhih x₀ 0 = 15 ∧ witnessPhih x₀ 1 = 135 / 4 := by
      simp only [witnessPhih, witnessLinAntideriv, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
        one_ne_zero, Fin.val_zero, Fin.val_one, Fin.val_two, x₀]; norm_num
    have hΩ : (EuclideanSpace.equiv (Fin 3) ℝ (witnessOmegaX x₀ 0)) 0 = 1 / 2 ∧
        (EuclideanSpace.equiv (Fin 3) ℝ (witnessOmegaX x₀ 1)) 0 = 1 / 2 := by
      simp [witnessOmegaX, EuclideanSpace.equiv, x₀]
    simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_smul, map_zero, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hinv0, hdet0, hΘ_x₀.1, hΘ_x₀.2.1, hΘ_x₀.2.2.1,
      hΘ_x₀.2.2.2, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hφ.1, hφ.2, hΩ.1, hΩ.2]
      at h
    norm_num at h
  exact ⟨hx₀, hΘ_unit, by rw [hΘ_x₀.2.1]; norm_num, witnessX, witnessH, witnessY, witnessYstar,
    witnessOmegaX, witnessPhih, hr_part, hΩ_pot, hΘ_pot, hφ_pot,
    fun m y hy ↦ fundWitnessHhat_pos m hy, hnet, hβ01_ne, hrhat_ne⟩
end Witness3DVectorial
end Papers.arxiv_2308_15959
