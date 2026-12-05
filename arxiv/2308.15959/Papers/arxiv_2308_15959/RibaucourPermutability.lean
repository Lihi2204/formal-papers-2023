module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Doliwa, "B\"{a}cklund transformations
   as integrable discretization. The geometric approach", arXiv:2308.15959 (v1),
   https://arxiv.org/abs/2308.15959v1, DOI: https://doi.org/10.46298/ocnmp.12215. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15959.RibaucourTransform
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Permutability of Vectorial Ribaucour Transformations

This module formalizes the permutability theorem for vectorial Ribaucour transformations in
Section 4 of Adam Doliwa, *"Bäcklund transformations as integrable discretization. The geometric
approach"*, `arXiv:2308.15959v1`, under standard Lean axioms.

## Main declarations

* `ribaucourSchurYstar`, `ribaucourSchurY`, `ribaucourSchurOmega`, `ribaucourSchurTheta`,
  `ribaucourSchurPhi`, `ribaucourSchurChi`: `{a}`-level Schur-reduced data on `Ka ⊕ Kb`.
* `ribaucourPermutability_constraints_preserved`, `ribaucourPermutability_chi_eq`,
  `ribaucourPermutability_pdes`: preservation of Ribaucour reduction constraints, the
  `χ_b^{\{a\}}` position-potential PDE, and the Darboux PDEs under Schur reduction.
* `isUnit_fromBlocks_of_schur`, `fundamentalTransformR_fromBlocks_eq`,
  `ribaucourPermutability_isOrthogonalConjugateNetOn`: Schur block invertibility, equivalence of
  the iterated two-step transform `r^{\{a,b\}}` with the simultaneous `Ka ⊕ Kb` transform, and
  permutability preserving orthogonal conjugate nets.

## Source correspondence

Corresponds to `OCNMP_Special_1_Doliwa.tex` (Section 4, line
870): permutability of superpositions of vectorial Ribaucour transformations via `{a}`-level
Schur reduction on `Ka ⊕ Kb`.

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

private lemma hasDerivAt_coordPartial_loc {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set (Fin N → ℝ)} (hU : IsOpen U) {f : (Fin N → ℝ) → F}
    (hf : ContDiffOn ℝ 1 f U) {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N) :
    HasDerivAt (fun t ↦ f (Function.update x i t)) (coordPartial f i x) (x i) := by
  rw [coordPartial_def]; exact (dAt hU le_rfl hf hx i).hasDerivAt

private noncomputable def matEntryCLM_loc {K L : Type*} [Fintype K] [Fintype L] (p : K)
    (q : L) : Matrix K L ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M p q, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      change ‖M p q‖ ≤ 1 * ‖M‖
      simpa using Matrix.norm_apply_le_linfty_opNorm M p q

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
  exact matOf.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun p ↦ contDiffOn_pi.mpr fun q ↦ hF p q)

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

private lemma contDiffOn_matrix_mul_loc {N : ℕ} {K L M : Type*} [Fintype K] [Fintype L]
    [Fintype M] {n : WithTop ℕ∞} {U : Set (Fin N → ℝ)} {A : (Fin N → ℝ) → Matrix K L ℝ}
    {B : (Fin N → ℝ) → Matrix L M ℝ} (hA : ContDiffOn ℝ n A U) (hB : ContDiffOn ℝ n B U) :
    ContDiffOn ℝ n (fun y ↦ A y * B y) U := contDiffOn_matrix_of_loc fun p q ↦
  ContDiffOn.sum fun l _ ↦
    (contDiffOn_matrix_entry_loc hA p l).mul (contDiffOn_matrix_entry_loc hB l q)

private lemma contDiffOn_mulVec_apply_loc {N : ℕ} {K L : Type*} [Fintype K] [Fintype L]
    {n : WithTop ℕ∞} {U : Set (Fin N → ℝ)} {B : (Fin N → ℝ) → Matrix K L ℝ}
    {v : (Fin N → ℝ) → L → ℝ} (hB : ContDiffOn ℝ n B U)
    (hv : ∀ l, ContDiffOn ℝ n (fun y ↦ v y l) U) (p : K) :
    ContDiffOn ℝ n (fun y ↦ (B y *ᵥ v y) p) U :=
  ContDiffOn.sum fun l _ ↦ (contDiffOn_matrix_entry_loc hB p l).mul (hv l)

private lemma contDiffOn_vecMul_apply_loc {N : ℕ} {K L : Type*} [Fintype K] [Fintype L]
    {n : WithTop ℕ∞} {U : Set (Fin N → ℝ)} {w : (Fin N → ℝ) → K → ℝ}
    {B : (Fin N → ℝ) → Matrix K L ℝ} (hw : ∀ k, ContDiffOn ℝ n (fun y ↦ w y k) U)
    (hB : ContDiffOn ℝ n B U) (q : L) : ContDiffOn ℝ n (fun y ↦ (w y ᵥ* B y) q) U :=
  ContDiffOn.sum fun k _ ↦ (hw k).mul (contDiffOn_matrix_entry_loc hB k q)

private lemma mulVec_inv_mulVec_cancel {K : Type*} [Fintype K] [DecidableEq K]
    {M : Matrix K K ℝ} (hM : IsUnit M) (v : K → ℝ) : M *ᵥ (M⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
    Matrix.one_mulVec]

private lemma inv_mul_cancel_left_unit {K L : Type*} [Fintype K] [DecidableEq K]
    {M : Matrix K K ℝ} (hM : IsUnit M) (B : Matrix K L ℝ) : M * (M⁻¹ * B) = B :=
  Matrix.mul_nonsing_inv_cancel_left M B ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma outer_mulVec {K L : Type*} [Fintype L] (u : K → ℝ) (v w : L → ℝ) :
    (Matrix.of fun a b ↦ u a * v b) *ᵥ w = dotProduct v w • u := by
  ext a; simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma outer_mul_eq {K L M : Type*} [Fintype L] (u : K → ℝ) (v : L → ℝ)
    (B : Matrix L M ℝ) :
    Matrix.of (fun a b ↦ u a * v b) * B = Matrix.of (fun a q ↦ u a * (v ᵥ* B) q) := by
  ext a q; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, mul_assoc, Finset.mul_sum]

private lemma mat_mul_outer_apply {K L M : Type*} [Fintype L] (A : Matrix K L ℝ) (u : L → ℝ)
    (w : M → ℝ) (p : K) (q : M) :
    (A * Matrix.of fun a b ↦ u a * w b) p q = (A *ᵥ u) p * w q := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

private lemma vecMul_outer_apply {K L : Type*} [Fintype K] (v u : K → ℝ) (w : L → ℝ) (q : L) :
    (v ᵥ* Matrix.of fun k q' ↦ u k * w q') q = dotProduct v u * w q := by
  simp [Matrix.vecMul, dotProduct, Finset.sum_mul, mul_assoc]

private lemma hasDerivAt_dotProduct_update_loc {N : ℕ} {K : Type*} [Fintype K]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {u v : (Fin N → ℝ) → K → ℝ}
    (hu : ∀ p, ContDiffOn ℝ 1 (fun y ↦ u y p) U) (hv : ∀ p, ContDiffOn ℝ 1 (fun y ↦ v y p) U)
    {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N) :
    HasDerivAt (fun t ↦ dotProduct (u (Function.update x i t)) (v (Function.update x i t)))
      (∑ p : K, (coordPartial (fun y ↦ u y p) i x * v x p +
        u x p * coordPartial (fun y ↦ v y p) i x)) (x i) :=
  HasDerivAt.fun_sum fun p _ ↦ by
    simpa [Function.update_eq_self] using (hasDerivAt_coordPartial_loc hU (hu p) hx i).fun_mul
      (hasDerivAt_coordPartial_loc hU (hv p) hx i)

private lemma coordPartial_mulVec_apply_loc {N : ℕ} {K L : Type*} [Fintype K] [Fintype L]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {B : (Fin N → ℝ) → Matrix K L ℝ}
    {v : (Fin N → ℝ) → L → ℝ} (hB : ContDiffOn ℝ 1 B U)
    (hv : ∀ l, ContDiffOn ℝ 1 (fun y ↦ v y l) U) {x : Fin N → ℝ} (hx : x ∈ U)
    (i : Fin N) (p : K) :
    coordPartial (fun y ↦ (B y *ᵥ v y) p) i x =
      (coordPartial B i x *ᵥ v x) p + (B x *ᵥ fun l ↦ coordPartial (fun y ↦ v y l) i x) p := by
  rw [coordPartial_def]
  change deriv (fun t ↦ dotProduct (B (Function.update x i t) p)
    (v (Function.update x i t))) (x i) = _
  rw [(hasDerivAt_dotProduct_update_loc hU
    (fun l ↦ contDiffOn_matrix_entry_loc hB p l) hv hx i).deriv, Finset.sum_add_distrib]
  exact congrArg (· + _) (Finset.sum_congr rfl fun l _ ↦
    by rw [coordPartial_matrix_apply_loc hU hB hx i p l])

private lemma coordPartial_vecMul_apply_loc {N : ℕ} {K L : Type*} [Fintype K] [Fintype L]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {w : (Fin N → ℝ) → K → ℝ}
    {B : (Fin N → ℝ) → Matrix K L ℝ} (hw : ∀ k, ContDiffOn ℝ 1 (fun y ↦ w y k) U)
    (hB : ContDiffOn ℝ 1 B U) {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N) (q : L) :
    coordPartial (fun y ↦ (w y ᵥ* B y) q) i x =
      ((fun k ↦ coordPartial (fun y ↦ w y k) i x) ᵥ* B x) q + (w x ᵥ* coordPartial B i x) q := by
  rw [coordPartial_def]
  change deriv (fun t ↦ dotProduct (w (Function.update x i t))
    (fun k ↦ B (Function.update x i t) k q)) (x i) = _
  rw [(hasDerivAt_dotProduct_update_loc hU hw
    (fun k ↦ contDiffOn_matrix_entry_loc hB k q) hx i).deriv, Finset.sum_add_distrib]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦
    by rw [coordPartial_matrix_apply_loc hU hB hx i k q])

private lemma coordPartial_sum_smul_loc {N : ℕ} {K : Type*} [Fintype K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {c : (Fin N → ℝ) → K → ℝ} {v : (Fin N → ℝ) → K → E}
    (hc : ∀ p, ContDiffOn ℝ 1 (fun y ↦ c y p) U) (hv : ∀ p, ContDiffOn ℝ 1 (fun y ↦ v y p) U)
    {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N) :
    coordPartial (fun y ↦ ∑ p : K, c y p • v y p) i x = ∑ p : K,
      (coordPartial (fun y ↦ c y p) i x • v x p +
        c x p • coordPartial (fun y ↦ v y p) i x) := by
  rw [coordPartial_def]; refine (HasDerivAt.fun_sum fun p _ ↦ ?_).deriv
  simpa [Function.update_eq_self, add_comm] using
    (hasDerivAt_coordPartial_loc hU (hc p) hx i).fun_smul
      (hasDerivAt_coordPartial_loc hU (hv p) hx i)

private lemma coordPartial_inv_mulVec_phi_loc {N : ℕ} {K : Type*} [Fintype K] [DecidableEq K]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {Y Ystar : Fin N → (Fin N → ℝ) → K → ℝ}
    {h : Fin N → (Fin N → ℝ) → ℝ} {Θ : (Fin N → ℝ) → Matrix K K ℝ} {φh : (Fin N → ℝ) → K → ℝ}
    (hΘ_cd : ContDiffOn ℝ 1 Θ U) (hΘ_unit : ∀ y ∈ U, IsUnit (Θ y))
    (hφ_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ φh y p) U) (hΘ : IsMatrixPotentialOn U Y Ystar Θ)
    (hφ : IsColPotentialOn U Y h φh) (i : Fin N) (p : K) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (fun y ↦ ((Θ y)⁻¹ *ᵥ φh y) p) i x =
      fundamentalTransformH h Ystar Θ φh i x * ((Θ x)⁻¹ *ᵥ Y i x) p := by
  have hφ_i : (fun l ↦ coordPartial (fun y ↦ φh y l) i x) = h i x • Y i x := by
    ext l
    rw [(isColPotentialOn_def U Y h φh).mp hφ i l x hx, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [coordPartial_mulVec_apply_loc hU (contDiffOn_matrix_inv_loc hΘ_cd hΘ_unit) hφ_cd hx i p,
    coordPartial_matrix_inv hU hΘ_cd hx (hΘ_unit x hx) i,
    (isMatrixPotentialOn_def U Y Ystar Θ).mp hΘ i x hx, hφ_i, Matrix.mulVec_smul, Pi.smul_apply,
    smul_eq_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mulVec, Pi.neg_apply,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, outer_mulVec,
    Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, fundamentalTransformH_apply]
  ring

private lemma coordPartial_inv_mul_entry {N : ℕ} {Ka Kb : Type*} [Fintype Ka] [DecidableEq Ka]
    [Fintype Kb] {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {Ya Ystara : Fin N → (Fin N → ℝ) → Ka → ℝ} {Ystarb : Fin N → (Fin N → ℝ) → Kb → ℝ}
    {Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ} {Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ}
    (hΘaa_cd : ContDiffOn ℝ 1 Θaa U) (hΘab_cd : ContDiffOn ℝ 1 Θab U)
    (hΘaa_unit : ∀ y ∈ U, IsUnit (Θaa y)) (hΘaa : IsMatrixPotentialOn U Ya Ystara Θaa)
    (hΘab : IsMatrixPotentialOn U Ya Ystarb Θab) (i : Fin N) (p : Ka) (q : Kb) {x : Fin N → ℝ}
    (hx : x ∈ U) : coordPartial (fun y ↦ ((Θaa y)⁻¹ * Θab y) p q) i x =
      ((Θaa x)⁻¹ *ᵥ Ya i x) p * (Ystarb i x q - (Ystara i x ᵥ* ((Θaa x)⁻¹ * Θab x)) q) := by
  have hinv_cd := contDiffOn_matrix_inv_loc hΘaa_cd hΘaa_unit
  rw [coordPartial_matrix_apply_loc hU (contDiffOn_matrix_mul_loc hinv_cd hΘab_cd) hx i p q,
    coordPartial_matrix_mul (dAt hU le_rfl hinv_cd hx i) (dAt hU le_rfl hΘab_cd hx i),
    coordPartial_matrix_inv hU hΘaa_cd hx (hΘaa_unit x hx) i,
    (isMatrixPotentialOn_def U Ya Ystara Θaa).mp hΘaa i x hx,
    (isMatrixPotentialOn_def U Ya Ystarb Θab).mp hΘab i x hx, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.neg_mul, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_assoc, Matrix.mul_assoc,
    outer_mul_eq, mat_mul_outer_apply, mat_mul_outer_apply]; ring

private lemma inner_sum_omega_eq {K E : Type*} [Fintype K] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : K → E} {Θ : Matrix K K ℝ}
    (hΘ : ∀ p q : K, Θ q p + Θ p q = ⟪Ω p, Ω q⟫) (u v : K → ℝ) :
    ⟪∑ p : K, u p • Ω p, ∑ q : K, v q • Ω q⟫ =
      dotProduct v (Θ *ᵥ u) + dotProduct u (Θ *ᵥ v) := by
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (f := fun p q ↦ u p * (Θ p q * v q)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [← hΘ p q]; ring

private lemma schur_sub_inner_sub {Ka E : Type*} [Fintype Ka] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ωa : Ka → E} {Θaa : Matrix Ka Ka ℝ} {Mcol u ab ba : Ka → ℝ}
    {w₁ w₂ : E} (h_aa : ∀ p₁ p₂ : Ka, Θaa p₂ p₁ + Θaa p₁ p₂ = ⟪Ωa p₁, Ωa p₂⟫)
    (h_ab : ∀ p : Ka, ba p + ab p = ⟪Ωa p, w₁⟫) (hΘM : Θaa *ᵥ Mcol = ab) :
    ⟪w₁ - ∑ p : Ka, Mcol p • Ωa p, w₂ - ∑ p : Ka, u p • Ωa p⟫ =
      ⟪w₁, w₂⟫ - dotProduct ba u - ∑ p : Ka, Mcol p * ⟪Ωa p, w₂⟫ +
        dotProduct Mcol (Θaa *ᵥ u) := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_sum_omega_eq h_aa Mcol u, hΘM]
  have h1 : ⟪w₁, ∑ p : Ka, u p • Ωa p⟫ = dotProduct ba u + dotProduct u ab := by
    simp only [inner_sum, real_inner_smul_right, dotProduct, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [real_inner_comm (Ωa p) w₁, ← h_ab p]; ring
  have h2 : ⟪∑ p : Ka, Mcol p • Ωa p, w₂⟫ = ∑ p : Ka, Mcol p * ⟪Ωa p, w₂⟫ := by
    simp only [sum_inner, real_inner_smul_left]
  rw [h1, h2]; ring

private lemma contDiffOn_fundR_loc {N : ℕ} {E K : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype K] [DecidableEq K] {U : Set (Fin N → ℝ)} {n : WithTop ℕ∞}
    {r : (Fin N → ℝ) → E} {Ω : (Fin N → ℝ) → K → E} {Θ : (Fin N → ℝ) → Matrix K K ℝ}
    {φ : (Fin N → ℝ) → K → ℝ} (hr : ContDiffOn ℝ n r U)
    (hΩ : ∀ p, ContDiffOn ℝ n (fun y ↦ Ω y p) U) (hΘ : ContDiffOn ℝ n Θ U)
    (hΘu : ∀ y ∈ U, IsUnit (Θ y)) (hφ : ∀ p, ContDiffOn ℝ n (fun y ↦ φ y p) U) :
    ContDiffOn ℝ n (fundamentalTransformR r Ω Θ φ) U :=
  (hr.sub (ContDiffOn.sum fun p _ ↦
    (contDiffOn_mulVec_apply_loc (contDiffOn_matrix_inv_loc hΘ hΘu) hφ p).smul (hΩ p))).congr
    fun y _ ↦ by rw [fundamentalTransformR_apply]; rfl

end Helpers

/-! ### 4. Permutability of Vectorial Ribaucour Transformations -/

section RibaucourPermutability

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ka Kb : Type*} [Fintype Ka] [DecidableEq Ka]

/-- `{a}`-level Schur-reduced adjoint eigenfunctions:
`Y^{*\{a\}}_{bi} = Y^*_{bi} - Y^*_{ai} (Θ_{aa}⁻¹ Θ_{ab})`. -/
noncomputable def ribaucourSchurYstar (Ystara : Fin N → (Fin N → ℝ) → Ka → ℝ)
    (Ystarb : Fin N → (Fin N → ℝ) → Kb → ℝ) (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ)
    (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ) (i : Fin N) (x : Fin N → ℝ) : Kb → ℝ :=
  Ystarb i x - Ystara i x ᵥ* ((Θaa x)⁻¹ * Θab x)

/-- Definitional unfolding of `ribaucourSchurYstar`. -/
theorem ribaucourSchurYstar_def (Ystara : Fin N → (Fin N → ℝ) → Ka → ℝ)
    (Ystarb : Fin N → (Fin N → ℝ) → Kb → ℝ) (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ)
    (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ) (i : Fin N) (x : Fin N → ℝ) :
    ribaucourSchurYstar Ystara Ystarb Θaa Θab i x =
      Ystarb i x - Ystara i x ᵥ* ((Θaa x)⁻¹ * Θab x) := by rfl

/-- Pointwise evaluation of `ribaucourSchurYstar`. -/
@[simp, grind =]
theorem ribaucourSchurYstar_apply (Ystara : Fin N → (Fin N → ℝ) → Ka → ℝ)
    (Ystarb : Fin N → (Fin N → ℝ) → Kb → ℝ) (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ)
    (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ) (i : Fin N) (x : Fin N → ℝ) :
    ribaucourSchurYstar Ystara Ystarb Θaa Θab i x =
      Ystarb i x - Ystara i x ᵥ* ((Θaa x)⁻¹ * Θab x) := by rfl

/-- `{a}`-level Schur-reduced linear eigenfunctions:
`Y^{b\{a\}}_i = Y^b_i - Θ_{ba} (Θ_{aa}⁻¹ Y^a_i)`. -/
noncomputable def ribaucourSchurY (Ya : Fin N → (Fin N → ℝ) → Ka → ℝ)
    (Yb : Fin N → (Fin N → ℝ) → Kb → ℝ) (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ)
    (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ) (i : Fin N) (x : Fin N → ℝ) : Kb → ℝ :=
  Yb i x - Θba x *ᵥ ((Θaa x)⁻¹ *ᵥ Ya i x)

/-- Definitional unfolding of `ribaucourSchurY`. -/
theorem ribaucourSchurY_def (Ya : Fin N → (Fin N → ℝ) → Ka → ℝ)
    (Yb : Fin N → (Fin N → ℝ) → Kb → ℝ) (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ)
    (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ) (i : Fin N) (x : Fin N → ℝ) :
    ribaucourSchurY Ya Yb Θaa Θba i x = Yb i x - Θba x *ᵥ ((Θaa x)⁻¹ *ᵥ Ya i x) := by rfl

/-- Pointwise evaluation of `ribaucourSchurY`. -/
@[simp, grind =]
theorem ribaucourSchurY_apply (Ya : Fin N → (Fin N → ℝ) → Ka → ℝ)
    (Yb : Fin N → (Fin N → ℝ) → Kb → ℝ) (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ)
    (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ) (i : Fin N) (x : Fin N → ℝ) :
    ribaucourSchurY Ya Yb Θaa Θba i x = Yb i x - Θba x *ᵥ ((Θaa x)⁻¹ *ᵥ Ya i x) := by rfl

/-- `{a}`-level Schur-reduced vector potential:
`Ω_b^{\{a\}} q = Ω_b q - ∑ p, (Θ_{aa}⁻¹ Θ_{ab})_{pq} • Ω_a p`. -/
noncomputable def ribaucourSchurOmega (Ωa : (Fin N → ℝ) → Ka → E) (Ωb : (Fin N → ℝ) → Kb → E)
    (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ) (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ)
    (x : Fin N → ℝ) (q : Kb) : E :=
  Ωb x q - ∑ p : Ka, ((Θaa x)⁻¹ * Θab x) p q • Ωa x p

/-- Definitional unfolding of `ribaucourSchurOmega`. -/
theorem ribaucourSchurOmega_def (Ωa : (Fin N → ℝ) → Ka → E) (Ωb : (Fin N → ℝ) → Kb → E)
    (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ) (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ) (x : Fin N → ℝ)
    (q : Kb) : ribaucourSchurOmega Ωa Ωb Θaa Θab x q =
      Ωb x q - ∑ p : Ka, ((Θaa x)⁻¹ * Θab x) p q • Ωa x p := by rfl

/-- Pointwise evaluation of `ribaucourSchurOmega`. -/
@[simp, grind =]
theorem ribaucourSchurOmega_apply (Ωa : (Fin N → ℝ) → Ka → E) (Ωb : (Fin N → ℝ) → Kb → E)
    (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ) (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ) (x : Fin N → ℝ)
    (q : Kb) : ribaucourSchurOmega Ωa Ωb Θaa Θab x q =
      Ωb x q - ∑ p : Ka, ((Θaa x)⁻¹ * Θab x) p q • Ωa x p := by rfl

/-- `{a}`-level Schur-reduced matrix potential `Θ_{bb}^{\{a\}} = Θ_{bb} - Θ_{ba} Θ_{aa}⁻¹ Θ_{ab}`.
-/
noncomputable def ribaucourSchurTheta (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ)
    (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ) (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ)
    (Θbb : (Fin N → ℝ) → Matrix Kb Kb ℝ) (x : Fin N → ℝ) : Matrix Kb Kb ℝ :=
  Θbb x - Θba x * (Θaa x)⁻¹ * Θab x

/-- Definitional unfolding of `ribaucourSchurTheta`. -/
theorem ribaucourSchurTheta_def (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ)
    (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ) (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ)
    (Θbb : (Fin N → ℝ) → Matrix Kb Kb ℝ) (x : Fin N → ℝ) :
    ribaucourSchurTheta Θaa Θab Θba Θbb x = Θbb x - Θba x * (Θaa x)⁻¹ * Θab x := by rfl

/-- Pointwise evaluation of `ribaucourSchurTheta`. -/
@[simp, grind =]
theorem ribaucourSchurTheta_apply (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ)
    (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ) (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ)
    (Θbb : (Fin N → ℝ) → Matrix Kb Kb ℝ) (x : Fin N → ℝ) :
    ribaucourSchurTheta Θaa Θab Θba Θbb x = Θbb x - Θba x * (Θaa x)⁻¹ * Θab x := by rfl

/-- `{a}`-level Schur-reduced column potential
`φ_b^{\{a\}} = φ_b - Θ_{ba} (Θ_{aa}⁻¹ φ_a)`. -/
noncomputable def ribaucourSchurPhi (φa : (Fin N → ℝ) → Ka → ℝ) (φb : (Fin N → ℝ) → Kb → ℝ)
    (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ) (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ)
    (x : Fin N → ℝ) : Kb → ℝ :=
  φb x - Θba x *ᵥ ((Θaa x)⁻¹ *ᵥ φa x)

/-- Definitional unfolding of `ribaucourSchurPhi`. -/
theorem ribaucourSchurPhi_def (φa : (Fin N → ℝ) → Ka → ℝ) (φb : (Fin N → ℝ) → Kb → ℝ)
    (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ) (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ)
    (x : Fin N → ℝ) :
    ribaucourSchurPhi φa φb Θaa Θba x = φb x - Θba x *ᵥ ((Θaa x)⁻¹ *ᵥ φa x) := by rfl

/-- Pointwise evaluation of `ribaucourSchurPhi`. -/
@[simp, grind =]
theorem ribaucourSchurPhi_apply (φa : (Fin N → ℝ) → Ka → ℝ) (φb : (Fin N → ℝ) → Kb → ℝ)
    (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ) (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ)
    (x : Fin N → ℝ) :
    ribaucourSchurPhi φa φb Θaa Θba x = φb x - Θba x *ᵥ ((Θaa x)⁻¹ *ᵥ φa x) := by rfl

/-- `{a}`-level Schur-reduced position potential:
`χ_b^{\{a\}} q = χ_b q - ∑ p, (Θ_{aa}⁻¹ Θ_{ab})_{pq} * χ_a p`. -/
noncomputable def ribaucourSchurChi (χa : (Fin N → ℝ) → Ka → ℝ) (χb : (Fin N → ℝ) → Kb → ℝ)
    (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ) (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ)
    (x : Fin N → ℝ) (q : Kb) : ℝ :=
  χb x q - ∑ p : Ka, ((Θaa x)⁻¹ * Θab x) p q * χa x p

/-- Definitional unfolding of `ribaucourSchurChi`. -/
theorem ribaucourSchurChi_def (χa : (Fin N → ℝ) → Ka → ℝ) (χb : (Fin N → ℝ) → Kb → ℝ)
    (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ) (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ) (x : Fin N → ℝ)
    (q : Kb) : ribaucourSchurChi χa χb Θaa Θab x q =
      χb x q - ∑ p : Ka, ((Θaa x)⁻¹ * Θab x) p q * χa x p := by rfl

/-- Pointwise evaluation of `ribaucourSchurChi`. -/
@[simp, grind =]
theorem ribaucourSchurChi_apply (χa : (Fin N → ℝ) → Ka → ℝ) (χb : (Fin N → ℝ) → Kb → ℝ)
    (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ) (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ) (x : Fin N → ℝ)
    (q : Kb) : ribaucourSchurChi χa χb Θaa Θab x q =
      χb x q - ∑ p : Ka, ((Θaa x)⁻¹ * Θab x) p q * χa x p := by rfl

/-- **Permutability of Ribaucour reduction constraints**:
if the block data on `Ka ⊕ Kb` satisfy all three Ribaucour reduction conditions on `U` and
`Θ_{aa}` is invertible on `U`, then the `{a}`-level Schur-reduced data `(X^{\{a\}}, r^{\{a\}},
Y^{b\{a\}}, Ω_b^{\{a\}}, Θ_{bb}^{\{a\}}, φ_b^{\{a\}}, χ_b^{\{a\}})` satisfy all three Ribaucour
reduction conditions on `U`. -/
theorem ribaucourPermutability_constraints_preserved {U : Set (Fin N → ℝ)}
    {r : (Fin N → ℝ) → E} {X : Fin N → (Fin N → ℝ) → E}
    {Ωa : (Fin N → ℝ) → Ka → E} {Ωb : (Fin N → ℝ) → Kb → E}
    {Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ} {Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ}
    {Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ} {Θbb : (Fin N → ℝ) → Matrix Kb Kb ℝ}
    {φa χa : (Fin N → ℝ) → Ka → ℝ} {φb χb : (Fin N → ℝ) → Kb → ℝ}
    (hΘaa_unit : ∀ x ∈ U, IsUnit (Θaa x))
    (hΘ_constr : IsRibaucourMatrixConstraintOn U (fun y ↦ Sum.elim (Ωa y) (Ωb y))
      (fun y ↦ Matrix.fromBlocks (Θaa y) (Θab y) (Θba y) (Θbb y)))
    (hφ_constr : IsRibaucourColConstraintOn U r (fun y ↦ Sum.elim (Ωa y) (Ωb y))
      (fun y ↦ Sum.elim (φa y) (φb y)) (fun y ↦ Sum.elim (χa y) (χb y))) :
    let Ya := ribaucourDualSol Ωa X; let Yb := ribaucourDualSol Ωb X
    let ra := fundamentalTransformR r Ωa Θaa φa; let Xa := fundamentalTransformX X Ωa Θaa Ya
    let Yb_a := ribaucourSchurY Ya Yb Θaa Θba; let Ωb_a := ribaucourSchurOmega Ωa Ωb Θaa Θab
    let Θbb_a := ribaucourSchurTheta Θaa Θab Θba Θbb
    let φb_a := ribaucourSchurPhi φa φb Θaa Θba; let χb_a := ribaucourSchurChi χa χb Θaa Θab
    (∀ i, ∀ x ∈ U, ∀ q : Kb, Yb_a i x q = ribaucourDualSol Ωb_a Xa i x q) ∧
    IsRibaucourMatrixConstraintOn U Ωb_a Θbb_a ∧
    IsRibaucourColConstraintOn U ra Ωb_a φb_a χb_a := by
  dsimp only
  have hΘc := (isRibaucourMatrixConstraintOn_iff _ _ _).mp hΘ_constr
  have hφc := (isRibaucourColConstraintOn_iff _ _ _ _ _).mp hφ_constr
  have h_aa : ∀ x ∈ U, ∀ p₁ p₂ : Ka, Θaa x p₂ p₁ + Θaa x p₁ p₂ = ⟪Ωa x p₁, Ωa x p₂⟫ :=
    fun x hx p₁ p₂ ↦ by simpa using hΘc (Sum.inl p₁) (Sum.inl p₂) x hx
  have h_ab : ∀ x ∈ U, ∀ (p : Ka) (q : Kb), Θba x q p + Θab x p q = ⟪Ωa x p, Ωb x q⟫ :=
    fun x hx p q ↦ by simpa using hΘc (Sum.inl p) (Sum.inr q) x hx
  have h_bb : ∀ x ∈ U, ∀ q₁ q₂ : Kb, Θbb x q₂ q₁ + Θbb x q₁ q₂ = ⟪Ωb x q₁, Ωb x q₂⟫ :=
    fun x hx q₁ q₂ ↦ by simpa using hΘc (Sum.inr q₁) (Sum.inr q₂) x hx
  have hM_mulVec : ∀ x ∈ U, ∀ q : Kb,
      Θaa x *ᵥ (fun p : Ka ↦ ((Θaa x)⁻¹ * Θab x) p q) = fun p ↦ Θab x p q := fun x hx q ↦ by
    ext a; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using
      congrFun (congrFun (inv_mul_cancel_left_unit (hΘaa_unit x hx) (Θab x)) a) q
  refine ⟨?_, (isRibaucourMatrixConstraintOn_iff _ _ _).mpr ?_,
    (isRibaucourColConstraintOn_iff _ _ _ _ _).mpr ?_⟩
  · intro i x hx q; let u : Ka → ℝ := (Θaa x)⁻¹ *ᵥ ribaucourDualSol Ωa X i x
    rw [ribaucourSchurY_apply, Pi.sub_apply, ribaucourDualSol_apply, ribaucourDualSol_apply,
      ribaucourSchurOmega_apply, fundamentalTransformX_apply]
    change ⟪Ωb x q, X i x⟫ - (Θba x *ᵥ u) q =
      ⟪Ωb x q - ∑ p, ((Θaa x)⁻¹ * Θab x) p q • Ωa x p, X i x - ∑ p, u p • Ωa x p⟫
    rw [schur_sub_inner_sub (h_aa x hx) (fun p ↦ h_ab x hx p q) (hM_mulVec x hx q),
      mulVec_inv_mulVec_cancel (hΘaa_unit x hx) _]
    simp only [Matrix.mulVec, dotProduct, ribaucourDualSol_apply]; ring
  · intro q₁ q₂ x hx; let Mcol : Kb → Ka → ℝ := fun q p ↦ ((Θaa x)⁻¹ * Θab x) p q
    have h1 : (Θba x * (Θaa x)⁻¹ * Θab x) q₂ q₁ = ∑ p : Ka, Θba x q₂ p * Mcol q₁ p := by
      rw [Matrix.mul_assoc]; rfl
    have h2 : (Θba x * (Θaa x)⁻¹ * Θab x) q₁ q₂ = ∑ p : Ka, Θba x q₁ p * Mcol q₂ p := by
      rw [Matrix.mul_assoc]; rfl
    rw [ribaucourSchurTheta_apply, Matrix.sub_apply, Matrix.sub_apply, h1, h2,
      ribaucourSchurOmega_apply, ribaucourSchurOmega_apply]
    change Θbb x q₂ q₁ - ∑ p, Θba x q₂ p * Mcol q₁ p +
        (Θbb x q₁ q₂ - ∑ p, Θba x q₁ p * Mcol q₂ p) =
      ⟪Ωb x q₁ - ∑ p, Mcol q₁ p • Ωa x p, Ωb x q₂ - ∑ p, Mcol q₂ p • Ωa x p⟫
    rw [schur_sub_inner_sub (h_aa x hx) (fun p ↦ h_ab x hx p q₁) (hM_mulVec x hx q₁),
      hM_mulVec x hx q₂, sub_add_sub_comm, h_bb x hx q₁ q₂]
    have hsum_ab : ∑ p : Ka, Mcol q₁ p * ⟪Ωa x p, Ωb x q₂⟫ =
        ∑ p : Ka, Mcol q₁ p * Θba x q₂ p + dotProduct (Mcol q₁) (fun p ↦ Θab x p q₂) := by
      simp only [dotProduct, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [← h_ab x hx p q₂]; ring
    rw [hsum_ab]; dsimp only [dotProduct, Mcol]; simp only [mul_comm (Θba x q₂ _)]; ring
  · intro q x hx; let Mcol : Ka → ℝ := fun p ↦ ((Θaa x)⁻¹ * Θab x) p q
    let w : Ka → ℝ := (Θaa x)⁻¹ *ᵥ φa x
    have hφr : φb x q = ⟪Ωb x q, r x⟫ - χb x q := by simpa using hφc (Sum.inr q) x hx
    rw [ribaucourSchurPhi_apply, ribaucourSchurOmega_apply, fundamentalTransformR_apply,
      ribaucourSchurChi_apply]
    change φb x q - (Θba x *ᵥ w) q =
      ⟪Ωb x q - ∑ p, Mcol p • Ωa x p, r x - ∑ p, w p • Ωa x p⟫ -
        (χb x q - ∑ p, Mcol p * χa x p)
    rw [schur_sub_inner_sub (h_aa x hx) (fun p ↦ h_ab x hx p q) (hM_mulVec x hx q),
      mulVec_inv_mulVec_cancel (hΘaa_unit x hx) _, hφr]
    have hsum_r : ∑ p : Ka, Mcol p * ⟪Ωa x p, r x⟫ =
        dotProduct Mcol (φa x) + ∑ p : Ka, Mcol p * χa x p := by
      simp only [dotProduct, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [show φa x p = ⟪Ωa x p, r x⟫ - χa x p by simpa using hφc (Sum.inl p) x hx]; ring
    rw [hsum_r]; simp only [Matrix.mulVec, dotProduct]; ring

/-- **`{a}`-level position-potential differential equation**:
`∂_i (χ_b^{\{a\}} q) = X^{\{a\},\circ}_i * Y^{*\{a\}}_{bi,q}` on `U`. -/
theorem ribaucourPermutability_chi_eq [Fintype Kb] {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {r : (Fin N → ℝ) → E} {X : Fin N → (Fin N → ℝ) → E}
    {Ystara : Fin N → (Fin N → ℝ) → Ka → ℝ} {Ystarb : Fin N → (Fin N → ℝ) → Kb → ℝ}
    {Ωa : (Fin N → ℝ) → Ka → E} {Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ}
    {Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ} {φa χa : (Fin N → ℝ) → Ka → ℝ}
    {χb : (Fin N → ℝ) → Kb → ℝ} (hΘaa_cd : ContDiffOn ℝ 1 Θaa U)
    (hΘab_cd : ContDiffOn ℝ 1 Θab U)
    (hΘaa_unit : ∀ y ∈ U, IsUnit (Θaa y)) (hχa_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ χa y p) U)
    (hχb_cd : ∀ q, ContDiffOn ℝ 1 (fun y ↦ χb y q) U)
    (hΘaa : IsMatrixPotentialOn U (ribaucourDualSol Ωa X) Ystara Θaa)
    (hΘab : IsMatrixPotentialOn U (ribaucourDualSol Ωa X) Ystarb Θab)
    (hΘaa_constr : IsRibaucourMatrixConstraintOn U Ωa Θaa)
    (hφa_constr : IsRibaucourColConstraintOn U r Ωa φa χa)
    (hχa : ∀ i p, ∀ x ∈ U,
      coordPartial (fun y ↦ χa y p) i x = ribaucourPosProj r X i x * Ystara i x p)
    (hχb : ∀ i q, ∀ x ∈ U,
      coordPartial (fun y ↦ χb y q) i x = ribaucourPosProj r X i x * Ystarb i x q)
    (i : Fin N) (q : Kb) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (fun y ↦ ribaucourSchurChi χa χb Θaa Θab y q) i x =
      ribaucourPosProj (fundamentalTransformR r Ωa Θaa φa)
          (fundamentalTransformX X Ωa Θaa (ribaucourDualSol Ωa X)) i x *
        ribaucourSchurYstar Ystara Ystarb Θaa Θab i x q := by
  have hM_cd := contDiffOn_matrix_mul_loc (contDiffOn_matrix_inv_loc hΘaa_cd hΘaa_unit) hΘab_cd
  have hsum_cd : ContDiffOn ℝ 1 (fun y ↦ ∑ p : Ka, ((Θaa y)⁻¹ * Θab y) p q * χa y p) U :=
    ContDiffOn.sum fun p _ ↦ (contDiffOn_matrix_entry_loc hM_cd p q).mul (hχa_cd p)
  rw [show (fun y ↦ ribaucourSchurChi χa χb Θaa Θab y q) =
        fun y ↦ χb y q - ∑ p : Ka, ((Θaa y)⁻¹ * Θab y) p q * χa y p by
      ext y; rw [ribaucourSchurChi_apply],
    coordPartial_sub ((hχb_cd q).differentiableAt_update hU le_rfl hx i)
      (hsum_cd.differentiableAt_update hU le_rfl hx i),
    show coordPartial (fun y ↦ ∑ p : Ka, ((Θaa y)⁻¹ * Θab y) p q * χa y p) i x =
        ∑ p : Ka, (coordPartial (fun y ↦ ((Θaa y)⁻¹ * Θab y) p q) i x * χa x p +
          ((Θaa x)⁻¹ * Θab x) p q * coordPartial (fun y ↦ χa y p) i x) by
      rw [coordPartial_def]; refine (HasDerivAt.fun_sum fun p _ ↦ ?_).deriv
      simpa [Function.update_eq_self] using
        (hasDerivAt_coordPartial_loc hU (contDiffOn_matrix_entry_loc hM_cd p q) hx i).fun_mul
          (hasDerivAt_coordPartial_loc hU (hχa_cd p) hx i),
    hχb i q x hx]
  have hterms : ∑ p : Ka, (coordPartial (fun y ↦ ((Θaa y)⁻¹ * Θab y) p q) i x * χa x p +
      ((Θaa x)⁻¹ * Θab x) p q * coordPartial (fun y ↦ χa y p) i x) =
      dotProduct (χa x) ((Θaa x)⁻¹ *ᵥ ribaucourDualSol Ωa X i x) *
        ribaucourSchurYstar Ystara Ystarb Θaa Θab i x q +
      ribaucourPosProj r X i x * (Ystara i x ᵥ* ((Θaa x)⁻¹ * Θab x)) q := by
    simp only [dotProduct, Matrix.vecMul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ ↦ ?_)
      (Finset.sum_congr rfl fun p _ ↦ by rw [hχa i p x hx]; ring)
    rw [coordPartial_inv_mul_entry hU hΘaa_cd hΘab_cd hΘaa_unit hΘaa hΘab i p q hx,
      ribaucourSchurYstar_apply]; simp only [Pi.sub_apply]; ring
  rw [hterms, ribaucourPosProj_transform i (hΘaa_unit x hx)
      (fun p₁ p₂ ↦ (isRibaucourMatrixConstraintOn_iff _ _ _).mp hΘaa_constr p₁ p₂ x hx)
      (fun p ↦ (isRibaucourColConstraintOn_iff _ _ _ _ _).mp hφa_constr p x hx),
    ribaucourSchurYstar_apply]; simp only [Pi.sub_apply]; ring

/-- **`{a}`-level Darboux PDEs and potentials** for Schur-reduced Ribaucour data on `U`. -/
theorem ribaucourPermutability_pdes [Fintype Kb] {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {X : Fin N → (Fin N → ℝ) → E} {h : Fin N → (Fin N → ℝ) → ℝ}
    {β : Fin N → Fin N → (Fin N → ℝ) → ℝ} {Ya : Fin N → (Fin N → ℝ) → Ka → ℝ}
    {Yb : Fin N → (Fin N → ℝ) → Kb → ℝ} {Ystara : Fin N → (Fin N → ℝ) → Ka → ℝ}
    {Ystarb : Fin N → (Fin N → ℝ) → Kb → ℝ} {Ωa : (Fin N → ℝ) → Ka → E}
    {Ωb : (Fin N → ℝ) → Kb → E} {Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ}
    {Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ} {Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ}
    {Θbb : (Fin N → ℝ) → Matrix Kb Kb ℝ} {φa : (Fin N → ℝ) → Ka → ℝ}
    {φb : (Fin N → ℝ) → Kb → ℝ} (hYa_cd : ∀ m p, ContDiffOn ℝ 1 (fun y ↦ Ya m y p) U)
    (hYb_cd : ∀ m q, ContDiffOn ℝ 1 (fun y ↦ Yb m y q) U)
    (hYsa_cd : ∀ m p, ContDiffOn ℝ 1 (fun y ↦ Ystara m y p) U)
    (hYsb_cd : ∀ m q, ContDiffOn ℝ 1 (fun y ↦ Ystarb m y q) U)
    (hΩa_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ Ωa y p) U)
    (hΩb_cd : ∀ q, ContDiffOn ℝ 1 (fun y ↦ Ωb y q) U)
    (hΘaa_cd : ContDiffOn ℝ 1 Θaa U) (hΘab_cd : ContDiffOn ℝ 1 Θab U)
    (hΘba_cd : ContDiffOn ℝ 1 Θba U) (hΘbb_cd : ContDiffOn ℝ 1 Θbb U)
    (hΘaa_unit : ∀ y ∈ U, IsUnit (Θaa y)) (hφa_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ φa y p) U)
    (hφb_cd : ∀ q, ContDiffOn ℝ 1 (fun y ↦ φb y q) U)
    (hYa_eq : ∀ m n, m ≠ n → ∀ p, ∀ y ∈ U,
      coordPartial (fun z ↦ Ya m z p) n y = β m n y * Ya n y p)
    (hYb_eq : ∀ m n, m ≠ n → ∀ q, ∀ y ∈ U,
      coordPartial (fun z ↦ Yb m z q) n y = β m n y * Yb n y q)
    (hYsa_eq : ∀ m n, m ≠ n → ∀ p, ∀ y ∈ U,
      coordPartial (fun z ↦ Ystara n z p) m y = β m n y * Ystara m y p)
    (hYsb_eq : ∀ m n, m ≠ n → ∀ q, ∀ y ∈ U,
      coordPartial (fun z ↦ Ystarb n z q) m y = β m n y * Ystarb m y q)
    (hΩa : IsVecPotentialOn U X Ystara Ωa) (hΩb : IsVecPotentialOn U X Ystarb Ωb)
    (hΘaa : IsMatrixPotentialOn U Ya Ystara Θaa) (hΘab : IsMatrixPotentialOn U Ya Ystarb Θab)
    (hΘba : IsMatrixPotentialOn U Yb Ystara Θba) (hΘbb : IsMatrixPotentialOn U Yb Ystarb Θbb)
    (hφa : IsColPotentialOn U Ya h φa) (hφb : IsColPotentialOn U Yb h φb) :
    let Xa := fundamentalTransformX X Ωa Θaa Ya
    let ha := fundamentalTransformH h Ystara Θaa φa
    let βa := fundRotationCoeff β Ya Ystara Θaa
    let Yb_a := ribaucourSchurY Ya Yb Θaa Θba
    let Ystarb_a := ribaucourSchurYstar Ystara Ystarb Θaa Θab
    let Ωb_a := ribaucourSchurOmega Ωa Ωb Θaa Θab
    let Θbb_a := ribaucourSchurTheta Θaa Θab Θba Θbb
    let φb_a := ribaucourSchurPhi φa φb Θaa Θba
    IsVecPotentialOn U Xa Ystarb_a Ωb_a ∧ IsMatrixPotentialOn U Yb_a Ystarb_a Θbb_a ∧
    IsColPotentialOn U Yb_a ha φb_a ∧
    (∀ m n, m ≠ n → ∀ q, ∀ y ∈ U,
      coordPartial (fun z ↦ Yb_a m z q) n y = βa m n y * Yb_a n y q) ∧
    (∀ m n, m ≠ n → ∀ q, ∀ y ∈ U,
      coordPartial (fun z ↦ Ystarb_a n z q) m y = βa m n y * Ystarb_a m y q) := by
  dsimp only
  have hinv_cd := contDiffOn_matrix_inv_loc hΘaa_cd hΘaa_unit
  have hM_cd := contDiffOn_matrix_mul_loc hinv_cd hΘab_cd
  have hM_deriv : ∀ i x, x ∈ U → coordPartial (fun y ↦ (Θaa y)⁻¹ * Θab y) i x =
      Matrix.of fun p q' ↦
        ((Θaa x)⁻¹ *ᵥ Ya i x) p * ribaucourSchurYstar Ystara Ystarb Θaa Θab i x q' := by
    intro i x hx; ext p q'
    rw [← coordPartial_matrix_apply_loc hU hM_cd hx i p q',
      coordPartial_inv_mul_entry hU hΘaa_cd hΘab_cd hΘaa_unit hΘaa hΘab i p q' hx,
      ribaucourSchurYstar_apply]; rfl
  refine ⟨(isVecPotentialOn_def _ _ _ _).mpr ?_, (isMatrixPotentialOn_def _ _ _ _).mpr ?_,
    (isColPotentialOn_def _ _ _ _).mpr ?_, ?_, ?_⟩
  · intro i q x hx
    rw [show (fun y ↦ ribaucourSchurOmega Ωa Ωb Θaa Θab y q) =
          fun y ↦ Ωb y q - ∑ p : Ka, ((Θaa y)⁻¹ * Θab y) p q • Ωa y p by
        ext y; rw [ribaucourSchurOmega_apply],
      coordPartial_sub ((hΩb_cd q).differentiableAt_update hU le_rfl hx i)
        ((ContDiffOn.sum fun p _ ↦
          (contDiffOn_matrix_entry_loc hM_cd p q).smul (hΩa_cd p)).differentiableAt_update
          hU le_rfl hx i),
      coordPartial_sum_smul_loc hU (fun p ↦ contDiffOn_matrix_entry_loc hM_cd p q) hΩa_cd hx i,
      (isVecPotentialOn_def U X Ystarb Ωb).mp hΩb i q x hx, Finset.sum_add_distrib]
    have h1 : ∑ p : Ka, coordPartial (fun y ↦ ((Θaa y)⁻¹ * Θab y) p q) i x • Ωa x p =
        ribaucourSchurYstar Ystara Ystarb Θaa Θab i x q •
          ∑ p : Ka, ((Θaa x)⁻¹ *ᵥ Ya i x) p • Ωa x p := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [coordPartial_inv_mul_entry hU hΘaa_cd hΘab_cd hΘaa_unit hΘaa hΘab i p q hx,
        ribaucourSchurYstar_apply, mul_comm, ← smul_smul]; rfl
    have h2 : ∑ p : Ka, ((Θaa x)⁻¹ * Θab x) p q • coordPartial (fun y ↦ Ωa y p) i x =
        (Ystara i x ᵥ* ((Θaa x)⁻¹ * Θab x)) q • X i x := by
      simp only [Matrix.vecMul, dotProduct, Finset.sum_smul]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [(isVecPotentialOn_def U X Ystara Ωa).mp hΩa i p x hx, smul_smul, mul_comm]
    rw [h1, h2, ribaucourSchurYstar_apply, fundamentalTransformX_apply]; simp only [Pi.sub_apply]
    module
  · intro i x hx; ext r₁ q
    have hΘbba_cd : ContDiffOn ℝ 1 (ribaucourSchurTheta Θaa Θab Θba Θbb) U :=
      (hΘbb_cd.sub (contDiffOn_matrix_mul_loc hΘba_cd hM_cd)).congr fun y _ ↦ by
        rw [ribaucourSchurTheta_apply, Matrix.mul_assoc]
    rw [← coordPartial_matrix_apply_loc hU hΘbba_cd hx i r₁ q,
      show (fun y ↦ ribaucourSchurTheta Θaa Θab Θba Θbb y r₁ q) =
          fun y ↦ Θbb y r₁ q - (Θba y * ((Θaa y)⁻¹ * Θab y)) r₁ q by
        ext y; rw [ribaucourSchurTheta_apply, Matrix.sub_apply, Matrix.mul_assoc],
      coordPartial_sub ((contDiffOn_matrix_entry_loc hΘbb_cd r₁ q).differentiableAt_update
        hU le_rfl hx i) ((contDiffOn_matrix_entry_loc (contDiffOn_matrix_mul_loc hΘba_cd hM_cd)
        r₁ q).differentiableAt_update hU le_rfl hx i),
      coordPartial_matrix_apply_loc hU hΘbb_cd hx i r₁ q,
      coordPartial_matrix_apply_loc hU (contDiffOn_matrix_mul_loc hΘba_cd hM_cd) hx i r₁ q,
      coordPartial_matrix_mul (hΘba_cd.differentiableAt_update hU le_rfl hx i)
        (hM_cd.differentiableAt_update hU le_rfl hx i),
      (isMatrixPotentialOn_def U Yb Ystarb Θbb).mp hΘbb i x hx,
      (isMatrixPotentialOn_def U Yb Ystara Θba).mp hΘba i x hx,
      hM_deriv i x hx, outer_mul_eq, Matrix.add_apply, mat_mul_outer_apply]
    simp only [Matrix.of_apply, ribaucourSchurY_apply, ribaucourSchurYstar_apply, Pi.sub_apply]
    ring
  · intro i q x hx
    have hu_cd := fun p ↦ contDiffOn_mulVec_apply_loc hinv_cd hφa_cd p
    rw [show (fun y ↦ ribaucourSchurPhi φa φb Θaa Θba y q) =
          fun y ↦ φb y q - (Θba y *ᵥ ((Θaa y)⁻¹ *ᵥ φa y)) q by
        ext y; rw [ribaucourSchurPhi_apply, Pi.sub_apply],
      coordPartial_sub ((hφb_cd q).differentiableAt_update hU le_rfl hx i)
        ((contDiffOn_mulVec_apply_loc hΘba_cd hu_cd q).differentiableAt_update hU le_rfl hx i),
      coordPartial_mulVec_apply_loc hU hΘba_cd hu_cd hx i q,
      (isColPotentialOn_def U Yb h φb).mp hφb i q x hx,
      (isMatrixPotentialOn_def U Yb Ystara Θba).mp hΘba i x hx, outer_mulVec, Pi.smul_apply,
      smul_eq_mul,
      show (Θba x *ᵥ fun l ↦ coordPartial (fun y ↦ ((Θaa y)⁻¹ *ᵥ φa y) l) i x) q =
          fundamentalTransformH h Ystara Θaa φa i x * (Θba x *ᵥ ((Θaa x)⁻¹ *ᵥ Ya i x)) q by
        change ∑ l : Ka, Θba x q l * coordPartial (fun y ↦ ((Θaa y)⁻¹ *ᵥ φa y) l) i x =
          fundamentalTransformH h Ystara Θaa φa i x *
            ∑ l : Ka, Θba x q l * ((Θaa x)⁻¹ *ᵥ Ya i x) l
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by
          rw [coordPartial_inv_mulVec_phi_loc hU hΘaa_cd hΘaa_unit hφa_cd hΘaa hφa i l hx]; ring,
      fundamentalTransformH_apply, ribaucourSchurY_apply]; simp only [Pi.sub_apply]; ring
  · intro m n hmn q y hy
    have hu_cd := fun p ↦ contDiffOn_mulVec_apply_loc hinv_cd (hYa_cd m) p
    rw [show (fun z ↦ ribaucourSchurY Ya Yb Θaa Θba m z q) =
          fun z ↦ Yb m z q - (Θba z *ᵥ ((Θaa z)⁻¹ *ᵥ Ya m z)) q by
        ext z; rw [ribaucourSchurY_apply, Pi.sub_apply],
      coordPartial_sub ((hYb_cd m q).differentiableAt_update hU le_rfl hy n)
        ((contDiffOn_mulVec_apply_loc hΘba_cd hu_cd q).differentiableAt_update hU le_rfl hy n),
      coordPartial_mulVec_apply_loc hU hΘba_cd hu_cd hy n q, hYb_eq m n hmn q y hy,
      (isMatrixPotentialOn_def U Yb Ystara Θba).mp hΘba n y hy, outer_mulVec, Pi.smul_apply,
      smul_eq_mul,
      show (Θba y *ᵥ fun l ↦ coordPartial (fun z ↦ ((Θaa z)⁻¹ *ᵥ Ya m z) l) n y) q =
          fundRotationCoeff β Ya Ystara Θaa m n y * (Θba y *ᵥ ((Θaa y)⁻¹ *ᵥ Ya n y)) q by
        change ∑ l : Ka, Θba y q l * coordPartial (fun z ↦ ((Θaa z)⁻¹ *ᵥ Ya m z) l) n y =
          fundRotationCoeff β Ya Ystara Θaa m n y *
            ∑ l : Ka, Θba y q l * ((Θaa y)⁻¹ *ᵥ Ya n y) l
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hsol := fundLinearSol_eq hU hYa_cd hΘaa_cd hΘaa_unit hΘaa hYa_eq hmn l hy
        simp only [fundLinearSol_apply] at hsol; rw [hsol]; ring,
      fundRotationCoeff_apply, ribaucourSchurY_apply]; simp only [Pi.sub_apply]; ring
  · intro m n hmn q y hy
    rw [show (fun z ↦ ribaucourSchurYstar Ystara Ystarb Θaa Θab n z q) =
          fun z ↦ Ystarb n z q - (Ystara n z ᵥ* ((Θaa z)⁻¹ * Θab z)) q by
        ext z; rw [ribaucourSchurYstar_apply, Pi.sub_apply],
      coordPartial_sub ((hYsb_cd n q).differentiableAt_update hU le_rfl hy m)
        ((contDiffOn_vecMul_apply_loc (hYsa_cd n) hM_cd q).differentiableAt_update
          hU le_rfl hy m),
      coordPartial_vecMul_apply_loc hU (hYsa_cd n) hM_cd hy m q, hYsb_eq m n hmn q y hy,
      hM_deriv m y hy, vecMul_outer_apply,
      show ((fun k ↦ coordPartial (fun z ↦ Ystara n z k) m y) ᵥ* ((Θaa y)⁻¹ * Θab y)) q =
          β m n y * (Ystara m y ᵥ* ((Θaa y)⁻¹ * Θab y)) q by
        simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hYsa_eq m n hmn k y hy, mul_assoc],
      fundRotationCoeff_apply, ribaucourSchurYstar_apply]; simp only [Pi.sub_apply]; ring

/-- Invertibility of a `2 × 2` block matrix from invertibility of its `(1,1)` block and its
`(1,1)` Schur complement. -/
theorem isUnit_fromBlocks_of_schur [Fintype Kb] [DecidableEq Kb] {A : Matrix Ka Ka ℝ}
    (B : Matrix Ka Kb ℝ) (C : Matrix Kb Ka ℝ) {D : Matrix Kb Kb ℝ}
    (hA : IsUnit A) (hS : IsUnit (D - C * A⁻¹ * B)) : IsUnit (Matrix.fromBlocks A B C D) := by
  let S := D - C * A⁻¹ * B
  let M := Matrix.fromBlocks A B C D
  let Minv :=
    Matrix.fromBlocks (A⁻¹ + A⁻¹ * B * S⁻¹ * C * A⁻¹) (-(A⁻¹ * B * S⁻¹))
      (-(S⁻¹ * C * A⁻¹)) S⁻¹
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hAA' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  have hSS' : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  refine ⟨⟨M, Minv, ?_, ?_⟩, rfl⟩
  · dsimp [M, Minv]; rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]; congr 1
    · simp only [Matrix.mul_add, Matrix.mul_neg, ← Matrix.mul_assoc, hAA, Matrix.one_mul]; abel
    · simp only [Matrix.mul_neg, ← Matrix.mul_assoc, hAA, Matrix.one_mul, neg_add_cancel]
    · rw [show C * (A⁻¹ + A⁻¹ * B * S⁻¹ * C * A⁻¹) + D * -(S⁻¹ * C * A⁻¹) =
          C * A⁻¹ - S * S⁻¹ * C * A⁻¹ by
        simp only [S, Matrix.mul_add, Matrix.mul_neg, Matrix.sub_mul, ← Matrix.mul_assoc]; abel,
        hSS, Matrix.one_mul, sub_self]
    · rw [show C * -(A⁻¹ * B * S⁻¹) + D * S⁻¹ = S * S⁻¹ by
        simp only [S, Matrix.mul_neg, Matrix.sub_mul, ← Matrix.mul_assoc]; abel, hSS]
  · dsimp [M, Minv]; rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]; congr 1
    · rw [Matrix.add_mul, Matrix.neg_mul, hAA', Matrix.mul_assoc _ A⁻¹ A, hAA', Matrix.mul_one]
      abel
    · rw [show (A⁻¹ + A⁻¹ * B * S⁻¹ * C * A⁻¹) * B + -(A⁻¹ * B * S⁻¹) * D =
          A⁻¹ * B - A⁻¹ * B * S⁻¹ * S by
        simp only [S, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_sub, ← Matrix.mul_assoc]; abel,
        Matrix.mul_assoc _ S⁻¹ S, hSS', Matrix.mul_one, sub_self]
    · rw [Matrix.neg_mul, Matrix.mul_assoc (S⁻¹ * C) A⁻¹ A, hAA', Matrix.mul_one, neg_add_cancel]
    · rw [show -(S⁻¹ * C * A⁻¹) * B + S⁻¹ * D = S⁻¹ * S by
        simp only [S, Matrix.neg_mul, Matrix.mul_sub, ← Matrix.mul_assoc]; abel, hSS']

/-- Equivalence between the iterated two-step vectorial transform `r^{\{a,b\}}` and the
simultaneous `Ka ⊕ Kb` vectorial fundamental transform. -/
theorem fundamentalTransformR_fromBlocks_eq [Fintype Kb] [DecidableEq Kb] {r : (Fin N → ℝ) → E}
    {Ωa : (Fin N → ℝ) → Ka → E} {Ωb : (Fin N → ℝ) → Kb → E}
    {Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ} {Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ}
    {Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ} {Θbb : (Fin N → ℝ) → Matrix Kb Kb ℝ}
    {φa : (Fin N → ℝ) → Ka → ℝ} {φb : (Fin N → ℝ) → Kb → ℝ} {x : Fin N → ℝ}
    (hΘaa : IsUnit (Θaa x)) (hΘbb_a : IsUnit (ribaucourSchurTheta Θaa Θab Θba Θbb x)) :
    let ra := fundamentalTransformR r Ωa Θaa φa; let Ωb_a := ribaucourSchurOmega Ωa Ωb Θaa Θab
    let Θbb_a := ribaucourSchurTheta Θaa Θab Θba Θbb; let φb_a := ribaucourSchurPhi φa φb Θaa Θba
    fundamentalTransformR ra Ωb_a Θbb_a φb_a x =
      fundamentalTransformR r (fun y ↦ Sum.elim (Ωa y) (Ωb y))
        (fun y ↦ Matrix.fromBlocks (Θaa y) (Θab y) (Θba y) (Θbb y))
        (fun y ↦ Sum.elim (φa y) (φb y)) x := by
  dsimp only; let S := Θbb x - Θba x * (Θaa x)⁻¹ * Θab x
  let M : Matrix (Ka ⊕ Kb) (Ka ⊕ Kb) ℝ := Matrix.fromBlocks (Θaa x) (Θab x) (Θba x) (Θbb x)
  have hM := isUnit_fromBlocks_of_schur (Θab x) (Θba x) hΘaa hΘbb_a
  let v₁ := (Θaa x)⁻¹ *ᵥ φa x; let v₂ := S⁻¹ *ᵥ (φb x - Θba x *ᵥ v₁)
  let u : Ka ⊕ Kb → ℝ := Sum.elim (v₁ - ((Θaa x)⁻¹ * Θab x) *ᵥ v₂) v₂
  have hMu : M *ᵥ u = Sum.elim (φa x) (φb x) := by
    have hΘv₁ : Θaa x *ᵥ v₁ = φa x := mulVec_inv_mulVec_cancel hΘaa (φa x)
    have hSv₂ : S *ᵥ v₂ = φb x - Θba x *ᵥ v₁ :=
      mulVec_inv_mulVec_cancel (by simpa [S, ribaucourSchurTheta_apply] using hΘbb_a) _
    have hΘM := inv_mul_cancel_left_unit hΘaa (Θab x)
    ext s; rcases s with p | q
    · change (M *ᵥ u) (Sum.inl p) = φa x p
      rw [Matrix.fromBlocks_mulVec]; change (Θaa x *ᵥ (v₁ - ((Θaa x)⁻¹ * Θab x) *ᵥ v₂) +
        Θab x *ᵥ v₂) p = φa x p
      simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hΘM, sub_add_cancel, hΘv₁]
    · change (M *ᵥ u) (Sum.inr q) = φb x q
      rw [Matrix.fromBlocks_mulVec]; change (Θba x *ᵥ (v₁ - ((Θaa x)⁻¹ * Θab x) *ᵥ v₂) +
        Θbb x *ᵥ v₂) q = φb x q
      rw [show (Θba x *ᵥ (v₁ - ((Θaa x)⁻¹ * Θab x) *ᵥ v₂) + Θbb x *ᵥ v₂) q =
          (Θba x *ᵥ v₁ + S *ᵥ v₂) q by
        simp only [S, Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_assoc, Pi.add_apply, Pi.sub_apply]; ring, hSv₂]; simp
  have hinv_u : M⁻¹ *ᵥ Sum.elim (φa x) (φb x) = u := by
    rw [← hMu, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM), Matrix.one_mulVec]
  rw [fundamentalTransformR_apply, fundamentalTransformR_apply, fundamentalTransformR_apply]
  change (r x - ∑ p : Ka, v₁ p • Ωa x p) -
      ∑ q : Kb, v₂ q • (Ωb x q - ∑ p : Ka, ((Θaa x)⁻¹ * Θab x) p q • Ωa x p) =
    r x - ∑ s : Ka ⊕ Kb, (M⁻¹ *ᵥ Sum.elim (φa x) (φb x)) s • Sum.elim (Ωa x) (Ωb x) s
  rw [hinv_u, Fintype.sum_sum_type]
  simp only [u, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, sub_smul, smul_sub,
    Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
  rw [show ∑ p : Ka, (((Θaa x)⁻¹ * Θab x) *ᵥ v₂) p • Ωa x p =
      ∑ q : Kb, ∑ p : Ka, (v₂ q * ((Θaa x)⁻¹ * Θab x) p q) • Ωa x p by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]]; abel

/-- **Full permutability theorem for vectorial Ribaucour transformations**:
under block splitting `Ka ⊕ Kb`, the `{a}`-level Schur-reduced data satisfy all Ribaucour PDEs and
constraints (including `∂_i χ_b^{\{a\}} = X^{\{a\},\circ}_i * Y^{*\{a\}}_{bi}`), the iterated
two-step transform `r^{\{a,b\}}` equals the simultaneous `(Ka ⊕ Kb)` Ribaucour transform on `U`,
and `r^{\{a,b\}}` is an orthogonal conjugate net on `U`. -/
theorem ribaucourPermutability_isOrthogonalConjugateNetOn [Fintype Kb] [DecidableEq Kb]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {r : (Fin N → ℝ) → E} {X : Fin N → (Fin N → ℝ) → E}
    {h : Fin N → (Fin N → ℝ) → ℝ} {β : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    {Ystara : Fin N → (Fin N → ℝ) → Ka → ℝ} {Ystarb : Fin N → (Fin N → ℝ) → Kb → ℝ}
    {Ωa : (Fin N → ℝ) → Ka → E} {Ωb : (Fin N → ℝ) → Kb → E}
    {Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ} {Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ}
    {Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ} {Θbb : (Fin N → ℝ) → Matrix Kb Kb ℝ}
    {φa χa : (Fin N → ℝ) → Ka → ℝ} {φb χb : (Fin N → ℝ) → Kb → ℝ}
    (hr : ContDiffOn ℝ 3 r U) (hX : ∀ m, ContDiffOn ℝ 1 (X m) U)
    (hh : ∀ m, ContDiffOn ℝ 2 (h m) U) (hβ : ∀ m n, m ≠ n → ContDiffOn ℝ 1 (β m n) U)
    (hYsa : ∀ m p, ContDiffOn ℝ 2 (fun y ↦ Ystara m y p) U)
    (hYsb : ∀ m q, ContDiffOn ℝ 2 (fun y ↦ Ystarb m y q) U)
    (hΩa_cd : ∀ p, ContDiffOn ℝ 3 (fun y ↦ Ωa y p) U)
    (hΩb_cd : ∀ q, ContDiffOn ℝ 3 (fun y ↦ Ωb y q) U)
    (hΘaa_cd : ContDiffOn ℝ 3 Θaa U) (hΘab_cd : ContDiffOn ℝ 3 Θab U)
    (hΘba_cd : ContDiffOn ℝ 3 Θba U) (hΘbb_cd : ContDiffOn ℝ 3 Θbb U)
    (hΘaa_unit : ∀ y ∈ U, IsUnit (Θaa y))
    (hΘbb_a_unit : ∀ y ∈ U, IsUnit (ribaucourSchurTheta Θaa Θab Θba Θbb y))
    (hφa_cd : ∀ p, ContDiffOn ℝ 3 (fun y ↦ φa y p) U)
    (hφb_cd : ∀ q, ContDiffOn ℝ 3 (fun y ↦ φb y q) U)
    (hχa_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ χa y p) U)
    (hχb_cd : ∀ q, ContDiffOn ℝ 1 (fun y ↦ χb y q) U)
    (hrX : ∀ m, ∀ y ∈ U, coordPartial r m y = h m y • X m y)
    (hX_eq : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (X m) n y = β m n y • X n y)
    (hh_eq : ∀ m n, m ≠ n → ∀ y ∈ U, coordPartial (h n) m y = β m n y * h m y)
    (hβ_eq : ∀ m n s, m ≠ n → n ≠ s → m ≠ s → ∀ y ∈ U,
      coordPartial (β m n) s y = β m s y * β s n y)
    (hYsa_eq : ∀ m n, m ≠ n → ∀ p, ∀ y ∈ U,
      coordPartial (fun z ↦ Ystara n z p) m y = β m n y * Ystara m y p)
    (hYsb_eq : ∀ m n, m ≠ n → ∀ q, ∀ y ∈ U,
      coordPartial (fun z ↦ Ystarb n z q) m y = β m n y * Ystarb m y q)
    (hh_ne : ∀ m, ∀ y ∈ U, h m y ≠ 0)
    (horth : ∀ m n, m ≠ n → ∀ y ∈ U, ⟪coordPartial r m y, coordPartial r n y⟫ = 0)
    (hΩa : IsVecPotentialOn U X Ystara Ωa) (hΩb : IsVecPotentialOn U X Ystarb Ωb)
    (hΘaa : IsMatrixPotentialOn U (ribaucourDualSol Ωa X) Ystara Θaa)
    (hΘab : IsMatrixPotentialOn U (ribaucourDualSol Ωa X) Ystarb Θab)
    (hΘba : IsMatrixPotentialOn U (ribaucourDualSol Ωb X) Ystara Θba)
    (hΘbb : IsMatrixPotentialOn U (ribaucourDualSol Ωb X) Ystarb Θbb)
    (hφa : IsColPotentialOn U (ribaucourDualSol Ωa X) h φa)
    (hφb : IsColPotentialOn U (ribaucourDualSol Ωb X) h φb)
    (hΘ_constr : IsRibaucourMatrixConstraintOn U (fun y ↦ Sum.elim (Ωa y) (Ωb y))
      (fun y ↦ Matrix.fromBlocks (Θaa y) (Θab y) (Θba y) (Θbb y)))
    (hφ_constr : IsRibaucourColConstraintOn U r (fun y ↦ Sum.elim (Ωa y) (Ωb y))
      (fun y ↦ Sum.elim (φa y) (φb y)) (fun y ↦ Sum.elim (χa y) (χb y)))
    (hχa : ∀ i p, ∀ x ∈ U,
      coordPartial (fun y ↦ χa y p) i x = ribaucourPosProj r X i x * Ystara i x p)
    (hχb : ∀ i q, ∀ x ∈ U,
      coordPartial (fun y ↦ χb y q) i x = ribaucourPosProj r X i x * Ystarb i x q)
    (hha_ne : ∀ m, ∀ y ∈ U, fundamentalTransformH h Ystara Θaa φa m y ≠ 0)
    (hhab_ne : ∀ m, ∀ y ∈ U,
      fundamentalTransformH (fundamentalTransformH h Ystara Θaa φa)
        (ribaucourSchurYstar Ystara Ystarb Θaa Θab)
        (ribaucourSchurTheta Θaa Θab Θba Θbb) (ribaucourSchurPhi φa φb Θaa Θba) m y ≠ 0) :
    let Ya := ribaucourDualSol Ωa X; let ra := fundamentalTransformR r Ωa Θaa φa
    let ha := fundamentalTransformH h Ystara Θaa φa
    let Xa := fundamentalTransformX X Ωa Θaa Ya
    let Ystarb_a := ribaucourSchurYstar Ystara Ystarb Θaa Θab
    let Ωb_a := ribaucourSchurOmega Ωa Ωb Θaa Θab
    let Θbb_a := ribaucourSchurTheta Θaa Θab Θba Θbb
    let φb_a := ribaucourSchurPhi φa φb Θaa Θba; let χb_a := ribaucourSchurChi χa χb Θaa Θab
    let r_ab := fundamentalTransformR ra Ωb_a Θbb_a φb_a
    let h_ab := fundamentalTransformH ha Ystarb_a Θbb_a φb_a
    IsOrthogonalConjugateNetOn r_ab U (fun i j x ↦ coordPartial (h_ab i) j x / h_ab i x) ∧
    (∀ x ∈ U, r_ab x = fundamentalTransformR r (fun y ↦ Sum.elim (Ωa y) (Ωb y))
      (fun y ↦ Matrix.fromBlocks (Θaa y) (Θab y) (Θba y) (Θbb y))
      (fun y ↦ Sum.elim (φa y) (φb y)) x) ∧
    (∀ i q, ∀ x ∈ U, coordPartial (fun y ↦ χb_a y q) i x =
      ribaucourPosProj ra Xa i x * Ystarb_a i x q) := by
  dsimp only
  have hΘaa1 := hΘaa_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hΘab1 := hΘab_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hΩa1 := fun p ↦ (hΩa_cd p).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hΩb1 := fun q ↦ (hΩb_cd q).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hYsa1 := fun m p ↦ (hYsa m p).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hΘc := (isRibaucourMatrixConstraintOn_iff _ _ _).mp hΘ_constr
  have hφc := (isRibaucourColConstraintOn_iff _ _ _ _ _).mp hφ_constr
  have hΘaa_constr : IsRibaucourMatrixConstraintOn U Ωa Θaa :=
    (isRibaucourMatrixConstraintOn_iff _ _ _).mpr fun p₁ p₂ x hx ↦ by
      simpa using hΘc (Sum.inl p₁) (Sum.inl p₂) x hx
  have hφa_constr : IsRibaucourColConstraintOn U r Ωa φa χa :=
    (isRibaucourColConstraintOn_iff _ _ _ _ _).mpr fun p x hx ↦ by
      simpa using hφc (Sum.inl p) x hx
  obtain ⟨hra_orth, _, _, hra_part, hXa_part, hha_part, hβa_part⟩ :=
    ribaucourTransform_isOrthogonalConjugateNetOn hU hr hX hh hβ hYsa hΩa_cd hΘaa_cd hΘaa_unit
      hφa_cd hrX hX_eq hh_eq hβ_eq hYsa_eq hh_ne horth hΩa hΘaa hφa hΘaa_constr hha_ne
  obtain ⟨hYba_eq_dual, hΘbb_a_constr, _⟩ :=
    ribaucourPermutability_constraints_preserved (X := X) hΘaa_unit hΘ_constr hφ_constr
  have hYa_cd : ∀ m p, ContDiffOn ℝ 1 (fun y ↦ ribaucourDualSol Ωa X m y p) U := fun m p ↦
    ((hΩa1 p).inner ℝ (hX m)).congr fun y _ ↦ by rw [ribaucourDualSol_apply]
  have hYb_cd : ∀ m q, ContDiffOn ℝ 1 (fun y ↦ ribaucourDualSol Ωb X m y q) U := fun m q ↦
    ((hΩb1 q).inner ℝ (hX m)).congr fun y _ ↦ by rw [ribaucourDualSol_apply]
  obtain ⟨hΩb_a, hΘbb_a, hφb_a, _, hYsba_eq⟩ :=
    ribaucourPermutability_pdes hU hYa_cd hYb_cd hYsa1 (fun m q ↦ (hYsb m q).of_le (by norm_num))
      hΩa1 hΩb1 hΘaa1 hΘab1 (hΘba_cd.of_le (by norm_num)) (hΘbb_cd.of_le (by norm_num)) hΘaa_unit
      (fun p ↦ (hφa_cd p).of_le (by norm_num)) (fun q ↦ (hφb_cd q).of_le (by norm_num))
      (fun m n hmn p y hy ↦
        ribaucourDualSol_linear hU hΩa1 hX hrX hh_ne horth hΩa hX_eq hmn p hy)
      (fun m n hmn q y hy ↦
        ribaucourDualSol_linear hU hΩb1 hX hrX hh_ne horth hΩb hX_eq hmn q hy)
      hYsa_eq hYsb_eq hΩa hΩb hΘaa hΘab hΘba hΘbb hφa hφb
  have hinv3 := contDiffOn_matrix_inv_loc hΘaa_cd hΘaa_unit
  have hinv1 := hinv3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hM3 := contDiffOn_matrix_mul_loc hinv3 hΘab_cd
  obtain ⟨hrab_orth, _⟩ := ribaucourTransform_isOrthogonalConjugateNetOn hU
    (contDiffOn_fundR_loc hr hΩa_cd hΘaa_cd hΘaa_unit hφa_cd)
    (fun m ↦ ((hX m).sub (ContDiffOn.sum fun p _ ↦
      (contDiffOn_mulVec_apply_loc hinv1 (hYa_cd m) p).smul (hΩa1 p))).congr fun y _ ↦ by
      rw [fundamentalTransformX_apply]; rfl)
    (fun m ↦ ((hh m).sub (ContDiffOn.sum fun p _ ↦ (hYsa m p).mul (contDiffOn_mulVec_apply_loc
      (hinv3.of_le (by norm_num)) (fun l ↦ (hφa_cd l).of_le (by norm_num)) p))).congr
      fun y _ ↦ by rw [fundamentalTransformH_apply]; rfl)
    (fun m n hmn ↦ ((hβ m n hmn).sub (ContDiffOn.sum fun p _ ↦ (hYsa1 n p).mul
      (contDiffOn_mulVec_apply_loc hinv1 (hYa_cd m) p))).congr fun y _ ↦ by
      rw [fundRotationCoeff_apply]; rfl)
    (fun m q ↦ ((hYsb m q).sub (contDiffOn_vecMul_apply_loc (fun p ↦ hYsa m p)
      (hM3.of_le (by norm_num)) q)).congr fun y _ ↦ by rw [ribaucourSchurYstar_apply]; rfl)
    (fun q ↦ ((hΩb_cd q).sub (ContDiffOn.sum fun p _ ↦
      (contDiffOn_matrix_entry_loc hM3 p q).smul (hΩa_cd p))).congr fun y _ ↦ by
      rw [ribaucourSchurOmega_apply]; rfl)
    ((hΘbb_cd.sub (contDiffOn_matrix_mul_loc hΘba_cd hM3)).congr fun y _ ↦ by
      rw [ribaucourSchurTheta_apply, Matrix.mul_assoc]) hΘbb_a_unit
    (fun q ↦ ((hφb_cd q).sub (contDiffOn_mulVec_apply_loc hΘba_cd
      (fun p ↦ contDiffOn_mulVec_apply_loc hinv3 hφa_cd p) q)).congr fun y _ ↦ by
      rw [ribaucourSchurPhi_apply]; rfl)
    hra_part hXa_part hha_part hβa_part hYsba_eq hha_ne (fun _ _ hmn _ hy ↦ hra_orth.orth hmn hy)
    hΩb_a
    ((isMatrixPotentialOn_def _ _ _ _).mpr fun i x hx ↦ by
      rw [(isMatrixPotentialOn_def _ _ _ _).mp hΘbb_a i x hx]; ext p q
      simp only [Matrix.of_apply, hYba_eq_dual i x hx p])
    ((isColPotentialOn_def _ _ _ _).mpr fun i q x hx ↦ by
      rw [(isColPotentialOn_def _ _ _ _).mp hφb_a i q x hx, hYba_eq_dual i x hx q])
    hΘbb_a_constr hhab_ne
  exact ⟨hrab_orth, fun x hx ↦ fundamentalTransformR_fromBlocks_eq (hΘaa_unit x hx)
      (hΘbb_a_unit x hx),
    fun i q x hx ↦ ribaucourPermutability_chi_eq hU hΘaa1 hΘab1 hΘaa_unit hχa_cd hχb_cd
      hΘaa hΘab hΘaa_constr hφa_constr hχa hχb i q hx⟩

end RibaucourPermutability

end Papers.arxiv_2308_15959
