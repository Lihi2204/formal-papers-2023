/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Cummings, Sergio Da Silva, Megumi
   Harada, Jenna Rajchgot, "Gröbner geometry for regular nilpotent Hessenberg Schubert cells",
   arXiv:2305.19335, https://arxiv.org/abs/2305.19335, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107648. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19335.Defs

import Mathlib.Algebra.Polynomial.Roots

/-!
# Coordinates on Regular Nilpotent Hessenberg Schubert Cells

Formalization of Section 3 of Cummings--Da Silva--Harada--Rajchgot (`arXiv:2305.19335`):
relating Schubert cell coordinates $\Omega_w$ to the opposite-Borel $w_0$-patch via $\psi_w$,
showing $\psi_w$ commutes with inversion and maps $f^{w_0}_{v_w(k), v_w(\ell)}$ to $g^w_{k,\ell}$,
proving upper-unitriangular vanishing/unit entries of $\Omega_w^{-1} \mathsf{N} \Omega_w$,
characterizing non-empty intersections $\mathrm{Hess}(\mathsf{N}, h) \cap X^w_\circ$ and
circle-fixed points $\mathrm{Hess}(\mathsf{N}, h)^{\mathsf{S}}$, and verifying Examples 3.2
and 3.15 ($n = 4$, $w = 3421$).

## Main declarations

- `omegaGenGL_eq_map_psiMap_patchGenGL_mul_vPerm`: Remark 3.10, $\Omega_w = \psi_w((w_0 M) v_w)$.
- `cellToRevPatch`, `aeval_comp_psiMap`, `aeval_psiMap`, `eval_psiMap`,
  `omegaGL_mul_vPerm_inv_eq_patchGL_revPerm`: Remark 3.9 embedding
  $X^w_\circ \hookrightarrow \mathcal{N}_{w_0}$.
- `inv_map_psiMap_patchGenGL_mul_vPerm`, `coe_inv_omegaGenGL_eq_map_psiMap`: Lemma 3.11.
- `cellPoly_eq_psiMap_patchPoly`: Lemma 3.20, $g^w_{k,\ell} = \psi_w(f^{w_0}_{v_w(k), v_w(\ell)})$.
- `omegaGL_mul_permutationGL_inv_mem_upperUnitriangular`, `eval_cellPoly_of_w_le`,
  `eval_cellPoly_of_w_succ`, `cellPoly_eq_zero_of_vPerm_le`,
  `cellPoly_eq_one_of_vPerm_eq_succ`, `hessCellIdeal_eq_top_of_not_isHessPerm`.
- `sTorusGL_smul_omegaGL_smul_stdCompleteFlag`, `sTorusGL_smul_mem_bruhatCell_iff`,
  `nonempty_regNilpotentHess_inter_bruhatCell_iff`,
  `nonempty_regNilpotentHess_inter_bruhatCell_iff_isHessPerm`: torus action and Lemma 3.18.
- `mem_sFixedPoints_iff_exists_isHessPerm`, `sFixedPoints_eq_image_permFlag`: Lemma 3.19.
- `egPerm`, `vPerm_egPerm`, `droppedVars_egPerm`, `cellPoly_egPerm_matrix`,
  `cellPoly_egPerm_2_1`, `cellPoly_egPerm_3_0`, `cellPoly_egPerm_3_1`: Examples 3.2 and 3.15.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.19335`, Section 3):
`\label{eg:motivation}` (Example 3.2), Remark 3.9 after `\label{def:psi}`, `\label{rmk: omega_w}`
(Remark 3.10), `\label{lem:psiCommutesInverse}` (Lemma 3.11), `\label{eg:motivation-part2}`
(Example 3.15), `\label{lem:whenNonEmpty}` (Lemma 3.18), `\label{lem:fixedPoint}` (Lemma 3.19 /
`[AHHM, Lemma 2.3]`), and `\label{lem:psiImage}` (Lemma 3.20).

## Formalization Notes

None.
-/

@[expose] public section

open AlgebraicGeometry Matrix Module Module.CompleteFlag

namespace Papers.arxiv_2305_19335

private lemma coe_gl_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ}
    (g : GL (Fin n) A) : (GeneralLinearGroup.map f g).val = g.val.map f := by
  apply Matrix.ext; intro i j; exact GeneralLinearGroup.map_apply f i j g

private lemma coe_permutationGL_inv_mul_matrix_mul_permutationGL_apply {R : Type*} [Semiring R]
    {n : ℕ} (w : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) R) (k l : Fin n) :
    ((TauCeti.permutationGL (k := R) w)⁻¹.val * A * (TauCeti.permutationGL (k := R) w).val) k l =
      A (w k) (w l) := by
  rw [← map_inv, TauCeti.permutationGL_coe, TauCeti.permutationGL_coe, inv_inv,
    Equiv.Perm.permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]; simp [Equiv.Perm.inv_def]

/-! ### 1. Specialization of $(w_0 M) v_w$ and geometric embedding into the $w_0$-patch -/

section Remark32AndEmbedding
variable {n : ℕ}

/-- Applying $\psi_w$ entrywise to $(w_0 M) v_w$ recovers the generic Schubert cell matrix
$\Omega_w$. -/
theorem omegaGenGL_eq_map_psiMap_patchGenGL_mul_vPerm (R : Type*) [CommRing R]
    (w : Equiv.Perm (Fin n)) :
    omegaGenGL R w =
      GeneralLinearGroup.map (psiMap R w).toRingHom
        (patchGenGL R (Fin.revPerm (n := n)) *
          TauCeti.permutationGL
            (k := MvPolynomial (PatchIdx (Fin.revPerm (n := n))) R) (vPerm w)) := by
  apply Units.ext; apply Matrix.ext; intro i j
  rw [GeneralLinearGroup.map_apply, TauCeti.coe_mul_permutationGL_apply]
  have hrev_lt : ∀ a b : Fin n, a < b ↔ b.rev < a.rev := fun a b ↦ by
    simp only [Fin.lt_def, Fin.val_rev]; omega
  rcases lt_trichotomy i (w j) with hi | rfl | hi
  · have hpatch : vPerm w j < (Fin.revPerm (n := n)).symm i := by
      simpa only [vPerm_apply, Fin.revPerm_symm, Fin.revPerm_apply] using (hrev_lt i (w j)).mp hi
    rw [coe_patchGenGL_apply_of_lt R (Fin.revPerm (n := n)) hpatch]
    let p : PatchIdx (Fin.revPerm (n := n)) := ⟨(i, vPerm w j), hpatch⟩
    change (omegaGenGL R w).val i j = psiMap R w (MvPolynomial.X p)
    by_cases hp : p ∈ droppedVars w
    · have hj : w.symm i < j := by rw [mem_droppedVars_iff] at hp; simpa [p] using hp
      rw [coe_omegaGenGL_apply_of_gt_col R w hj, psiMap_X_of_mem R w hp]
    · have hle : j ≤ w.symm i := by
        rw [mem_droppedVars_iff] at hp; exact not_lt.mp (by simpa [p] using hp)
      have hj : j < w.symm i :=
        lt_of_le_of_ne hle fun h ↦ hi.ne (by rw [h, w.apply_symm_apply])
      rw [coe_omegaGenGL_apply_of_lt R w hi hj, psiMap_X_of_notMem R w hp]
      congr 1; exact Subtype.ext (Prod.ext rfl
        (by rw [psiVar_val_snd]; exact ((vPerm w).symm_apply_apply j).symm))
  · have h1 : (patchGenGL R (Fin.revPerm (n := n))).val (w j) (vPerm w j) = 1 := by
      simpa only [vPerm_apply, Fin.revPerm_apply, Fin.rev_rev] using
        coe_patchGenGL_apply_eq R (Fin.revPerm (n := n)) (vPerm w j)
    rw [coe_omegaGenGL_apply_eq, h1, map_one]
  · have hpatch : (Fin.revPerm (n := n)).symm i < vPerm w j := by
      simpa only [vPerm_apply, Fin.revPerm_symm, Fin.revPerm_apply] using (hrev_lt (w j) i).mp hi
    rw [coe_omegaGenGL_apply_of_gt_row R w hi,
      coe_patchGenGL_apply_of_gt R (Fin.revPerm (n := n)) hpatch, map_zero]

/-- Embedding of Schubert cell coordinates `z : CellIdx w → R` into the $w_0$-patch coordinates
`PatchIdx (Fin.revPerm (n := n)) → R`, setting dropped variables to `0`. -/
def cellToRevPatch {R : Type*} [Zero R] (w : Equiv.Perm (Fin n)) (z : CellIdx w → R) :
    PatchIdx (Fin.revPerm (n := n)) → R :=
  fun p ↦ if hp : p ∈ droppedVars w then 0 else z (psiVar w p hp)

/-- Definitional unfolding of `cellToRevPatch`. -/
theorem cellToRevPatch_def {R : Type*} [Zero R] (w : Equiv.Perm (Fin n)) (z : CellIdx w → R) :
    cellToRevPatch w z = fun p ↦ if hp : p ∈ droppedVars w then 0 else z (psiVar w p hp) := rfl

/-- `cellToRevPatch w z` vanishes on every dropped variable `p ∈ droppedVars w`. -/
@[simp] theorem cellToRevPatch_of_mem {R : Type*} [Zero R] (w : Equiv.Perm (Fin n))
    (z : CellIdx w → R) {p : PatchIdx (Fin.revPerm (n := n))} (hp : p ∈ droppedVars w) :
    cellToRevPatch w z p = 0 := by simp only [cellToRevPatch_def, hp, ↓reduceDIte]

/-- On every surviving variable `p ∉ droppedVars w`, `cellToRevPatch w z` evaluates `z` at
`psiVar w p hp`. -/
@[simp] theorem cellToRevPatch_of_notMem {R : Type*} [Zero R] (w : Equiv.Perm (Fin n))
    (z : CellIdx w → R) {p : PatchIdx (Fin.revPerm (n := n))} (hp : p ∉ droppedVars w) :
    cellToRevPatch w z p = z (psiVar w p hp) := by simp only [cellToRevPatch_def, hp, ↓reduceDIte]

/-- The coordinate embedding `cellToRevPatch w` is injective. -/
theorem cellToRevPatch_injective {R : Type*} [Zero R] (w : Equiv.Perm (Fin n)) :
    Function.Injective (cellToRevPatch (R := R) w) := fun z₁ z₂ h ↦ funext fun q ↦ by
  have hpatch : vPerm w q.1.2 < (Fin.revPerm (n := n)).symm q.1.1 := by
    have := Fin.lt_def.mp q.2.1
    simp only [Fin.lt_def, vPerm_apply, Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]; omega
  let p : PatchIdx (Fin.revPerm (n := n)) := ⟨(q.1.1, vPerm w q.1.2), hpatch⟩
  have hp : p ∉ droppedVars w := by
    simp only [p, mem_droppedVars_iff, Equiv.symm_apply_apply]; exact not_lt.mpr q.2.2.le
  have hpsi : psiVar w p hp = q :=
    Subtype.ext (Prod.ext rfl (by rw [psiVar_val_snd]; exact (vPerm w).symm_apply_apply q.1.2))
  simpa only [cellToRevPatch_of_notMem w _ hp, hpsi] using congrFun h p

/-- Evaluation after `psiMap R w` agrees as an `AlgHom` with evaluation at `cellToRevPatch w z`. -/
theorem aeval_comp_psiMap {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (w : Equiv.Perm (Fin n)) (z : CellIdx w → S) :
    (MvPolynomial.aeval (R := R) z).comp (psiMap R w) =
      MvPolynomial.aeval (cellToRevPatch w z) := by
  apply MvPolynomial.algHom_ext; intro p; by_cases hp : p ∈ droppedVars w <;> simp [hp]

/-- Pointwise evaluation of `psiMap R w f` at `z` equals evaluation of `f` at
`cellToRevPatch w z`. -/
@[simp] theorem aeval_psiMap {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (w : Equiv.Perm (Fin n)) (z : CellIdx w → S)
    (f : MvPolynomial (PatchIdx (Fin.revPerm (n := n))) R) :
    MvPolynomial.aeval z (psiMap R w f) = MvPolynomial.aeval (cellToRevPatch w z) f :=
  AlgHom.congr_fun (aeval_comp_psiMap w z) f

/-- Ring evaluation of `psiMap R w f` at `z` equals evaluation of `f` at `cellToRevPatch w z`. -/
@[simp] theorem eval_psiMap {R : Type*} [CommRing R] (w : Equiv.Perm (Fin n)) (z : CellIdx w → R)
    (f : MvPolynomial (PatchIdx (Fin.revPerm (n := n))) R) :
    MvPolynomial.eval z (psiMap R w f) = MvPolynomial.eval (cellToRevPatch w z) f := by
  simpa only [MvPolynomial.aeval_eq_eval] using aeval_psiMap (R := R) (S := R) w z f

/-- Evaluated specialization identity
$\Omega_w(z) = M_{w_0}(\mathrm{cellToRevPatch}_w(z)) P_{v_w}$. -/
theorem omegaGL_eq_patchGL_revPerm_mul_vPerm {R : Type*} [CommRing R] (w : Equiv.Perm (Fin n))
    (z : CellIdx w → R) :
    omegaGL w z =
      patchGL (Fin.revPerm (n := n)) (cellToRevPatch w z) *
        TauCeti.permutationGL (k := R) (vPerm w) := by
  have hmap := congrArg (GeneralLinearGroup.map (MvPolynomial.eval z))
    (omegaGenGL_eq_map_psiMap_patchGenGL_mul_vPerm R w)
  rw [map_omegaGenGL_eval] at hmap
  have hcomp :
      GeneralLinearGroup.map (MvPolynomial.eval z)
        (GeneralLinearGroup.map (psiMap R w).toRingHom
          (patchGenGL R (Fin.revPerm (n := n)) *
            TauCeti.permutationGL
              (k := MvPolynomial (PatchIdx (Fin.revPerm (n := n))) R) (vPerm w))) =
      GeneralLinearGroup.map (MvPolynomial.eval (cellToRevPatch w z))
        (patchGenGL R (Fin.revPerm (n := n)) *
          TauCeti.permutationGL
            (k := MvPolynomial (PatchIdx (Fin.revPerm (n := n))) R) (vPerm w)) := by
    apply Units.ext; apply Matrix.ext; intro i j
    simp only [GeneralLinearGroup.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      eval_psiMap]
  rwa [hcomp, map_mul, map_patchGenGL_eval, TauCeti.map_permutationGL] at hmap

/-- Right multiplication by $P_{v_w}^{-1}$ sends $\Omega_w(z)$ to the $w_0$-patch matrix
$M_{w_0}(\mathrm{cellToRevPatch}_w(z))$. -/
theorem omegaGL_mul_vPerm_inv_eq_patchGL_revPerm {R : Type*} [CommRing R]
    (w : Equiv.Perm (Fin n)) (z : CellIdx w → R) :
    omegaGL w z * (TauCeti.permutationGL (k := R) (vPerm w))⁻¹ =
      patchGL (Fin.revPerm (n := n)) (cellToRevPatch w z) := by
  rw [omegaGL_eq_patchGL_revPerm_mul_vPerm, mul_inv_cancel_right]

/-- Geometrically, $\Omega_w(z) P_{v_w}^{-1} \cdot F^{\mathrm{std}}_\bullet$ lies in the
opposite-Borel chart $\mathcal{N}_{w_0}(K)$. -/
theorem omegaGL_mul_vPerm_inv_smul_mem_oppBorelChart {K : Type*} [Field K]
    (w : Equiv.Perm (Fin n)) (z : CellIdx w → K) :
    (omegaGL w z * (TauCeti.permutationGL (k := K) (vPerm w))⁻¹) • stdCompleteFlag K n ∈
      oppBorelChart K (Fin.revPerm (n := n)) := by
  rw [omegaGL_mul_vPerm_inv_eq_patchGL_revPerm]
  exact mem_oppBorelChart_iff.mpr ⟨cellToRevPatch w z, rfl⟩
end Remark32AndEmbedding

/-! ### 2. Commutation with matrix inversion and image of patch generators -/

section PsiInverseAndImage
variable {n : ℕ}

/-- Applying $\psi_w$ commutes with matrix inversion on $(w_0 M) v_w$. -/
theorem inv_map_psiMap_patchGenGL_mul_vPerm (R : Type*) [CommRing R] (w : Equiv.Perm (Fin n)) :
    (GeneralLinearGroup.map (psiMap R w).toRingHom
        (patchGenGL R (Fin.revPerm (n := n)) *
          TauCeti.permutationGL
            (k := MvPolynomial (PatchIdx (Fin.revPerm (n := n))) R) (vPerm w)))⁻¹ =
      GeneralLinearGroup.map (psiMap R w).toRingHom
        ((patchGenGL R (Fin.revPerm (n := n)) *
          TauCeti.permutationGL
            (k := MvPolynomial (PatchIdx (Fin.revPerm (n := n))) R) (vPerm w))⁻¹) :=
  (map_inv (GeneralLinearGroup.map (psiMap R w).toRingHom) _).symm

/-- The inverse matrix of $\Omega_w$ is obtained by applying $\psi_w$ entrywise to
$((w_0 M) v_w)^{-1}$. -/
theorem coe_inv_omegaGenGL_eq_map_psiMap (R : Type*) [CommRing R] (w : Equiv.Perm (Fin n)) :
    ((omegaGenGL R w)⁻¹).val =
      (((patchGenGL R (Fin.revPerm (n := n)) *
          TauCeti.permutationGL
            (k := MvPolynomial (PatchIdx (Fin.revPerm (n := n))) R)
            (vPerm w))⁻¹).val).map (psiMap R w) := by
  rw [omegaGenGL_eq_map_psiMap_patchGenGL_mul_vPerm, inv_map_psiMap_patchGenGL_mul_vPerm,
    coe_gl_map]; rfl

/-- For all $w \in \mathfrak{S}_n$ and $k, \ell \in \mathrm{Fin}\,n$,
$g^w_{k,\ell} = \psi_w(f^{w_0}_{v_w(k), v_w(\ell)})$. -/
theorem cellPoly_eq_psiMap_patchPoly (R : Type*) [CommRing R] (w : Equiv.Perm (Fin n))
    (k l : Fin n) :
    cellPoly R w k l =
      psiMap R w (patchPoly R (Fin.revPerm (n := n)) (vPerm w k) (vPerm w l)) := by
  let A := MvPolynomial (PatchIdx (Fin.revPerm (n := n))) R
  let M : GL (Fin n) A := patchGenGL R (Fin.revPerm (n := n))
  let P : GL (Fin n) A := TauCeti.permutationGL (k := A) (vPerm w)
  have hmat :
      (omegaGenGL R w)⁻¹.val * regNilpotent n (MvPolynomial (CellIdx w) R) *
          (omegaGenGL R w).val =
        ((M * P)⁻¹.val * regNilpotent n A * (M * P).val).map (psiMap R w).toRingHom := by
    rw [Matrix.map_mul, Matrix.map_mul, regNilpotent_map (psiMap R w).toRingHom]
    have hinv : ((M * P)⁻¹.val).map (psiMap R w).toRingHom = ((omegaGenGL R w)⁻¹).val :=
      (coe_inv_omegaGenGL_eq_map_psiMap R w).symm
    have hcoe : ((M * P).val).map (psiMap R w).toRingHom = (omegaGenGL R w).val := by
      rw [omegaGenGL_eq_map_psiMap_patchGenGL_mul_vPerm R w, coe_gl_map]
    rw [hinv, hcoe]
  have hconj :
      (M * P)⁻¹.val * regNilpotent n A * (M * P).val =
        P⁻¹.val * (M⁻¹.val * regNilpotent n A * M.val) * P.val := by
    rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]; simp only [Matrix.mul_assoc]
  rw [cellPoly_def, hmat, Matrix.map_apply, hconj,
    coe_permutationGL_inv_mul_matrix_mul_permutationGL_apply]; rfl
end PsiInverseAndImage

/-! ### 3. Upper-unitriangular factorization of `omegaGL` and constant/zero `cellPoly` -/

section UpperUnitriangularFactorization
variable {R : Type*} [CommRing R] {n : ℕ}

/-- Right-multiplying $\Omega_w(z)$ by $P_w^{-1}$ produces an upper-unitriangular matrix. -/
theorem omegaGL_mul_permutationGL_inv_mem_upperUnitriangular (w : Equiv.Perm (Fin n))
    (z : CellIdx w → R) :
    omegaGL w z * (TauCeti.permutationGL (k := R) w)⁻¹ ∈
      TauCeti.upperUnitriangularGroup (Fin n) R := by
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  have hentry : ∀ a b : Fin n, (omegaGL w z * (TauCeti.permutationGL (k := R) w)⁻¹).val a b =
      (omegaGL w z).val a (w.symm b) := fun a b ↦ by
    rw [← map_inv, TauCeti.coe_mul_permutationGL_apply]; rfl
  refine ⟨fun a b hba ↦ ?_, fun a ↦ ?_⟩
  · rw [hentry]; exact coe_omegaGL_apply_of_gt_row w z (by simpa using hba)
  · rw [hentry]; simpa only [Equiv.apply_symm_apply] using coe_omegaGL_apply_eq w z (w.symm a)

private lemma upperUnitriangular_mul_regNilpotent_eq_zero_of_le {U : Matrix (Fin n) (Fin n) R}
    (hU : U.IsUpperUnitriangular) {i m : Fin n} (him : m ≤ i) :
    (U * regNilpotent n R) i m = 0 := by
  rw [mul_regNilpotent_apply]; split_ifs with hm
  · exact hU.isUpperTriangular (Fin.lt_def.mpr (by have := Fin.le_def.mp him; dsimp; omega))
  · rfl

private lemma upperUnitriangular_mul_regNilpotent_eq_one_of_succ {U : Matrix (Fin n) (Fin n) R}
    (hU : U.IsUpperUnitriangular) {i m : Fin n} (him : i.val + 1 = m.val) :
    (U * regNilpotent n R) i m = 1 := by
  rw [mul_regNilpotent_apply]; split_ifs with hm
  · rw [show (⟨m.val - 1, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega), hU.apply_diag i]
  · omega

/-- Conjugating `regNilpotent n R` by an upper-unitriangular matrix `U` vanishes for $j \le i$. -/
theorem conj_regNilpotent_eq_zero_of_le {U : GL (Fin n) R}
    (hU : U ∈ TauCeti.upperUnitriangularGroup (Fin n) R) {i j : Fin n} (hij : j ≤ i) :
    (U⁻¹.val * regNilpotent n R * U.val) i j = 0 := by
  have hUinv : U⁻¹.val.IsUpperUnitriangular := TauCeti.UpperUnitriangularGroup.mem_iff.mp
    ((TauCeti.upperUnitriangularGroup (Fin n) R).inv_mem hU)
  have hUmat : U.val.IsUpperUnitriangular := TauCeti.UpperUnitriangularGroup.mem_iff.mp hU
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hmi : m ≤ i
  · rw [upperUnitriangular_mul_regNilpotent_eq_zero_of_le hUinv hmi, zero_mul]
  · rw [hUmat.isUpperTriangular (lt_of_le_of_lt hij (not_le.mp hmi)), mul_zero]

/-- Conjugating `regNilpotent n R` by an upper-unitriangular `U` equals $1$ on $i + 1 = j$. -/
theorem conj_regNilpotent_eq_one_of_succ {U : GL (Fin n) R}
    (hU : U ∈ TauCeti.upperUnitriangularGroup (Fin n) R) {i j : Fin n}
    (hij : i.val + 1 = j.val) : (U⁻¹.val * regNilpotent n R * U.val) i j = 1 := by
  have hUinv : U⁻¹.val.IsUpperUnitriangular := TauCeti.UpperUnitriangularGroup.mem_iff.mp
    ((TauCeti.upperUnitriangularGroup (Fin n) R).inv_mem hU)
  have hUmat : U.val.IsUpperUnitriangular := TauCeti.UpperUnitriangularGroup.mem_iff.mp hU
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [upperUnitriangular_mul_regNilpotent_eq_one_of_succ hUinv hij, hUmat.apply_diag j, mul_one]
  · intro m _ hmj
    rcases lt_or_gt_of_ne hmj with hlt | hgt
    · have hmi : m ≤ i := Fin.le_def.mpr (by have := Fin.lt_def.mp hlt; omega)
      rw [upperUnitriangular_mul_regNilpotent_eq_zero_of_le hUinv hmi, zero_mul]
    · rw [hUmat.isUpperTriangular hgt, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ j) h

private lemma omegaGL_conj_regNilpotent_apply (w : Equiv.Perm (Fin n)) (z : CellIdx w → R)
    (k l : Fin n) :
    ((omegaGL w z)⁻¹.val * regNilpotent n R * (omegaGL w z).val) k l =
      (((omegaGL w z * (TauCeti.permutationGL (k := R) w)⁻¹)⁻¹).val * regNilpotent n R *
        (omegaGL w z * (TauCeti.permutationGL (k := R) w)⁻¹).val) (w k) (w l) := by
  let U := omegaGL w z * (TauCeti.permutationGL (k := R) w)⁻¹
  let P := TauCeti.permutationGL (k := R) w
  have hfac : omegaGL w z = U * P := by simp [U, P]
  have hassoc : (U * P)⁻¹.val * regNilpotent n R * (U * P).val =
      P⁻¹.val * (U⁻¹.val * regNilpotent n R * U.val) * P.val := by
    rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]; simp only [Matrix.mul_assoc]
  calc ((omegaGL w z)⁻¹.val * regNilpotent n R * (omegaGL w z).val) k l
      = ((U * P)⁻¹.val * regNilpotent n R * (U * P).val) k l := by rw [hfac]
    _ = (P⁻¹.val * (U⁻¹.val * regNilpotent n R * U.val) * P.val) k l := by rw [hassoc]
    _ = (U⁻¹.val * regNilpotent n R * U.val) (w k) (w l) :=
          coe_permutationGL_inv_mul_matrix_mul_permutationGL_apply w _ k l

/-- For $w(\ell) \le w(k)$, the $(k, \ell)$-entry of $\Omega_w(z)^{-1} \mathsf{N} \Omega_w(z)$
vanishes identically. -/
theorem eval_cellPoly_of_w_le (w : Equiv.Perm (Fin n)) (z : CellIdx w → R) {k l : Fin n}
    (hkl : w l ≤ w k) : ((omegaGL w z)⁻¹.val * regNilpotent n R * (omegaGL w z).val) k l = 0 := by
  rw [omegaGL_conj_regNilpotent_apply]
  exact conj_regNilpotent_eq_zero_of_le (omegaGL_mul_permutationGL_inv_mem_upperUnitriangular w z)
    hkl

/-- For $w(k) + 1 = w(\ell)$, the $(k, \ell)$-entry of $\Omega_w(z)^{-1} \mathsf{N} \Omega_w(z)$
equals $1$ identically. -/
theorem eval_cellPoly_of_w_succ (w : Equiv.Perm (Fin n)) (z : CellIdx w → R) {k l : Fin n}
    (hkl : (w k).val + 1 = (w l).val) :
    ((omegaGL w z)⁻¹.val * regNilpotent n R * (omegaGL w z).val) k l = 1 := by
  rw [omegaGL_conj_regNilpotent_apply]
  exact conj_regNilpotent_eq_one_of_succ (omegaGL_mul_permutationGL_inv_mem_upperUnitriangular w z)
    hkl

section ExplicitR
variable (R)

/-- For $v_w(k) \le v_w(\ell)$ (equivalently $w(\ell) \le w(k)$), $g^w_{k,\ell} = 0$. -/
theorem cellPoly_eq_zero_of_vPerm_le (w : Equiv.Perm (Fin n))
    {k l : Fin n} (hkl : vPerm w k ≤ vPerm w l) : cellPoly R w k l = 0 := by
  have hw : w l ≤ w k := Fin.le_def.mpr <| by
    have := Fin.le_def.mp hkl; have := vPerm_apply_add_w_val w k
    have := vPerm_apply_add_w_val w l; omega
  exact eval_cellPoly_of_w_le w MvPolynomial.X hw

/-- For $v_w(\ell) + 1 = v_w(k)$ (equivalently $w(k) + 1 = w(\ell)$), $g^w_{k,\ell} = 1$. -/
theorem cellPoly_eq_one_of_vPerm_eq_succ (w : Equiv.Perm (Fin n))
    {k l : Fin n} (hkl : (vPerm w l).val + 1 = (vPerm w k).val) : cellPoly R w k l = 1 := by
  have hw : (w k).val + 1 = (w l).val := by
    have := vPerm_apply_add_w_val w k; have := vPerm_apply_add_w_val w l; omega
  exact eval_cellPoly_of_w_succ w MvPolynomial.X hw

/-- If $w$ is not a Hessenberg permutation for $h$, then $1 \in J_{w, h}$, so
$J_{w, h} = \top$. -/
theorem hessCellIdeal_eq_top_of_not_isHessPerm (w : Equiv.Perm (Fin n))
    {h : Fin n → Fin n} (hw : ¬ IsHessPerm h w) : hessCellIdeal R w h = ⊤ := by
  rw [isHessPerm_iff] at hw; push Not at hw
  obtain ⟨l, h0, hlt⟩ := hw
  let k : Fin n := w.symm ⟨(w l).val - 1, by omega⟩
  have hmem : cellPoly R w k l ∈ hessCellIdeal R w h := cellPoly_mem_hessCellIdeal R w hlt
  have hwk : (w k).val + 1 = (w l).val := by simp only [k, Equiv.apply_symm_apply]; omega
  have hv : (vPerm w l).val + 1 = (vPerm w k).val := by
    have := vPerm_apply_add_w_val w k; have := vPerm_apply_add_w_val w l; omega
  rw [cellPoly_eq_one_of_vPerm_eq_succ R w hv] at hmem
  exact Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one
end ExplicitR
end UpperUnitriangularFactorization

/-! ### 4. Torus $\mathsf{S}$-action on Schubert cells, Lemma 3.6, and Lemma 3.7 -/

section TorusActionAndFixedPoints
variable {K : Type*} [Field K] {n : ℕ}

/-- The Schubert cell parametrization `z ↦ omegaGL w z • stdCompleteFlag K n` is injective. -/
theorem omegaGL_smul_stdCompleteFlag_injective (w : Equiv.Perm (Fin n)) :
    Function.Injective (fun z : CellIdx w → K ↦ omegaGL w z • stdCompleteFlag K n) :=
  (patchGL_smul_stdCompleteFlag_injective w).comp (cellToPatch_injective w)

/-- Every complete flag in the Bruhat cell $C_w$ is represented by `omegaGL w z` for some `z`. -/
theorem mem_bruhatCell_iff_exists_omegaGL (w : Equiv.Perm (Fin n))
    (F : CompleteFlag K n (Fin n → K)) :
    F ∈ bruhatCell K w ↔ ∃ z : CellIdx w → K, omegaGL w z • stdCompleteFlag K n = F := by
  refine ⟨fun hF ↦ ?_, fun ⟨z, hz⟩ ↦ hz ▸ omegaGL_smul_stdCompleteFlag_mem_bruhatCell w z⟩
  let _ := affineZariskiTopology K (CellIdx w); let _ := flagZariskiTopology K n
  refine ⟨(cellChartZariskiHomeomorph K w).symm ⟨F, hF⟩, ?_⟩
  rw [← coe_cellChartZariskiHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- Explicit $\mathsf{S}$-action on Schubert cell coordinates:
$\underline{t} \cdot (\Omega_w(z) \cdot F^{\mathrm{std}}_\bullet) =
\Omega_w((t^{-\deg(z_p)} z_p)_p) \cdot F^{\mathrm{std}}_\bullet$. -/
theorem sTorusGL_smul_omegaGL_smul_stdCompleteFlag (t : Kˣ) (w : Equiv.Perm (Fin n))
    (z : CellIdx w → K) :
    sTorusGL n t • (omegaGL w z • stdCompleteFlag K n) =
      omegaGL w (fun p ↦ (t : K)⁻¹ ^ cellWeight w p * z p) • stdCompleteFlag K n := by
  let D : GL (Fin n) K := TauCeti.diagGL (fun j : Fin n ↦ t⁻¹ ^ ((w j).val + 1))
  have hD_fix : D • stdCompleteFlag K n = stdCompleteFlag K n :=
    (smul_stdCompleteFlag_eq_iff D).mpr <| by
      rw [TauCeti.diagGL_coe]; exact fun _ _ h ↦ Matrix.diagonal_apply_ne _ (ne_of_gt h)
  have hmat : sTorusGL n t * omegaGL w z * D =
      omegaGL w (fun p ↦ (t : K)⁻¹ ^ cellWeight w p * z p) := by
    apply Units.ext; apply Matrix.ext; intro i j
    rw [Units.val_mul, Units.val_mul, coe_sTorusGL,
      show D.val = Matrix.diagonal (fun j : Fin n ↦ (t : K)⁻¹ ^ ((w j).val + 1)) by
        simp [D, TauCeti.diagGL_coe], Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases lt_trichotomy i (w j) with hi | rfl | hi
    · rcases lt_trichotomy j (w.symm i) with hj | rfl | hj
      · let p : CellIdx w := ⟨(i, j), hi, hj⟩
        rw [coe_omegaGL_apply_of_lt w z hi hj, coe_omegaGL_apply_of_lt w _ hi hj]
        have hexp : (w j).val + 1 = (i.val + 1) + cellWeight w p := by
          have := Fin.lt_def.mp hi; simp only [cellWeight_def, p]; omega
        rw [hexp, pow_add (t : K)⁻¹ (i.val + 1) (cellWeight w p)]
        have hcancel : (t : K) ^ (i.val + 1) * (t : K)⁻¹ ^ (i.val + 1) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ t.ne_zero, one_pow]
        change (t : K) ^ (i.val + 1) * z p *
            ((t : K)⁻¹ ^ (i.val + 1) * (t : K)⁻¹ ^ cellWeight w p) =
          (t : K)⁻¹ ^ cellWeight w p * z p
        calc (t : K) ^ (i.val + 1) * z p *
              ((t : K)⁻¹ ^ (i.val + 1) * (t : K)⁻¹ ^ cellWeight w p)
            = ((t : K) ^ (i.val + 1) * (t : K)⁻¹ ^ (i.val + 1)) *
                ((t : K)⁻¹ ^ cellWeight w p * z p) := by ring
          _ = (t : K)⁻¹ ^ cellWeight w p * z p := by rw [hcancel, one_mul]
      · simp at hi
      · simp [coe_omegaGL_apply_of_gt_col w _ hj]
    · rw [coe_omegaGL_apply_eq, coe_omegaGL_apply_eq, mul_one, ← mul_pow,
        mul_inv_cancel₀ t.ne_zero, one_pow]
    · simp [coe_omegaGL_apply_of_gt_row w _ hi]
  calc sTorusGL n t • (omegaGL w z • stdCompleteFlag K n)
      = sTorusGL n t • (omegaGL w z • (D • stdCompleteFlag K n)) := by rw [hD_fix]
    _ = (sTorusGL n t * omegaGL w z * D) • stdCompleteFlag K n := by
          rw [← mul_smul, ← mul_smul, mul_assoc]
    _ = omegaGL w (fun p ↦ (t : K)⁻¹ ^ cellWeight w p * z p) • stdCompleteFlag K n := by rw [hmat]

/-- The circle action `sTorusGL n t` preserves every Bruhat cell $C_w$. -/
theorem sTorusGL_smul_mem_bruhatCell_iff (t : Kˣ) (w : Equiv.Perm (Fin n))
    (F : CompleteFlag K n (Fin n → K)) :
    sTorusGL n t • F ∈ bruhatCell K w ↔ F ∈ bruhatCell K w := by
  have himp : ∀ (u : Kˣ) (G : CompleteFlag K n (Fin n → K)),
      G ∈ bruhatCell K w → sTorusGL n u • G ∈ bruhatCell K w := fun u G hG ↦ by
    obtain ⟨z, rfl⟩ := (mem_bruhatCell_iff_exists_omegaGL w G).mp hG
    rw [sTorusGL_smul_omegaGL_smul_stdCompleteFlag]
    exact omegaGL_smul_stdCompleteFlag_mem_bruhatCell w _
  refine ⟨fun h ↦ ?_, himp t F⟩
  have h' := himp t⁻¹ (sTorusGL n t • F) h
  rwa [← mul_smul, ← sTorusGL_mul, inv_mul_cancel, sTorusGL_one, one_smul] at h'

/-- Over any field $K$, for monotone $h$, $\mathrm{Hess}(\mathsf{N}, h) \cap C_w$ is nonempty iff
`IsHessPerm h w`. -/
theorem nonempty_regNilpotentHess_inter_bruhatCell_iff_isHessPerm {h : Fin n → Fin n}
    (hh : Monotone h) (w : Equiv.Perm (Fin n)) :
    (regNilpotentHess K h ∩ bruhatCell K w).Nonempty ↔ IsHessPerm h w := by
  refine ⟨fun ⟨F, hFH, hFC⟩ ↦ ?_, fun hw ↦
    ⟨permFlag K w, (permFlag_mem_regNilpotentHess_iff hh w).mpr hw, permFlag_mem_bruhatCell K w⟩⟩
  by_contra hnot
  obtain ⟨z, rfl⟩ := (mem_bruhatCell_iff_exists_omegaGL w F).mp hFC
  have hz := (mem_zeroLocus_hessCellIdeal_iff w hh z).mpr hFH
  have h1 : (1 : MvPolynomial (CellIdx w) K) ∈ hessCellIdeal K w h := by
    rw [hessCellIdeal_eq_top_of_not_isHessPerm K w hnot]; exact Submodule.mem_top
  have h0 : MvPolynomial.aeval z (1 : MvPolynomial (CellIdx w) K) = 0 := hz 1 h1
  simp at h0

/-- Over any field $K$, for monotone $h$, $\mathrm{Hess}(\mathsf{N}, h) \cap C_w$ is nonempty iff
$P_w \cdot F^{\mathrm{std}}_\bullet \in \mathrm{Hess}(\mathsf{N}, h)^{\mathsf{S}}$. -/
theorem nonempty_regNilpotentHess_inter_bruhatCell_iff {h : Fin n → Fin n} (hh : Monotone h)
    (w : Equiv.Perm (Fin n)) :
    (regNilpotentHess K h ∩ bruhatCell K w).Nonempty ↔ permFlag K w ∈ sFixedPoints K h := by
  rw [nonempty_regNilpotentHess_inter_bruhatCell_iff_isHessPerm hh w,
    permFlag_mem_sFixedPoints_iff hh w]

private lemma exists_units_inv_pow_ne_one [Infinite K] {d : ℕ} (hd : 0 < d) :
    ∃ t : Kˣ, (t : K)⁻¹ ^ d ≠ 1 := by
  classical
  let P : Polynomial K := Polynomial.X ^ d - 1
  have hP : P ≠ 0 := fun h0 ↦ by
    have hev := congrArg (Polynomial.eval (0 : K)) h0; simp [P, zero_pow hd.ne'] at hev
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (insert (0 : K) P.roots.toFinset)
  have hx0 : x ≠ 0 := fun h ↦ hx (Finset.mem_insert.mpr (Or.inl h))
  have hxroot : x ∉ P.roots := fun h ↦ hx (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr h))
  have hpow : x ^ d ≠ 1 := fun h ↦ hxroot <| by
    rw [Polynomial.mem_roots hP, Polynomial.IsRoot.def]; simp [P, h]
  refine ⟨(Units.mk0 x hx0)⁻¹, ?_⟩; simpa using hpow

/-- Over any infinite field $K$, for monotone $h$, a flag lies in
$\mathrm{Hess}(\mathsf{N}, h)^{\mathsf{S}}$ iff it equals `permFlag K w` for some permutation $w$
satisfying `IsHessPerm h w`. -/
theorem mem_sFixedPoints_iff_exists_isHessPerm [Infinite K] {h : Fin n → Fin n} (hh : Monotone h)
    (F : CompleteFlag K n (Fin n → K)) :
    F ∈ sFixedPoints K h ↔ ∃ w : Equiv.Perm (Fin n), IsHessPerm h w ∧ F = permFlag K w := by
  refine ⟨fun hF ↦ ?_, fun ⟨w, hw, hFw⟩ ↦ hFw ▸ (permFlag_mem_sFixedPoints_iff hh w).mpr hw⟩
  obtain ⟨w, hFC⟩ := Set.mem_iUnion.mp (iUnion_bruhatCell_eq_univ K n ▸ Set.mem_univ F)
  obtain ⟨z, rfl⟩ := (mem_bruhatCell_iff_exists_omegaGL w F).mp hFC
  have hz : z = 0 := funext fun p ↦ by
    obtain ⟨t, ht⟩ := exists_units_inv_pow_ne_one (K := K) (cellWeight_pos w p)
    have hfix := hF.2 t; rw [sTorusGL_smul_omegaGL_smul_stdCompleteFlag] at hfix
    have hcoord := congrFun (omegaGL_smul_stdCompleteFlag_injective w hfix) p
    have hsub : ((t : K)⁻¹ ^ cellWeight w p - 1) * z p = 0 := by
      rw [sub_mul, one_mul, hcoord, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ht)
  have hperm : omegaGL w z • stdCompleteFlag K n = permFlag K w := by
    rw [hz, omegaGL_zero, permFlag_def]
  exact ⟨w, (permFlag_mem_regNilpotentHess_iff hh w).mp (hperm ▸ hF.1), hperm⟩

/-- Over any infinite field $K$ and monotone $h$,
$\mathrm{Hess}(\mathsf{N}, h)^{\mathsf{S}} = \{P_w \cdot F^{\mathrm{std}}_\bullet :
\mathrm{IsHessPerm}\,h\,w\}$. -/
theorem sFixedPoints_eq_image_permFlag [Infinite K] {h : Fin n → Fin n} (hh : Monotone h) :
    sFixedPoints K h = permFlag K '' {w : Equiv.Perm (Fin n) | IsHessPerm h w} := by
  ext F
  simp only [mem_sFixedPoints_iff_exists_isHessPerm hh, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨w, hw, hF⟩ ↦ ⟨w, hw, hF.symm⟩, fun ⟨w, hw, hF⟩ ↦ ⟨w, hw, hF.symm⟩⟩
end TorusActionAndFixedPoints

/-! ### 5. Examples 3.2 and 3.15 ($n = 4$, $w = 3421$) -/

section Examples32And315

/-- The permutation $w = 3421 \in \mathfrak{S}_4$ (0-indexed: `![2, 3, 1, 0]`). -/
def egPerm : Equiv.Perm (Fin 4) where
  toFun := ![2, 3, 1, 0]
  invFun := ![3, 2, 0, 1]
  left_inv := by decide
  right_inv := by decide

/-- For $w = 3421 \in \mathfrak{S}_4$, $v_w = w_0 w = 2134 = (1\,2)$ (0-indexed: `Equiv.swap 0 1`).
-/
theorem vPerm_egPerm : vPerm egPerm = Equiv.swap (0 : Fin 4) 1 := by
  ext i; fin_cases i <;> decide

/-- For $w = 3421 \in \mathfrak{S}_4$, the sole dropped variable in $D_w$ is $x_{3, 1}$
(0-indexed `(2, 0)`). -/
theorem droppedVars_egPerm : droppedVars egPerm = {⟨(2, 0), by decide⟩} := by
  ext ⟨⟨i, j⟩, hp⟩
  simp only [mem_droppedVars_iff, vPerm_egPerm, Set.mem_singleton_iff, Subtype.mk.injEq,
    Prod.mk.injEq]
  fin_cases i <;> fin_cases j <;> first | exact absurd hp (by decide) | decide

section EgMapAndPolys
variable (R : Type*) [CommRing R]

/-- For $w = 3421$, $\psi_w(x_{1,1}) = z_{1,2}$ (0-indexed: `(0, 0) ↦ (0, 1)`). -/
theorem psiMap_egPerm_X_0_0 :
    psiMap R egPerm (MvPolynomial.X ⟨(0, 0), by decide⟩) = MvPolynomial.X ⟨(0, 1), by decide⟩ := by
  rw [psiMap_X_of_notMem R egPerm (by rw [droppedVars_egPerm]; decide)]; rfl

/-- For $w = 3421$, $\psi_w(x_{1,2}) = z_{1,1}$ (0-indexed: `(0, 1) ↦ (0, 0)`). -/
theorem psiMap_egPerm_X_0_1 :
    psiMap R egPerm (MvPolynomial.X ⟨(0, 1), by decide⟩) = MvPolynomial.X ⟨(0, 0), by decide⟩ := by
  rw [psiMap_X_of_notMem R egPerm (by rw [droppedVars_egPerm]; decide)]; rfl

/-- For $w = 3421$, $\psi_w(x_{1,3}) = z_{1,3}$ (0-indexed: `(0, 2) ↦ (0, 2)`). -/
theorem psiMap_egPerm_X_0_2 :
    psiMap R egPerm (MvPolynomial.X ⟨(0, 2), by decide⟩) = MvPolynomial.X ⟨(0, 2), by decide⟩ := by
  rw [psiMap_X_of_notMem R egPerm (by rw [droppedVars_egPerm]; decide)]; rfl

/-- For $w = 3421$, $\psi_w(x_{2,1}) = z_{2,2}$ (0-indexed: `(1, 0) ↦ (1, 1)`). -/
theorem psiMap_egPerm_X_1_0 :
    psiMap R egPerm (MvPolynomial.X ⟨(1, 0), by decide⟩) = MvPolynomial.X ⟨(1, 1), by decide⟩ := by
  rw [psiMap_X_of_notMem R egPerm (by rw [droppedVars_egPerm]; decide)]; rfl

/-- For $w = 3421$, $\psi_w(x_{2,2}) = z_{2,1}$ (0-indexed: `(1, 1) ↦ (1, 0)`). -/
theorem psiMap_egPerm_X_1_1 :
    psiMap R egPerm (MvPolynomial.X ⟨(1, 1), by decide⟩) = MvPolynomial.X ⟨(1, 0), by decide⟩ := by
  rw [psiMap_X_of_notMem R egPerm (by rw [droppedVars_egPerm]; decide)]; rfl

/-- For $w = 3421$, $\psi_w(x_{3,1}) = 0$ (0-indexed: `(2, 0) ↦ 0`). -/
theorem psiMap_egPerm_X_2_0 : psiMap R egPerm (MvPolynomial.X ⟨(2, 0), by decide⟩) = 0 :=
  psiMap_X_of_mem R egPerm (by rw [droppedVars_egPerm]; rfl)

private lemma gl_inv_val_eq_of_mul_eq_one {A : Type*} [CommRing A] {m : ℕ}
    {g : GL (Fin m) A} {B : Matrix (Fin m) (Fin m) A} (hB : B * g.val = 1) : g⁻¹.val = B := by
  calc g⁻¹.val = 1 * g⁻¹.val := (Matrix.one_mul _).symm
    _ = (B * g.val) * g⁻¹.val := by rw [hB]
    _ = B * (g.val * g⁻¹.val) := Matrix.mul_assoc _ _ _
    _ = B * 1 := by rw [show g.val * g⁻¹.val = 1 from Units.mul_inv g]
    _ = B := Matrix.mul_one _

private lemma coe_omegaGenGL_apply_of_eq {n : ℕ} (w : Equiv.Perm (Fin n)) {i j : Fin n}
    (h : i = w j) : (omegaGenGL R w).val i j = 1 := h ▸ coe_omegaGenGL_apply_eq R w j

private lemma coe_patchGenGL_apply_of_eq {n : ℕ} (w : Equiv.Perm (Fin n)) {i j : Fin n}
    (h : i = w j) : (patchGenGL R w).val i j = 1 := h ▸ coe_patchGenGL_apply_eq R w j

private lemma coe_omegaGenGL_egPerm :
    (omegaGenGL R egPerm).val =
      !![MvPolynomial.X ⟨(0, 0), by decide⟩, MvPolynomial.X ⟨(0, 1), by decide⟩,
           MvPolynomial.X ⟨(0, 2), by decide⟩, 1;
         MvPolynomial.X ⟨(1, 0), by decide⟩, MvPolynomial.X ⟨(1, 1), by decide⟩, 1, 0;
         1, 0, 0, 0;
         0, 1, 0, 0] := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    first
    | (apply coe_omegaGenGL_apply_of_eq; decide)
    | (apply coe_omegaGenGL_apply_of_gt_row; decide)
    | (apply coe_omegaGenGL_apply_of_gt_col; decide)
    | (apply coe_omegaGenGL_apply_of_lt <;> decide)

/-- Explicit inverse of $\Omega_w$ for $w = 3421 \in \mathfrak{S}_4$. -/
theorem coe_inv_omegaGenGL_egPerm :
    ((omegaGenGL R egPerm)⁻¹).val =
      !![0, 0, 1, 0;
         0, 0, 0, 1;
         0, 1, -MvPolynomial.X ⟨(1, 0), by decide⟩, -MvPolynomial.X ⟨(1, 1), by decide⟩;
         1, -MvPolynomial.X ⟨(0, 2), by decide⟩,
           -MvPolynomial.X ⟨(0, 0), by decide⟩ +
             MvPolynomial.X ⟨(0, 2), by decide⟩ * MvPolynomial.X ⟨(1, 0), by decide⟩,
           -MvPolynomial.X ⟨(0, 1), by decide⟩ +
             MvPolynomial.X ⟨(0, 2), by decide⟩ * MvPolynomial.X ⟨(1, 1), by decide⟩] := by
  apply gl_inv_val_eq_of_mul_eq_one; rw [coe_omegaGenGL_egPerm]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Full matrix computation of $\Omega_w^{-1} \mathsf{N} \Omega_w$ for
$w = 3421 \in \mathfrak{S}_4$. -/
theorem cellPoly_egPerm_matrix :
    (omegaGenGL R egPerm)⁻¹.val * regNilpotent 4 (MvPolynomial (CellIdx egPerm) R) *
        (omegaGenGL R egPerm).val =
      !![0, 1, 0, 0;
         0, 0, 0, 0;
         1, -MvPolynomial.X ⟨(1, 0), by decide⟩, 0, 0;
         -MvPolynomial.X ⟨(0, 2), by decide⟩ + MvPolynomial.X ⟨(1, 0), by decide⟩,
           -MvPolynomial.X ⟨(0, 0), by decide⟩ +
             MvPolynomial.X ⟨(0, 2), by decide⟩ * MvPolynomial.X ⟨(1, 0), by decide⟩ +
             MvPolynomial.X ⟨(1, 1), by decide⟩,
           1, 0] := by
  have hNΩ : regNilpotent 4 (MvPolynomial (CellIdx egPerm) R) * (omegaGenGL R egPerm).val =
      !![MvPolynomial.X ⟨(1, 0), by decide⟩, MvPolynomial.X ⟨(1, 1), by decide⟩, 1, 0;
         1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0] := by
    rw [coe_omegaGenGL_egPerm]; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [regNilpotent_mul_apply]
  rw [Matrix.mul_assoc, hNΩ, coe_inv_omegaGenGL_egPerm]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- For $w = 3421$, $g^w_{3, 2} = -z_{2, 1}$ (0-indexed: `cellPoly R egPerm 2 1 = -z_{1, 0}`). -/
theorem cellPoly_egPerm_2_1 : cellPoly R egPerm 2 1 = -MvPolynomial.X ⟨(1, 0), by decide⟩ := by
  rw [cellPoly_def, cellPoly_egPerm_matrix]; rfl

/-- For $w = 3421$, $g^w_{4, 1} = -z_{1, 3} + z_{2, 1}$
(0-indexed: `cellPoly R egPerm 3 0 = -z_{0, 2} + z_{1, 0}`). -/
theorem cellPoly_egPerm_3_0 :
    cellPoly R egPerm 3 0 =
      -MvPolynomial.X ⟨(0, 2), by decide⟩ + MvPolynomial.X ⟨(1, 0), by decide⟩ := by
  rw [cellPoly_def, cellPoly_egPerm_matrix]; rfl

/-- For $w = 3421$, $g^w_{4, 2} = -z_{1, 1} + z_{1, 3} z_{2, 1} + z_{2, 2}$
(0-indexed: `cellPoly R egPerm 3 1 = -z_{0, 0} + z_{0, 2} * z_{1, 0} + z_{1, 1}`). -/
theorem cellPoly_egPerm_3_1 :
    cellPoly R egPerm 3 1 =
      -MvPolynomial.X ⟨(0, 0), by decide⟩ +
        MvPolynomial.X ⟨(0, 2), by decide⟩ * MvPolynomial.X ⟨(1, 0), by decide⟩ +
        MvPolynomial.X ⟨(1, 1), by decide⟩ := by
  rw [cellPoly_def, cellPoly_egPerm_matrix]; rfl

/-- On the $w_0$-patch for $n = 4$, $f^{w_0}_{3, 1} = -x_{2, 2} + x_{3, 1}$
(0-indexed: `(2, 0)`), whose image under $\psi_w$ for $w = 3421$ is $g^w_{3, 2} = -z_{2, 1}$. -/
theorem patchPoly_revPerm_2_0_eg :
    patchPoly R (Fin.revPerm (n := 4)) 2 0 =
      -MvPolynomial.X ⟨(1, 1), by decide⟩ + MvPolynomial.X ⟨(2, 0), by decide⟩ := by
  let x₀₀ : MvPolynomial (PatchIdx (Fin.revPerm (n := 4))) R := MvPolynomial.X ⟨(0, 0), by decide⟩
  let x₀₁ : MvPolynomial (PatchIdx (Fin.revPerm (n := 4))) R := MvPolynomial.X ⟨(0, 1), by decide⟩
  let x₀₂ : MvPolynomial (PatchIdx (Fin.revPerm (n := 4))) R := MvPolynomial.X ⟨(0, 2), by decide⟩
  let x₁₀ : MvPolynomial (PatchIdx (Fin.revPerm (n := 4))) R := MvPolynomial.X ⟨(1, 0), by decide⟩
  let x₁₁ : MvPolynomial (PatchIdx (Fin.revPerm (n := 4))) R := MvPolynomial.X ⟨(1, 1), by decide⟩
  let x₂₀ : MvPolynomial (PatchIdx (Fin.revPerm (n := 4))) R := MvPolynomial.X ⟨(2, 0), by decide⟩
  have hM : (patchGenGL R (Fin.revPerm (n := 4))).val =
      !![x₀₀, x₀₁, x₀₂, 1; x₁₀, x₁₁, 1, 0; x₂₀, 1, 0, 0; 1, 0, 0, 0] := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      first
      | (apply coe_patchGenGL_apply_of_eq; decide)
      | (apply coe_patchGenGL_apply_of_gt; decide)
      | apply coe_patchGenGL_apply_of_lt
  let B : Matrix (Fin 4) (Fin 4) (MvPolynomial (PatchIdx (Fin.revPerm (n := 4))) R) :=
    !![0, 0, 0, 1; 0, 0, 1, -x₂₀; 0, 1, -x₁₁, -x₁₀ + x₁₁ * x₂₀;
       1, -x₀₂, -x₀₁ + x₀₂ * x₁₁, -x₀₀ + x₀₁ * x₂₀ + x₀₂ * x₁₀ - x₀₂ * x₁₁ * x₂₀]
  have hMinv : ((patchGenGL R (Fin.revPerm (n := 4)))⁻¹).val = B := by
    apply gl_inv_val_eq_of_mul_eq_one; rw [hM]; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have hNM : regNilpotent 4 (MvPolynomial (PatchIdx (Fin.revPerm (n := 4))) R) *
      (patchGenGL R (Fin.revPerm (n := 4))).val =
      !![x₁₀, x₁₁, 1, 0; x₂₀, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0] := by
    rw [hM]; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [regNilpotent_mul_apply]
  rw [patchPoly_def, Matrix.mul_assoc, hNM, hMinv]
  simp only [B, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
    zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero]
  exact add_comm _ _

/-- For $w = 3421$, $\psi_w(-x_{2, 2} + x_{3, 1}) = -z_{2, 1} = g^w_{3, 2}$. -/
theorem psiMap_egPerm_patchPoly_2_0 :
    psiMap R egPerm (patchPoly R (Fin.revPerm (n := 4)) 2 0) = cellPoly R egPerm 2 1 := by
  rw [patchPoly_revPerm_2_0_eg, map_add, map_neg, psiMap_egPerm_X_1_1, psiMap_egPerm_X_2_0,
    add_zero, cellPoly_egPerm_2_1]

end EgMapAndPolys
end Examples32And315

end Papers.arxiv_2305_19335
