module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bairrington, "Bonded Trajectories
   of the $3x+\gamma$ Problem", arXiv:2310.07071 (v1), https://arxiv.org/abs/2310.07071.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Papers.arxiv_2310_07071.Perspectives
public import Papers.arxiv_2310_07071.Trajectories

import Papers.arxiv_2310_07071.SeqProdMatrix

/-!
# Equivalence Relations, Homogeneous Affine Group, and Eigenvector Theorem for $3x+\gamma$

This module formalizes Section 4.5 of Chapter 4 ("Perspectives") of `arXiv:2310.07071v1` under
standard Lean axioms: equivalence relations of special linear and one-row-sum loop transforms, the
homogeneous affine subgroup of $\mathrm{GL}(\nu, F)$ and its isomorphism with affine equivalences,
the eigenmatrix $\mathcal{A}_n$ and its $\mathcal{P}$-conjugate fixed-point theorems, and a
concrete distinct-loops non-vacuity witness.

## Main declarations

- `Papers.arxiv_2310_07071.slTransformRel`, `Papers.arxiv_2310_07071.orsTransformRel`,
  `Papers.arxiv_2310_07071.sl_and_ors_loop_equiv`,
  `Papers.arxiv_2310_07071.equivalence_slLoopRel`,
  `Papers.arxiv_2310_07071.equivalence_orsLoopRel`: equivalence relations of loop transforms.
- `Papers.arxiv_2310_07071.homogeneousAffineGroup`,
  `Papers.arxiv_2310_07071.homogeneousAffineGroupEquivAffineEquiv`: homogeneous affine subgroup
  of $\mathrm{GL}(\nu, F)$ and group isomorphism with `(Fin m → F) ≃ᵃ[F] (Fin m → F)`.
- `Papers.arxiv_2310_07071.loopEigenMatrixA`,
  `Papers.arxiv_2310_07071.pap_part1_combined_transform`,
  `Papers.arxiv_2310_07071.pap_part2_eigenvec`,
  `Papers.arxiv_2310_07071.loopEigenMatrixA_row_zero`, `Papers.arxiv_2310_07071.papConjGL`,
  `Papers.arxiv_2310_07071.pap_part3_conj_mem_affine`, `Papers.arxiv_2310_07071.papAffineEquiv`,
  `Papers.arxiv_2310_07071.pap_part4_shifted_eigenvec`,
  `Papers.arxiv_2310_07071.pap_part5_fixedPt`,
  `Papers.arxiv_2310_07071.pap_inhomogeneous_fixedPt`,
  `Papers.arxiv_2310_07071.perspectives_distinct_loops_witness`: eigenmatrix $\mathcal{A}_n$,
  affine fixed-point theorem, and non-vacuity witness $(\gamma, n, \tilde{n}, N) = (37, 23, 19, 9)$.

## Source correspondence

- `Thesis_wo_USTC.tex` (`arXiv:2310.07071v1`):
  - `\label{equiv}` (`L3019-3041`): `slTransformRel`, `orsTransformRel`, `sl_and_ors_loop_equiv`,
    `equivalence_slLoopRel`, `equivalence_orsLoopRel`.
  - `\label{pap}` (`L3045-3139`), `\label{a_n}` (`L3076`): `loopEigenMatrixA`,
    `loopEigenMatrixA_row_zero`, `pap_part1_combined_transform`, `pap_part2_eigenvec`,
    `pap_part3_conj_mem_affine`, `pap_part4_shifted_eigenvec`, `pap_part5_fixedPt`,
    `papAffineEquiv`, `pap_inhomogeneous_fixedPt`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Affine

namespace Papers.arxiv_2310_07071

private lemma reindex_sub_nsmul_one_aff {m n : Type*} [DecidableEq m] [DecidableEq n]
    {R : Type*} [Ring R] (e : m ≃ n) (A : Matrix m m R) (c : ℕ) :
    Matrix.reindex e e A - c • 1 = Matrix.reindex e e (A - c • 1) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.one_apply, nsmul_eq_mul, EmbeddingLike.apply_eq_iff_eq]

/-! ### Equivalence Relations of Loop Vector Transformations -/

/-- Binary relation $v = (\mathcal{D} - 3 I_\nu)^{-1} (\mathcal{D}' - 3 I_\nu) v'$ associated to
special linear loop transformations on $\mathbb{R}^\nu$. -/
def slTransformRel {ν : ℕ} (D D' : Matrix (Fin ν) (Fin ν) ℝ) (v v' : Fin ν → ℝ) : Prop :=
  v = ((D - 3 • 1)⁻¹ * (D' - 3 • 1)) *ᵥ v'

@[simp, grind =]
theorem slTransformRel_iff {ν : ℕ} (D D' : Matrix (Fin ν) (Fin ν) ℝ) (v v' : Fin ν → ℝ) :
    slTransformRel D D' v v' ↔ v = ((D - 3 • 1)⁻¹ * (D' - 3 • 1)) *ᵥ v' := by rfl

/-- Binary relation $v = \mathcal{M} \mathcal{M}'^{-1} v'$ associated to one-row-sum loop
transformations on $\mathbb{R}^\nu$. -/
def orsTransformRel {ν : ℕ} (M M' : Matrix (Fin ν) (Fin ν) ℝ) (v v' : Fin ν → ℝ) : Prop :=
  v = (M * M'⁻¹) *ᵥ v'

@[simp, grind =]
theorem orsTransformRel_iff {ν : ℕ} (M M' : Matrix (Fin ν) (Fin ν) ℝ) (v v' : Fin ν → ℝ) :
    orsTransformRel M M' v v' ↔ v = (M * M'⁻¹) *ᵥ v' := by rfl

/-- Reflexivity of `slTransformRel` when $\mathcal{D} - 3 I_\nu$ is invertible. -/
theorem slTransformRel_refl {ν : ℕ} {D : Matrix (Fin ν) (Fin ν) ℝ}
    (hD : IsUnit (D - 3 • 1)) (v : Fin ν → ℝ) : slTransformRel D D v v := by
  rw [slTransformRel_iff, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hD),
    Matrix.one_mulVec]

/-- Symmetry equivalence of `slTransformRel` when both $\mathcal{D} - 3 I_\nu$ and
$\mathcal{D}' - 3 I_\nu$ are invertible. -/
theorem slTransformRel_symm_iff {ν : ℕ} {D D' : Matrix (Fin ν) (Fin ν) ℝ}
    (hD : IsUnit (D - 3 • 1)) (hD' : IsUnit (D' - 3 • 1)) (v v' : Fin ν → ℝ) :
    slTransformRel D D' v v' ↔ slTransformRel D' D v' v := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hD
  have hu' := (Matrix.isUnit_iff_isUnit_det _).mp hD'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> rw [slTransformRel_iff] at h ⊢ <;>
    rw [h, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  · rw [Matrix.mul_assoc _ (D - 3 • 1), Matrix.mul_nonsing_inv _ hu, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ hu', Matrix.one_mulVec]
  · rw [Matrix.mul_assoc _ (D' - 3 • 1), Matrix.mul_nonsing_inv _ hu', Matrix.mul_one,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

/-- Transitivity of `slTransformRel` when the intermediate shifted matrix $\mathcal{D}' - 3 I_\nu$
is invertible. -/
theorem slTransformRel_trans {ν : ℕ} {D D' D'' : Matrix (Fin ν) (Fin ν) ℝ}
    (hD' : IsUnit (D' - 3 • 1)) {v v' v'' : Fin ν → ℝ}
    (h1 : slTransformRel D D' v v') (h2 : slTransformRel D' D'' v' v'') :
    slTransformRel D D'' v v'' := by
  rw [slTransformRel_iff] at h1 h2 ⊢; rw [h1, h2, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    Matrix.mul_assoc (D - 3 • 1)⁻¹,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD'), Matrix.mul_one]

/-- Reflexivity of `orsTransformRel` when $\mathcal{M}$ is invertible. -/
theorem orsTransformRel_refl {ν : ℕ} {M : Matrix (Fin ν) (Fin ν) ℝ}
    (hM : IsUnit M) (v : Fin ν → ℝ) : orsTransformRel M M v v := by
  rw [orsTransformRel_iff, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM),
    Matrix.one_mulVec]

/-- Symmetry equivalence of `orsTransformRel` when both $\mathcal{M}$ and $\mathcal{M}'$ are
invertible. -/
theorem orsTransformRel_symm_iff {ν : ℕ} {M M' : Matrix (Fin ν) (Fin ν) ℝ}
    (hM : IsUnit M) (hM' : IsUnit M') (v v' : Fin ν → ℝ) :
    orsTransformRel M M' v v' ↔ orsTransformRel M' M v' v := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hu' := (Matrix.isUnit_iff_isUnit_det _).mp hM'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> rw [orsTransformRel_iff] at h ⊢ <;>
    rw [h, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  · rw [Matrix.mul_assoc M', Matrix.nonsing_inv_mul _ hu, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ hu', Matrix.one_mulVec]
  · rw [Matrix.mul_assoc M, Matrix.nonsing_inv_mul _ hu', Matrix.mul_one,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

/-- Transitivity of `orsTransformRel` when the intermediate matrix $\mathcal{M}'$ is invertible. -/
theorem orsTransformRel_trans {ν : ℕ} {M M' M'' : Matrix (Fin ν) (Fin ν) ℝ}
    (hM' : IsUnit M') {v v' v'' : Fin ν → ℝ}
    (h1 : orsTransformRel M M' v v') (h2 : orsTransformRel M' M'' v' v'') :
    orsTransformRel M M'' v v'' := by
  rw [orsTransformRel_iff] at h1 h2 ⊢; rw [h1, h2, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    Matrix.mul_assoc M, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM'),
    Matrix.mul_one]

private lemma isUnit_reindex_sub_three {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) {ν₀ : ℕ} (h : oneCount γ n N = ν₀) :
    IsUnit (Matrix.reindex (finCongr h) (finCongr h) (loopMatrixDReal γ n N) - 3 • 1) := by
  rw [Matrix.isUnit_iff_isUnit_det, reindex_sub_nsmul_one_aff, Matrix.det_reindex_self]
  exact isUnit_iff_ne_zero.mpr (det_loopMatrixDReal_sub_three_ne_zero hγ hn hloop)
private lemma isUnit_reindex_M {γ n N : ℕ}
    (hM : IsUnit ((loopMatrixM γ n N).map (Int.castRingHom ℂ))) {ν₀ : ℕ} (h : oneCount γ n N = ν₀) :
    IsUnit (Matrix.reindex (finCongr h) (finCongr h) (loopMatrixMReal γ n N)) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self, ← Matrix.isUnit_iff_isUnit_det]
  exact (isUnit_loopMatrixM_complex_iff γ n N).mp hM
/-- Reflexivity, symmetry, and transitivity of both the $\mathrm{SL}$ and one-row-sum
transformation equations on any triple of integral loops $(n, \tilde{n}, \tilde{\tilde{n}})$ of
common length $N$ and odd-step count $\nu$ with $\mathcal{M}_n, \mathcal{M}_{\tilde{n}},
\mathcal{M}_{\tilde{\tilde{n}}}$ invertible over $\mathbb{C}$. -/
theorem sl_and_ors_loop_equiv {γ n n' n'' N : ℕ} (hγ : Odd γ)
    (hn : Odd n) (hn' : Odd n') (hn'' : Odd n'')
    (hloop : StartsIntegralLoopOfLength γ n N) (hloop' : StartsIntegralLoopOfLength γ n' N)
    (hloop'' : StartsIntegralLoopOfLength γ n'' N)
    (hν' : oneCount γ n N = oneCount γ n' N) (hν'' : oneCount γ n N = oneCount γ n'' N)
    (hM : IsUnit ((loopMatrixM γ n N).map (Int.castRingHom ℂ)))
    (hM' : IsUnit ((loopMatrixM γ n' N).map (Int.castRingHom ℂ)))
    (hM'' : IsUnit ((loopMatrixM γ n'' N).map (Int.castRingHom ℂ))) :
    let D := loopMatrixDReal γ n N
    let D' := Matrix.reindex (finCongr hν'.symm) (finCongr hν'.symm) (loopMatrixDReal γ n' N)
    let D'' := Matrix.reindex (finCongr hν''.symm) (finCongr hν''.symm) (loopMatrixDReal γ n'' N)
    let M := loopMatrixMReal γ n N
    let M' := Matrix.reindex (finCongr hν'.symm) (finCongr hν'.symm) (loopMatrixMReal γ n' N)
    let M'' := Matrix.reindex (finCongr hν''.symm) (finCongr hν''.symm) (loopMatrixMReal γ n'' N)
    let v := integralLoopVecReal γ n N
    let v' := fun j : Fin (oneCount γ n N) ↦ integralLoopVecReal γ n' N (j.cast hν')
    let v'' := fun j : Fin (oneCount γ n N) ↦ integralLoopVecReal γ n'' N (j.cast hν'')
    (slTransformRel D D v v ∧ slTransformRel D' D' v' v' ∧ slTransformRel D'' D'' v'' v'') ∧
    (orsTransformRel M M v v ∧ orsTransformRel M' M' v' v' ∧ orsTransformRel M'' M'' v'' v'') ∧
    (slTransformRel D D' v v' ↔ slTransformRel D' D v' v) ∧
    (orsTransformRel M M' v v' ↔ orsTransformRel M' M v' v) ∧
    (slTransformRel D D' v v' → slTransformRel D' D'' v' v'' → slTransformRel D D'' v v'') ∧
    (orsTransformRel M M' v v' → orsTransformRel M' M'' v' v'' → orsTransformRel M M'' v v'') := by
  have hD := isUnit_loopMatrixDReal_sub_three hγ hn hloop
  have hD' := isUnit_reindex_sub_three hγ hn' hloop' hν'.symm
  have hD'' := isUnit_reindex_sub_three hγ hn'' hloop'' hν''.symm
  have huM := (isUnit_loopMatrixM_complex_iff γ n N).mp hM
  have huM' := isUnit_reindex_M hM' hν'.symm; have huM'' := isUnit_reindex_M hM'' hν''.symm
  exact ⟨⟨slTransformRel_refl hD _, slTransformRel_refl hD' _, slTransformRel_refl hD'' _⟩,
    ⟨orsTransformRel_refl huM _, orsTransformRel_refl huM' _, orsTransformRel_refl huM'' _⟩,
    slTransformRel_symm_iff hD hD' _ _, orsTransformRel_symm_iff huM huM' _ _,
    slTransformRel_trans hD', orsTransformRel_trans huM'⟩

/-- Bundled `Equivalence` instance for `slTransformRel` on the subtype of odd loop-starting
integers of length $N$ and odd-step count $\nu$. -/
theorem equivalence_slLoopRel {γ N ν : ℕ} (hγ : Odd γ) :
    Equivalence (fun a b :
        {m : ℕ // Odd m ∧ StartsIntegralLoopOfLength γ m N ∧ oneCount γ m N = ν} ↦
      slTransformRel
        (Matrix.reindex (finCongr a.2.2.2) (finCongr a.2.2.2) (loopMatrixDReal γ a.1 N))
        (Matrix.reindex (finCongr b.2.2.2) (finCongr b.2.2.2) (loopMatrixDReal γ b.1 N))
        (fun j ↦ integralLoopVecReal γ a.1 N (j.cast a.2.2.2.symm))
        (fun j ↦ integralLoopVecReal γ b.1 N (j.cast b.2.2.2.symm))) :=
  ⟨fun a ↦ slTransformRel_refl (isUnit_reindex_sub_three hγ a.2.1 a.2.2.1 a.2.2.2) _,
   fun {a b} h ↦ (slTransformRel_symm_iff (isUnit_reindex_sub_three hγ a.2.1 a.2.2.1 a.2.2.2)
     (isUnit_reindex_sub_three hγ b.2.1 b.2.2.1 b.2.2.2) _ _).mp h,
   fun {_ b _} h1 h2 ↦ slTransformRel_trans
     (isUnit_reindex_sub_three hγ b.2.1 b.2.2.1 b.2.2.2) h1 h2⟩

/-- Bundled `Equivalence` instance for `orsTransformRel` on the subtype of odd loop-starting
integers of length $N$ and odd-step count $\nu$ with invertible $\mathcal{M}_m$. -/
theorem equivalence_orsLoopRel (γ N ν : ℕ) :
    Equivalence (fun a b :
        {m : ℕ // Odd m ∧ StartsIntegralLoopOfLength γ m N ∧ oneCount γ m N = ν ∧
          IsUnit ((loopMatrixM γ m N).map (Int.castRingHom ℂ))} ↦
      orsTransformRel
        (Matrix.reindex (finCongr a.2.2.2.1) (finCongr a.2.2.2.1) (loopMatrixMReal γ a.1 N))
        (Matrix.reindex (finCongr b.2.2.2.1) (finCongr b.2.2.2.1) (loopMatrixMReal γ b.1 N))
        (fun j ↦ integralLoopVecReal γ a.1 N (j.cast a.2.2.2.1.symm))
        (fun j ↦ integralLoopVecReal γ b.1 N (j.cast b.2.2.2.1.symm))) :=
  ⟨fun a ↦ orsTransformRel_refl (isUnit_reindex_M a.2.2.2.2 a.2.2.2.1) _,
   fun {a b} h ↦ (orsTransformRel_symm_iff (isUnit_reindex_M a.2.2.2.2 a.2.2.2.1)
     (isUnit_reindex_M b.2.2.2.2 b.2.2.2.1) _ _).mp h,
   fun {_ b _} h1 h2 ↦ orsTransformRel_trans (isUnit_reindex_M b.2.2.2.2 b.2.2.2.1) h1 h2⟩

/-! ### Homogeneous Affine Group and Isomorphism to `AffineEquiv` -/

private lemma lastRow_iff_single_vecMul {ν : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin ν) (Fin ν) F) :
    (∀ (hν : 0 < ν) (c : Fin ν), A ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ c =
      if c = ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ then 1 else 0) ↔ ∀ hν : 0 < ν,
      Pi.single ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ (1 : F) ᵥ* A =
        Pi.single ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ 1 := by
  have hs (hν : 0 < ν) (c : Fin ν) : (Pi.single ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ (1 : F) ᵥ* A)
      c = A ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ c := by
    rw [Matrix.vecMul, dotProduct, Fintype.sum_eq_single ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩
      (fun r hr ↦ by rw [Pi.single_eq_of_ne hr, zero_mul]), Pi.single_eq_same, one_mul]
  exact ⟨fun h hν ↦ funext fun c ↦ by rw [hs hν c, h hν c, Pi.single_apply],
    fun h hν c ↦ by simpa [hs hν c, Pi.single_apply] using congrFun (h hν) c⟩

/-- The homogeneous affine subgroup of $\mathrm{GL}(\nu, F)$ consisting of invertible matrices
whose bottom row (when $\nu > 0$) is the standard unit row vector $(0, \dots, 0, 1)$. -/
def homogeneousAffineGroup (ν : ℕ) (F : Type*) [Field F] :
    Subgroup (Matrix.GeneralLinearGroup (Fin ν) F) where
  carrier := {g | ∀ (hν : 0 < ν) (c : Fin ν),
    (g : Matrix (Fin ν) (Fin ν) F) ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ c =
      if c = ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ then 1 else 0}
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, lastRow_iff_single_vecMul] at ha hb ⊢
    exact fun hν ↦ by rw [Matrix.GeneralLinearGroup.coe_mul, ← Matrix.vecMul_vecMul, ha hν, hb hν]
  one_mem' := by
    rw [Set.mem_ofPred_eq, lastRow_iff_single_vecMul]
    exact fun hν ↦ by rw [Matrix.GeneralLinearGroup.coe_one, Matrix.vecMul_one]
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq, lastRow_iff_single_vecMul] at hg ⊢; intro hν
    conv_lhs => rw [← hg hν]
    rw [Matrix.vecMul_vecMul, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.vecMul_one]

@[simp, grind =]
theorem mem_homogeneousAffineGroup_iff {ν : ℕ} {F : Type*} [Field F]
    (g : Matrix.GeneralLinearGroup (Fin ν) F) :
    g ∈ homogeneousAffineGroup ν F ↔ ∀ (hν : 0 < ν) (c : Fin ν),
      (g : Matrix (Fin ν) (Fin ν) F) ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ c =
        if c = ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ then 1 else 0 := by rfl

/-- Compatibility bridge identifying `homogeneousAffineGroup (m + 1) ℝ` with the canonical
`PaperLib` subgroup `Matrix.realAffineSubgroup m`. -/
theorem homogeneousAffineGroup_succ_real_eq_realAffineSubgroup (m : ℕ) :
    homogeneousAffineGroup (m + 1) ℝ = Matrix.realAffineSubgroup m := by
  ext g
  rw [mem_homogeneousAffineGroup_iff, Matrix.mem_realAffineSubgroup_iff]
  refine ⟨fun h j ↦ h (Nat.succ_pos m) j, fun h _ j ↦ h j⟩
private abbrev homLinBlock {m : ℕ} {F : Type*} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :=
  A.submatrix Fin.castSucc Fin.castSucc
private abbrev homTransVec {m : ℕ} {F : Type*} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :
    Fin m → F := fun i ↦ A i.castSucc (Fin.last m)

private lemma homLinBlock_mul {m : ℕ} {F : Type*} [Field F]
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    (hB : ∀ c : Fin (m + 1), B (Fin.last m) c = if c = Fin.last m then 1 else 0) :
    homLinBlock (A * B) = homLinBlock A * homLinBlock B := by
  ext i j; simp only [homLinBlock, Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_castSucc,
    hB, (Fin.castSucc_lt_last j).ne, ↓reduceIte, mul_zero, add_zero]
private lemma homTransVec_mul {m : ℕ} {F : Type*} [Field F]
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    (hB : ∀ c : Fin (m + 1), B (Fin.last m) c = if c = Fin.last m then 1 else 0) :
    homTransVec (A * B) = homLinBlock A *ᵥ homTransVec B + homTransVec A := by
  ext i; simp only [homTransVec, homLinBlock, Matrix.submatrix_apply, Matrix.mul_apply,
    Fin.sum_univ_castSucc, hB, ↓reduceIte, mul_one, Pi.add_apply, Matrix.mulVec, dotProduct]
private def augAffineMatrix {m : ℕ} {F : Type*} [Zero F] [One F]
    (L : Matrix (Fin m) (Fin m) F) (b : Fin m → F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  Matrix.of fun r c : Fin (m + 1) ↦ if hr : r.val < m then
    if hc : c.val < m then L ⟨r.val, hr⟩ ⟨c.val, hc⟩ else b ⟨r.val, hr⟩
    else if c = Fin.last m then 1 else 0
private lemma eq_of_homBlocks {m : ℕ} {F : Type*} [Field F]
    {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) F}
    (hA : ∀ c, A (Fin.last m) c = if c = Fin.last m then 1 else 0)
    (hB : ∀ c, B (Fin.last m) c = if c = Fin.last m then 1 else 0)
    (hL : homLinBlock A = homLinBlock B) (hb : homTransVec A = homTransVec B) : A = B := by
  ext r c; exact Fin.lastCases (by rw [hA c, hB c]) (fun i ↦ Fin.lastCases (congrFun hb i)
    (fun j ↦ congrFun (congrFun hL i) j) c) r
private lemma homLinBlock_aug {m : ℕ} {F : Type*} [Zero F] [One F]
    (L : Matrix (Fin m) (Fin m) F) (b : Fin m → F) : homLinBlock (augAffineMatrix L b) = L := by
  ext i j; simp [homLinBlock, augAffineMatrix, i.isLt, j.isLt]
private lemma homTransVec_aug {m : ℕ} {F : Type*} [Zero F] [One F]
    (L : Matrix (Fin m) (Fin m) F) (b : Fin m → F) : homTransVec (augAffineMatrix L b) = b := by
  ext i; simp [homTransVec, augAffineMatrix, i.isLt, Fin.val_last]
private lemma augAffineMatrix_last {m : ℕ} {F : Type*} [Zero F] [One F]
    (L : Matrix (Fin m) (Fin m) F) (b : Fin m → F) (c : Fin (m + 1)) :
    augAffineMatrix L b (Fin.last m) c = if c = Fin.last m then 1 else 0 := by
  simp [augAffineMatrix, Fin.val_last]
private lemma augAffineMatrix_mul {m : ℕ} {F : Type*} [Field F]
    (L₁ L₂ : Matrix (Fin m) (Fin m) F) (b₁ b₂ : Fin m → F) :
    augAffineMatrix L₁ b₁ * augAffineMatrix L₂ b₂ = augAffineMatrix (L₁ * L₂) (L₁ *ᵥ b₂ + b₁) := by
  refine eq_of_homBlocks (fun c ↦ ?_) (augAffineMatrix_last _ _)
    (by rw [homLinBlock_mul _ _ (augAffineMatrix_last _ _), homLinBlock_aug, homLinBlock_aug,
      homLinBlock_aug])
    (by rw [homTransVec_mul _ _ (augAffineMatrix_last _ _), homLinBlock_aug, homTransVec_aug,
      homTransVec_aug, homTransVec_aug])
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ ↦ by
    rw [augAffineMatrix_last, ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.castSucc_lt_last i).ne,
      zero_mul]]; simp [augAffineMatrix_last]

private noncomputable def homAffToFun {m : ℕ} {F : Type*} [Field F]
    (g : homogeneousAffineGroup (m + 1) F) : (Fin m → F) ≃ᵃ[F] (Fin m → F) :=
  let G : Matrix (Fin (m + 1)) (Fin (m + 1)) F := g.1
  let Gi : Matrix (Fin (m + 1)) (Fin (m + 1)) F := (g⁻¹).1
  have hG := g.2 (Nat.succ_pos m); have hGi := (g⁻¹).2 (Nat.succ_pos m)
  have h1 : G * Gi = 1 := by change g.1.1 * (g.1⁻¹).1 = 1; rw [← Matrix.GeneralLinearGroup.coe_mul,
    mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
  have h2 : Gi * G = 1 := by change (g.1⁻¹).1 * g.1.1 = 1; rw [← Matrix.GeneralLinearGroup.coe_mul,
    inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
  have hL1 : homLinBlock Gi * homLinBlock G = 1 := by
    rw [← homLinBlock_mul _ _ hG, h2]; ext i j; simp [homLinBlock, Matrix.one_apply]
  have hL2 : homLinBlock G * homLinBlock Gi = 1 := by
    rw [← homLinBlock_mul _ _ hGi, h1]; ext i j; simp [homLinBlock, Matrix.one_apply]
  have hb1 : homLinBlock Gi *ᵥ homTransVec G + homTransVec Gi = 0 := by
    rw [← homTransVec_mul _ _ hG, h2]; ext i; simp [homTransVec, (Fin.castSucc_lt_last i).ne]
  have hb2 : homLinBlock G *ᵥ homTransVec Gi + homTransVec G = 0 := by
    rw [← homTransVec_mul _ _ hGi, h1]; ext i; simp [homTransVec, (Fin.castSucc_lt_last i).ne]
  { toFun := fun x ↦ homLinBlock G *ᵥ x + homTransVec G
    invFun := fun y ↦ homLinBlock Gi *ᵥ y + homTransVec Gi
    left_inv := fun x ↦ by dsimp only; rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hL1,
      Matrix.one_mulVec, add_assoc, hb1, add_zero]
    right_inv := fun y ↦ by dsimp only; rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hL2,
      Matrix.one_mulVec, add_assoc, hb2, add_zero]
    linear := LinearEquiv.ofLinearMap (Matrix.toLin' (homLinBlock G))
      (Matrix.toLin' (homLinBlock Gi)) (by rw [← Matrix.toLin'_mul, hL2, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hL1, Matrix.toLin'_one])
    map_vadd' := fun p v ↦ by
      change homLinBlock G *ᵥ (v + p) + homTransVec G = homLinBlock G *ᵥ v +
        (homLinBlock G *ᵥ p + homTransVec G)
      rw [Matrix.mulVec_add, add_assoc] }

private noncomputable def homAffInvFun {m : ℕ} {F : Type*} [Field F]
    (e : (Fin m → F) ≃ᵃ[F] (Fin m → F)) : homogeneousAffineGroup (m + 1) F :=
  let matOf (f : (Fin m → F) ≃ᵃ[F] (Fin m → F)) :=
    augAffineMatrix (LinearMap.toMatrix' f.linear.toLinearMap) (f 0)
  have hm : ∀ f₁ f₂, matOf (f₁ * f₂) = matOf f₁ * matOf f₂ := fun f₁ f₂ ↦ by
    dsimp only [matOf]; rw [augAffineMatrix_mul]; congr 1
    · exact LinearMap.toMatrix'_comp f₁.linear.toLinearMap f₂.linear.toLinearMap
    · have ha : (f₁ * f₂) (0 : Fin m → F) = f₁.linear (f₂ 0) +ᵥ f₁ 0 := by
        rw [AffineEquiv.coe_mul, Function.comp_apply, ← show f₂ (0 : Fin m → F) +ᵥ (0 : Fin m → F)
          = f₂ 0 from add_zero _, AffineEquiv.map_vadd]; simp [vadd_eq_add]
      rw [ha]; change f₁.linear (f₂ 0) + f₁ 0 = LinearMap.toMatrix' f₁.linear *ᵥ f₂ 0 + f₁ 0
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  have h1 : matOf 1 = 1 := by
    dsimp only [matOf]; refine eq_of_homBlocks (augAffineMatrix_last _ _)
      (fun c ↦ by simp [Matrix.one_apply, eq_comm]) ?_
      (by ext i; simp [homTransVec, augAffineMatrix, i.isLt, (Fin.castSucc_lt_last i).ne])
    rw [homLinBlock_aug, show (1 : (Fin m → F) ≃ᵃ[F] (Fin m → F)).linear.toLinearMap = LinearMap.id
      from rfl, LinearMap.toMatrix'_id]; ext i j; simp [homLinBlock, Matrix.one_apply]
  ⟨⟨matOf e, matOf e⁻¹, by rw [← hm, mul_inv_cancel, h1], by rw [← hm, inv_mul_cancel, h1]⟩,
    fun _ c ↦ augAffineMatrix_last _ _ c⟩

/-- Canonical group isomorphism between the $(m + 1) \times (m + 1)$ homogeneous affine matrix
group `homogeneousAffineGroup (m + 1) F` and the group of affine equivalences
`(Fin m → F) ≃ᵃ[F] (Fin m → F)`. -/
noncomputable def homogeneousAffineGroupEquivAffineEquiv (m : ℕ) (F : Type*) [Field F] :
    homogeneousAffineGroup (m + 1) F ≃* ((Fin m → F) ≃ᵃ[F] (Fin m → F)) where
  toFun := homAffToFun
  invFun := homAffInvFun
  left_inv g := by
    ext r c; change augAffineMatrix (LinearMap.toMatrix' (Matrix.toLin' (homLinBlock
      (g.1 : Matrix _ _ F)))) (homLinBlock (g.1 : Matrix _ _ F) *ᵥ 0 +
      homTransVec (g.1 : Matrix _ _ F)) r c = (g.1 : Matrix _ _ F) r c
    rw [LinearMap.toMatrix'_toLin', Matrix.mulVec_zero, zero_add]
    exact congrFun (congrFun (eq_of_homBlocks (augAffineMatrix_last _ _) (g.2 (Nat.succ_pos m))
      (homLinBlock_aug _ _) (homTransVec_aug _ _)) r) c
  right_inv e := by
    ext x i; have hx : e x = e.linear x + e 0 := by
      conv_lhs => rw [show x = x +ᵥ (0 : Fin m → F) from (add_zero _).symm, AffineEquiv.map_vadd]
      simp [vadd_eq_add]
    change (homLinBlock (augAffineMatrix (LinearMap.toMatrix' e.linear.toLinearMap) (e 0)) *ᵥ x +
      homTransVec (augAffineMatrix (LinearMap.toMatrix' e.linear.toLinearMap) (e 0))) i = (e x) i
    rw [homLinBlock_aug, homTransVec_aug, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix', hx]; rfl
  map_mul' g₁ g₂ := by
    ext x i; have h2 := g₂.2 (Nat.succ_pos m)
    let A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) F := g₁.1
    let A₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) F := g₂.1
    change (homLinBlock (A₁ * A₂) *ᵥ x + homTransVec (A₁ * A₂)) i = (homLinBlock A₁ *ᵥ
      (homLinBlock A₂ *ᵥ x + homTransVec A₂) + homTransVec A₁) i
    rw [homLinBlock_mul A₁ A₂ h2, homTransVec_mul A₁ A₂ h2, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, add_assoc]

@[simp, grind =]
theorem homogeneousAffineGroupEquivAffineEquiv_apply {m : ℕ} {F : Type*} [Field F]
    (g : homogeneousAffineGroup (m + 1) F) (x : Fin m → F) :
    homogeneousAffineGroupEquivAffineEquiv m F g x =
      (g.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F).submatrix Fin.castSucc Fin.castSucc *ᵥ x +
        fun i ↦ (g.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc (Fin.last m) := by rfl

/-! ### Eigenmatrix $\mathcal{A}_n$ and Affine Fixed-Point Theorem -/

/-- The $\nu \times \nu$ operator
$\mathcal{A}_n = \mathcal{M}_n \, \mathrm{diag}\!\left(\frac{3^{\nu - 1 - j}}{2^\rho - 3^\nu}
\right) (\mathcal{D}_n - 3 I_\nu)$ fixing $[n]$ with eigenvalue $1$. -/
noncomputable def loopEigenMatrixA (γ n N : ℕ) :
    Matrix (Fin (oneCount γ n N)) (Fin (oneCount γ n N)) ℝ :=
  loopMatrixMReal γ n N * Matrix.diagonal (fun j : Fin (oneCount γ n N) ↦
    (3 : ℝ) ^ (oneCount γ n N - 1 - j.val) /
      ((2 : ℝ) ^ zeroCount γ n N - (3 : ℝ) ^ oneCount γ n N)) * (loopMatrixDReal γ n N - 3 • 1)

theorem loopEigenMatrixA_def (γ n N : ℕ) :
    loopEigenMatrixA γ n N = loopMatrixMReal γ n N * Matrix.diagonal (fun j : Fin (oneCount γ n N) ↦
      (3 : ℝ) ^ (oneCount γ n N - 1 - j.val) /
        ((2 : ℝ) ^ zeroCount γ n N - (3 : ℝ) ^ oneCount γ n N)) *
      (loopMatrixDReal γ n N - 3 • 1) := by rfl

/-- Combined $\mathrm{SL}$ and one-row-sum closed-loop identity
$[n] = (\mathcal{D}_n - 3 I_\nu)^{-1} (\mathcal{D}_{\tilde{n}} - 3 I_\nu)
\mathcal{M}_{\tilde{n}} \mathcal{M}_n^{-1} [n]$. -/
theorem pap_part1_combined_transform {γ n n' N : ℕ} (hγ : Odd γ) (hn : Odd n) (hn' : Odd n')
    (hloop : StartsIntegralLoopOfLength γ n N) (hloop' : StartsIntegralLoopOfLength γ n' N)
    (hν : oneCount γ n N = oneCount γ n' N)
    (hM : IsUnit ((loopMatrixM γ n N).map (Int.castRingHom ℂ))) :
    integralLoopVecReal γ n N =
      ((loopMatrixDReal γ n N - 3 • 1)⁻¹ *
        (Matrix.reindex (finCongr hν.symm) (finCongr hν.symm) (loopMatrixDReal γ n' N) - 3 • 1) *
        Matrix.reindex (finCongr hν.symm) (finCongr hν.symm) (loopMatrixMReal γ n' N) *
        (loopMatrixMReal γ n N)⁻¹) *ᵥ integralLoopVecReal γ n N := by
  have hsl := integralLoopVecReal_eq_slLoopTransform_mulVec hγ hn hn' hloop hloop' hν
  rw [coe_slLoopTransform] at hsl
  have hsl_rev := (slTransformRel_symm_iff (isUnit_loopMatrixDReal_sub_three hγ hn hloop)
    (isUnit_reindex_sub_three hγ hn' hloop' hν.symm) _ _).mpr hsl
  rw [slTransformRel_iff] at hsl_rev; conv_lhs =>
    rw [hsl_rev, ors_loop_transform hγ hn hn' hloop hloop' hν hM, Matrix.mulVec_mulVec]
  rw [Matrix.mul_assoc ((loopMatrixDReal γ n N - 3 • 1)⁻¹ * _)]
/-- Eigenvector identity $[n] = \mathcal{A}_n [n]$ with eigenvalue $1$. -/
theorem pap_part2_eigenvec {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) :
    integralLoopVecReal γ n N = loopEigenMatrixA γ n N *ᵥ integralLoopVecReal γ n N := by
  rw [loopEigenMatrixA_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    loopMatrixDReal_sub_three_mulVec hn hloop]
  have hdiag : Matrix.diagonal (fun j : Fin (oneCount γ n N) ↦
      (3 : ℝ) ^ (oneCount γ n N - 1 - j.val) /
        ((2 : ℝ) ^ zeroCount γ n N - (3 : ℝ) ^ oneCount γ n N)) *ᵥ
      ((γ : ℝ) • onesVec (oneCount γ n N) ℝ) = ((γ : ℝ) / ((2 : ℝ) ^ zeroCount γ n N -
      (3 : ℝ) ^ oneCount γ n N)) • fun j : Fin (oneCount γ n N) ↦
      (threeVec (oneCount γ n N) j : ℝ) := by
    ext j; simp [Matrix.mulVec_diagonal, onesVec_apply, threeVec_apply]; ring
  rw [hdiag, Matrix.mulVec_smul, ← integralLoopVecReal_eq_smul_loopMatrixMReal_mulVec hγ hn hloop]

/-- Initial-row block decomposition of $\mathcal{A}_n$: row $0$ of `loopEigenMatrixA` equals the
standard unit basis vector $e_0 = (1, 0, \dots, 0)$. -/
theorem loopEigenMatrixA_row_zero {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N)
    (hν : 0 < oneCount γ n N := oneCount_pos_of_startsIntegralLoopOfLength hn.pos hloop)
    (c : Fin (oneCount γ n N)) :
    loopEigenMatrixA γ n N ⟨0, hν⟩ c = if c = ⟨0, hν⟩ then 1 else 0 := by
  let ν := oneCount γ n N; let ρ := zeroCount γ n N; let Δ : ℝ := (2 : ℝ) ^ ρ - (3 : ℝ) ^ ν
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by
    exact_mod_cast three_pow_lt_two_pow_of_startsIntegralLoopOfLength hγ hn.pos hloop))
  let B := loopMatrixMReal γ n N * Matrix.diagonal (fun j : Fin ν ↦ (3 : ℝ) ^ (ν - 1 - j.val) / Δ)
  have hB0 (k : Fin ν) : B ⟨0, hν⟩ k = (2 : ℝ) ^ (∑ r ∈ Finset.range k.val,
      loopGapVec γ n N ⟨r % ν, Nat.mod_lt _ hν⟩) * ((3 : ℝ) ^ (ν - 1 - k.val) / Δ) := by
    dsimp only [B]; rw [Matrix.mul_diagonal, loopMatrixMReal_apply, loopMatrixM_apply]
    simp only [zero_add, Int.cast_pow, Int.cast_ofNat]; rfl
  have hpow2 (m : ℕ) (hm : m < ν) : (2 : ℝ) ^ (∑ r ∈ Finset.range m,
      loopGapVec γ n N ⟨r % ν, Nat.mod_lt _ hν⟩) * (2 : ℝ) ^ loopGapVec γ n N ⟨m, hm⟩ =
      (2 : ℝ) ^ (∑ r ∈ Finset.range (m + 1), loopGapVec γ n N ⟨r % ν, Nat.mod_lt _ hν⟩) := by
    rw [← pow_add, Finset.sum_range_succ,
      show (⟨m % ν, Nat.mod_lt _ hν⟩ : Fin _) = ⟨m, hm⟩ from Fin.ext (Nat.mod_eq_of_lt hm)]
  rw [loopEigenMatrixA_def, Matrix.mul_sub, Matrix.sub_apply, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  change (B * loopMatrixDReal γ n N) ⟨0, hν⟩ c - 3 * B ⟨0, hν⟩ c = _; rw [Matrix.mul_apply]
  let kp : Fin ν := ⟨(c.val + ν - 1) % ν, Nat.mod_lt _ hν⟩
  have hk_iff (k : Fin ν) : (k.val + 1) % ν = c.val ↔ k = kp := by
    refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ ?_⟩
    · rw [← Nat.mod_eq_of_lt k.isLt, ← Nat.add_mod_right k.val ν, show k.val + ν =
        k.val + 1 + (ν - 1) by omega, ← Nat.mod_add_mod, h,
        show c.val + (ν - 1) = c.val + ν - 1 by omega]
    · rw [h, show kp.val = (c.val + ν - 1) % ν from rfl, Nat.mod_add_mod,
        show c.val + ν - 1 + 1 = c.val + ν by omega, Nat.add_mod_right, Nat.mod_eq_of_lt c.isLt]
  rw [Finset.sum_eq_single kp]
  · rw [loopMatrixDReal_apply, loopMatrixD_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd ((hk_iff kp).mpr rfl) h]; push_cast
    by_cases hc0 : c = ⟨0, hν⟩
    · subst hc0; have hkv : kp.val = ν - 1 := by
        dsimp only [kp]; simp [Nat.mod_eq_of_lt (show ν - 1 < ν by omega)]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hB0 kp, hB0 ⟨0, hν⟩, hkv, Nat.sub_self,
        pow_zero]; simp only [Finset.range_zero, Finset.sum_empty, Nat.sub_zero]
      have hfull := hpow2 (ν - 1) (by omega)
      have hsf : (∑ r ∈ Finset.range (ν - 1 + 1),
          loopGapVec γ n N ⟨r % ν, Nat.mod_lt _ hν⟩) = ρ := by
        dsimp only [ρ]; rw [show ν - 1 + 1 = ν by omega, ← Fin.sum_univ_eq_sum_range,
          ← sum_loopGapVec_eq_zeroCount (γ := γ) (len := N) hn]
        exact Finset.sum_congr rfl fun x _ ↦
          congrArg (loopGapVec γ n N) (Fin.ext (Nat.mod_eq_of_lt x.isLt))
      rw [show (⟨ν - 1, by omega⟩ : Fin _) = kp from Fin.ext hkv.symm, hsf] at hfull
      calc _ = ((2 : ℝ) ^ (∑ r ∈ Finset.range (ν - 1), loopGapVec γ n N ⟨r % ν, Nat.mod_lt _ hν⟩)
          * (2 : ℝ) ^ loopGapVec γ n N kp - 3 * (3 : ℝ) ^ (ν - 1)) / Δ := by ring
        _ = ((2 : ℝ) ^ ρ - (3 : ℝ) ^ ν) / Δ := by rw [hfull, show (3 : ℝ) * (3 : ℝ) ^ (ν - 1) =
          (3 : ℝ) ^ ν by rw [← pow_succ', show ν - 1 + 1 = ν by omega]]
        _ = 1 := div_self hΔ
    · have hc_pos : 0 < c.val := Nat.pos_of_ne_zero fun h ↦ hc0 (Fin.ext h)
      have hkv : kp.val = c.val - 1 := by dsimp only [kp]; rw [show c.val + ν - 1 =
        (c.val - 1) + ν by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc0, hB0 kp, hB0 c, hkv]
      have hpart := hpow2 (c.val - 1) (by omega)
      rw [show (⟨c.val - 1, by omega⟩ : Fin _) = kp from Fin.ext hkv.symm,
        show c.val - 1 + 1 = c.val by omega] at hpart
      rw [show (3 : ℝ) ^ (ν - 1 - (c.val - 1)) = 3 * (3 : ℝ) ^ (ν - 1 - c.val) by
        have := c.isLt; rw [← pow_succ', show ν - 1 - (c.val - 1) = ν - 1 - c.val + 1 by omega]]
      calc _ = ((2 : ℝ) ^ (∑ r ∈ Finset.range (c.val - 1),
              loopGapVec γ n N ⟨r % ν, Nat.mod_lt _ hν⟩) * (2 : ℝ) ^ loopGapVec γ n N kp -
            (2 : ℝ) ^ (∑ r ∈ Finset.range c.val, loopGapVec γ n N ⟨r % ν, Nat.mod_lt _ hν⟩)) *
          (3 * (3 : ℝ) ^ (ν - 1 - c.val) / Δ) := by ring
        _ = 0 := by rw [hpart, sub_self, zero_mul]
  · intro k _ hk; rw [loopMatrixDReal_apply, loopMatrixD_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (fun h ↦ hk ((hk_iff k).mp h)), Int.cast_zero, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma cyclicPermMatrix_inv_eq_transpose (ν : ℕ) :
    (cyclicPermMatrix ν ℝ)⁻¹ = (cyclicPermMatrix ν ℝ)ᵀ := by
  have hu : IsUnit (cyclicPermMatrix ν ℝ) := ⟨⟨cyclicPermMatrix ν ℝ,
    (cyclicPermMatrix ν ℝ)ᵀ, cyclicPermMatrix_mul_transpose ν ℝ,
    transpose_mul_cyclicPermMatrix ν ℝ⟩, rfl⟩
  rw [← Matrix.mul_one (cyclicPermMatrix ν ℝ)⁻¹, ← cyclicPermMatrix_mul_transpose ν ℝ,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    Matrix.one_mul]

/-- Invertibility of `loopEigenMatrixA` over $\mathbb{R}$ when $\mathcal{M}_n$ is invertible over
$\mathbb{C}$. -/
theorem isUnit_loopEigenMatrixA {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N)
    (hM : IsUnit ((loopMatrixM γ n N).map (Int.castRingHom ℂ))) :
    IsUnit (loopEigenMatrixA γ n N) := by
  rw [loopEigenMatrixA_def]
  have hΔ : (2 : ℝ) ^ zeroCount γ n N - (3 : ℝ) ^ oneCount γ n N ≠ 0 := sub_ne_zero.mpr (ne_of_gt
    (by exact_mod_cast three_pow_lt_two_pow_of_startsIntegralLoopOfLength hγ hn.pos hloop))
  have huDiag : IsUnit (Matrix.diagonal (fun j : Fin (oneCount γ n N) ↦
      (3 : ℝ) ^ (oneCount γ n N - 1 - j.val) /
        ((2 : ℝ) ^ zeroCount γ n N - (3 : ℝ) ^ oneCount γ n N))) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ div_ne_zero (by positivity) hΔ
  exact (((isUnit_loopMatrixM_complex_iff γ n N).mp hM).mul huDiag).mul
    (isUnit_loopMatrixDReal_sub_three hγ hn hloop)

/-- Lift of the $\mathcal{P}$-conjugated eigenmatrix $\mathcal{P} \mathcal{A}_n \mathcal{P}^{-1}$
into $\mathrm{GL}(\nu, \mathbb{R})$ when $\mathcal{M}_n$ is invertible over $\mathbb{C}$. -/
noncomputable def papConjGL {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N)
    (hM : IsUnit ((loopMatrixM γ n N).map (Int.castRingHom ℂ))) :
    Matrix.GeneralLinearGroup (Fin (oneCount γ n N)) ℝ :=
  let P := cyclicPermMatrix (oneCount γ n N) ℝ
  have huP : IsUnit P :=
    ⟨⟨P, Pᵀ, cyclicPermMatrix_mul_transpose _ ℝ, transpose_mul_cyclicPermMatrix _ ℝ⟩, rfl⟩
  have huPinv : IsUnit P⁻¹ := by rw [cyclicPermMatrix_inv_eq_transpose]; exact
    ⟨⟨Pᵀ, P, transpose_mul_cyclicPermMatrix _ ℝ, cyclicPermMatrix_mul_transpose _ ℝ⟩, rfl⟩
  Matrix.GeneralLinearGroup.mk'' (P * loopEigenMatrixA γ n N * P⁻¹)
    ((Matrix.isUnit_iff_isUnit_det _).mp ((huP.mul (isUnit_loopEigenMatrixA hγ hn hloop hM)).mul
      huPinv))

@[simp, grind =]
theorem coe_papConjGL {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N)
    (hM : IsUnit ((loopMatrixM γ n N).map (Int.castRingHom ℂ))) :
    (papConjGL hγ hn hloop hM : Matrix (Fin (oneCount γ n N)) (Fin (oneCount γ n N)) ℝ) =
      cyclicPermMatrix (oneCount γ n N) ℝ * loopEigenMatrixA γ n N *
        (cyclicPermMatrix (oneCount γ n N) ℝ)⁻¹ := by rfl

/-- Membership $\mathcal{P} \mathcal{A}_n \mathcal{P}^{-1} \in \mathrm{Aff}(\nu - 1, \mathbb{R})$
in the homogeneous affine subgroup `homogeneousAffineGroup`. -/
theorem pap_part3_conj_mem_affine {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N)
    (hM : IsUnit ((loopMatrixM γ n N).map (Int.castRingHom ℂ))) :
    papConjGL hγ hn hloop hM ∈ homogeneousAffineGroup (oneCount γ n N) ℝ := by
  rw [mem_homogeneousAffineGroup_iff, coe_papConjGL, cyclicPermMatrix_inv_eq_transpose]; intro hν c
  let ν := oneCount γ n N; let lastIdx : Fin ν := ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩
  have hlm : (lastIdx.val + 1) % ν = 0 := by
    dsimp only [lastIdx]; rw [show ν - 1 + 1 = ν by omega, Nat.mod_self]
  have hmr (M : Matrix (Fin ν) (Fin ν) ℝ) : (cyclicPermMatrix ν ℝ * M) lastIdx = M ⟨0, hν⟩ := by
    ext k; rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, hν⟩]
    · simp [cyclicPermMatrix_apply, hlm]
    · intro l _ hl; simp [cyclicPermMatrix_apply, show (lastIdx.val + 1) % ν ≠ l.val by
        rw [hlm]; exact fun h ↦ hl (Fin.ext h.symm)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hE : (cyclicPermMatrix ν ℝ * loopEigenMatrixA γ n N * (cyclicPermMatrix ν ℝ)ᵀ) lastIdx c =
      if (c.val + 1) % ν = 0 then 1 else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, hν⟩]
    · rw [hmr, loopEigenMatrixA_row_zero hγ hn hloop hν ⟨0, hν⟩]; simp [cyclicPermMatrix_apply]
    · intro l _ hl; rw [hmr, loopEigenMatrixA_row_zero hγ hn hloop hν l]; simp [hl]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hc_iff : (c.val + 1) % ν = 0 ↔ c = lastIdx := by
    rw [Fin.ext_iff]; dsimp only [lastIdx]; by_cases h1 : c.val + 1 < ν
    · rw [Nat.mod_eq_of_lt h1]; omega
    · rw [show c.val + 1 = ν by have := c.isLt; omega, Nat.mod_self]; omega
  change (cyclicPermMatrix ν ℝ * loopEigenMatrixA γ n N * (cyclicPermMatrix ν ℝ)ᵀ) lastIdx c =
    if c = lastIdx then 1 else 0; rw [hE]; simp only [hc_iff]

/-- Bridge placing the reindexed $\mathcal{P} \mathcal{A}_n \mathcal{P}^{-1}$ inside the
canonical `PaperLib` subgroup `Matrix.realAffineSubgroup (oneCount γ n N - 1)`. -/
theorem papConjGL_mem_realAffineSubgroup {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N)
    (hM : IsUnit ((loopMatrixM γ n N).map (Int.castRingHom ℂ))) :
    Units.map
      (Matrix.reindexAlgEquiv ℝ ℝ
        (finCongr (Nat.sub_add_cancel (oneCount_pos_of_startsIntegralLoopOfLength hn.pos
          hloop)).symm)).toMulEquiv.toMonoidHom
      (papConjGL hγ hn hloop hM) ∈ Matrix.realAffineSubgroup (oneCount γ n N - 1) := by
  have hν := oneCount_pos_of_startsIntegralLoopOfLength hn.pos hloop
  rw [← homogeneousAffineGroup_succ_real_eq_realAffineSubgroup, mem_homogeneousAffineGroup_iff]
  intro _ c
  simpa [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Fin.ext_iff] using
    (mem_homogeneousAffineGroup_iff _).mp (pap_part3_conj_mem_affine hγ hn hloop hM) hν
      (c.cast (Nat.sub_add_cancel hν))

/-- The inhomogeneous affine equivalence on $\mathbb{R}^{\nu - 1}$ associated to
$\mathcal{P} \mathcal{A}_n \mathcal{P}^{-1}$ via `homogeneousAffineGroupEquivAffineEquiv`. -/
noncomputable def papAffineEquiv {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N)
    (hM : IsUnit ((loopMatrixM γ n N).map (Int.castRingHom ℂ))) :
    (Fin (oneCount γ n N - 1) → ℝ) ≃ᵃ[ℝ] (Fin (oneCount γ n N - 1) → ℝ) :=
  let hν := oneCount_pos_of_startsIntegralLoopOfLength hn.pos hloop
  let heq := Nat.sub_add_cancel hν
  let g0 : Matrix.GeneralLinearGroup (Fin (oneCount γ n N - 1 + 1)) ℝ := Units.map
    (Matrix.reindexAlgEquiv ℝ ℝ (finCongr heq.symm)).toMulEquiv.toMonoidHom
      (papConjGL hγ hn hloop hM)
  have hg0 : g0 ∈ homogeneousAffineGroup (oneCount γ n N - 1 + 1) ℝ := by
    rw [mem_homogeneousAffineGroup_iff]; intro _ c
    simpa [g0, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Fin.ext_iff] using
      (mem_homogeneousAffineGroup_iff _).mp (pap_part3_conj_mem_affine hγ hn hloop hM) hν
        (c.cast heq)
  homogeneousAffineGroupEquivAffineEquiv (oneCount γ n N - 1) ℝ ⟨g0, hg0⟩

/-- Shifted eigenvector identity
$\mathcal{P} [n] = (\mathcal{P} \mathcal{A}_n \mathcal{P}^{-1}) (\mathcal{P} [n])$. -/
theorem pap_part4_shifted_eigenvec {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) :
    cyclicPermMatrix (oneCount γ n N) ℝ *ᵥ integralLoopVecReal γ n N =
      (cyclicPermMatrix (oneCount γ n N) ℝ * loopEigenMatrixA γ n N *
        (cyclicPermMatrix (oneCount γ n N) ℝ)⁻¹) *ᵥ
        (cyclicPermMatrix (oneCount γ n N) ℝ *ᵥ integralLoopVecReal γ n N) := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, cyclicPermMatrix_inv_eq_transpose,
    transpose_mul_cyclicPermMatrix _ ℝ, Matrix.mul_one, ← Matrix.mulVec_mulVec,
    ← pap_part2_eigenvec hγ hn hloop]

/-- Homogeneous fixed-point property: $\mathcal{P} [n]$ is a fixed point of left-multiplication by
$\mathcal{P} \mathcal{A}_n \mathcal{P}^{-1}$. -/
theorem pap_part5_fixedPt {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) :
    Function.IsFixedPt (fun v ↦ (cyclicPermMatrix (oneCount γ n N) ℝ * loopEigenMatrixA γ n N *
        (cyclicPermMatrix (oneCount γ n N) ℝ)⁻¹) *ᵥ v)
      (cyclicPermMatrix (oneCount γ n N) ℝ *ᵥ integralLoopVecReal γ n N) :=
  (pap_part4_shifted_eigenvec hγ hn hloop).symm
/-- Projectively normalized inhomogeneous fixed-point theorem: since the bottom coordinate of
$\mathcal{P} [n]$ equals $n > 0$, the dehomogenized vector in $\mathbb{R}^{\nu - 1}$ obtained by
dividing the first $\nu - 1$ entries of $\mathcal{P} [n]$ by $n$ is a fixed point of
`papAffineEquiv`. -/
theorem pap_inhomogeneous_fixedPt {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N)
    (hM : IsUnit ((loopMatrixM γ n N).map (Int.castRingHom ℂ))) :
    Function.IsFixedPt (papAffineEquiv hγ hn hloop hM)
      (fun i : Fin (oneCount γ n N - 1) ↦
        (cyclicPermMatrix (oneCount γ n N) ℝ *ᵥ integralLoopVecReal γ n N)
          ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩ / (n : ℝ)) := by
  set ν := oneCount γ n N; have hν := oneCount_pos_of_startsIntegralLoopOfLength hn.pos hloop
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.pos.ne'
  let C := cyclicPermMatrix ν ℝ * loopEigenMatrixA γ n N * (cyclicPermMatrix ν ℝ)⁻¹
  let w := cyclicPermMatrix ν ℝ *ᵥ integralLoopVecReal γ n N
  let ι (j : Fin (ν - 1)) : Fin ν := ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le _ _)⟩
  have hw_last : w ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ = (n : ℝ) := by
    dsimp only [w]; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, hν⟩]
    · have hm : (ν - 1 + 1) % ν = 0 := by rw [show ν - 1 + 1 = ν by omega, Nat.mod_self]
      rw [cyclicPermMatrix_apply, Fin.val_mk, ite_eq_left_iff.mpr fun h ↦ absurd hm h, one_mul,
        integralLoopVecReal_apply, integralLoopVec_apply, oddIndex_zero_of_odd hn hν,
        Function.iterate_zero_apply, Int.cast_natCast]
    · intro k _ hk; have hm : (ν - 1 + 1) % ν ≠ k.val := by
        rw [show ν - 1 + 1 = ν by omega, Nat.mod_self]; exact fun h ↦ hk (Fin.ext h.symm)
      rw [cyclicPermMatrix_apply, Fin.val_mk, ite_eq_right_iff.mpr fun h ↦ absurd h hm, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hCw : C *ᵥ w = w := (pap_part4_shifted_eigenvec hγ hn hloop).symm
  ext i; have hrow := congrFun hCw (ι i); rw [Matrix.mulVec, dotProduct] at hrow
  have heq : ν - 1 + 1 = ν := Nat.sub_add_cancel hν
  have hlast : (Fin.last (ν - 1)).cast heq = ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ := rfl
  have hsplit : (∑ k : Fin ν, C (ι i) k * w k) = (∑ j : Fin (ν - 1), C (ι i) (ι j) * w (ι j)) +
      C (ι i) ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ * (n : ℝ) := by
    rw [← Fintype.sum_equiv (finCongr heq) (fun k ↦ C (ι i) (k.cast heq) * w (k.cast heq)) _
      (fun _ ↦ rfl), Fin.sum_univ_castSucc, hlast, hw_last]; rfl
  rw [hsplit] at hrow; dsimp only [papAffineEquiv]
  rw [homogeneousAffineGroupEquivAffineEquiv_apply, Pi.add_apply, Matrix.mulVec, dotProduct]
  let M0 : Matrix (Fin (ν - 1 + 1)) (Fin (ν - 1 + 1)) ℝ :=
    Units.map (Matrix.reindexAlgEquiv ℝ ℝ (finCongr heq.symm)).toMulEquiv.toMonoidHom
      (papConjGL hγ hn hloop hM)
  have hCe (c : Fin (ν - 1 + 1)) : M0 i.castSucc c = C (ι i) (c.cast heq) := rfl
  have hsd : ∑ j : Fin (ν - 1), M0.submatrix Fin.castSucc Fin.castSucc i j * (w (ι j) / (n : ℝ)) =
      (∑ j : Fin (ν - 1), C (ι i) (ι j) * w (ι j)) / (n : ℝ) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.submatrix_apply, hCe, mul_div_assoc]; rfl
  change ∑ j : Fin (ν - 1), M0.submatrix Fin.castSucc Fin.castSucc i j * (w (ι j) / (n : ℝ)) +
      M0 i.castSucc (Fin.last (ν - 1)) = w (ι i) / (n : ℝ)
  rw [hsd, hCe, hlast, ← mul_div_cancel_right₀ (C (ι i) ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩) hn_ne,
    ← add_div, hrow]

/-! ### Intended-Domain Distinct Integral Loops Witness -/

private lemma loop_data_of_list {γ n : ℕ} (L : List ℕ) (h0 : L[0]? = some n)
    (hstep : ∀ k < 9, (if L.getD k 0 % 2 = 1 then 3 * L.getD k 0 + γ else L.getD k 0 / 2) =
      L.getD ((k + 1) % 9) 0) (hdistinct : ∀ i : ℕ, 0 < i → i < 9 → L.getD i 0 ≠ n)
    (S : Finset ℕ) (hS : ∀ i < 9, (i ∈ S ↔ L.getD i 0 % 2 = 1)) (hS_le : ∀ i ∈ S, i < 9)
    (hScard : S.card = 3) :
    StartsIntegralLoopOfLength γ n 9 ∧ oneIndicesFinset γ n 9 = S ∧ oneCount γ n 9 = 3 ∧
      ∀ k : ℕ, k ≤ 9 → (collatzGamma γ)^[k] n = L.getD (k % 9) 0 := by
  have hit : ∀ k : ℕ, (collatzGamma γ)^[k] n = L.getD (k % 9) 0 := fun k ↦ by
    induction k with
    | zero => rw [Function.iterate_zero_apply, Nat.zero_mod, List.getD_eq_getElem?_getD, h0]; rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, collatzGamma_def]
      have hk := hstep (k % 9) (Nat.mod_lt k (by decide))
      have hodd : Odd (L.getD (k % 9) 0) ↔ L.getD (k % 9) 0 % 2 = 1 := Nat.odd_iff
      split_ifs at hk ⊢ <;> simp_all [Nat.mod_add_mod]
  have hset : oneIndicesFinset γ n 9 = S := by
    ext i; rw [mem_oneIndicesFinset, charTraj_def]
    exact ⟨fun ⟨hlt, hm⟩ ↦ (hS i hlt).mpr (by rwa [hit i, Nat.mod_eq_of_lt hlt] at hm),
      fun hiS ↦ ⟨hS_le i hiS, by
        rw [hit i, Nat.mod_eq_of_lt (hS_le i hiS)]; exact (hS i (hS_le i hiS)).mp hiS⟩⟩
  refine ⟨?_, hset, by rw [oneCount_def, hset, hScard], fun k _ ↦ hit k⟩
  rw [startsIntegralLoopOfLength_iff]; exact ⟨by decide, by
    rw [hit 9, Nat.mod_self, List.getD_eq_getElem?_getD, h0]; rfl,
    fun i hi hlt ↦ by rw [hit i, Nat.mod_eq_of_lt hlt]; exact hdistinct i hi hlt⟩

private lemma oddIndex_and_gap3_of_finset3 {γ m b c : ℕ} (hb : 0 < b) (hbc : b < c)
    (hset : oneIndicesFinset γ m 9 = {0, b, c}) (hν : oneCount γ m 9 = 3) :
    (oddIndex γ m 9 ⟨0, by omega⟩ = 0 ∧ oddIndex γ m 9 ⟨1, by omega⟩ = b ∧
      oddIndex γ m 9 ⟨2, by omega⟩ = c) ∧
    (loopGapVec γ m 9 ⟨0, by omega⟩ = b - 1 ∧ loopGapVec γ m 9 ⟨1, by omega⟩ = c - b - 1 ∧
      loopGapVec γ m 9 ⟨2, by omega⟩ = 8 - c) := by
  have hm (j : Fin (oneCount γ m 9)) :
      oddIndex γ m 9 j = 0 ∨ oddIndex γ m 9 j = b ∨ oddIndex γ m 9 j = c := by
    have h := Finset.orderEmbOfFin_mem (oneIndicesFinset γ m 9) (oneCount_def γ m 9).symm j
    rw [← oddIndex_def γ m 9 j, hset] at h; simpa using h
  have h01 := oddIndex_strictMono γ m 9 (show (⟨0, by omega⟩ : Fin _) < ⟨1, by omega⟩ by simp)
  have h12 := oddIndex_strictMono γ m 9 (show (⟨1, by omega⟩ : Fin _) < ⟨2, by omega⟩ by simp)
  have hi : oddIndex γ m 9 ⟨0, by omega⟩ = 0 ∧ oddIndex γ m 9 ⟨1, by omega⟩ = b ∧
      oddIndex γ m 9 ⟨2, by omega⟩ = c := by
    rcases hm ⟨0, by omega⟩ with _ | _ | _ <;> rcases hm ⟨1, by omega⟩ with _ | _ | _ <;>
      rcases hm ⟨2, by omega⟩ with _ | _ | _ <;> omega
  refine ⟨hi, ?_, ?_, ?_⟩
  · rw [loopGapVec_apply]; change zeroGap γ m 9 1 = _; rw [zeroGap_eq_oddIndex_sub le_rfl
      (by omega : 1 < _), show oddIndex γ m 9 ⟨1, _⟩ = b from hi.2.1,
      show oddIndex γ m 9 ⟨1 - 1, _⟩ = 0 from hi.1]; omega
  · rw [loopGapVec_apply]; change zeroGap γ m 9 2 = _; rw [zeroGap_eq_oddIndex_sub (by decide)
      (by omega : 2 < _), show oddIndex γ m 9 ⟨2, _⟩ = c from hi.2.2,
      show oddIndex γ m 9 ⟨2 - 1, _⟩ = b from hi.2.1]
  · rw [loopGapVec_apply]; change zeroGap γ m 9 (2 + 1) = _; rw [show 2 + 1 = oneCount γ m 9 by
      omega, zeroGap_oneCount_eq_sub (by omega), show (⟨oneCount γ m 9 - 1, by omega⟩ :
      Fin (oneCount γ m 9)) = ⟨2, by omega⟩ by ext; simp [hν], hi.2.2]

private lemma isUnit_loopMatrixM_complex_of_fin3 {γ m g0 g1 g2 : ℕ}
    (hν : oneCount γ m 9 = 3) (hg0 : loopGapVec γ m 9 ⟨0, by omega⟩ = g0)
    (hg1 : loopGapVec γ m 9 ⟨1, by omega⟩ = g1) (hg2 : loopGapVec γ m 9 ⟨2, by omega⟩ = g2)
    (hdet : ((Matrix.of fun i k : Fin 3 ↦ (2 : ℤ) ^ (∑ r ∈ Finset.range k.val,
        ![g0, g1, g2] ⟨(i.val + r) % 3, Nat.mod_lt _ (by decide)⟩))).det ≠ 0) :
    IsUnit ((loopMatrixM γ m 9).map (Int.castRingHom ℂ)) := by
  have hdetM : (loopMatrixM γ m 9).det ≠ 0 := by
    rw [← Matrix.det_reindex_self (finCongr hν) (loopMatrixM γ m 9)]
    have hv (r : ℕ) : loopGapVec γ m 9 ⟨r % oneCount γ m 9, Nat.mod_lt _ (by omega)⟩ =
        ![g0, g1, g2] ⟨r % 3, Nat.mod_lt _ (by decide)⟩ := by
      rcases (show r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 by omega) with hr | hr | hr <;>
        [rw [show (⟨r % oneCount γ m 9, _⟩ : Fin _) = ⟨0, by omega⟩ by ext; simp [hν, hr], hg0];
         rw [show (⟨r % oneCount γ m 9, _⟩ : Fin _) = ⟨1, by omega⟩ by ext; simp [hν, hr], hg1];
         rw [show (⟨r % oneCount γ m 9, _⟩ : Fin _) = ⟨2, by omega⟩ by ext; simp [hν, hr], hg2]] <;>
        simp [hr]
    have hmat : Matrix.reindex (finCongr hν) (finCongr hν) (loopMatrixM γ m 9) = Matrix.of fun
        i k : Fin 3 ↦ (2 : ℤ) ^ (∑ r ∈ Finset.range k.val,
          ![g0, g1, g2] ⟨(i.val + r) % 3, Nat.mod_lt _ (by decide)⟩) := by
      ext i k; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm,
        finCongr_apply, loopMatrixM_apply, Fin.val_cast, Matrix.of_apply]
      congr 1; exact Finset.sum_congr rfl fun r _ ↦ hv _
    rwa [hmat]
  rw [isUnit_loopMatrixM_complex_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    loopMatrixMReal_def]; change ((Int.castRingHom ℝ).mapMatrix (loopMatrixM γ m 9)).det ≠ 0
  rwa [← RingHom.map_det, Int.coe_castRingHom, Int.cast_ne_zero]

/-- Concrete intended-domain non-vacuity witness on $(\gamma = 37, n = 23, \tilde{n} = 19,
N = 9)$: both $23$ and $19$ start distinct integral loops of minimal length $9$ with
$\nu = \tilde{\nu} = 3$, and both $\mathcal{M}_{23}$ and $\mathcal{M}_{19}$ are invertible over
$\mathbb{C}$. -/
theorem perspectives_distinct_loops_witness :
    Odd 37 ∧ Odd 23 ∧ Odd 19 ∧
      StartsIntegralLoopOfLength 37 23 9 ∧ StartsIntegralLoopOfLength 37 19 9 ∧
      ∃ hν : oneCount 37 23 9 = oneCount 37 19 9,
        oneCount 37 23 9 = 3 ∧ IntegralLoopVecDistinct 37 23 19 9 hν ∧
        IsUnit ((loopMatrixM 37 23 9).map (Int.castRingHom ℂ)) ∧
        IsUnit ((loopMatrixM 37 19 9).map (Int.castRingHom ℂ)) := by
  obtain ⟨hl23, hs23, hν23, hit23⟩ := loop_data_of_list (γ := 37) (n := 23)
    [23, 106, 53, 196, 98, 49, 184, 92, 46] (by decide) (by decide)
    (fun i _ _ ↦ by interval_cases i <;> decide) {0, 2, 5}
    (fun i _ ↦ by interval_cases i <;> decide) (by decide) (by decide)
  obtain ⟨hl19, hs19, hν19, hit19⟩ := loop_data_of_list (γ := 37) (n := 19)
    [19, 94, 47, 178, 89, 304, 152, 76, 38] (by decide) (by decide)
    (fun i _ _ ↦ by interval_cases i <;> decide) {0, 2, 4}
    (fun i _ ↦ by interval_cases i <;> decide) (by decide) (by decide)
  have hν : oneCount 37 23 9 = oneCount 37 19 9 := hν23.trans hν19.symm
  obtain ⟨⟨i23_0, i23_1, i23_2⟩, g23_0, g23_1, g23_2⟩ :=
    oddIndex_and_gap3_of_finset3 (by decide) (by decide) hs23 hν23
  obtain ⟨⟨i19_0, i19_1, i19_2⟩, g19_0, g19_1, g19_2⟩ :=
    oddIndex_and_gap3_of_finset3 (by decide) (by decide) hs19 hν19
  have hv23 (j k v : ℕ) (hj : j < oneCount 37 23 9) (hk : oddIndex 37 23 9 ⟨j, hj⟩ = k)
      (hkl : k ≤ 9) (hv : [23, 106, 53, 196, 98, 49, 184, 92, 46].getD (k % 9) 0 = v) :
      integralLoopVec 37 23 9 ⟨j, hj⟩ = (v : ℤ) := by
    rw [integralLoopVec_apply, hk, hit23 k hkl, hv]
  have hdist : IntegralLoopVecDistinct 37 23 19 9 hν := by
    have v19_0 : integralLoopVec 37 19 9 ⟨0, by omega⟩ = 19 := by
      rw [integralLoopVec_apply, i19_0, hit19 0 (by decide)]; rfl
    have hc : (⟨0, by omega⟩ : Fin (oneCount 37 23 9)).cast hν = ⟨0, by omega⟩ := rfl
    rw [integralLoopVecDistinct_iff, integralLoopVecEqual_iff, integralLoopVecSimilar_iff]
    refine ⟨fun heq ↦ ?_, fun ⟨k, hk0, hklt, hsim⟩ ↦ ?_⟩
    · have h0 := heq ⟨0, by omega⟩
      rw [hv23 0 0 23 _ i23_0 (by decide) rfl, hc, v19_0] at h0; revert h0; decide
    · rw [hν23] at hklt; have h0 := hsim ⟨0, by omega⟩; rw [hc, v19_0] at h0; interval_cases k
      · rw [show (⟨(0 + 1) % oneCount 37 23 9, Nat.mod_lt _ (by omega)⟩ : Fin _) = ⟨1, by omega⟩
          by ext; simp [hν23], hv23 1 2 53 _ i23_1 (by decide) rfl] at h0; revert h0; decide
      · rw [show (⟨(0 + 2) % oneCount 37 23 9, Nat.mod_lt _ (by omega)⟩ : Fin _) = ⟨2, by omega⟩
          by ext; simp [hν23], hv23 2 5 49 _ i23_2 (by decide) rfl] at h0; revert h0; decide
  exact ⟨by decide, by decide, by decide, hl23, hl19, hν, hν23, hdist,
    isUnit_loopMatrixM_complex_of_fin3 hν23 g23_0 g23_1 g23_2 (by decide),
    isUnit_loopMatrixM_complex_of_fin3 hν19 g19_0 g19_1 g19_2 (by decide)⟩

end Papers.arxiv_2310_07071
