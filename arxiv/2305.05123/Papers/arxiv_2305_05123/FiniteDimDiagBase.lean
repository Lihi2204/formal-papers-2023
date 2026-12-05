module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiya Mori, Peter Å emrl, "Nonexpansive
   and noncontractive mappings on the set of quantum pure states", arXiv:2305.05123,
   https://arxiv.org/abs/2305.05123, DOI: https://doi.org/10.1017/prm.2023.133. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05123.Defs
public import Papers.arxiv_2305_05123.MetricAndFiniteDim
public import Papers.arxiv_2305_05123.CircleAndDimTwo
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Diagonal Unitaries, Coordinate Embeddings, and Remark 3.2

Diagonal unitary conjugation API, pure-state coordinate embeddings and restrictions, and Remark 3.2
from Section 3 of Michiya Mori and Peter Šemrl, *"Nonexpansive and
noncontractive mappings on the set of quantum pure states"* (`arXiv:2305.05123v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_05123.diagUnitary`,
  `Papers.arxiv_2305_05123.exists_diagUnitary_of_isDiag`.
- `Papers.arxiv_2305_05123.embedPureState`,
  `Papers.arxiv_2305_05123.restrictEmbedMap`,
  `Papers.arxiv_2305_05123.permEquiv`,
  `Papers.arxiv_2305_05123.twoState`.
- `Papers.arxiv_2305_05123.diagAntiunitaryEquiv`,
  `Papers.arxiv_2305_05123.antiunitaryConjPureState_diagAntiunitaryEquiv`,
  `Papers.arxiv_2305_05123.transposePureState_diagUnitary_eq_antiunitaryConj`,
  `Papers.arxiv_2305_05123.diagUnitary_unique_of_eq`,
  `Papers.arxiv_2305_05123.diagonalUnitary_unique_of_eq`,
  `Papers.arxiv_2305_05123.prop_diagonal_cases_disjoint` (Remark 3.2).

## Source correspondence

- `main.tex` (`arXiv:2305.05123v1`): Remark 3.2 and diagonal unitary / coordinate embedding
  prerequisites for Proposition 3.1.

## Formalization Notes

None.
-/

public section

open scoped ComplexConjugate InnerProductSpace
open ContinuousLinearMap InnerProductSpace PaperLib.ContinuousLinearMap PaperLib.LinearIsometryEquiv

namespace Papers.arxiv_2305_05123

/-! ### Diagonal Unitary Matrices and Conjugation API -/

section DiagonalUnitaries

private lemma circle_mul_conj (c : Circle) : (c : ℂ) * conj (c : ℂ) = 1 := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]

/-- Diagonal `n × n` unitary matrix associated to `d : Fin n → Circle`. -/
noncomputable def diagUnitary {n : ℕ} (d : Fin n → Circle) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.diagonal (fun i ↦ (d i : ℂ)), by
    change Matrix.diagonal (fun i ↦ (d i : ℂ)) ∈ unitary (Matrix (Fin n) (Fin n) ℂ)
    rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
    constructor <;> ext i <;> simp [Complex.mul_conj', Complex.conj_mul']⟩

private noncomputable abbrev diagLIE {n : ℕ} (d : Fin n → Circle) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary d)

theorem diagUnitary_def {n : ℕ} (d : Fin n → Circle) :
    (diagUnitary d : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal (fun i ↦ (d i : ℂ)) := by rfl

@[simp]
theorem diagUnitary_isDiag {n : ℕ} (d : Fin n → Circle) :
    (diagUnitary d : Matrix (Fin n) (Fin n) ℂ).IsDiag := by
  rw [diagUnitary_def]; exact Matrix.isDiag_diagonal _

@[simp]
theorem diagUnitary_apply_self {n : ℕ} (d : Fin n → Circle) (i : Fin n) :
    (diagUnitary d : Matrix (Fin n) (Fin n) ℂ) i i = (d i : ℂ) := by
  rw [diagUnitary_def, Matrix.diagonal_apply_eq]

theorem diagUnitary_mul {n : ℕ} (d₁ d₂ : Fin n → Circle) :
    diagUnitary d₁ * diagUnitary d₂ = diagUnitary (d₁ * d₂) :=
  Subtype.ext (by
    change (diagUnitary d₁ : Matrix (Fin n) (Fin n) ℂ) *
      (diagUnitary d₂ : Matrix (Fin n) (Fin n) ℂ) = _
    simp [diagUnitary_def, Matrix.diagonal_mul_diagonal])

theorem diagUnitary_inv {n : ℕ} (d : Fin n → Circle) :
    (diagUnitary d)⁻¹ = diagUnitary d⁻¹ := by
  apply mul_left_cancel (a := diagUnitary d)
  rw [mul_inv_cancel, diagUnitary_mul, mul_inv_cancel]
  exact Subtype.ext (by simp [diagUnitary_def])

theorem diagUnitary_one (n : ℕ) : diagUnitary (1 : Fin n → Circle) = 1 :=
  Subtype.ext (by simp [diagUnitary_def])

theorem exists_diagUnitary_of_isDiag {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (hU : (U : Matrix (Fin n) (Fin n) ℂ).IsDiag) :
    ∃ d : Fin n → Circle, U = diagUnitary d := by
  have hnorm : ∀ i : Fin n, ‖(U : Matrix (Fin n) (Fin n) ℂ) i i‖ = 1 := fun i ↦ by
    have hm := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A i i)
      (Matrix.mem_unitaryGroup_iff.mp U.2)
    rw [Matrix.mul_apply, Matrix.one_apply_eq,
      Finset.sum_eq_single i (fun j _ hji ↦ by simp [hU hji.symm]) (by simp)] at hm
    simp only [Matrix.star_apply, Complex.star_def] at hm
    rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_one, Complex.ofReal_inj] at hm
    nlinarith [norm_nonneg ((U : Matrix (Fin n) (Fin n) ℂ) i i)]
  let d : Fin n → Circle := fun i ↦
    ⟨(U : Matrix (Fin n) (Fin n) ℂ) i i, mem_sphere_zero_iff_norm.mpr (hnorm i)⟩
  refine ⟨d, Subtype.ext ?_⟩; rw [diagUnitary_def]; ext i j
  by_cases hij : i = j <;> [subst hij; rw [Matrix.diagonal_apply_ne _ hij, hU hij]]
  simp [d]

theorem toLinearIsometryEquiv_diagUnitary_apply {n : ℕ} (d : Fin n → Circle)
    (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    (Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary d) v).ofLp i =
      (d i : ℂ) * v.ofLp i := by
  rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, diagUnitary_def]
  exact Matrix.mulVec_diagonal (fun k ↦ (d k : ℂ)) v.ofLp i

theorem toLinearIsometryEquiv_diagUnitary_single {n : ℕ} (d : Fin n → Circle) (j : Fin n) :
    Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary d) (EuclideanSpace.single j (1 : ℂ)) =
      (d j : ℂ) • EuclideanSpace.single j (1 : ℂ) := by
  classical
  ext i
  rw [toLinearIsometryEquiv_diagUnitary_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  split_ifs with h <;> [subst h; skip] <;> ring

theorem isDiagonalUnitary_diagUnitary {n : ℕ} (d : Fin n → Circle) :
    IsDiagonalUnitary (EuclideanSpace.basisFun (Fin n) ℂ).toHilbertBasis
      (Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary d)) := by
  rw [isDiagonalUnitary_iff]; intro i
  exact ⟨d i, by rw [OrthonormalBasis.coe_toHilbertBasis, EuclideanSpace.basisFun_apply];
                  exact toLinearIsometryEquiv_diagUnitary_single d i⟩

@[simp]
theorem unitaryConjPureState_pureStateVec {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U : H ≃ₗᵢ[ℂ] K) {v : H} (hv : ‖v‖ = 1) :
    unitaryConjPureState U (pureStateVec v hv) =
      pureStateVec (U v) ((U.norm_map v).trans hv) :=
  Subtype.ext (by simp)

@[simp]
theorem unitaryConjPureState_mul {n : ℕ} (U₁ U₂ : Matrix.unitaryGroup (Fin n) ℂ)
    (P : PureState (EuclideanSpace ℂ (Fin n))) :
    unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U₁)
      (unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U₂) P) =
      unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv (U₁ * U₂)) P := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩; simp only [unitaryConjPureState_pureStateVec]
  exact Subtype.ext (by simp)

@[simp]
theorem unitaryConjPureState_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : PureState H) :
    unitaryConjPureState (1 : H ≃ₗᵢ[ℂ] H) P = P := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩; simp

@[simp]
theorem pureStateMatrix_unitaryConj_diagUnitary {n : ℕ} (d : Fin n → Circle)
    (P : PureState (EuclideanSpace ℂ (Fin n))) (i j : Fin n) :
    pureStateMatrix (unitaryConjPureState
      (Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary d)) P) i j =
      (d i : ℂ) * pureStateMatrix P i j * conj (d j : ℂ) := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rw [unitaryConjPureState_pureStateVec, pureStateMatrix_pureStateVec, pureStateMatrix_pureStateVec,
    toLinearIsometryEquiv_diagUnitary_apply, toLinearIsometryEquiv_diagUnitary_apply, map_mul]; ring

@[simp]
theorem unitaryConjPureState_diagUnitary_stdProj {n : ℕ} (d : Fin n → Circle) (j : Fin n) :
    unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary d))
      (stdProj n j) = stdProj n j := by
  apply pureStateMatrix_injective; ext a b
  rw [pureStateMatrix_unitaryConj_diagUnitary, pureStateMatrix_stdProj]
  simp only [Matrix.single_apply]
  split_ifs with h <;> [rw [← h.1, ← h.2, mul_one, circle_mul_conj]; simp]

@[simp]
theorem entryAbsMap_transposePureState {n : ℕ} (P : PureState (EuclideanSpace ℂ (Fin n))) :
    entryAbsMap n (transposePureState P) = entryAbsMap n P := by
  apply pureStateMatrix_injective; ext i j
  rw [pureStateMatrix_entryAbsMap, pureStateMatrix_entryAbsMap, pureStateMatrix_transposePureState,
    Matrix.transpose_apply, ← (pureStateMatrix_isHermitian P).apply j i, norm_star]

@[simp]
theorem transposePureState_transposePureState {n : ℕ}
    (P : PureState (EuclideanSpace ℂ (Fin n))) :
    transposePureState (transposePureState P) = P :=
  pureStateMatrix_injective (by rw [pureStateMatrix_transposePureState,
    pureStateMatrix_transposePureState, Matrix.transpose_transpose])

@[simp]
theorem transposePureState_stdProj {n : ℕ} (j : Fin n) :
    transposePureState (stdProj n j) = stdProj n j := by
  apply pureStateMatrix_injective; rw [pureStateMatrix_transposePureState, pureStateMatrix_stdProj]
  ext a b; simp only [Matrix.transpose_apply, Matrix.single_apply, and_comm]

@[simp]
theorem entryAbsMap_stdProj {n : ℕ} (j : Fin n) :
    entryAbsMap n (stdProj n j) = stdProj n j := by
  apply pureStateMatrix_injective; ext a b
  rw [pureStateMatrix_entryAbsMap, pureStateMatrix_stdProj]
  simp only [Matrix.single_apply]; split_ifs <;> simp

theorem isometry_transposePureState (n : ℕ) : Isometry (transposePureState (n := n)) := by
  rw [show (transposePureState (n := n)) = antiunitaryConjPureState (coordConjEquiv n) from
    funext fun P ↦ transposePureState_def P]
  exact isometry_antiunitaryConjPureState (coordConjEquiv n)

end DiagonalUnitaries

/-! ### Coordinate Embeddings, Restrictions, and Permutations -/

section EmbedAndPermute

private lemma stdProj_apply_ofLp {n : ℕ} (j : Fin n) (x : EuclideanSpace ℂ (Fin n)) (r : Fin n) :
    ((stdProj n j : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) x).ofLp r =
      if r = j then x.ofLp j else 0 := by
  classical
  rw [← toEuclideanCLM_pureStateMatrix (stdProj n j), pureStateMatrix_stdProj,
    Matrix.toEuclideanCLM_apply_apply]
  split_ifs with hr
  · subst hr; rw [Finset.sum_eq_single r (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp
  · exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hr]

private noncomputable abbrev extZero {k n : ℕ} (f : Fin k ↪ Fin n) :
    EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearIsometry.piLpExtendByZero 2 ℂ ℂ f

/-- Embedding of pure states on `ℂ^k` into `ℂ^n` along a coordinate injection `f : Fin k ↪ Fin n`.
-/
noncomputable def embedPureState {k n : ℕ} (f : Fin k ↪ Fin n)
    (P : PureState (EuclideanSpace ℂ (Fin k))) : PureState (EuclideanSpace ℂ (Fin n)) :=
  ⟨(extZero f).toContinuousLinearMap ∘L P.1 ∘L (extZero f).toContinuousLinearMap.adjoint, by
    rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
    convert isRankOneProjection_rankOne_self (((extZero f).norm_map v).trans hv) using 1
    ext x; simp [coe_pureStateVec, rankOne_apply, adjoint_inner_right]⟩

private lemma embedPureState_pureStateVec {k n : ℕ} (f : Fin k ↪ Fin n)
    {v : EuclideanSpace ℂ (Fin k)} (hv : ‖v‖ = 1) :
    embedPureState f (pureStateVec v hv) =
      pureStateVec (extZero f v) (((extZero f).norm_map v).trans hv) :=
  Subtype.ext (by ext x; simp [embedPureState, rankOne_apply, adjoint_inner_right])

private lemma embedPureState_pureStateVec_of_entries {k n : ℕ} (f : Fin k ↪ Fin n)
    {v : EuclideanSpace ℂ (Fin k)} (hv : ‖v‖ = 1)
    {w : EuclideanSpace ℂ (Fin n)} (hw : ‖w‖ = 1)
    (happly : ∀ i, w.ofLp (f i) = v.ofLp i) (hzero : ∀ {r}, r ∉ Set.range f → w.ofLp r = 0) :
    pureStateVec w hw = embedPureState f (pureStateVec v hv) := by
  rw [embedPureState_pureStateVec]; refine Subtype.ext ?_; simp only [coe_pureStateVec]
  refine congrArg (fun x ↦ rankOne ℂ x x) (PiLp.ext fun r ↦ ?_)
  by_cases hr : r ∈ Set.range f
  · rcases hr with ⟨i, rfl⟩; rw [LinearIsometry.piLpExtendByZero_apply_apply, happly]
  · rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hr, hzero hr]

theorem embedPureState_castAddEmb (r m : ℕ) (P : PureState (EuclideanSpace ℂ (Fin r))) :
    embedPureState (Fin.castAddEmb m) P = blockTopPureState r m P := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rw [embedPureState_pureStateVec, blockTopPureState_pureStateVec, blockTopEmbed_def]

theorem embedPureState_natAddEmb (r m : ℕ) (P : PureState (EuclideanSpace ℂ (Fin m))) :
    embedPureState (Fin.natAddEmb r) P = blockBotPureState r m P := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rw [embedPureState_pureStateVec, blockBotPureState_pureStateVec, blockBotEmbed_def]

private lemma isometry_embedPureState {k n : ℕ} (f : Fin k ↪ Fin n) :
    Isometry (embedPureState f) := by
  rw [isometry_iff_dist_eq]; intro P Q
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩; rcases exists_pureStateVec Q with ⟨w, hw, rfl⟩
  rw [embedPureState_pureStateVec, embedPureState_pureStateVec, dist_pureStateVec,
    dist_pureStateVec, (extZero f).inner_map_map]

theorem pureStateMatrix_embedPureState_apply {k n : ℕ} (f : Fin k ↪ Fin n)
    (P : PureState (EuclideanSpace ℂ (Fin k))) (i j : Fin k) :
    pureStateMatrix (embedPureState f P) (f i) (f j) = pureStateMatrix P i j := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rw [embedPureState_pureStateVec, pureStateMatrix_pureStateVec, pureStateMatrix_pureStateVec,
    LinearIsometry.piLpExtendByZero_apply_apply, LinearIsometry.piLpExtendByZero_apply_apply]

private lemma pureStateMatrix_embedPureState_eq_zero_left {k n : ℕ} (f : Fin k ↪ Fin n)
    (P : PureState (EuclideanSpace ℂ (Fin k))) {r : Fin n} (hr : r ∉ Set.range f) (s : Fin n) :
    pureStateMatrix (embedPureState f P) r s = 0 := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rw [embedPureState_pureStateVec, pureStateMatrix_pureStateVec]
  simp [LinearIsometry.piLpExtendByZero_apply_eq_zero hr v]

private lemma pureStateMatrix_embedPureState_eq_zero_right {k n : ℕ} (f : Fin k ↪ Fin n)
    (P : PureState (EuclideanSpace ℂ (Fin k))) (r : Fin n) {s : Fin n} (hs : s ∉ Set.range f) :
    pureStateMatrix (embedPureState f P) r s = 0 := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rw [embedPureState_pureStateVec, pureStateMatrix_pureStateVec]
  simp [LinearIsometry.piLpExtendByZero_apply_eq_zero hs v]

theorem embedPureState_stdProj {k n : ℕ} (f : Fin k ↪ Fin n) (i : Fin k) :
    embedPureState f (stdProj k i) = stdProj n (f i) := by
  apply pureStateMatrix_injective; ext a b; rw [pureStateMatrix_stdProj]
  by_cases ha : a ∈ Set.range f
  · rcases ha with ⟨i', rfl⟩; by_cases hb : b ∈ Set.range f
    · rcases hb with ⟨j', rfl⟩; rw [pureStateMatrix_embedPureState_apply, pureStateMatrix_stdProj]
      simp [Matrix.single_apply, f.injective.eq_iff]
    · rw [pureStateMatrix_embedPureState_eq_zero_right _ _ _ hb]
      simp [show f i ≠ b from fun h ↦ hb ⟨i, h⟩]
  · rw [pureStateMatrix_embedPureState_eq_zero_left _ _ ha]
    simp [show f i ≠ a from fun h ↦ ha ⟨i, h⟩]

private noncomputable def embedProjSum {k n : ℕ} (f : Fin k ↪ Fin n) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  ∑ i : Fin k, (stdProj n (f i) : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))

private lemma sum_stdProj_apply_ofLp {k n : ℕ} (f : Fin k ↪ Fin n)
    (x : EuclideanSpace ℂ (Fin n)) (r : Fin n) :
    (embedProjSum f x).ofLp r = if r ∈ Set.range f then x.ofLp r else 0 := by
  classical
  dsimp [embedProjSum]; rw [sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [stdProj_apply_ofLp]
  split_ifs with hr
  · rcases hr with ⟨i₀, rfl⟩; rw [Finset.sum_eq_single i₀
      (fun _ _ h ↦ ite_eq_right_iff.mpr fun h' ↦ absurd (f.injective h') h.symm) (by simp)]; simp
  · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨i, h.symm⟩ hr

private lemma isStarProjection_sum_stdProj_finset {k n : ℕ} (f : Fin k ↪ Fin n)
    (s : Finset (Fin k)) :
    IsStarProjection (∑ i ∈ s, (stdProj n (f i) : EuclideanSpace ℂ (Fin n) →L[ℂ]
      EuclideanSpace ℂ (Fin n))) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨by simp [IsIdempotentElem], by simp⟩
  | @insert a s has ih =>
      rw [Finset.sum_insert has]; refine (stdProj n (f a)).2.isStarProjection.add ih ?_
      rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun j hj ↦ (isOrthogonal_iff _ _).mp
        ((isOSP_iff (stdProj n)).mp (isOSP_stdProj n) (f.injective.ne fun h ↦ has (h ▸ hj)))

private lemma isStarProjection_sum_stdProj {k n : ℕ} (f : Fin k ↪ Fin n) :
    IsStarProjection (embedProjSum f) := isStarProjection_sum_stdProj_finset f Finset.univ

private lemma exists_preimage_embedPureState_of_le_sum {k n : ℕ} (f : Fin k ↪ Fin n)
    {R : PureState (EuclideanSpace ℂ (Fin n))}
    (hR : (R : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ≤ embedProjSum f) :
    ∃ Q : PureState (EuclideanSpace ℂ (Fin k)), embedPureState f Q = R := by
  rcases exists_pureStateVec R with ⟨y, hy, rfl⟩
  have hS_mul := (IsStarProjection.le_iff_mul_eq_right (isStarProjection_sum_stdProj f)
    (pureStateVec y hy).2.isStarProjection).mp hR
  have hSy : embedProjSum f y = y := by
    have h1 := congrArg (fun T : EuclideanSpace ℂ (Fin n) →L[ℂ]
      EuclideanSpace ℂ (Fin n) ↦ T y) hS_mul
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at h1
    rwa [show (pureStateVec y hy).1 y = y by rw [coe_pureStateVec, rankOne_apply,
      inner_self_eq_norm_sq_to_K, hy, RCLike.ofReal_one, one_pow, one_smul]] at h1
  let w : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (fun i ↦ y.ofLp (f i))
  have hLw : extZero f w = y := by
    ext r; by_cases hr : r ∈ Set.range f
    · rcases hr with ⟨i, rfl⟩; exact LinearIsometry.piLpExtendByZero_apply_apply f w i
    · rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hr w, ← hSy, sum_stdProj_apply_ofLp,
        ite_eq_right_iff.mpr fun h ↦ absurd h hr]
  exact ⟨pureStateVec w (by rw [← (extZero f).norm_map w, hLw, hy]),
    by rw [embedPureState_pureStateVec]; exact Subtype.ext (by simp [hLw])⟩

/-- Restriction of a nonexpansive map `φ` fixing the embedded coordinate projections
`stdProj n (f i)` to a nonexpansive map `ψ` on `PureState (EuclideanSpace ℂ (Fin k))`. -/
noncomputable def restrictEmbedMap {k n : ℕ} (f : Fin k ↪ Fin n)
    {φ : PureState (EuclideanSpace ℂ (Fin n)) → PureState (EuclideanSpace ℂ (Fin n))}
    (hφ : IsNonexpansive φ) (hfix : ∀ i : Fin k, φ (stdProj n (f i)) = stdProj n (f i)) :
    { ψ : PureState (EuclideanSpace ℂ (Fin k)) → PureState (EuclideanSpace ℂ (Fin k)) //
      IsNonexpansive ψ ∧ (∀ i : Fin k, ψ (stdProj k i) = stdProj k i) ∧
        ∀ P, embedPureState f (ψ P) = φ (embedPureState f P) } := by
  have hle : ∀ P, (embedPureState f P : EuclideanSpace ℂ (Fin n) →L[ℂ]
      EuclideanSpace ℂ (Fin n)) ≤ embedProjSum f := fun P ↦ by
    rw [IsStarProjection.le_iff_mul_eq_right (isStarProjection_sum_stdProj f)
      (embedPureState f P).2.isStarProjection]
    rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
    rw [embedPureState_pureStateVec]; ext x r
    change (embedProjSum f ((pureStateVec (extZero f v)
      (((extZero f).norm_map v).trans hv)).1 x)).ofLp r = _
    rw [sum_stdProj_apply_ofLp, coe_pureStateVec, rankOne_apply]
    by_cases hr : r ∈ Set.range f
    · exact ite_eq_left_iff.mpr fun h ↦ absurd hr h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
      simp [LinearIsometry.piLpExtendByZero_apply_eq_zero hr v]
  have himg : ∀ P, ∃ Q, embedPureState f Q = φ (embedPureState f P) := fun P ↦
    exists_preimage_embedPureState_of_le_sum f <| le_sum_of_isNonexpansive_of_le_sum hφ
      ((isOSP_iff _).mpr fun a b hab ↦
        (isOSP_iff (stdProj n)).mp (isOSP_stdProj n) (f.injective.ne hab))
      (fun i ↦ by rw [hfix i]) (hle P)
  let ψ := fun P ↦ Classical.choose (himg P)
  have hψ_eq : ∀ P, embedPureState f (ψ P) = φ (embedPureState f P) :=
    fun P ↦ Classical.choose_spec (himg P)
  have hψ_ne : IsNonexpansive ψ := (isNonexpansive_iff ψ).mpr fun P Q ↦ by
    rw [← (isometry_embedPureState f).dist_eq (ψ P) (ψ Q), hψ_eq P, hψ_eq Q]
    exact ((isNonexpansive_iff φ).mp hφ _ _).trans_eq ((isometry_embedPureState f).dist_eq P Q)
  exact ⟨ψ, hψ_ne, fun i ↦ (isometry_embedPureState f).injective
    (by rw [hψ_eq, embedPureState_stdProj, hfix i]), hψ_eq⟩

theorem embedPureState_transposePureState {k n : ℕ} (f : Fin k ↪ Fin n)
    (P : PureState (EuclideanSpace ℂ (Fin k))) :
    transposePureState (embedPureState f P) = embedPureState f (transposePureState P) := by
  apply pureStateMatrix_injective; ext a b
  rw [pureStateMatrix_transposePureState, Matrix.transpose_apply]
  by_cases ha : a ∈ Set.range f <;> [rcases ha with ⟨i, rfl⟩;
    rw [pureStateMatrix_embedPureState_eq_zero_right f P b ha,
      pureStateMatrix_embedPureState_eq_zero_left f _ ha b]]
  by_cases hb : b ∈ Set.range f <;> [rcases hb with ⟨j, rfl⟩;
    rw [pureStateMatrix_embedPureState_eq_zero_left f P hb (f i),
      pureStateMatrix_embedPureState_eq_zero_right f _ (f i) hb]]
  rw [pureStateMatrix_embedPureState_apply, pureStateMatrix_embedPureState_apply,
    pureStateMatrix_transposePureState, Matrix.transpose_apply]

theorem embedPureState_entryAbsMap {k n : ℕ} (f : Fin k ↪ Fin n)
    (P : PureState (EuclideanSpace ℂ (Fin k))) :
    entryAbsMap n (embedPureState f P) = embedPureState f (entryAbsMap k P) := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rw [embedPureState_pureStateVec, entryAbsMap_pureStateVec, entryAbsMap_pureStateVec]
  exact embedPureState_pureStateVec_of_entries f _ _
    (fun i ↦ by simp [f.injective.extend_apply])
    (fun hr ↦ by simp [Function.extend_apply' _ _ _ hr])

theorem embedPureState_unitaryConj_diagUnitary {k n : ℕ} (f : Fin k ↪ Fin n)
    (d : Fin n → Circle) (P : PureState (EuclideanSpace ℂ (Fin k))) :
    unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary d))
        (embedPureState f P) =
      embedPureState f (unitaryConjPureState
        (Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary (d ∘ f))) P) := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rw [embedPureState_pureStateVec, unitaryConjPureState_pureStateVec,
    unitaryConjPureState_pureStateVec]
  exact embedPureState_pureStateVec_of_entries f _ _
    (fun i ↦ by rw [toLinearIsometryEquiv_diagUnitary_apply,
      LinearIsometry.piLpExtendByZero_apply_apply, toLinearIsometryEquiv_diagUnitary_apply]; rfl)
    (fun hr ↦ by rw [toLinearIsometryEquiv_diagUnitary_apply,
      LinearIsometry.piLpExtendByZero_apply_eq_zero hr, mul_zero])

theorem embedPureState_trans {k r n : ℕ} (f : Fin k ↪ Fin r) (g : Fin r ↪ Fin n)
    (Q : PureState (EuclideanSpace ℂ (Fin k))) :
    embedPureState (f.trans g) Q = embedPureState g (embedPureState f Q) := by
  rcases exists_pureStateVec Q with ⟨v, hv, rfl⟩
  rw [embedPureState_pureStateVec (f.trans g), embedPureState_pureStateVec f]
  refine embedPureState_pureStateVec_of_entries g _ _ (fun j ↦ ?_)
    fun {a} ha ↦ LinearIsometry.piLpExtendByZero_apply_eq_zero (fun ⟨i, hi⟩ ↦ ha ⟨f i, hi⟩) v
  by_cases hj : j ∈ Set.range f
  · rcases hj with ⟨i, rfl⟩
    rw [show g (f i) = (f.trans g) i from rfl, LinearIsometry.piLpExtendByZero_apply_apply,
      LinearIsometry.piLpExtendByZero_apply_apply]
  · rw [LinearIsometry.piLpExtendByZero_apply_eq_zero (fun ⟨i, hi⟩ ↦ hj ⟨i, g.injective hi⟩),
      LinearIsometry.piLpExtendByZero_apply_eq_zero hj]

/-- Coordinate permutation linear isometry equivalence induced by `σ : Fin r ≃ Fin n`. -/
noncomputable def permEquiv {r n : ℕ} (σ : Fin r ≃ Fin n) :
    EuclideanSpace ℂ (Fin r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ

theorem pureStateMatrix_unitaryConj_permEquiv_symm {r n : ℕ} (σ : Fin r ≃ Fin n)
    (P : PureState (EuclideanSpace ℂ (Fin n))) (i j : Fin r) :
    pureStateMatrix (unitaryConjPureState (permEquiv σ).symm P) i j =
      pureStateMatrix P (σ i) (σ j) := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rw [unitaryConjPureState_pureStateVec, pureStateMatrix_pureStateVec, pureStateMatrix_pureStateVec]
  simp [permEquiv]

theorem unitaryConj_permEquiv_symm_self {r n : ℕ} (σ : Fin r ≃ Fin n)
    (P : PureState (EuclideanSpace ℂ (Fin n))) :
    unitaryConjPureState (permEquiv σ) (unitaryConjPureState (permEquiv σ).symm P) = P := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩; exact Subtype.ext (by simp)

private lemma unitaryConj_permEquiv_embedPureState {k r n : ℕ} (f : Fin k ↪ Fin r)
    (σ : Fin r ≃ Fin n) (P : PureState (EuclideanSpace ℂ (Fin k))) :
    unitaryConjPureState (permEquiv σ) (embedPureState f P) =
      embedPureState (f.trans σ.toEmbedding) P := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rw [embedPureState_pureStateVec, unitaryConjPureState_pureStateVec]
  refine embedPureState_pureStateVec_of_entries (f.trans σ.toEmbedding) hv _
    (fun i ↦ by simp [permEquiv, f.injective.extend_apply]) (fun {a} ha ↦ ?_)
  obtain ⟨x, rfl⟩ := σ.surjective a
  simp only [permEquiv, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft',
    Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  exact LinearIsometry.piLpExtendByZero_apply_eq_zero (fun ⟨i, hi⟩ ↦ ha ⟨i, congrArg σ hi⟩) v

theorem unitaryConj_permEquiv_blockTop {r m n : ℕ} (σ : Fin (r + m) ≃ Fin n)
    (P : PureState (EuclideanSpace ℂ (Fin r))) :
    unitaryConjPureState (permEquiv σ) (blockTopPureState r m P) =
      embedPureState ((Fin.castAddEmb m).trans σ.toEmbedding) P := by
  rw [← embedPureState_castAddEmb, unitaryConj_permEquiv_embedPureState]

theorem unitaryConj_permEquiv_blockBot {r m n : ℕ} (σ : Fin (r + m) ≃ Fin n)
    (P : PureState (EuclideanSpace ℂ (Fin m))) :
    unitaryConjPureState (permEquiv σ) (blockBotPureState r m P) =
      embedPureState ((Fin.natAddEmb r).trans σ.toEmbedding) P := by
  rw [← embedPureState_natAddEmb, unitaryConj_permEquiv_embedPureState]

end EmbedAndPermute

/-! ### Remark 3.2: Uniqueness, Disjointness, and Antiunitary Form -/

section RemarkThreeTwo

private def coordConjLocal (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i ↦ conj (x.ofLp i))
  invFun x := WithLp.toLp 2 (fun i ↦ conj (x.ofLp i))
  map_add' _ _ := by ext; simp [PiLp.add_apply]
  map_smul' _ _ := by ext; simp [PiLp.smul_apply, smul_eq_mul]
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  norm_map' x := by
    let y : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i ↦ conj (x.ofLp i))
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; simp [y]
    change ‖y‖ = ‖x‖; nlinarith [norm_nonneg y, norm_nonneg x]

/-- The antiunitary operator `V x = U (conj x)` realizing `P ↦ U P^t U^*`. -/
noncomputable def diagAntiunitaryEquiv {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin n) :=
  (coordConjLocal n).trans (Matrix.UnitaryGroup.toLinearIsometryEquiv U)

theorem diagAntiunitaryEquiv_apply {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    diagAntiunitaryEquiv U x =
      Matrix.UnitaryGroup.toLinearIsometryEquiv U (WithLp.toLp 2 fun i ↦ conj (x.ofLp i)) := by
  rfl

theorem diagAntiunitaryEquiv_diagUnitary_single {n : ℕ} (d : Fin n → Circle) (j : Fin n) :
    diagAntiunitaryEquiv (diagUnitary d) (EuclideanSpace.single j (1 : ℂ)) =
      (d j : ℂ) • EuclideanSpace.single j (1 : ℂ) := by
  classical
  have hconj : WithLp.toLp 2 (fun i ↦ conj ((EuclideanSpace.single j (1 : ℂ)).ofLp i)) =
      EuclideanSpace.single j (1 : ℂ) := by
    ext i; simp only [PiLp.single_apply]; split_ifs <;> simp
  rw [diagAntiunitaryEquiv_apply, hconj, toLinearIsometryEquiv_diagUnitary_single]

/-- For any unitary matrix `U : Matrix.unitaryGroup (Fin n) ℂ` and pure state `P`,
`U P^t U^* = V P V^*` where `V := diagAntiunitaryEquiv U` acts by `V x = U (conj x)`. -/
theorem antiunitaryConjPureState_diagAntiunitaryEquiv {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (P : PureState (EuclideanSpace ℂ (Fin n))) :
    unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U) (transposePureState P) =
      antiunitaryConjPureState (diagAntiunitaryEquiv U) P := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  have hanti1 : antiunitaryConjPureState (coordConjLocal n) (pureStateVec v hv) =
      transposePureState (pureStateVec v hv) := by
    apply pureStateMatrix_injective; rw [pureStateMatrix_transposePureState]; ext i j
    rw [show antiunitaryConjPureState (coordConjLocal n) (pureStateVec v hv) =
        pureStateVec (coordConjLocal n v) (((coordConjLocal n).norm_map v).trans hv) from
      Subtype.ext (by simp),
      pureStateMatrix_pureStateVec, Matrix.transpose_apply, pureStateMatrix_pureStateVec]
    simp [coordConjLocal, mul_comm]
  rw [← hanti1]; apply Subtype.ext
  simp [diagAntiunitaryEquiv]

/-- For any unitary matrix `U : Matrix.unitaryGroup (Fin n) ℂ` and pure state `P`,
`U P^t U^* = V P V^*` where `V := (coordConjEquiv n).trans U.toLinearIsometryEquiv`. -/
theorem transposePureState_diagUnitary_eq_antiunitaryConj {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (P : PureState (EuclideanSpace ℂ (Fin n))) :
    unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U) (transposePureState P) =
      antiunitaryConjPureState
        ((coordConjEquiv n).trans (Matrix.UnitaryGroup.toLinearIsometryEquiv U)) P :=
  transposePureState_conj_eq_antiunitaryConj U P

private def pairEmb {n : ℕ} {a b : Fin n} (hab : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then a else b, fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Rank-one pure state supported equally on coordinates `a ≠ b` with relative phase `c`. -/
noncomputable def twoState {n : ℕ} {a b : Fin n} (hab : a ≠ b) (c : Circle) :
    PureState (EuclideanSpace ℂ (Fin n)) :=
  embedPureState (pairEmb hab) (rankOneTwoProj (1 / 2) (by norm_num) (by norm_num) c)

theorem pureStateMatrix_twoState_apply {n : ℕ} {a b : Fin n} (hab : a ≠ b) (c : Circle) :
    pureStateMatrix (twoState hab c) a b = (c : ℂ) * (1 / 2 : ℂ) := by
  change pureStateMatrix (embedPureState (pairEmb hab) _) (pairEmb hab 0) (pairEmb hab 1) = _
  rw [pureStateMatrix_embedPureState_apply, pureStateMatrix_rankOneTwoProj,
    rankOneTwoMatrix_apply_zero_one, show √((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 by
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  norm_num

theorem twoState_one_transpose {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    transposePureState (twoState hab 1) = twoState hab 1 := by
  rw [twoState, embedPureState_transposePureState]; congr 1; apply pureStateMatrix_injective
  rw [pureStateMatrix_transposePureState, pureStateMatrix_rankOneTwoProj]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem twoState_one_entryAbs {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    entryAbsMap n (twoState hab 1) = twoState hab 1 := by
  rw [twoState, embedPureState_entryAbsMap]; congr 1; apply pureStateMatrix_injective; ext i j
  rw [pureStateMatrix_entryAbsMap, pureStateMatrix_rankOneTwoProj]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, rankOneTwoMatrix_apply_zero_zero, Complex.norm_real]
    norm_num
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, rankOneTwoMatrix_apply_zero_one,
      Circle.coe_one, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, rankOneTwoMatrix_apply_one_zero,
      Circle.coe_one, map_one, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · simp only [Fin.mk_one, Fin.isValue, rankOneTwoMatrix_apply_one_one, Complex.norm_real]
    norm_num

theorem pureStateMatrix_twoState_circleI {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    let circleI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
    pureStateMatrix (twoState hab circleI) a b = Complex.I / 2 ∧
    pureStateMatrix (transposePureState (twoState hab circleI)) a b = -(Complex.I / 2) ∧
    pureStateMatrix (entryAbsMap n (twoState hab circleI)) a b = (1 / 2 : ℂ) := by
  intro circleI
  have hPI : pureStateMatrix (twoState hab circleI) a b = Complex.I / 2 := by
    simpa [circleI, div_eq_mul_inv] using pureStateMatrix_twoState_apply hab circleI
  refine ⟨hPI, ?_, ?_⟩
  · rw [pureStateMatrix_transposePureState, Matrix.transpose_apply,
      ← (pureStateMatrix_isHermitian _).apply b a, hPI]; simp [Complex.conj_I, div_eq_mul_inv]
  · rw [pureStateMatrix_entryAbsMap, hPI, norm_div, Complex.norm_I,
      show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]; norm_num

private lemma diag_conj_ratio_eq_of_eq {n : ℕ} (d₁ d₂ : Fin n → Circle) {a b : Fin n}
    (P₁ P₂ : PureState (EuclideanSpace ℂ (Fin n)))
    (h1 : pureStateMatrix P₁ a b = (1 / 2 : ℂ)) (h2 : pureStateMatrix P₂ a b = (1 / 2 : ℂ))
    (heq : unitaryConjPureState (diagLIE d₁) P₁ = unitaryConjPureState (diagLIE d₂) P₂) :
    (d₁ a : ℂ) * conj (d₁ b : ℂ) = (d₂ a : ℂ) * conj (d₂ b : ℂ) := by
  have hm := congrArg (fun Q ↦ pureStateMatrix Q a b) heq
  rw [pureStateMatrix_unitaryConj_diagUnitary, pureStateMatrix_unitaryConj_diagUnitary, h1, h2]
    at hm
  exact mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) (by linear_combination hm)

/-- Uniqueness of diagonal unitary phases `d : Fin n → Circle` normalized by `d 0 = 1`: if `φ`
acts in any of the three diagonal forms (`P ↦ U P U^*`, `P ↦ U P^t U^*`, or
`P ↦ U (entryAbsMap n P) U^*`) for both `diagUnitary d₁` and `diagUnitary d₂`, then `d₁ = d₂`. -/
theorem diagUnitary_unique_of_eq {n : ℕ} [NeZero n] (d₁ d₂ : Fin n → Circle)
    (hd₁ : d₁ 0 = 1) (hd₂ : d₂ 0 = 1)
    {φ : PureState (EuclideanSpace ℂ (Fin n)) → PureState (EuclideanSpace ℂ (Fin n))}
    (hφ₁ : (∀ P, φ P = unitaryConjPureState
        (Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary d₁)) P) ∨
      (∀ P, φ P = unitaryConjPureState
        (Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary d₁)) (transposePureState P)) ∨
      (∀ P, φ P = unitaryConjPureState
        (Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary d₁)) (entryAbsMap n P)))
    (hφ₂ : (∀ P, φ P = unitaryConjPureState
        (Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary d₂)) P) ∨
      (∀ P, φ P = unitaryConjPureState
        (Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary d₂)) (transposePureState P)) ∨
      (∀ P, φ P = unitaryConjPureState
        (Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary d₂)) (entryAbsMap n P))) :
    d₁ = d₂ := by
  funext j; by_cases hj : j = 0
  · subst hj; rw [hd₁, hd₂]
  · have hne : (0 : Fin n) ≠ j := fun h ↦ hj h.symm
    let P := twoState hne 1
    have hP : pureStateMatrix P 0 j = (1 / 2 : ℂ) := by
      simpa [P] using pureStateMatrix_twoState_apply hne 1
    have eval_at : ∀ d : Fin n → Circle,
        ((∀ Q, φ Q = unitaryConjPureState (diagLIE d) Q) ∨
          (∀ Q, φ Q = unitaryConjPureState (diagLIE d) (transposePureState Q)) ∨
          (∀ Q, φ Q = unitaryConjPureState (diagLIE d) (entryAbsMap n Q))) →
        φ P = unitaryConjPureState (diagLIE d) P := fun d h ↦ by
      rcases h with h | h | h <;> [exact h P; rw [h P, twoState_one_transpose];
        rw [h P, twoState_one_entryAbs]]
    have hratio := diag_conj_ratio_eq_of_eq d₁ d₂ P P hP hP
      ((eval_at d₁ hφ₁).symm.trans (eval_at d₂ hφ₂))
    rw [hd₁, hd₂, Circle.coe_one, one_mul, one_mul] at hratio
    exact Circle.coe_injective ((starRingEnd ℂ).injective hratio)

/-- Uniqueness of the normalized diagonal unitary `U : Matrix.unitaryGroup (Fin n) ℂ` with
`U_{00} = 1` representing a map `φ` in one of the three diagonal forms. -/
theorem diagonalUnitary_unique_of_eq {n : ℕ} [NeZero n]
    (U₁ U₂ : Matrix.unitaryGroup (Fin n) ℂ)
    (hdiag₁ : (U₁ : Matrix (Fin n) (Fin n) ℂ).IsDiag)
    (hdiag₂ : (U₂ : Matrix (Fin n) (Fin n) ℂ).IsDiag)
    (hU₁ : (U₁ : Matrix (Fin n) (Fin n) ℂ) 0 0 = 1)
    (hU₂ : (U₂ : Matrix (Fin n) (Fin n) ℂ) 0 0 = 1)
    {φ : PureState (EuclideanSpace ℂ (Fin n)) → PureState (EuclideanSpace ℂ (Fin n))}
    (hφ₁ : (∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U₁) P) ∨
      (∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U₁)
        (transposePureState P)) ∨
      (∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U₁)
        (entryAbsMap n P)))
    (hφ₂ : (∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U₂) P) ∨
      (∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U₂)
        (transposePureState P)) ∨
      (∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U₂)
        (entryAbsMap n P))) :
    U₁ = U₂ := by
  rcases exists_diagUnitary_of_isDiag U₁ hdiag₁ with ⟨d₁, rfl⟩
  rcases exists_diagUnitary_of_isDiag U₂ hdiag₂ with ⟨d₂, rfl⟩
  exact congrArg diagUnitary (diagUnitary_unique_of_eq d₁ d₂
    (Circle.coe_injective (by simpa using hU₁)) (Circle.coe_injective (by simpa using hU₂))
    hφ₁ hφ₂)

/-- Mutual exclusivity for `2 ≤ n`: no map `φ : P(ℂ^n) → P(ℂ^n)` can satisfy two different
diagonal forms among `P ↦ U P U^*`, `P ↦ U P^t U^*`, and `P ↦ U (entryAbsMap n P) U^*`
simultaneously, even with distinct diagonal unitary matrices `U₁, U₂`. -/
theorem prop_diagonal_cases_disjoint {n : ℕ} (hn : 2 ≤ n)
    {φ : PureState (EuclideanSpace ℂ (Fin n)) → PureState (EuclideanSpace ℂ (Fin n))}
    (U₁ U₂ : Matrix.unitaryGroup (Fin n) ℂ)
    (hdiag₁ : (U₁ : Matrix (Fin n) (Fin n) ℂ).IsDiag)
    (hdiag₂ : (U₂ : Matrix (Fin n) (Fin n) ℂ).IsDiag) :
    ¬ ((∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U₁) P) ∧
        (∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U₂)
          (transposePureState P))) ∧
    ¬ ((∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U₁) P) ∧
        (∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U₂)
          (entryAbsMap n P))) ∧
    ¬ ((∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U₁)
          (transposePureState P)) ∧
        (∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U₂)
          (entryAbsMap n P))) := by
  rcases exists_diagUnitary_of_isDiag U₁ hdiag₁ with ⟨d₁, rfl⟩
  rcases exists_diagUnitary_of_isDiag U₂ hdiag₂ with ⟨d₂, rfl⟩
  let a : Fin n := ⟨0, by omega⟩; let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by intro h; simp [a, b] at h
  let circleI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  let Pone := twoState hab 1; let PI := twoState hab circleI
  have hPone : pureStateMatrix Pone a b = (1 / 2 : ℂ) := by
    simpa [Pone] using pureStateMatrix_twoState_apply hab 1
  obtain ⟨hPI, hPI_t, hPI_abs⟩ := pureStateMatrix_twoState_circleI hab
  have heq : ∀ {P₁ P₂ Q₁ Q₂ : PureState (EuclideanSpace ℂ (Fin n))} {x y : ℂ},
      pureStateMatrix P₁ a b = (1 / 2 : ℂ) → pureStateMatrix P₂ a b = (1 / 2 : ℂ) →
      pureStateMatrix Q₁ a b = x → pureStateMatrix Q₂ a b = y →
      unitaryConjPureState (diagLIE d₁) P₁ = unitaryConjPureState (diagLIE d₂) P₂ →
      unitaryConjPureState (diagLIE d₁) Q₁ = unitaryConjPureState (diagLIE d₂) Q₂ → x = y := by
    intro P₁ P₂ Q₁ Q₂ x y h1 h2 hq1 hq2 hP hQ
    have hc := diag_conj_ratio_eq_of_eq d₁ d₂ P₁ P₂ h1 h2 hP
    have hm := congrArg (fun Q ↦ pureStateMatrix Q a b) hQ
    rw [pureStateMatrix_unitaryConj_diagUnitary, pureStateMatrix_unitaryConj_diagUnitary,
      hq1, hq2] at hm
    have hc0 : (d₁ a : ℂ) * conj (d₁ b : ℂ) ≠ 0 :=
      mul_ne_zero (d₁ a).coe_ne_zero (star_ne_zero.mpr (d₁ b).coe_ne_zero)
    exact mul_left_cancel₀ hc0 (by linear_combination hm - y * hc)
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have := congrArg Complex.im (heq hPone (by rw [twoState_one_transpose]; exact hPone)
      hPI hPI_t ((h1 Pone).symm.trans (h2 Pone)) ((h1 PI).symm.trans (h2 PI)))
    simp at this; linarith
  · have := congrArg Complex.re (heq hPone (by rw [twoState_one_entryAbs]; exact hPone)
      hPI hPI_abs ((h1 Pone).symm.trans (h2 Pone)) ((h1 PI).symm.trans (h2 PI)))
    simp at this
  · have := congrArg Complex.re (heq (by rw [twoState_one_transpose]; exact hPone)
      (by rw [twoState_one_entryAbs]; exact hPone) hPI_t hPI_abs
      ((h1 Pone).symm.trans (h2 Pone)) ((h1 PI).symm.trans (h2 PI)))
    simp at this

end RemarkThreeTwo

end Papers.arxiv_2305_05123
