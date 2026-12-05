module

public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Isospectral Matrix Reductions: Core Definitions and Algebraic Properties

Local core definitions and foundational theorems for scalar and rational isospectral reductions
(`Matrix.isospectralReductionEval`, `Matrix.properKernelReduction`, `Matrix.isospectralReduction`,
and `Matrix.nestedSubtypeEquiv`) used across `Papers.arxiv_2308_00063`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Matrix

/-- Scalar isospectral reduction of `A` onto `S` evaluated at `ζ`:
`R_S(A, ζ) = A_{SS} + A_{S Sᶜ} (ζ I - A_{Sᶜ Sᶜ})⁻¹ A_{Sᶜ S}`. -/
noncomputable def isospectralReductionEval {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (S : Set ι) [DecidablePred (· ∈ S)] (ζ : R) : Matrix ↥S ↥S R :=
  A.submatrix Subtype.val Subtype.val +
    A.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι) *
      (ζ • (1 : Matrix ↥Sᶜ ↥Sᶜ R) - A.submatrix Subtype.val Subtype.val)⁻¹ *
      A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val

/-- Unfolding lemma for `Matrix.isospectralReductionEval`. -/
theorem isospectralReductionEval_def {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (S : Set ι) [DecidablePred (· ∈ S)] (ζ : R) :
    A.isospectralReductionEval S ζ =
      A.submatrix Subtype.val Subtype.val +
        A.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι) *
          (ζ • (1 : Matrix ↥Sᶜ ↥Sᶜ R) - A.submatrix Subtype.val Subtype.val)⁻¹ *
          A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val := rfl

/-- Entrywise formula for `Matrix.isospectralReductionEval`. -/
theorem isospectralReductionEval_apply {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (S : Set ι) [DecidablePred (· ∈ S)] (ζ : R) (i j : ↥S) :
    A.isospectralReductionEval S ζ i j =
      A i.1 j.1 +
        ((A.submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥Sᶜ → ι) *
          (ζ • (1 : Matrix ↥Sᶜ ↥Sᶜ R) - A.submatrix Subtype.val Subtype.val)⁻¹ *
          A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥S → ι)) : Matrix ↥S ↥S R) i j := rfl

/-- Rational-function matrix reduction `M_{SS} + M_{S Sᶜ} (X I - M_{Sᶜ Sᶜ})⁻¹ M_{Sᶜ S}`. -/
noncomputable def properKernelReduction {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (RatFunc K)) (S : Set ι) [DecidablePred (· ∈ S)] :
    Matrix ↥S ↥S (RatFunc K) :=
  M.isospectralReductionEval S RatFunc.X

/-- Entrywise formula for `Matrix.properKernelReduction`. -/
theorem properKernelReduction_apply {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (RatFunc K)) (S : Set ι) [DecidablePred (· ∈ S)] (i j : ↥S) :
    M.properKernelReduction S i j =
      M i.1 j.1 +
        ((M.submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥Sᶜ → ι) *
          ((RatFunc.X : RatFunc K) • (1 : Matrix ↥Sᶜ ↥Sᶜ (RatFunc K)) -
            M.submatrix Subtype.val Subtype.val)⁻¹ *
          M.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥S → ι)) :
          Matrix ↥S ↥S (RatFunc K)) i j := rfl

/-- Rational isospectral reduction of a scalar matrix `A : Matrix ι ι K` onto `S`. -/
noncomputable def isospectralReduction {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (S : Set ι) [DecidablePred (· ∈ S)] : Matrix ↥S ↥S (RatFunc K) :=
  (A.map (algebraMap K (RatFunc K))).properKernelReduction S

/-- Canonical equivalence between the nested subtype `↥(Subtype.val ⁻¹' U : Set ↥S)` and `↥U`
for `U ⊆ S`. -/
def nestedSubtypeEquiv {ι : Type*} {U S : Set ι} (hUS : U ⊆ S) :
    ↥(Subtype.val ⁻¹' U : Set ↥S) ≃ ↥U where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, hUS y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Schur-complement determinant factorization for `ζ • 1 - A` in terms of
`A.isospectralReductionEval S ζ`. -/
theorem det_smul_one_sub_eq_mul_det_isospectralReductionEval {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (S : Set ι) [DecidablePred (· ∈ S)] (ζ : R)
    (hWW : IsUnit (ζ • (1 : Matrix ↥Sᶜ ↥Sᶜ R) - A.submatrix Subtype.val Subtype.val)) :
    (ζ • (1 : Matrix ι ι R) - A).det =
      (ζ • (1 : Matrix ↥Sᶜ ↥Sᶜ R) - A.submatrix Subtype.val Subtype.val).det *
        (ζ • (1 : Matrix ↥S ↥S R) - A.isospectralReductionEval S ζ).det := by
  let e : ↥S ⊕ ↥Sᶜ ≃ ι := Equiv.Set.sumCompl S
  set B₁₁ : Matrix ↥S ↥S R := ζ • 1 - A.submatrix Subtype.val Subtype.val
  set B₁₂ : Matrix ↥S ↥Sᶜ R := -A.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι)
  set B₂₁ : Matrix ↥Sᶜ ↥S R := -A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val
  set B₂₂ : Matrix ↥Sᶜ ↥Sᶜ R := ζ • 1 - A.submatrix Subtype.val Subtype.val
  have hblk : (ζ • (1 : Matrix ι ι R) - A).submatrix e e = fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ := by
    ext (i | u) (j | v)
    · by_cases hij : i = j
      · subst hij; simp [B₁₁, e]
      · simp [B₁₁, e, hij, Subtype.val_injective.ne hij]
    · have hne : i.1 ≠ v.1 := fun h ↦ v.2 (h ▸ i.2)
      simp [B₁₂, e, Matrix.smul_apply, Matrix.one_apply_ne hne]
    · have hne : u.1 ≠ j.1 := fun h ↦ u.2 (h ▸ j.2)
      simp [B₂₁, e, Matrix.smul_apply, Matrix.one_apply_ne hne]
    · by_cases huv : u = v
      · subst huv; simp [B₂₂, e]
      · simp [B₂₂, e, huv, Subtype.val_injective.ne huv]
  cases hWW.nonempty_invertible
  have hschur : B₁₁ - B₁₂ * ⅟B₂₂ * B₂₁ = ζ • 1 - A.isospectralReductionEval S ζ := by
    rw [isospectralReductionEval_def, Matrix.invOf_eq_nonsing_inv]
    simp only [B₁₁, B₁₂, B₂₁, B₂₂, Matrix.neg_mul, Matrix.mul_neg, neg_neg, sub_sub]
  rw [← Matrix.det_submatrix_equiv_self e (ζ • 1 - A), hblk,
    Matrix.det_fromBlocks₂₂ B₁₁ B₁₂ B₂₁ B₂₂, hschur]

private lemma algebraMap_charpoly_eq_det_X_smul_one_sub {K κ : Type*} [Field K] [Fintype κ]
    [DecidableEq κ] (B : Matrix κ κ K) :
    algebraMap (Polynomial K) (RatFunc K) B.charpoly =
      ((RatFunc.X : RatFunc K) • (1 : Matrix κ κ (RatFunc K)) -
        B.map (algebraMap K (RatFunc K))).det := by
  rw [Matrix.charpoly, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, map_sub]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, smul_eq_mul, mul_one, Polynomial.C_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K), RatFunc.algebraMap_X]
  · simp only [hij, ↓reduceIte, smul_zero, map_zero, Polynomial.C_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K)]

private lemma isUnit_X_smul_one_sub_map {K κ : Type*} [Field K] [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ K) :
    IsUnit ((RatFunc.X : RatFunc K) • (1 : Matrix κ κ (RatFunc K)) -
      B.map (algebraMap K (RatFunc K))) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    ← algebraMap_charpoly_eq_det_X_smul_one_sub]
  exact (map_ne_zero_iff (algebraMap (Polynomial K) (RatFunc K))
    (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr B.charpoly_monic.ne_zero

/-- Characteristic polynomial factorization in `RatFunc K`:
`charpoly A = charpoly A_{Sᶜ Sᶜ} * det (X I - A.isospectralReduction S)`. -/
theorem charpoly_eq_mul_det_isospectralReduction {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι K) (S : Set ι) [DecidablePred (· ∈ S)] :
    algebraMap (Polynomial K) (RatFunc K) A.charpoly =
      algebraMap (Polynomial K) (RatFunc K)
        (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι)).charpoly *
      ((RatFunc.X : RatFunc K) • 1 - A.isospectralReduction S).det := by
  have hsub : (A.map (algebraMap K (RatFunc K))).submatrix
        (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι) =
      (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι)).map
        (algebraMap K (RatFunc K)) := rfl
  have hWW : IsUnit ((RatFunc.X : RatFunc K) • (1 : Matrix ↥Sᶜ ↥Sᶜ (RatFunc K)) -
      (A.map (algebraMap K (RatFunc K))).submatrix Subtype.val Subtype.val) := by
    rw [hsub]
    exact isUnit_X_smul_one_sub_map _
  rw [algebraMap_charpoly_eq_det_X_smul_one_sub A,
    algebraMap_charpoly_eq_det_X_smul_one_sub (A.submatrix Subtype.val Subtype.val), ← hsub]
  exact det_smul_one_sub_eq_mul_det_isospectralReductionEval
    (A.map (algebraMap K (RatFunc K))) S RatFunc.X hWW

/-- Block eigenvector equivalence for `A.isospectralReductionEval S ζ`. -/
theorem mulVec_eq_smul_iff_isospectralReductionEval_mulVec_eq {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι R} (S : Set ι) [DecidablePred (· ∈ S)]
    {z : ι → R} {ζ : R}
    (hWW : IsUnit (ζ • (1 : Matrix ↥Sᶜ ↥Sᶜ R) - A.submatrix Subtype.val Subtype.val)) :
    A *ᵥ z = ζ • z ↔
      A.isospectralReductionEval S ζ *ᵥ (z ∘ (Subtype.val : ↥S → ι)) =
        ζ • (z ∘ (Subtype.val : ↥S → ι)) ∧
      z ∘ (Subtype.val : ↥Sᶜ → ι) =
        (ζ • (1 : Matrix ↥Sᶜ ↥Sᶜ R) - A.submatrix Subtype.val Subtype.val)⁻¹ *ᵥ
          (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥S → ι) *ᵥ
            (z ∘ (Subtype.val : ↥S → ι))) := by
  set A_SS : Matrix ↥S ↥S R := A.submatrix Subtype.val Subtype.val
  set A_SW : Matrix ↥S ↥Sᶜ R := A.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι)
  set A_WS : Matrix ↥Sᶜ ↥S R := A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val
  set A_WW : Matrix ↥Sᶜ ↥Sᶜ R := A.submatrix Subtype.val Subtype.val
  set P : Matrix ↥Sᶜ ↥Sᶜ R := ζ • 1 - A_WW
  set zS : ↥S → R := z ∘ (Subtype.val : ↥S → ι)
  set zW : ↥Sᶜ → R := z ∘ (Subtype.val : ↥Sᶜ → ι)
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hWW
  have hsplit_S : ∀ i : ↥S, (A *ᵥ z) i.1 = (A_SS *ᵥ zS + A_SW *ᵥ zW) i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, A_SS, A_SW, zS, zW,
      Matrix.submatrix_apply, Function.comp_apply]
    rw [← (Equiv.Set.sumCompl S).sum_comp, Fintype.sum_sum_type]
    rfl
  have hsplit_W : ∀ u : ↥Sᶜ, (A *ᵥ z) u.1 = (A_WS *ᵥ zS + A_WW *ᵥ zW) u := fun u ↦ by
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, A_WS, A_WW, zS, zW,
      Matrix.submatrix_apply, Function.comp_apply]
    rw [← (Equiv.Set.sumCompl S).sum_comp, Fintype.sum_sum_type]
    rfl
  have hW_iff : (A_WS *ᵥ zS + A_WW *ᵥ zW = ζ • zW) ↔ zW = P⁻¹ *ᵥ (A_WS *ᵥ zS) := by
    have hP_zW : P *ᵥ zW = ζ • zW - A_WW *ᵥ zW := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    constructor
    · intro h
      have hPz : P *ᵥ zW = A_WS *ᵥ zS := by
        rw [hP_zW, ← h]; abel
      rw [← hPz, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPdet, Matrix.one_mulVec]
    · intro h
      have hPz : P *ᵥ zW = A_WS *ᵥ zS := by
        rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hPdet, Matrix.one_mulVec]
      rw [← hPz, hP_zW]; abel
  have hAz_iff : A *ᵥ z = ζ • z ↔
      A_SS *ᵥ zS + A_SW *ᵥ zW = ζ • zS ∧ A_WS *ᵥ zS + A_WW *ᵥ zW = ζ • zW := by
    constructor
    · intro h
      refine ⟨funext fun i ↦ ?_, funext fun u ↦ ?_⟩
      · rw [← hsplit_S i, h]; rfl
      · rw [← hsplit_W u, h]; rfl
    · rintro ⟨hS, hW⟩
      funext k
      by_cases hk : k ∈ S
      · simpa [zS] using (hsplit_S ⟨k, hk⟩).trans (congrFun hS ⟨k, hk⟩)
      · simpa [zW] using (hsplit_W ⟨k, hk⟩).trans (congrFun hW ⟨k, hk⟩)
  rw [hAz_iff, hW_iff]
  refine ⟨fun ⟨hS, hW⟩ ↦ ⟨?_, hW⟩, fun ⟨hR, hW⟩ ↦ ⟨?_, hW⟩⟩
  · rw [isospectralReductionEval_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← hW]
    exact hS
  · rw [isospectralReductionEval_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← hW] at hR
    exact hR

/-- Unique eigenvector lift from `A.isospectralReductionEval S ζ` to `A`. -/
theorem existsUnique_mulVec_eq_smul_of_isospectralReductionEval_mulVec_eq {R ι : Type*}
    [CommRing R] [Fintype ι] [DecidableEq ι] {A : Matrix ι ι R} (S : Set ι)
    [DecidablePred (· ∈ S)] {ζ : R}
    (hWW : IsUnit (ζ • (1 : Matrix ↥Sᶜ ↥Sᶜ R) - A.submatrix Subtype.val Subtype.val))
    {x : ↥S → R} (hx : A.isospectralReductionEval S ζ *ᵥ x = ζ • x) :
    ∃! z : ι → R, z ∘ (Subtype.val : ↥S → ι) = x ∧ A *ᵥ z = ζ • z := by
  let y : ↥Sᶜ → R :=
    (ζ • (1 : Matrix ↥Sᶜ ↥Sᶜ R) - A.submatrix Subtype.val Subtype.val)⁻¹ *ᵥ
      (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥S → ι) *ᵥ x)
  refine ⟨fun i ↦ if hi : i ∈ S then x ⟨i, hi⟩ else y ⟨i, hi⟩, ?_, ?_⟩
  · have hcompS : (fun i ↦ if hi : i ∈ S then x ⟨i, hi⟩ else y ⟨i, hi⟩) ∘
        (Subtype.val : ↥S → ι) = x := by
      ext s; simp [s.2]
    have hcompW : (fun i ↦ if hi : i ∈ S then x ⟨i, hi⟩ else y ⟨i, hi⟩) ∘
        (Subtype.val : ↥Sᶜ → ι) = y := by
      ext u; have hu : u.1 ∉ S := u.2; simp [hu]
    refine ⟨hcompS, (mulVec_eq_smul_iff_isospectralReductionEval_mulVec_eq S hWW).mpr ?_⟩
    rw [hcompS, hcompW]
    exact ⟨hx, rfl⟩
  · rintro z ⟨hzS, hz⟩
    have hzw := ((mulVec_eq_smul_iff_isospectralReductionEval_mulVec_eq S hWW).mp hz).2
    funext i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceDIte]
      exact congrFun hzS ⟨i, hi⟩
    · simp only [hi, ↓reduceDIte]
      have h1 := congrFun hzw ⟨i, hi⟩
      rw [hzS] at h1
      exact h1

private lemma isospectralReductionEval_trans_aux {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R) {U S : Set ι} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ U)]
    [DecidablePred (· ∈ (Subtype.val ⁻¹' U : Set ↥S))] (hUS : U ⊆ S) (ζ : R)
    (hWW_S : IsUnit (ζ • 1 - A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι)))
    (hWW_U : IsUnit (ζ • 1 - A.submatrix (Subtype.val : ↥Uᶜ → ι) (Subtype.val : ↥Uᶜ → ι))) :
    ((A.isospectralReductionEval S ζ).isospectralReductionEval (Subtype.val ⁻¹' U) ζ).reindex
        (Matrix.nestedSubtypeEquiv hUS) (Matrix.nestedSubtypeEquiv hUS) =
      A.isospectralReductionEval U ζ := by
  let W₁ := ↥Sᶜ
  let W₂ := ↥(Subtype.val ⁻¹' U : Set ↥S)ᶜ
  let eW : W₂ ⊕ W₁ ≃ ↥Uᶜ :=
    { toFun := fun x ↦ match x with
        | Sum.inl y => ⟨y.1.1, y.2⟩
        | Sum.inr z => ⟨z.1, fun hzU ↦ z.2 (hUS hzU)⟩
      invFun := fun w ↦ if hw : w.1 ∈ S then Sum.inl ⟨⟨w.1, hw⟩, w.2⟩ else Sum.inr ⟨w.1, hw⟩
      left_inv := fun x ↦ by
        rcases x with y | z
        · simp [y.1.2]
        · have hzS : z.1 ∉ S := z.2
          simp [hzS]
      right_inv := fun w ↦ by
        by_cases hw : w.1 ∈ S <;> simp [hw] }
  set B₁₁ : Matrix W₂ W₂ R :=
    ζ • 1 - A.submatrix (fun y : W₂ ↦ y.1.1) (fun y : W₂ ↦ y.1.1)
  set B₁₂ : Matrix W₂ W₁ R :=
    -A.submatrix (fun y : W₂ ↦ y.1.1) (Subtype.val : W₁ → ι)
  set B₂₁ : Matrix W₁ W₂ R :=
    -A.submatrix (Subtype.val : W₁ → ι) (fun y : W₂ ↦ y.1.1)
  set B₂₂ : Matrix W₁ W₁ R :=
    ζ • 1 - A.submatrix (Subtype.val : W₁ → ι) (Subtype.val : W₁ → ι)
  have hPU_sub : (ζ • 1 - A.submatrix (Subtype.val : ↥Uᶜ → ι) (Subtype.val : ↥Uᶜ → ι)).submatrix
      eW eW = Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ := by
    ext (y | z) (y' | z')
    · by_cases hy : y = y'
      · subst hy; simp [B₁₁, eW]
      · have hne : y.1.1 ≠ y'.1.1 := fun h ↦ hy (Subtype.ext (Subtype.ext h))
        simp [B₁₁, eW, hy, hne]
    · have hne : (⟨y.1.1, y.2⟩ : ↥Uᶜ) ≠ ⟨z'.1, fun hzU ↦ z'.2 (hUS hzU)⟩ :=
        fun h ↦ z'.2 ((congrArg Subtype.val h) ▸ y.1.2)
      simp [B₁₂, eW, Matrix.smul_apply, Matrix.one_apply_ne hne]
    · have hne : (⟨z.1, fun hzU ↦ z.2 (hUS hzU)⟩ : ↥Uᶜ) ≠ ⟨y'.1.1, y'.2⟩ :=
        fun h ↦ z.2 ((congrArg Subtype.val h) ▸ y'.1.2)
      simp [B₂₁, eW, Matrix.smul_apply, Matrix.one_apply_ne hne]
    · by_cases hz : z = z'
      · subst hz; simp [B₂₂, eW]
      · simp [B₂₂, eW, hz, Subtype.val_injective.ne hz]
  have hfbUnit : IsUnit (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) :=
    hPU_sub ▸ (Matrix.isUnit_iff_isUnit_det _).mpr
      ((Matrix.det_submatrix_equiv_self eW
        (ζ • 1 - A.submatrix (Subtype.val : ↥Uᶜ → ι) (Subtype.val : ↥Uᶜ → ι))).symm ▸
        (Matrix.isUnit_iff_isUnit_det _).mp hWW_U)
  cases hWW_S.nonempty_invertible
  cases hfbUnit.nonempty_invertible
  let _ := Matrix.invertibleOfFromBlocks₂₂Invertible B₁₁ B₁₂ B₂₁ B₂₂
  have hSchur_eq : B₁₁ - B₁₂ * ⅟B₂₂ * B₂₁ =
      ζ • 1 - (A.isospectralReductionEval S ζ).submatrix
        (Subtype.val : W₂ → ↥S) (Subtype.val : W₂ → ↥S) := by
    ext y y'
    simp only [B₁₁, B₁₂, B₂₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, Matrix.submatrix_apply, Matrix.isospectralReductionEval_apply,
      Matrix.invOf_eq_nonsing_inv]
    by_cases hy : y = y'
    · subst hy
      simp only [sub_sub]
      congr 1
    · simp only [Matrix.one_apply_ne hy, smul_zero, zero_sub]
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, B₂₂]
      ring
  let eU := Matrix.nestedSubtypeEquiv hUS
  have hinv_fb := Matrix.invOf_fromBlocks₂₂_eq B₁₁ B₁₂ B₂₁ B₂₂
  have hPU_inv : ((ζ • 1 - A.submatrix (Subtype.val : ↥Uᶜ → ι) Subtype.val)⁻¹).reindex
      eW.symm eW.symm = (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂)⁻¹ := by
    rw [Matrix.reindex_apply, ← hPU_sub, Matrix.inv_submatrix_equiv]
    ext a b; simp
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.isospectralReductionEval_apply]
  have heU_u : ((eU.symm u : ↥(Subtype.val ⁻¹' U : Set ↥S)) : ↥S).1 = u.1 := rfl
  have heU_v : ((eU.symm v : ↥(Subtype.val ⁻¹' U : Set ↥S)) : ↥S).1 = v.1 := rfl
  rw [heU_u, heU_v, add_assoc]
  congr 1
  set S_mat := B₁₁ - B₁₂ * ⅟B₂₂ * B₂₁
  have hS_inv : (ζ • 1 - (A.isospectralReductionEval S ζ).submatrix
      (Subtype.val : W₂ → ↥S) (Subtype.val : W₂ → ↥S))⁻¹ = ⅟S_mat := by
    rw [← hSchur_eq, Matrix.invOf_eq_nonsing_inv]
  have hB22_inv : B₂₂⁻¹ = ⅟B₂₂ := (Matrix.invOf_eq_nonsing_inv B₂₂).symm
  rw [hS_inv]
  set L_U : Matrix ↥U ↥Uᶜ R := A.submatrix Subtype.val Subtype.val
  set P_U : Matrix ↥Uᶜ ↥Uᶜ R := ζ • 1 - A.submatrix (Subtype.val : ↥Uᶜ → ι) Subtype.val
  set R_U : Matrix ↥Uᶜ ↥U R := A.submatrix Subtype.val Subtype.val
  have hRHS_sum : (L_U * P_U⁻¹ * R_U) u v =
      ∑ a : W₂ ⊕ W₁, ∑ b : W₂ ⊕ W₁,
        A u.1 (eW b).1 * ((Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂)⁻¹ b a) * A (eW a).1 v.1 := by
    dsimp only [L_U, R_U]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Finset.sum_mul]
    rw [← eW.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← eW.sum_comp]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hinv_ba : P_U⁻¹ (eW b) (eW a) = (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂)⁻¹ b a := by
      have h0 := congrFun (congrFun hPU_inv b) a
      simpa [P_U] using h0
    rw [hinv_ba]
  let A_UC : Matrix ↥U W₁ R := A.submatrix Subtype.val Subtype.val
  let A_CU : Matrix W₁ ↥U R := A.submatrix Subtype.val Subtype.val
  let A_UW : Matrix ↥U W₂ R := A.submatrix Subtype.val (fun y ↦ y.1.1)
  let A_WU : Matrix W₂ ↥U R := A.submatrix (fun y ↦ y.1.1) Subtype.val
  let A_WC : Matrix W₂ W₁ R := A.submatrix (fun y ↦ y.1.1) Subtype.val
  let A_CW : Matrix W₁ W₂ R := A.submatrix Subtype.val (fun y ↦ y.1.1)
  have hB12_eq : B₁₂ = -A_WC := rfl
  have hB21_eq : B₂₁ = -A_CW := rfl
  have hS_inv' : (B₁₁ - B₁₂ * B₂₂⁻¹ * B₂₁)⁻¹ = ⅟S_mat := by
    rw [hB22_inv]; exact (Matrix.invOf_eq_nonsing_inv S_mat).symm
  have hRHS_split : (L_U * P_U⁻¹ * R_U) u v =
      (A_UW * ⅟S_mat * A_WU + A_UW * (⅟S_mat * A_WC * ⅟B₂₂) * A_CU +
        A_UC * (⅟B₂₂ * A_CW * ⅟S_mat) * A_WU +
        A_UC * (⅟B₂₂ + ⅟B₂₂ * A_CW * ⅟S_mat * A_WC * ⅟B₂₂) * A_CU) u v := by
    rw [hRHS_sum]
    simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
    simp only [Matrix.invOf_eq_nonsing_inv] at hinv_fb
    rw [hinv_fb, hS_inv']
    dsimp only [eW]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply, Matrix.submatrix_apply,
      Equiv.coe_fn_mk, hB12_eq, hB21_eq, hB22_inv, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Finset.sum_mul, Finset.mul_sum, A_UW, A_WU, A_UC, A_CU, A_WC, A_CW]
    ring
  have hLHS_eq :
      (A.submatrix (Subtype.val : ↥U → ι) (Subtype.val : ↥Sᶜ → ι) *
          ((ζ • 1 - A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val)⁻¹ : Matrix ↥Sᶜ ↥Sᶜ R) *
          A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥U → ι)) u v +
        ((A.isospectralReductionEval S ζ).submatrix
            (Subtype.val : ↥(Subtype.val ⁻¹' U : Set ↥S) → ↥S) (Subtype.val : W₂ → ↥S) *
          ⅟S_mat *
          (A.isospectralReductionEval S ζ).submatrix (Subtype.val : W₂ → ↥S)
            (Subtype.val : ↥(Subtype.val ⁻¹' U : Set ↥S) → ↥S)) (eU.symm u) (eU.symm v) =
      (A_UC * ⅟B₂₂ * A_CU +
        (A_UW + A_UC * ⅟B₂₂ * A_CW) * ⅟S_mat * (A_WU + A_WC * ⅟B₂₂ * A_CU)) u v := by
    have h1 : (A.submatrix (Subtype.val : ↥U → ι) (Subtype.val : ↥Sᶜ → ι) *
        ((ζ • 1 - A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val)⁻¹ : Matrix ↥Sᶜ ↥Sᶜ R) *
        A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥U → ι)) =
        A_UC * ⅟B₂₂ * A_CU := by
      change A_UC * B₂₂⁻¹ * A_CU = _; rw [hB22_inv]
    have h2 : ((A.isospectralReductionEval S ζ).submatrix
          (Subtype.val : ↥(Subtype.val ⁻¹' U : Set ↥S) → ↥S) (Subtype.val : W₂ → ↥S) *
        ⅟S_mat *
        (A.isospectralReductionEval S ζ).submatrix (Subtype.val : W₂ → ↥S)
          (Subtype.val : ↥(Subtype.val ⁻¹' U : Set ↥S) → ↥S)) (eU.symm u) (eU.symm v) =
        ((A_UW + A_UC * ⅟B₂₂ * A_CW) * ⅟S_mat * (A_WU + A_WC * ⅟B₂₂ * A_CU)) u v := by
      change ((A_UW + A_UC * B₂₂⁻¹ * A_CW) * ⅟S_mat * (A_WU + A_WC * B₂₂⁻¹ * A_CU)) u v = _
      rw [hB22_inv]
    rw [h1, h2]; rfl
  have hmat_id :
      A_UC * ⅟B₂₂ * A_CU +
        (A_UW + A_UC * ⅟B₂₂ * A_CW) * ⅟S_mat * (A_WU + A_WC * ⅟B₂₂ * A_CU) =
      A_UW * ⅟S_mat * A_WU + A_UW * (⅟S_mat * A_WC * ⅟B₂₂) * A_CU +
        A_UC * (⅟B₂₂ * A_CW * ⅟S_mat) * A_WU +
        A_UC * (⅟B₂₂ + ⅟B₂₂ * A_CW * ⅟S_mat * A_WC * ⅟B₂₂) * A_CU := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  exact hLHS_eq.trans ((congrFun (congrFun hmat_id u) v).trans hRHS_split.symm)

/-- Sequential transitivity of rational isospectral reductions along `U ⊆ S`. -/
theorem isospectralReduction_trans {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) {U S : Set ι} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ U)]
    [DecidablePred (· ∈ (Subtype.val ⁻¹' U : Set ↥S))] (hUS : U ⊆ S) :
    ((A.isospectralReduction S).properKernelReduction (Subtype.val ⁻¹' U)).reindex
        (Matrix.nestedSubtypeEquiv hUS) (Matrix.nestedSubtypeEquiv hUS) =
      A.isospectralReduction U := by
  have hWW_S : IsUnit ((RatFunc.X : RatFunc K) • (1 : Matrix ↥Sᶜ ↥Sᶜ (RatFunc K)) -
      (A.map (algebraMap K (RatFunc K))).submatrix Subtype.val Subtype.val) :=
    isUnit_X_smul_one_sub_map (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι))
  have hWW_U : IsUnit ((RatFunc.X : RatFunc K) • (1 : Matrix ↥Uᶜ ↥Uᶜ (RatFunc K)) -
      (A.map (algebraMap K (RatFunc K))).submatrix Subtype.val Subtype.val) :=
    isUnit_X_smul_one_sub_map (A.submatrix (Subtype.val : ↥Uᶜ → ι) (Subtype.val : ↥Uᶜ → ι))
  exact isospectralReductionEval_trans_aux (A.map (algebraMap K (RatFunc K))) hUS RatFunc.X
    hWW_S hWW_U

end Matrix
