module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhou Qiu, E. Alper Yıldırım, "Polyhedral
   Properties of RLT Relaxations of Nonconvex Quadratic Programs and Their Implications on Exact
   Relaxations", arXiv:2303.15073, https://arxiv.org/abs/2303.15073, DOI:
   https://doi.org/10.1007/s10107-024-02070-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15073.PolyhedralDecomp

/-!
# Symmetric Matrix Equations and General Vertex Relations for RLT Relaxations

This module formalizes the solvability and full-row-rank uniqueness of the symmetric matrix
equation $A^\top W A = Z$ (Lemma 3.4), the preservation of vertex absence from $F$ to $\mathcal{F}$
(Lemma 3.3), the correspondence between vertices of $F$ and rank-one lifted vertices $(x, x x^\top)$
of $\mathcal{F}$ (Proposition 3.1), vertex existence equivalence between $F$ and $\mathcal{F}$
(Corollary 3.1), the construction of midpoint cross-product vertices of $\mathcal{F}$ from pairs of
distinct vertices of $F$ (Proposition 3.2), and the two-dimensional unit-square counterexample
showing that additional RLT vertices can exist in general (Example 3.1).

## Main declarations

- `Papers.arxiv_2303_15073.fullRowRank_iff_injective_transpose_mulVecLin`,
  `Papers.arxiv_2303_15073.exists_symmFrobenius_transpose_mul_mul_eq_iff`,
  `Papers.arxiv_2303_15073.symmFrobenius_eq_of_injective_transpose_mulVecLin`,
  `Papers.arxiv_2303_15073.symmFrobenius_eq_of_transpose_mul_mul_eq`,
  `Papers.arxiv_2303_15073.symmFrobenius_eq_zero_of_active_quad_zero`: symmetric matrix equation
  $A^\top W A = Z$ (Lemma 3.4).
- `Papers.arxiv_2303_15073.
    extremePoints_rltFeasible_eq_empty_of_extremePoints_qpFeasible_eq_empty`:
  absence of RLT vertices when $F$ has no vertices (Lemma 3.3).
- `Papers.arxiv_2303_15073.symmOuter_mem_extremePoints_rltFeasible_iff`,
  `Papers.arxiv_2303_15073.nonempty_extremePoints_qpFeasible_iff_rltFeasible`: rank-one lifted
  vertex equivalence (Proposition 3.1) and vertex existence equivalence (Corollary 3.1).
- `Papers.arxiv_2303_15073.symmCross_mem_extremePoints_rltFeasible`: midpoint cross-product
  RLT vertices (Proposition 3.2).
- `Papers.arxiv_2303_15073.unitBoxG`, `Papers.arxiv_2303_15073.unitBoxRhs`,
  `Papers.arxiv_2303_15073.unitBoxH`, `Papers.arxiv_2303_15073.unitBoxEqRhs`,
  `Papers.arxiv_2303_15073.example1Vec`, `Papers.arxiv_2303_15073.example1Mat`,
  `Papers.arxiv_2303_15073.example1_mem_extremePoints_rltFeasible`,
  `Papers.arxiv_2303_15073.example1_not_type1_or_type2`: unit-square extra RLT vertex
  (Example 3.1).

## Source correspondence

Formalizes Section 3.3 (`\label{vertices}`, Lemmas 3.3–3.4, Propositions 3.1–3.2, Corollary 3.1,
and Example 3.1) of `arXiv:2303.15073`:
- `\label{novertex_imp}` (Lemma 3.3):
  `extremePoints_rltFeasible_eq_empty_of_extremePoints_qpFeasible_eq_empty`.
- `\label{matrix-equation}` (Lemma 3.4): `fullRowRank_iff_injective_transpose_mulVecLin`,
  `exists_symmFrobenius_transpose_mul_mul_eq_iff`,
  `symmFrobenius_eq_of_injective_transpose_mulVecLin`,
  `symmFrobenius_eq_of_transpose_mul_mul_eq`, `symmFrobenius_eq_zero_of_active_quad_zero`.
- `\label{vertex1}` (Proposition 3.1): `symmOuter_mem_extremePoints_rltFeasible_iff`.
- `\label{vertex_existence}` (Corollary 3.1): `nonempty_extremePoints_qpFeasible_iff_rltFeasible`.
- `\label{midpoint-vertex}` (Proposition 3.2): `symmCross_mem_extremePoints_rltFeasible`.
- `\label{Example1}`, `\eqref{box_vertices}`, `\eqref{different_vertex}` (Example 3.1):
  `mem_qpFeasible_unitBox_iff`, `mem_extremePoints_qpFeasible_unitBox_iff`,
  `example1_mem_extremePoints_rltFeasible`, `example1_not_type1_or_type2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_15073

open Matrix

/-! ### Symmetric matrix equation $A^\top W A = Z$ (Lemma 3.4) -/

section MatrixEquation

/-- A matrix `A : Matrix n k ℝ` has full row rank `A.rank = Fintype.card n` if and only if the
transposed linear map `Aᵀ.mulVecLin : (n → ℝ) →ₗ[ℝ] (k → ℝ)` is injective. -/
theorem fullRowRank_iff_injective_transpose_mulVecLin {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n k ℝ) :
    A.rank = Fintype.card n ↔ Function.Injective Aᵀ.mulVecLin := by
  have hrn := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have htr : Module.finrank ℝ (LinearMap.range Aᵀ.mulVecLin) = A.rank := A.rank_transpose
  rw [htr] at hrn
  have hker : A.rank = Fintype.card n ↔ Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) = 0 := by
    omega
  rw [hker, Submodule.finrank_eq_zero, LinearMap.ker_eq_bot]

/-- For `A : Matrix n k ℝ` and `Z : Matrix.SymmFrobenius k`, the symmetric matrix equation
`Aᵀ * W.toMatrix * A = Z.toMatrix` admits a solution `W : Matrix.SymmFrobenius n` if and only if
the column space `LinearMap.range Z.toMatrix.mulVecLin` is contained in
`LinearMap.range Aᵀ.mulVecLin` (Lemma 3.4). -/
theorem exists_symmFrobenius_transpose_mul_mul_eq_iff {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n k ℝ) (Z : Matrix.SymmFrobenius k) :
    (∃ W : Matrix.SymmFrobenius n, Aᵀ * W.toMatrix * A = Z.toMatrix) ↔
      LinearMap.range Z.toMatrix.mulVecLin ≤ LinearMap.range Aᵀ.mulVecLin := by
  constructor
  · rintro ⟨W, hW⟩ _ ⟨y, rfl⟩
    refine ⟨(W.toMatrix * A) *ᵥ y, ?_⟩
    simp only [Matrix.mulVecLin_apply, ← hW, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  · intro hrange
    classical
    let R : Submodule ℝ (k → ℝ) := LinearMap.range Aᵀ.mulVecLin
    let B := Module.Basis.ofVectorSpace ℝ R
    let s : R →ₗ[ℝ] (n → ℝ) := B.constr ℝ fun i ↦ (B i).2.choose
    have hs : ∀ v : R, Aᵀ.mulVecLin (s v) = (v : k → ℝ) := by
      have hcomp : Aᵀ.mulVecLin.comp s = R.subtype :=
        B.ext fun i ↦ by
          simp only [LinearMap.comp_apply, Submodule.subtype_apply, s, Module.Basis.constr_basis]
          exact (B i).2.choose_spec
      exact fun v ↦ DFunLike.congr_fun hcomp v
    obtain ⟨C, hC⟩ := R.exists_isCompl
    let L : (k → ℝ) →ₗ[ℝ] (n → ℝ) := s.comp (R.projectionOnto C hC)
    let M : Matrix n k ℝ := LinearMap.toMatrix' L
    have hMZ : Aᵀ * M * Z.toMatrix = Z.toMatrix := by
      refine Matrix.toLin'.injective (LinearMap.ext fun y ↦ ?_)
      have hy : Z.toMatrix.mulVecLin y ∈ R := hrange ⟨y, rfl⟩
      have hproj : R.projectionOnto C hC (Z.toMatrix.mulVecLin y) = ⟨Z.toMatrix.mulVecLin y, hy⟩ :=
        Submodule.projectionOnto_apply_of_mem_left hC hy
      have hLy : Aᵀ.mulVecLin (L (Z.toMatrix.mulVecLin y)) = Z.toMatrix.mulVecLin y := by
        simpa only [L, LinearMap.comp_apply, hproj] using hs ⟨Z.toMatrix.mulVecLin y, hy⟩
      have hML : M *ᵥ (Z.toMatrix *ᵥ y) = L (Z.toMatrix.mulVecLin y) :=
        LinearMap.toMatrix'_mulVec L (Z.toMatrix *ᵥ y)
      simp only [Matrix.toLin'_apply]
      calc (Aᵀ * M * Z.toMatrix) *ᵥ y
        _ = Aᵀ *ᵥ (M *ᵥ (Z.toMatrix *ᵥ y)) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = Z.toMatrix *ᵥ y := by rw [hML]; exact hLy
    have hZM : Z.toMatrix * Mᵀ * A = Z.toMatrix := by
      calc Z.toMatrix * Mᵀ * A
        _ = Z.toMatrixᵀ * (Mᵀ * Aᵀᵀ) := by
            rw [Z.transpose_toMatrix, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = (Aᵀ * M * Z.toMatrix)ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul]
        _ = Z.toMatrix := by rw [hMZ, Z.transpose_toMatrix]
    have hWsymm : (M * Z.toMatrix * Mᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Z.transpose_toMatrix, Matrix.mul_assoc]
    refine ⟨Matrix.SymmFrobenius.ofIsSymm (M * Z.toMatrix * Mᵀ) hWsymm, ?_⟩
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    calc Aᵀ * (M * Z.toMatrix * Mᵀ) * A
      _ = (Aᵀ * M * Z.toMatrix) * Mᵀ * A := by simp only [Matrix.mul_assoc]
      _ = Z.toMatrix * Mᵀ * A := by rw [hMZ]
      _ = Z.toMatrix := hZM

/-- If `Aᵀ.mulVecLin` is injective, then `W ↦ Aᵀ * W.toMatrix * A` is injective on
`Matrix.SymmFrobenius n`. -/
theorem symmFrobenius_eq_of_injective_transpose_mulVecLin {n k : Type*} [Fintype n]
    {A : Matrix n k ℝ} (hinj : Function.Injective Aᵀ.mulVecLin)
    {W₁ W₂ : Matrix.SymmFrobenius n}
    (h : Aᵀ * W₁.toMatrix * A = Aᵀ * W₂.toMatrix * A) : W₁ = W₂ := by
  let Δ : Matrix.SymmFrobenius n := W₁ - W₂
  have hΔ : Aᵀ * (Δ.toMatrix * A) = 0 := by
    rw [← Matrix.mul_assoc]
    simp only [Δ, map_sub, Matrix.mul_sub, Matrix.sub_mul, h, sub_self]
  have hΔA : Δ.toMatrix * A = 0 := by
    ext r j
    have hcol : Aᵀ.mulVecLin (fun i ↦ (Δ.toMatrix * A) i j) = 0 := by
      ext l
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Pi.zero_apply, Matrix.zero_apply] using congrFun (congrFun hΔ l) j
    exact congrFun (hinj (hcol.trans Aᵀ.mulVecLin.map_zero.symm)) r
  have hAtΔ : Aᵀ * Δ.toMatrix = 0 := by
    calc Aᵀ * Δ.toMatrix
      _ = Aᵀ * Δ.toMatrixᵀ := by rw [Δ.transpose_toMatrix]
      _ = (Δ.toMatrix * A)ᵀ := (Matrix.transpose_mul Δ.toMatrix A).symm
      _ = 0 := by rw [hΔA, Matrix.transpose_zero]
  have hΔ0 : Δ = 0 := by
    rw [← Matrix.SymmFrobenius.toMatrix_eq_zero_iff]
    ext r s
    have hcol : Aᵀ.mulVecLin (fun i ↦ Δ.toMatrix i s) = 0 := by
      ext l
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Pi.zero_apply, Matrix.zero_apply] using congrFun (congrFun hAtΔ l) s
    exact congrFun (hinj (hcol.trans Aᵀ.mulVecLin.map_zero.symm)) r
  exact sub_eq_zero.mp hΔ0

/-- If `A : Matrix n k ℝ` has full row rank `A.rank = Fintype.card n`, then any solution `W` in
`Matrix.SymmFrobenius n` to `Aᵀ * W.toMatrix * A = Z` is unique (Lemma 3.4). -/
theorem symmFrobenius_eq_of_transpose_mul_mul_eq {n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix n k ℝ} {W₁ W₂ : Matrix.SymmFrobenius n} (hrank : A.rank = Fintype.card n)
    (h : Aᵀ * W₁.toMatrix * A = Aᵀ * W₂.toMatrix * A) : W₁ = W₂ :=
  symmFrobenius_eq_of_injective_transpose_mulVecLin
    ((fullRowRank_iff_injective_transpose_mulVecLin A).mp hrank) h

/-- Active-constraint symmetric matrix vanishing lemma: if the active columns `{G_i : i ∈ I}` and
equality columns `H` have trivial common left kernel, `Hᵀ * Δ.toMatrix = 0`, and the `I × I`
principal block of `Gᵀ * Δ.toMatrix * G` vanishes, then `Δ = 0`. -/
theorem symmFrobenius_eq_zero_of_active_quad_zero {n m p : Type*} [Fintype n]
    {G : Matrix n m ℝ} {H : Matrix n p ℝ} {I : Set m} {Δ : Matrix.SymmFrobenius n}
    (hker : ∀ d : n → ℝ, (∀ i ∈ I, (Gᵀ *ᵥ d) i = 0) → Hᵀ *ᵥ d = 0 → d = 0)
    (hH : Hᵀ * Δ.toMatrix = 0)
    (hG : ∀ i ∈ I, ∀ j ∈ I, (Gᵀ * Δ.toMatrix * G) i j = 0) : Δ = 0 := by
  let A : Matrix n ({i : m // i ∈ I} ⊕ p) ℝ :=
    Matrix.of fun r col ↦ Sum.elim (fun i : {i : m // i ∈ I} ↦ G r i.1) (fun l : p ↦ H r l) col
  have hinj : Function.Injective Aᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro d hd
    have hd' : Aᵀ *ᵥ d = 0 := LinearMap.mem_ker.mp hd
    refine hker d (fun i hi ↦ ?_) ?_
    · simpa only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Sum.elim_inl, Pi.zero_apply] using congrFun hd' (Sum.inl ⟨i, hi⟩)
    · ext l
      simpa only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Sum.elim_inr, Pi.zero_apply] using congrFun hd' (Sum.inr l)
  have hΔH : Δ.toMatrix * H = 0 := by
    calc Δ.toMatrix * H
      _ = Δ.toMatrixᵀ * Hᵀᵀ := by rw [Δ.transpose_toMatrix, Matrix.transpose_transpose]
      _ = (Hᵀ * Δ.toMatrix)ᵀ := (Matrix.transpose_mul Hᵀ Δ.toMatrix).symm
      _ = 0 := by rw [hH, Matrix.transpose_zero]
  refine symmFrobenius_eq_of_injective_transpose_mulVecLin hinj (W₂ := 0) ?_
  rw [map_zero, Matrix.mul_zero, Matrix.zero_mul]
  ext c₁ c₂
  rw [Matrix.zero_apply]
  rcases c₁ with ⟨i, hi⟩ | l₁ <;> rcases c₂ with ⟨j, hj⟩ | l₂
  · simpa only [A, Matrix.mul_apply, Matrix.of_apply, Sum.elim_inl, Matrix.transpose_apply] using
      hG i hi j hj
  · have hcol : (Gᵀ * (Δ.toMatrix * H)) i l₂ = 0 := by rw [hΔH, Matrix.mul_zero]; rfl
    rw [Matrix.mul_assoc]
    simpa only [A, Matrix.mul_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.transpose_apply] using hcol
  · have hrow : ((Hᵀ * Δ.toMatrix) * G) l₁ j = 0 := by rw [hH, Matrix.zero_mul]; rfl
    simpa only [A, Matrix.mul_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.transpose_apply] using hrow
  · have hrow : ((Hᵀ * Δ.toMatrix) * H) l₁ l₂ = 0 := by rw [hH, Matrix.zero_mul]; rfl
    simpa only [A, Matrix.mul_apply, Matrix.of_apply, Sum.elim_inr, Matrix.transpose_apply] using
      hrow

end MatrixEquation

/-! ### Rank-one, vertex-existence, and midpoint RLT vertices (Lemma 3.3, Props 3.1–3.2, Cor 3.1) -/

section GeneralVertices

/-- `symmCross x y` vanishes if and only if `x = 0` or `y = 0`. -/
@[simp, grind =] theorem symmCross_eq_zero_iff {n : Type*} {x y : n → ℝ} :
    symmCross x y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    · refine Or.inr (funext fun j ↦ ?_)
      have ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
      have hii : (symmCross x y).toMatrix i i = 0 := by rw [h, map_zero]; rfl
      rw [toMatrix_symmCross_apply] at hii
      have hyi : y i = 0 := by
        have hprod : x i * y i = 0 := by linarith
        exact (mul_eq_zero.mp hprod).resolve_left hi
      have hij : (symmCross x y).toMatrix i j = 0 := by rw [h, map_zero]; rfl
      rw [toMatrix_symmCross_apply, hyi, zero_mul, add_zero] at hij
      have hprod : x i * y j = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_left hi
  · rintro (rfl | rfl) <;> simp

/-- If `qpFeasible G g H h` is nonempty and has no extreme points, then `rltFeasible G g H h` has
no extreme points (Lemma 3.3). -/
theorem extremePoints_rltFeasible_eq_empty_of_extremePoints_qpFeasible_eq_empty
    {n m p : Type*} [Fintype n] [Finite m] [Finite p]
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    (hne : (qpFeasible G g H h).Nonempty)
    (hemp : Set.extremePoints ℝ (qpFeasible G g H h) = ∅) :
    Set.extremePoints ℝ (rltFeasible G g H h) = ∅ := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨d, hd0, hd, hnd⟩ :=
    (extremePoints_qpFeasible_eq_empty_iff_exists_line_qpRecession ⟨x, hx⟩).mp hemp
  have hne_rlt : (rltFeasible G g H h).Nonempty :=
    (nonempty_rltFeasible_iff G g H h).mpr ⟨x, hx⟩
  rw [extremePoints_rltFeasible_eq_empty_iff_exists_line_rltRecession hne_rlt]
  refine ⟨(d, (2 : ℝ) • symmCross x d), fun h0 ↦ hd0 (congrArg Prod.fst h0),
    two_smul_symmCross_mem_rltRecession hx hd, ?_⟩
  have hneg : -(d, (2 : ℝ) • symmCross x d) = (-d, (2 : ℝ) • symmCross x (-d)) := by
    ext i j <;> simp [symmCross_neg_right]
  rw [hneg]
  exact two_smul_symmCross_mem_rltRecession hx hnd

private lemma transpose_mul_two_smul_symmCross {n p : Type*} [Fintype n]
    (H : Matrix n p ℝ) (v d : n → ℝ) :
    Hᵀ * ((2 : ℝ) • symmCross v d).toMatrix =
      Matrix.vecMulVec (Hᵀ *ᵥ v) d + Matrix.vecMulVec (Hᵀ *ᵥ d) v := by
  ext k j
  simp only [map_smul, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    toMatrix_symmCross_apply, smul_eq_mul, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma transpose_mul_two_smul_symmCross_mul_apply {n m : Type*} [Fintype n]
    (G : Matrix n m ℝ) (v d : n → ℝ) (i j : m) :
    (Gᵀ * ((2 : ℝ) • symmCross v d).toMatrix * G) i j =
      (Gᵀ *ᵥ v) i * (Gᵀ *ᵥ d) j + (Gᵀ *ᵥ d) i * (Gᵀ *ᵥ v) j := by
  rw [transpose_mul_two_smul_symmCross, Matrix.add_mul]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma rltQuadLin_two_smul_symmCross_apply {n m : Type*} [Fintype n]
    (G : Matrix n m ℝ) (g : m → ℝ) (v d : n → ℝ) (i j : m) :
    rltQuadLin G g d ((2 : ℝ) • symmCross v d) i j =
      ((Gᵀ *ᵥ v) i - g i) * (Gᵀ *ᵥ d) j + (Gᵀ *ᵥ d) i * ((Gᵀ *ᵥ v) j - g j) := by
  rw [rltQuadLin_apply, transpose_mul_two_smul_symmCross_mul_apply]
  ring

/-- For any QP-feasible point `x ∈ qpFeasible G g H h`, its rank-one lift `(x, symmOuter x)` is an
extreme point of `rltFeasible G g H h` if and only if `x` is an extreme point of
`qpFeasible G g H h` (Proposition 3.1). -/
theorem symmOuter_mem_extremePoints_rltFeasible_iff {n m p : Type*} [Fintype n]
    [Finite m] [Finite p] {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x : n → ℝ} (hx : x ∈ qpFeasible G g H h) :
    (x, symmOuter x) ∈ Set.extremePoints ℝ (rltFeasible G g H h) ↔
      x ∈ Set.extremePoints ℝ (qpFeasible G g H h) := by
  rw [mem_extremePoints_rltFeasible_iff, mem_extremePoints_qpFeasible_iff]
  constructor
  · rintro ⟨_, hrlt⟩
    refine ⟨hx, fun d hdG hdH ↦ ?_⟩
    have hxH : Hᵀ *ᵥ x = h := (mem_qpFeasible_iff.mp hx).2
    have hHD : Hᵀ * ((2 : ℝ) • symmCross x d).toMatrix = Matrix.vecMulVec h d := by
      rw [transpose_mul_two_smul_symmCross, hxH, hdH]
      ext k j
      simp [Matrix.vecMulVec_apply]
    have hQ : ∀ i j : m,
        rltQuadMat G g x (symmOuter x) i j = 0 →
          rltQuadLin G g d ((2 : ℝ) • symmCross x d) i j = 0 := by
      intro i j hij
      rw [rltQuadMat_symmOuter, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.sub_apply,
        mul_eq_zero, sub_eq_zero, sub_eq_zero] at hij
      rw [rltQuadLin_two_smul_symmCross_apply]
      rcases hij with hi | hj
      · rw [hi.symm, hdG i hi.symm]; ring
      · rw [hj.symm, hdG j hj.symm]; ring
    exact (hrlt d ((2 : ℝ) • symmCross x d) hdG hdH hHD hQ).1
  · rintro ⟨_, hker⟩
    refine ⟨symmOuter_mem_rltFeasible hx, fun d D hdG hdH hHD hQ ↦ ?_⟩
    have hd0 : d = 0 := hker d hdG hdH
    refine ⟨hd0, ?_⟩
    subst hd0
    have hHD0 : Hᵀ * D.toMatrix = 0 := by
      rw [hHD]; ext k j; simp [Matrix.vecMulVec_apply]
    refine symmFrobenius_eq_zero_of_active_quad_zero (I := {i : m | (Gᵀ *ᵥ x) i = g i})
      hker hHD0 fun i hi j hj ↦ ?_
    have hi' : (Gᵀ *ᵥ x) i = g i := hi
    have hj' : (Gᵀ *ᵥ x) j = g j := hj
    have hQ0 : rltQuadMat G g x (symmOuter x) i j = 0 := by
      rw [rltQuadMat_symmOuter, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.sub_apply, hi', hj',
        sub_self, zero_mul]
    have hlin := hQ i j hQ0
    simpa only [rltQuadLin_apply, Matrix.mulVec_zero, Pi.zero_apply, zero_mul, mul_zero,
      sub_zero] using hlin

/-- For a nonempty `qpFeasible G g H h`, the set of vertices of `qpFeasible G g H h` is nonempty
if and only if the set of vertices of `rltFeasible G g H h` is nonempty (Corollary 3.1). -/
theorem nonempty_extremePoints_qpFeasible_iff_rltFeasible {n m p : Type*}
    [Fintype n] [Finite m] [Finite p]
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    (hne : (qpFeasible G g H h).Nonempty) :
    (Set.extremePoints ℝ (qpFeasible G g H h)).Nonempty ↔
      (Set.extremePoints ℝ (rltFeasible G g H h)).Nonempty := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨(v, symmOuter v), (symmOuter_mem_extremePoints_rltFeasible_iff hv.1).mpr hv⟩
  · intro hne_rlt
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hemp_rlt :=
      extremePoints_rltFeasible_eq_empty_of_extremePoints_qpFeasible_eq_empty hne hemp
    rw [hemp_rlt] at hne_rlt
    exact Set.not_nonempty_empty hne_rlt

private lemma eq_two_smul_symmCross_of_active {n m p : Type*} [Fintype n]
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {v₁ v₂ d : n → ℝ} {D : Matrix.SymmFrobenius n}
    (hv₁H : Hᵀ *ᵥ v₁ = h)
    (hv₁_ker : ∀ u : n → ℝ, (∀ i : m, (Gᵀ *ᵥ v₁) i = g i → (Gᵀ *ᵥ u) i = 0) → Hᵀ *ᵥ u = 0 → u = 0)
    (hdH : Hᵀ *ᵥ d = 0)
    (hHD : Hᵀ * D.toMatrix = Matrix.vecMulVec h d)
    (hQ : ∀ i j : m,
      rltQuadMat G g ((1 / 2 : ℝ) • (v₁ + v₂)) (symmCross v₁ v₂) i j = 0 →
        rltQuadLin G g d D i j = 0) :
    D = (2 : ℝ) • symmCross v₁ d := by
  have hΔ_eq : D - (2 : ℝ) • symmCross v₁ d = 0 := by
    refine symmFrobenius_eq_zero_of_active_quad_zero (I := {i : m | (Gᵀ *ᵥ v₁) i = g i})
      hv₁_ker ?_ fun i hi j hj ↦ ?_
    · rw [map_sub, Matrix.mul_sub, hHD, transpose_mul_two_smul_symmCross, hv₁H, hdH]
      ext k l
      simp [Matrix.vecMulVec_apply]
    · have hi' : (Gᵀ *ᵥ v₁) i = g i := hi
      have hj' : (Gᵀ *ᵥ v₁) j = g j := hj
      have hmat0 : rltQuadMat G g ((1 / 2 : ℝ) • (v₁ + v₂)) (symmCross v₁ v₂) i j = 0 := by
        rw [rltQuadMat_symmCross]
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.sub_apply,
          hi', hj', sub_self, zero_mul, mul_zero, add_zero, smul_zero]
      have hlin := hQ i j hmat0
      rw [rltQuadLin_apply] at hlin
      simp only [map_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply,
        transpose_mul_two_smul_symmCross_mul_apply, hi', hj']
      linarith
  exact sub_eq_zero.mp hΔ_eq

/-- For any two extreme points `v₁` and `v₂` of `qpFeasible G g H h`, the midpoint cross-product
lift `((1 / 2) • (v₁ + v₂), symmCross v₁ v₂)` is an extreme point of `rltFeasible G g H h`
(Proposition 3.2). -/
theorem symmCross_mem_extremePoints_rltFeasible {n m p : Type*} [Fintype n]
    [Finite m] [Finite p] {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {v₁ v₂ : n → ℝ} (hv₁ : v₁ ∈ Set.extremePoints ℝ (qpFeasible G g H h))
    (hv₂ : v₂ ∈ Set.extremePoints ℝ (qpFeasible G g H h)) :
    ((1 / 2 : ℝ) • (v₁ + v₂), symmCross v₁ v₂) ∈ Set.extremePoints ℝ (rltFeasible G g H h) := by
  by_cases hne : v₁ = v₂
  · subst hne
    have hmid : (1 / 2 : ℝ) • (v₁ + v₁) = v₁ := by
      ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [hmid, symmCross_self]
    exact (symmOuter_mem_extremePoints_rltFeasible_iff hv₁.1).mpr hv₁
  · obtain ⟨hv₁_feas, hv₁_ker⟩ := mem_extremePoints_qpFeasible_iff.mp hv₁
    obtain ⟨hv₂_feas, hv₂_ker⟩ := mem_extremePoints_qpFeasible_iff.mp hv₂
    rw [mem_extremePoints_rltFeasible_iff]
    refine ⟨symmCross_mem_rltFeasible hv₁_feas hv₂_feas, fun d D _ hdH hHD hQ ↦ ?_⟩
    have hD₁ : D = (2 : ℝ) • symmCross v₁ d :=
      eq_two_smul_symmCross_of_active (mem_qpFeasible_iff.mp hv₁_feas).2 hv₁_ker hdH hHD hQ
    have hQ' : ∀ i j : m,
        rltQuadMat G g ((1 / 2 : ℝ) • (v₂ + v₁)) (symmCross v₂ v₁) i j = 0 →
          rltQuadLin G g d D i j = 0 := by
      rwa [add_comm v₂ v₁, symmCross_comm v₂ v₁]
    have hD₂ : D = (2 : ℝ) • symmCross v₂ d :=
      eq_two_smul_symmCross_of_active (mem_qpFeasible_iff.mp hv₂_feas).2 hv₂_ker hdH hHD hQ'
    have hdiff : symmCross (v₁ - v₂) d = 0 := by
      have h2 : (2 : ℝ) • symmCross (v₁ - v₂) d = 0 := by
        have hsub : (2 : ℝ) • symmCross v₁ d - (2 : ℝ) • symmCross v₂ d = 0 := by
          rw [← hD₁, ← hD₂, sub_self]
        ext i j
        have hij := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hsub) i) j
        simp only [map_sub, map_smul, map_zero, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.zero_apply, toMatrix_symmCross_apply, Pi.sub_apply, smul_eq_mul] at hij ⊢
        linarith
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hd0 : d = 0 := (symmCross_eq_zero_iff.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
    refine ⟨hd0, ?_⟩
    rw [hD₁, hd0, symmCross_zero_right, smul_zero]

end GeneralVertices

/-! ### Unit-square counterexample to sufficiency of rank-one and midpoint vertices (Example 3.1) -/

section UnitBoxExample

/-- Inequality constraint matrix `[I, -I]` presenting the unit square `[0, 1]^2` as
`unitBoxGᵀ *ᵥ x ≤ unitBoxRhs`. -/
def unitBoxG : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.of fun j col ↦ match col with
    | Sum.inl i => if j = i then 1 else 0
    | Sum.inr i => if j = i then -1 else 0

lemma unitBoxG_def :
    unitBoxG = Matrix.of fun j col ↦ match col with
      | Sum.inl i => if j = i then 1 else 0
      | Sum.inr i => if j = i then -1 else 0 := rfl

@[simp, grind =] lemma unitBoxG_apply_inl (j i : Fin 2) :
    unitBoxG j (Sum.inl i) = if j = i then 1 else 0 := rfl

@[simp, grind =] lemma unitBoxG_apply_inr (j i : Fin 2) :
    unitBoxG j (Sum.inr i) = if j = i then -1 else 0 := rfl

@[simp, grind =] lemma unitBoxG_transpose_mulVec_inl (x : Fin 2 → ℝ) (i : Fin 2) :
    (unitBoxGᵀ *ᵥ x) (Sum.inl i) = x i := by
  simp [Matrix.mulVec, dotProduct]

@[simp, grind =] lemma unitBoxG_transpose_mulVec_inr (x : Fin 2 → ℝ) (i : Fin 2) :
    (unitBoxGᵀ *ᵥ x) (Sum.inr i) = -x i := by
  simp [Matrix.mulVec, dotProduct]

/-- Right-hand side vector `[1, 1, 0, 0]` for the unit square `[0, 1]^2`. -/
def unitBoxRhs : Fin 2 ⊕ Fin 2 → ℝ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)

lemma unitBoxRhs_def : unitBoxRhs = Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) := rfl

@[simp, grind =] lemma unitBoxRhs_inl (i : Fin 2) : unitBoxRhs (Sum.inl i) = 1 := rfl
@[simp, grind =] lemma unitBoxRhs_inr (i : Fin 2) : unitBoxRhs (Sum.inr i) = 0 := rfl

/-- Empty equality constraint matrix for the equality-free unit square `[0, 1]^2`. -/
def unitBoxH : Matrix (Fin 2) Empty ℝ :=
  Matrix.of fun _ ↦ Empty.elim

lemma unitBoxH_def : unitBoxH = Matrix.of fun _ ↦ Empty.elim := rfl

/-- Empty equality right-hand side vector for `[0, 1]^2`. -/
def unitBoxEqRhs : Empty → ℝ :=
  Empty.elim

lemma unitBoxEqRhs_def : unitBoxEqRhs = Empty.elim := rfl

/-- A vector `x : Fin 2 → ℝ` belongs to the unit-box QP feasible set if and only if
`0 ≤ x i ≤ 1` for each coordinate `i`. -/
@[grind =] theorem mem_qpFeasible_unitBox_iff {x : Fin 2 → ℝ} :
    x ∈ qpFeasible unitBoxG unitBoxRhs unitBoxH unitBoxEqRhs ↔
      ∀ i : Fin 2, 0 ≤ x i ∧ x i ≤ 1 := by
  rw [mem_qpFeasible_iff]
  constructor
  · rintro ⟨hG, _⟩ i
    have h₁ := hG (Sum.inl i)
    have h₂ := hG (Sum.inr i)
    simp only [unitBoxG_transpose_mulVec_inl, unitBoxRhs_inl,
      unitBoxG_transpose_mulVec_inr, unitBoxRhs_inr] at h₁ h₂
    exact ⟨by linarith, h₁⟩
  · intro hx
    refine ⟨?_, funext fun k ↦ k.elim⟩
    rintro (i | i)
    · simpa using (hx i).2
    · simpa using (hx i).1

/-- Extreme points of the unit square `[0, 1]^2` are precisely the four binary corner vectors
`{0, 1}^2`. -/
theorem mem_extremePoints_qpFeasible_unitBox_iff {x : Fin 2 → ℝ} :
    x ∈ Set.extremePoints ℝ (qpFeasible unitBoxG unitBoxRhs unitBoxH unitBoxEqRhs) ↔
      ∀ i : Fin 2, x i = 0 ∨ x i = 1 := by
  rw [mem_extremePoints_qpFeasible_iff, mem_qpFeasible_unitBox_iff]
  constructor
  · rintro ⟨_, hker⟩ i
    by_contra! hne
    let e : Fin 2 → ℝ := Pi.single i 1
    have h1 : e = 0 := by
      refine hker e ?_ (funext fun k ↦ k.elim)
      rintro (k | k) hk
      · simp only [unitBoxG_transpose_mulVec_inl, unitBoxRhs_inl] at hk ⊢
        have hki : k ≠ i := fun h ↦ hne.2 (h ▸ hk)
        exact Pi.single_eq_of_ne hki 1
      · simp only [unitBoxG_transpose_mulVec_inr, unitBoxRhs_inr, neg_eq_zero] at hk ⊢
        have hki : k ≠ i := fun h ↦ hne.1 (h ▸ hk)
        exact Pi.single_eq_of_ne hki 1
    have h1i := congrFun h1 i
    simp [e] at h1i
  · intro hx
    refine ⟨fun i ↦ ?_, fun d hdG _ ↦ funext fun i ↦ ?_⟩
    · rcases hx i with hi | hi <;> rw [hi] <;> norm_num
    · rcases hx i with hi | hi
      · have h0 := hdG (Sum.inr i) (by simp [hi])
        simpa using h0
      · have h1 := hdG (Sum.inl i) (by simp [hi])
        simpa using h1

/-- First coordinate `(1/2, 1/2)` of the non-standard RLT extreme point on `[0, 1]^2`. -/
noncomputable def example1Vec : Fin 2 → ℝ := ![1 / 2, 1 / 2]

lemma example1Vec_def : example1Vec = ![1 / 2, 1 / 2] := rfl

@[simp, grind =] lemma example1Vec_apply (i : Fin 2) : example1Vec i = 1 / 2 := by
  fin_cases i <;> rfl

/-- Symmetric matrix coordinate `(1/2) • symmSingle 0 0` of the non-standard RLT extreme point on
`[0, 1]^2`. -/
noncomputable def example1Mat : Matrix.SymmFrobenius (Fin 2) :=
  (1 / 2 : ℝ) • Matrix.SymmFrobenius.symmSingle 0 0

lemma example1Mat_def : example1Mat = (1 / 2 : ℝ) • Matrix.SymmFrobenius.symmSingle 0 0 := rfl

private lemma unitBoxG_quad_apply (X : Matrix.SymmFrobenius (Fin 2)) (c₁ c₂ : Fin 2 ⊕ Fin 2) :
    (unitBoxGᵀ * X.toMatrix * unitBoxG) c₁ c₂ =
      match c₁, c₂ with
      | Sum.inl i, Sum.inl j => X.toMatrix i j
      | Sum.inl i, Sum.inr j => -X.toMatrix i j
      | Sum.inr i, Sum.inl j => -X.toMatrix i j
      | Sum.inr i, Sum.inr j => X.toMatrix i j := by
  have hcol (c : Fin 2 ⊕ Fin 2) (r : Fin 2) :
      (X.toMatrix * unitBoxG) r c =
        match c with
        | Sum.inl j => X.toMatrix r j
        | Sum.inr j => -X.toMatrix r j := by
    cases c with
    | inl j =>
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases j <;> simp [unitBoxG]
    | inr j =>
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases j <;> simp [unitBoxG]
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two, hcol, hcol]
  rcases c₁ with i | i <;> rcases c₂ with j | j <;> fin_cases i <;> simp [unitBoxG]

private lemma toMatrix_example1Mat_apply (i j : Fin 2) :
    example1Mat.toMatrix i j = if i = 0 ∧ j = 0 then 1 / 2 else 0 := by
  rw [example1Mat_def, map_smul, Matrix.smul_apply, Matrix.SymmFrobenius.toMatrix_symmSingle_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;> norm_num

/-- The pair `(example1Vec, example1Mat)` is an extreme point of the RLT feasible polyhedron over
the unit square `[0, 1]^2` (Example 3.1). -/
theorem example1_mem_extremePoints_rltFeasible :
    (example1Vec, example1Mat) ∈
      Set.extremePoints ℝ (rltFeasible unitBoxG unitBoxRhs unitBoxH unitBoxEqRhs) := by
  rw [mem_extremePoints_rltFeasible_iff]
  refine ⟨?_, fun d D _ _ _ hQ ↦ ?_⟩
  · rw [mem_rltFeasible_iff]
    refine ⟨?_, funext fun k ↦ k.elim, Matrix.ext fun k ↦ k.elim, fun c₁ c₂ ↦ ?_⟩
    · rintro (i | i)
      · simp; norm_num
      · simp
    · rw [rltQuadMat_apply, unitBoxG_quad_apply]
      rcases c₁ with i | i <;> rcases c₂ with j | j <;>
        fin_cases i <;> fin_cases j <;>
        simp only [toMatrix_example1Mat_apply, unitBoxG_transpose_mulVec_inl,
          unitBoxG_transpose_mulVec_inr, unitBoxRhs_inl, unitBoxRhs_inr, example1Vec_apply] <;>
        norm_num
  · have hD01 : D.toMatrix 0 1 = 0 := by
      have h0 := hQ (Sum.inr 0) (Sum.inr 1) (by
        rw [rltQuadMat_apply, unitBoxG_quad_apply]
        simp [toMatrix_example1Mat_apply])
      rw [rltQuadLin_apply, unitBoxG_quad_apply] at h0
      simpa using h0
    have hD11 : D.toMatrix 1 1 = 0 := by
      have h0 := hQ (Sum.inr 1) (Sum.inr 1) (by
        rw [rltQuadMat_apply, unitBoxG_quad_apply]
        simp [toMatrix_example1Mat_apply])
      rw [rltQuadLin_apply, unitBoxG_quad_apply] at h0
      simpa using h0
    have hd1 : d 1 = 0 := by
      have h0 := hQ (Sum.inl 1) (Sum.inl 1) (by
        rw [rltQuadMat_apply, unitBoxG_quad_apply]
        simp only [toMatrix_example1Mat_apply, unitBoxG_transpose_mulVec_inl, unitBoxRhs_inl,
          example1Vec_apply]
        norm_num)
      rw [rltQuadLin_apply, unitBoxG_quad_apply] at h0
      simp only [unitBoxG_transpose_mulVec_inl, unitBoxRhs_inl, hD11] at h0
      linarith
    have hd0 : d 0 = 0 := by
      have h0 := hQ (Sum.inl 0) (Sum.inl 1) (by
        rw [rltQuadMat_apply, unitBoxG_quad_apply]
        simp only [toMatrix_example1Mat_apply, unitBoxG_transpose_mulVec_inl, unitBoxRhs_inl,
          example1Vec_apply]
        norm_num)
      rw [rltQuadLin_apply, unitBoxG_quad_apply] at h0
      simp only [unitBoxG_transpose_mulVec_inl, unitBoxRhs_inl, hD01, hd1] at h0
      linarith
    have hD00 : D.toMatrix 0 0 = 0 := by
      have h0 := hQ (Sum.inl 0) (Sum.inr 0) (by
        rw [rltQuadMat_apply, unitBoxG_quad_apply]
        simp only [toMatrix_example1Mat_apply, unitBoxG_transpose_mulVec_inl,
          unitBoxG_transpose_mulVec_inr, unitBoxRhs_inl, unitBoxRhs_inr, example1Vec_apply]
        norm_num)
      rw [rltQuadLin_apply, unitBoxG_quad_apply] at h0
      simp only [unitBoxG_transpose_mulVec_inl, unitBoxG_transpose_mulVec_inr, unitBoxRhs_inl,
        unitBoxRhs_inr, hd0] at h0
      linarith
    have hD10 : D.toMatrix 1 0 = 0 := by
      rw [D.toMatrix_apply_comm 1 0]; exact hD01
    refine ⟨funext fun i ↦ by fin_cases i <;> assumption, ?_⟩
    rw [← Matrix.SymmFrobenius.toMatrix_eq_zero_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simpa using ‹_›

/-- The RLT extreme point `(example1Vec, example1Mat)` is neither of the rank-one form
`(v, symmOuter v)` for a vertex `v` of `[0, 1]^2` nor of the midpoint cross-product form
`((1/2) • (v₁ + v₂), symmCross v₁ v₂)` for vertices `v₁, v₂` of `[0, 1]^2` (Example 3.1). -/
theorem example1_not_type1_or_type2 :
    (¬ ∃ v ∈ Set.extremePoints ℝ (qpFeasible unitBoxG unitBoxRhs unitBoxH unitBoxEqRhs),
        (example1Vec, example1Mat) = (v, symmOuter v)) ∧
      (¬ ∃ v₁ ∈ Set.extremePoints ℝ (qpFeasible unitBoxG unitBoxRhs unitBoxH unitBoxEqRhs),
          ∃ v₂ ∈ Set.extremePoints ℝ (qpFeasible unitBoxG unitBoxRhs unitBoxH unitBoxEqRhs),
            (example1Vec, example1Mat) = ((1 / 2 : ℝ) • (v₁ + v₂), symmCross v₁ v₂)) := by
  constructor
  · rintro ⟨v, hv, heq⟩
    have hv0 : v 0 = 0 ∨ v 0 = 1 := (mem_extremePoints_qpFeasible_unitBox_iff.mp hv) 0
    have hx0 : example1Vec 0 = v 0 := congrFun (congrArg Prod.fst heq) 0
    rw [example1Vec_apply] at hx0
    rcases hv0 with h0 | h1 <;> linarith
  · rintro ⟨v₁, hv₁, v₂, hv₂, heq⟩
    have hv₁0 : v₁ 0 = 0 ∨ v₁ 0 = 1 := (mem_extremePoints_qpFeasible_unitBox_iff.mp hv₁) 0
    have hv₂0 : v₂ 0 = 0 ∨ v₂ 0 = 1 := (mem_extremePoints_qpFeasible_unitBox_iff.mp hv₂) 0
    have hx0 : example1Vec 0 = ((1 / 2 : ℝ) • (v₁ + v₂)) 0 :=
      congrFun (congrArg Prod.fst heq) 0
    have hX00 : example1Mat.toMatrix 0 0 = (symmCross v₁ v₂).toMatrix 0 0 :=
      congrFun (congrFun (congrArg (Matrix.SymmFrobenius.toMatrix ∘ Prod.snd) heq) 0) 0
    simp only [example1Vec_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hx0
    rw [toMatrix_example1Mat_apply, toMatrix_symmCross_apply] at hX00
    simp only [and_self, ↓reduceIte] at hX00
    rcases hv₁0 with h1 | h1 <;> rcases hv₂0 with h2 | h2 <;> rw [h1, h2] at hx0 hX00 <;> linarith

end UnitBoxExample

end Papers.arxiv_2303_15073
