module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krassimira Vlachkova, "Testing tensor
   product B\'{e}zier surfaces for coincidence: A comprehensive solution", arXiv:2310.18337
   (v1), https://arxiv.org/abs/2310.18337. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18337.BilinearAndDegreeNM
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Matrix Rank Reduction, `(e23)`, and Repaired Claim 1 for Bilinear Reparameterization

Formalizes the coefficient matrix `M` (`(m1)`), its rank equality with `[ρ, ρ^{1,0}, ρ^{0,1}]`,
the rank-3 linear independence equivalence, existence of an annihilating linear functional in
rank 2, the coordinate system `(e23)`, and repaired Claim 1 (`(e325)` has at most 4 real
solutions in general and at most 2 in degenerate or `(1, 1)` cases) from Section 2.2 of Krassimira
Vlachkova, *Testing tensor product Bézier surfaces for coincidence: A comprehensive solution*
(`arXiv:2310.18337v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_18337.bilinearMatrixM`,
  `Papers.arxiv_2310_18337.bilinearVecMatrix`,
  `Papers.arxiv_2310_18337.rank_bilinearMatrixM_eq`,
  `Papers.arxiv_2310_18337.rank_bilinearVecMatrix_eq_three_iff`,
  `Papers.arxiv_2310_18337.exists_functional_vanishing_rho_of_rank_two`.
- `Papers.arxiv_2310_18337.BilinearSysE325`,
  `Papers.arxiv_2310_18337.bdryEq_iff_mul_e23`,
  `Papers.arxiv_2310_18337.bdryEq_iff_e23_coords`,
  `Papers.arxiv_2310_18337.bilinearSysE325_of_bdryEq`.
- `Papers.arxiv_2310_18337.bilinearSysE325_ncard_le_two_of_degenerate`,
  `Papers.arxiv_2310_18337.bilinearSysE325_ncard_le_two_of_one_one`,
  `Papers.arxiv_2310_18337.bilinearSysE325_finite`,
  `Papers.arxiv_2310_18337.bilinearSysE325_ncard_le_four`.

## Source correspondence

- Matrix `M` (`(m1)`, lines 527–535) and `rank(ρ, ρ^{1,0}, ρ^{0,1})`: `bilinearMatrixM`,
  `bilinearVecMatrix`, `rank_bilinearMatrixM_eq`, `rank_bilinearVecMatrix_eq_three_iff`.
- Equations `(e22)`–`(e23)` (lines 508–524): `bdryEq_iff_mul_e23`, `bdryEq_iff_e23_coords`,
  `bilinearSysE325_of_bdryEq`.
- Claim 1 (`c1` / `(e325)`, lines 566–576): `BilinearSysE325`, `bilinearSysE325_finite`,
  `bilinearSysE325_ncard_le_four`, `bilinearSysE325_ncard_le_two_of_degenerate`,
  `bilinearSysE325_ncard_le_two_of_one_one`.

## Formalization Notes

- Claim 1 (lines 574–576): the paper claims `(e325)` has at most 2 real solutions, which fails
  already for `n = 1, m = 2` (3 solutions) and `n = 2, m = 2` (4 solutions); see
  `ErrataBilinearProp1.lean`. Here we prove the sharp general upper bound `≤ 4` via Rolle's
  theorem for `1 ≤ n`, `1 ≤ m`, `κ ≠ 0`, `(α, β, C) ≠ (0, 0, 0)`, together with the sharp `≤ 2`
  bounds when `α = 0 ∨ β = 0 ∨ C = 0` or `n = 1 ∧ m = 1`.
-/

public section

namespace Papers.arxiv_2310_18337

section MatrixAndRank

/-- Coefficient matrix `M` (`(m1)`) with columns `[n • ρ10, m • ρ01, n • ρ, m • ρ]`. -/
noncomputable def bilinearMatrixM (n m : ℕ) (ρ ρ10 ρ01 : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match j with
    | 0 => (n : ℝ) * ρ10 i
    | 1 => (m : ℝ) * ρ01 i
    | 2 => (n : ℝ) * ρ i
    | 3 => (m : ℝ) * ρ i

/-- Definitional unfolding of `bilinearMatrixM`. -/
lemma bilinearMatrixM_def (n m : ℕ) (ρ ρ10 ρ01 : EuclideanSpace ℝ (Fin 3)) :
    bilinearMatrixM n m ρ ρ10 ρ01 = Matrix.of fun i j ↦ match j with
      | 0 => (n : ℝ) * ρ10 i
      | 1 => (m : ℝ) * ρ01 i
      | 2 => (n : ℝ) * ρ i
      | 3 => (m : ℝ) * ρ i := by rfl

/-- Entry lookup for `bilinearMatrixM`. -/
@[simp]
lemma bilinearMatrixM_apply (n m : ℕ) (ρ ρ10 ρ01 : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (j : Fin 4) :
    bilinearMatrixM n m ρ ρ10 ρ01 i j = match j with
      | 0 => (n : ℝ) * ρ10 i
      | 1 => (m : ℝ) * ρ01 i
      | 2 => (n : ℝ) * ρ i
      | 3 => (m : ℝ) * ρ i := by rfl

/-- Three-column matrix `[ρ, ρ10, ρ01]` in `ℝ³`. -/
noncomputable def bilinearVecMatrix (ρ ρ10 ρ01 : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match j with
    | 0 => ρ i
    | 1 => ρ10 i
    | 2 => ρ01 i

/-- Definitional unfolding of `bilinearVecMatrix`. -/
lemma bilinearVecMatrix_def (ρ ρ10 ρ01 : EuclideanSpace ℝ (Fin 3)) :
    bilinearVecMatrix ρ ρ10 ρ01 = Matrix.of fun i j ↦ match j with
      | 0 => ρ i
      | 1 => ρ10 i
      | 2 => ρ01 i := by rfl

/-- Entry lookup for `bilinearVecMatrix`. -/
@[simp]
lemma bilinearVecMatrix_apply (ρ ρ10 ρ01 : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    bilinearVecMatrix ρ ρ10 ρ01 i j = match j with
      | 0 => ρ i
      | 1 => ρ10 i
      | 2 => ρ01 i := by rfl

/-- For `1 ≤ n` and `1 ≤ m`, `rank(M) = rank(ρ, ρ10, ρ01)`. -/
theorem rank_bilinearMatrixM_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (ρ ρ10 ρ01 : EuclideanSpace ℝ (Fin 3)) :
    (bilinearMatrixM n m ρ ρ10 ρ01).rank = (bilinearVecMatrix ρ ρ10 ρ01).rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  have hspan : Submodule.span ℝ (Set.range (bilinearMatrixM n m ρ ρ10 ρ01).col) =
      Submodule.span ℝ (Set.range (bilinearVecMatrix ρ ρ10 ρ01).col) := by
    apply le_antisymm <;> refine Submodule.span_le.mpr ?_
    · rintro _ ⟨j, rfl⟩
      fin_cases j <;> dsimp only
      · change (bilinearMatrixM n m ρ ρ10 ρ01).col 0 ∈ _
        rw [show (bilinearMatrixM n m ρ ρ10 ρ01).col 0 =
            (n : ℝ) • (bilinearVecMatrix ρ ρ10 ρ01).col 1 from by ext i; simp [Matrix.col_apply]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      · change (bilinearMatrixM n m ρ ρ10 ρ01).col 1 ∈ _
        rw [show (bilinearMatrixM n m ρ ρ10 ρ01).col 1 =
            (m : ℝ) • (bilinearVecMatrix ρ ρ10 ρ01).col 2 from by ext i; simp [Matrix.col_apply]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
      · change (bilinearMatrixM n m ρ ρ10 ρ01).col 2 ∈ _
        rw [show (bilinearMatrixM n m ρ ρ10 ρ01).col 2 =
            (n : ℝ) • (bilinearVecMatrix ρ ρ10 ρ01).col 0 from by ext i; simp [Matrix.col_apply]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · change (bilinearMatrixM n m ρ ρ10 ρ01).col 3 ∈ _
        rw [show (bilinearMatrixM n m ρ ρ10 ρ01).col 3 =
            (m : ℝ) • (bilinearVecMatrix ρ ρ10 ρ01).col 0 from by ext i; simp [Matrix.col_apply]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rintro _ ⟨j, rfl⟩
      fin_cases j <;> dsimp only
      · change (bilinearVecMatrix ρ ρ10 ρ01).col 0 ∈ _
        rw [show (bilinearVecMatrix ρ ρ10 ρ01).col 0 =
            (1 / (n : ℝ)) • (bilinearMatrixM n m ρ ρ10 ρ01).col 2 from by
          ext i; simp [Matrix.col_apply, hn0]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
      · change (bilinearVecMatrix ρ ρ10 ρ01).col 1 ∈ _
        rw [show (bilinearVecMatrix ρ ρ10 ρ01).col 1 =
            (1 / (n : ℝ)) • (bilinearMatrixM n m ρ ρ10 ρ01).col 0 from by
          ext i; simp [Matrix.col_apply, hn0]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · change (bilinearVecMatrix ρ ρ10 ρ01).col 2 ∈ _
        rw [show (bilinearVecMatrix ρ ρ10 ρ01).col 2 =
            (1 / (m : ℝ)) • (bilinearMatrixM n m ρ ρ10 ρ01).col 1 from by
          ext i; simp [Matrix.col_apply, hm0]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  rw [hspan]

private lemma linearIndependent_bilinearVecMatrix_cols_iff
    (ρ ρ10 ρ01 : EuclideanSpace ℝ (Fin 3)) :
    LinearIndependent ℝ (bilinearVecMatrix ρ ρ10 ρ01).col ↔
      LinearIndependent ℝ ![ρ, ρ10, ρ01] := by
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  have hsum : ∀ c : Fin 3 → ℝ,
      (∑ j : Fin 3, c j • (bilinearVecMatrix ρ ρ10 ρ01).col j = 0) ↔
        (∑ j : Fin 3, c j • ![ρ, ρ10, ρ01] j = 0) := by
    intro c
    constructor <;> intro h <;> ext i
    · have hi := congrFun h i
      simpa [Fin.sum_univ_three, Matrix.col_apply] using hi
    · have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) h
      simpa [Fin.sum_univ_three, Matrix.col_apply] using hi
  exact ⟨fun h c hc ↦ h c ((hsum c).mpr hc), fun h c hc ↦ h c ((hsum c).mp hc)⟩

/-- `rank(ρ, ρ10, ρ01) = 3` if and only if `{ρ, ρ10, ρ01}` is linearly independent in `ℝ³`. -/
theorem rank_bilinearVecMatrix_eq_three_iff (ρ ρ10 ρ01 : EuclideanSpace ℝ (Fin 3)) :
    (bilinearVecMatrix ρ ρ10 ρ01).rank = 3 ↔ LinearIndependent ℝ ![ρ, ρ10, ρ01] := by
  rw [Matrix.rank_eq_finrank_span_cols, ← linearIndependent_bilinearVecMatrix_cols_iff]
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  exact eq_comm

/-- When `rank(ρ, ρ10, ρ01) = 2` and `ρ ≠ 0`, there is a linear functional vanishing on `ρ`
that does not vanish on both `ρ10` and `ρ01`. -/
theorem exists_functional_vanishing_rho_of_rank_two {ρ ρ10 ρ01 : EuclideanSpace ℝ (Fin 3)}
    (hrank : (bilinearVecMatrix ρ ρ10 ρ01).rank = 2) (hρ : ρ ≠ 0) :
    ∃ f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ, f ρ = 0 ∧ (f ρ10 ≠ 0 ∨ f ρ01 ≠ 0) := by
  have hnot : ¬ (ρ10 ∈ Submodule.span ℝ ({ρ} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ρ01 ∈ Submodule.span ℝ ({ρ} : Set (EuclideanSpace ℝ (Fin 3)))) := by
    rintro ⟨h10, h01⟩
    rw [Submodule.mem_span_singleton] at h10 h01
    rcases h10 with ⟨c₁, hc₁⟩; rcases h01 with ⟨c₂, hc₂⟩
    have hle : Submodule.span ℝ (Set.range (bilinearVecMatrix ρ ρ10 ρ01).col) ≤
        Submodule.span ℝ ({(bilinearVecMatrix ρ ρ10 ρ01).col 0} : Set (Fin 3 → ℝ)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      fin_cases j <;> dsimp only
      · exact Submodule.subset_span rfl
      · change (bilinearVecMatrix ρ ρ10 ρ01).col 1 ∈ _
        rw [show (bilinearVecMatrix ρ ρ10 ρ01).col 1 =
            c₁ • (bilinearVecMatrix ρ ρ10 ρ01).col 0 from by
          ext i; simp [Matrix.col_apply, ← hc₁]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · change (bilinearVecMatrix ρ ρ10 ρ01).col 2 ∈ _
        rw [show (bilinearVecMatrix ρ ρ10 ρ01).col 2 =
            c₂ • (bilinearVecMatrix ρ ρ10 ρ01).col 0 from by
          ext i; simp [Matrix.col_apply, ← hc₂]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hfin := (Submodule.finrank_mono hle).trans (finrank_span_le_card _)
    rw [Matrix.rank_eq_finrank_span_cols] at hrank
    have hcard : ({(bilinearVecMatrix ρ ρ10 ρ01).col 0} : Set (Fin 3 → ℝ)).toFinset.card ≤ 1 := by
      simp
    omega
  have hpick : ∃ v : EuclideanSpace ℝ (Fin 3),
      (v = ρ10 ∨ v = ρ01) ∧ v ∉ Submodule.span ℝ ({ρ} : Set (EuclideanSpace ℝ (Fin 3))) := by
    by_cases h10 : ρ10 ∈ Submodule.span ℝ ({ρ} : Set (EuclideanSpace ℝ (Fin 3)))
    · exact ⟨ρ01, Or.inr rfl, fun h01 ↦ hnot ⟨h10, h01⟩⟩
    · exact ⟨ρ10, Or.inl rfl, h10⟩
  rcases hpick with ⟨v, hv_or, hv_not⟩
  let u : EuclideanSpace ℝ (Fin 3) := v - (inner ℝ ρ v / inner ℝ ρ ρ) • ρ
  have hu0 : u ≠ 0 := by
    intro hu
    apply hv_not
    rw [Submodule.mem_span_singleton]
    refine ⟨inner ℝ ρ v / inner ℝ ρ ρ, ?_⟩
    exact (sub_eq_zero.mp hu).symm
  have hρρ : inner ℝ ρ ρ ≠ 0 := inner_self_ne_zero.mpr hρ
  have huρ : inner ℝ u ρ = 0 := by
    dsimp only [u]
    rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_comm v ρ, div_mul_cancel₀ _ hρρ, sub_self]
  have huv : inner ℝ u v ≠ 0 := by
    have heq : inner ℝ u v = inner ℝ u u := by
      calc inner ℝ u v = inner ℝ u v - (inner ℝ ρ v / inner ℝ ρ ρ) * inner ℝ u ρ := by
            rw [huρ, mul_zero, sub_zero]
        _ = inner ℝ u u := by
            dsimp only [u]; rw [inner_sub_right, inner_smul_right]
    rw [heq]
    exact inner_self_ne_zero.mpr hu0
  let f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ inner ℝ u w
      map_add' := fun x y ↦ inner_add_right u x y
      map_smul' := fun r x ↦ by simp [inner_smul_right] }
  refine ⟨f, huρ, ?_⟩
  rcases hv_or with rfl | rfl
  · exact Or.inl huv
  · exact Or.inr huv

end MatrixAndRank

section SystemE325Reduction

/-- Scalar system `(e325)`: `x ^ n * y ^ m = κ` and `α * x + β * y = C * x * y`. -/
def BilinearSysE325 (n m : ℕ) (κ α β C x y : ℝ) : Prop :=
  x ^ n * y ^ m = κ ∧ α * x + β * y = C * x * y

/-- Characterization of `BilinearSysE325`. -/
@[simp]
lemma bilinearSysE325_iff (n m : ℕ) (κ α β C x y : ℝ) :
    BilinearSysE325 n m κ α β C x y ↔ x ^ n * y ^ m = κ ∧ α * x + β * y = C * x * y := by rfl

/-- Vector equivalence between `(e22)` and `(e23)` when `κ = x ^ n * y ^ m ≠ 0`. -/
theorem bdryEq_iff_mul_e23 {E : Type*} [AddCommGroup E] [Module ℝ E] {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {κ x y u₀ v₀ : ℝ} (hκ_eq : κ = x ^ n * y ^ m) (hκ : κ ≠ 0)
    (ρ ρ10 ρ01 δ₁ : E) :
    (x ^ (n - 1) * y ^ (m - 1)) •
        ((n : ℝ) • (y • ρ10) + (m : ℝ) • (x • ρ01) +
          ((n : ℝ) * u₀ * y + (m : ℝ) * v₀ * x) • ρ) = δ₁ ↔
      κ • ((n : ℝ) • (y • ρ10) + (m : ℝ) • (x • ρ01) +
          ((n : ℝ) * u₀ * y + (m : ℝ) * v₀ * x) • ρ) = (x * y) • δ₁ := by
  have hx0 : x ≠ 0 := by
    intro hx; apply hκ; rw [hκ_eq, hx, zero_pow (by omega), zero_mul]
  have hy0 : y ≠ 0 := by
    intro hy; apply hκ; rw [hκ_eq, hy, zero_pow (by omega), mul_zero]
  have hxy0 : x * y ≠ 0 := mul_ne_zero hx0 hy0
  have hmul : (x * y) * (x ^ (n - 1) * y ^ (m - 1)) = κ := by
    have hx : x ^ n = x * x ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    have hy : y ^ m = y * y ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
    rw [hκ_eq, hx, hy]; ring
  constructor <;> intro h
  · have h' := congrArg ((x * y) • ·) h
    rwa [smul_smul, hmul] at h'
  · calc (x ^ (n - 1) * y ^ (m - 1)) • ((n : ℝ) • (y • ρ10) + (m : ℝ) • (x • ρ01) +
          ((n : ℝ) * u₀ * y + (m : ℝ) * v₀ * x) • ρ)
        = ((x * y)⁻¹ * κ) • ((n : ℝ) • (y • ρ10) + (m : ℝ) • (x • ρ01) +
          ((n : ℝ) * u₀ * y + (m : ℝ) * v₀ * x) • ρ) := by
          rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hxy0, one_mul]
      _ = (x * y)⁻¹ • (κ • ((n : ℝ) • (y • ρ10) + (m : ℝ) • (x • ρ01) +
          ((n : ℝ) * u₀ * y + (m : ℝ) * v₀ * x) • ρ)) := (smul_smul _ _ _).symm
      _ = (x * y)⁻¹ • ((x * y) • δ₁) := by rw [h]
      _ = δ₁ := by rw [smul_smul, inv_mul_cancel₀ hxy0, one_smul]

/-- Coordinatewise equivalence between `(e22)` and system `(e23)` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem bdryEq_iff_e23_coords {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {κ x y u₀ v₀ : ℝ}
    (hκ_eq : κ = x ^ n * y ^ m) (hκ : κ ≠ 0) (ρ ρ10 ρ01 δ₁ : EuclideanSpace ℝ (Fin 3)) :
    (x ^ (n - 1) * y ^ (m - 1)) •
        ((n : ℝ) • (y • ρ10) + (m : ℝ) • (x • ρ01) +
          ((n : ℝ) * u₀ * y + (m : ℝ) * v₀ * x) • ρ) = δ₁ ↔
      ∀ i : Fin 3,
        κ * ((n : ℝ) * ρ10 i * y + (m : ℝ) * ρ01 i * x +
          (n : ℝ) * ρ i * u₀ * y + (m : ℝ) * ρ i * v₀ * x) = δ₁ i * x * y := by
  rw [bdryEq_iff_mul_e23 hn hm hκ_eq hκ]
  constructor
  · intro h i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) h
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hi
    linarith
  · intro h
    ext i
    have hi := h i
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    linarith

/-- Applying any linear functional `f` vanishing on `ρ` to `(e22)` produces a solution to
`BilinearSysE325`. -/
theorem bilinearSysE325_of_bdryEq {E : Type*} [AddCommGroup E] [Module ℝ E] {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {κ x y u₀ v₀ : ℝ} {ρ ρ10 ρ01 δ₁ : E}
    (hκ : κ = x ^ n * y ^ m)
    (heq : (x ^ (n - 1) * y ^ (m - 1)) •
      ((n : ℝ) • (y • ρ10) + (m : ℝ) • (x • ρ01) +
        ((n : ℝ) * u₀ * y + (m : ℝ) * v₀ * x) • ρ) = δ₁)
    (f : E →ₗ[ℝ] ℝ) (hfρ : f ρ = 0) :
    BilinearSysE325 n m κ (κ * (m : ℝ) * f ρ01) (κ * (n : ℝ) * f ρ10) (f δ₁) x y := by
  refine ⟨hκ.symm, ?_⟩
  have hf := congrArg f heq
  simp only [map_smul, map_add, hfρ, mul_zero, add_zero, smul_eq_mul] at hf
  have hxy : (x * y) * (x ^ (n - 1) * y ^ (m - 1)) = κ := by
    have hx : x ^ n = x * x ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    have hy : y ^ m = y * y ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
    rw [hκ, hx, hy]; ring
  calc (κ * (m : ℝ) * f ρ01) * x + (κ * (n : ℝ) * f ρ10) * y
      = κ * ((n : ℝ) * (y * f ρ10) + (m : ℝ) * (x * f ρ01)) := by ring
    _ = (x * y) * (x ^ (n - 1) * y ^ (m - 1) *
          ((n : ℝ) * (y * f ρ10) + (m : ℝ) * (x * f ρ01))) := by rw [← hxy]; ring
    _ = (x * y) * f δ₁ := by rw [hf]
    _ = f δ₁ * x * y := by ring

end SystemE325Reduction

section RepairedClaim1

private lemma pow_eq_const_finite_and_ncard_le_two (k : ℕ) (hk : 1 ≤ k) (r : ℝ) :
    ({ x : ℝ | x ^ k = r } : Set ℝ).Finite ∧ ({ x : ℝ | x ^ k = r } : Set ℝ).ncard ≤ 2 := by
  by_cases hne : ({ x : ℝ | x ^ k = r } : Set ℝ).Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    have hsub : { x : ℝ | x ^ k = r } ⊆ ({x₀, -x₀} : Set ℝ) := by
      intro x hx
      have habs : |x| ^ k = |x₀| ^ k := by
        rw [← abs_pow, ← abs_pow, hx, hx₀]
      have hxeq : |x| = |x₀| :=
        (pow_left_inj₀ (abs_nonneg x) (abs_nonneg x₀) (by omega)).mp habs
      rcases abs_eq_abs.mp hxeq with rfl | rfl <;> simp
    have hfin2 : ({x₀, -x₀} : Set ℝ).Finite := (Set.finite_singleton _).insert _
    refine ⟨hfin2.subset hsub, (Set.ncard_le_ncard hsub hfin2).trans ?_⟩
    exact (Set.ncard_insert_le x₀ {-x₀}).trans (by simp)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact ⟨Set.finite_empty, by simp⟩

/-- Degenerate cases of `(e325)` (`α = 0 ∨ β = 0 ∨ C = 0`) have at most 2 real solutions. -/
theorem bilinearSysE325_ncard_le_two_of_degenerate {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {κ α β C : ℝ} (hκ : κ ≠ 0) (hne : α ≠ 0 ∨ β ≠ 0 ∨ C ≠ 0) (hdeg : α = 0 ∨ β = 0 ∨ C = 0) :
    { p : ℝ × ℝ | BilinearSysE325 n m κ α β C p.1 p.2 }.Finite ∧
      { p : ℝ × ℝ | BilinearSysE325 n m κ α β C p.1 p.2 }.ncard ≤ 2 := by
  let S : Set (ℝ × ℝ) := { p | BilinearSysE325 n m κ α β C p.1 p.2 }
  have hxy0 : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0 := fun p hp ↦ by
    have hpow := hp.1
    refine ⟨fun hx ↦ hκ ?_, fun hy ↦ hκ ?_⟩
    · rw [← hpow, hx, zero_pow (by omega), zero_mul]
    · rw [← hpow, hy, zero_pow (by omega), mul_zero]
  rcases hdeg with rfl | rfl | rfl
  · by_cases hC0 : C = 0
    · subst hC0
      have hβ0 : β ≠ 0 := by rcases hne with h | h | h <;> simp_all
      have hemp : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
        have hlin := hp.2
        simp only [zero_mul, zero_add] at hlin
        exact (hxy0 p hp).2 ((mul_eq_zero.mp hlin).resolve_left hβ0)
      change S.Finite ∧ S.ncard ≤ 2
      rw [hemp]
      exact ⟨Set.finite_empty, by simp⟩
    · have hsub : S ⊆ (fun y ↦ (β / C, y)) '' { y : ℝ | y ^ m = κ / (β / C) ^ n } := by
        rintro ⟨x, y⟩ hp
        have hy0 := (hxy0 (x, y) hp).2
        have hlin := hp.2
        have hx : x = β / C := by
          have hmul : (β - C * x) * y = 0 := by linarith
          have hsub0 : β - C * x = 0 := (mul_eq_zero.mp hmul).resolve_right hy0
          exact eq_div_of_mul_eq hC0 (by linarith)
        refine ⟨y, ?_, Prod.ext hx.symm rfl⟩
        have hx0 : x ≠ 0 := (hxy0 (x, y) hp).1
        rw [← hx]
        exact eq_div_of_mul_eq (pow_ne_zero n hx0) (by rw [mul_comm, hp.1])
      obtain ⟨hfinY, hcardY⟩ := pow_eq_const_finite_and_ncard_le_two m hm (κ / (β / C) ^ n)
      refine ⟨(hfinY.image _).subset hsub, ?_⟩
      exact (Set.ncard_le_ncard hsub (hfinY.image _)).trans
        ((Set.ncard_image_le hfinY).trans hcardY)
  · by_cases hC0 : C = 0
    · subst hC0
      have hα0 : α ≠ 0 := by rcases hne with h | h | h <;> simp_all
      have hemp : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
        have hlin := hp.2
        simp only [zero_mul, add_zero] at hlin
        exact (hxy0 p hp).1 ((mul_eq_zero.mp hlin).resolve_left hα0)
      change S.Finite ∧ S.ncard ≤ 2
      rw [hemp]
      exact ⟨Set.finite_empty, by simp⟩
    · have hsub : S ⊆ (fun x ↦ (x, α / C)) '' { x : ℝ | x ^ n = κ / (α / C) ^ m } := by
        rintro ⟨x, y⟩ hp
        have hx0 := (hxy0 (x, y) hp).1
        have hlin := hp.2
        have hy : y = α / C := by
          have hmul : (α - C * y) * x = 0 := by linarith
          have hsub0 : α - C * y = 0 := (mul_eq_zero.mp hmul).resolve_right hx0
          exact eq_div_of_mul_eq hC0 (by linarith)
        refine ⟨x, ?_, Prod.ext rfl hy.symm⟩
        have hy0 : y ≠ 0 := (hxy0 (x, y) hp).2
        rw [← hy]
        exact eq_div_of_mul_eq (pow_ne_zero m hy0) hp.1
      obtain ⟨hfinX, hcardX⟩ := pow_eq_const_finite_and_ncard_le_two n hn (κ / (α / C) ^ m)
      refine ⟨(hfinX.image _).subset hsub, ?_⟩
      exact (Set.ncard_le_ncard hsub (hfinX.image _)).trans
        ((Set.ncard_image_le hfinX).trans hcardX)
  · by_cases hβ0 : β = 0
    · subst hβ0
      have hα0 : α ≠ 0 := by rcases hne with h | h | h <;> simp_all
      have hemp : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
        have hlin := hp.2
        simp only [zero_mul, add_zero] at hlin
        exact (hxy0 p hp).1 ((mul_eq_zero.mp hlin).resolve_left hα0)
      change S.Finite ∧ S.ncard ≤ 2
      rw [hemp]
      exact ⟨Set.finite_empty, by simp⟩
    · have hsub : S ⊆ (fun x ↦ (x, (-α / β) * x)) ''
          { x : ℝ | x ^ (n + m) = κ / (-α / β) ^ m } := by
        rintro ⟨x, y⟩ hp
        have hlin := hp.2
        simp only [zero_mul] at hlin
        have hy : y = (-α / β) * x := by
          have : β * y = -α * x := by linarith
          calc y = (-α * x) / β := eq_div_of_mul_eq hβ0 (by linarith)
            _ = (-α / β) * x := by ring
        refine ⟨x, ?_, Prod.ext rfl hy.symm⟩
        have hα0 : α ≠ 0 := by
          intro h0; apply (hxy0 (x, y) hp).2; rw [hy, h0]; ring
        have hr0 : (-α / β) ^ m ≠ 0 := pow_ne_zero m (div_ne_zero (neg_ne_zero.mpr hα0) hβ0)
        refine eq_div_of_mul_eq hr0 ?_
        calc x ^ (n + m) * (-α / β) ^ m = x ^ n * (x ^ m * (-α / β) ^ m) := by
              rw [pow_add]; ring
          _ = x ^ n * ((-α / β) * x) ^ m := by rw [← mul_pow, mul_comm x]
          _ = x ^ n * y ^ m := by rw [hy]
          _ = κ := hp.1
      obtain ⟨hfinX, hcardX⟩ :=
        pow_eq_const_finite_and_ncard_le_two (n + m) (by omega) (κ / (-α / β) ^ m)
      refine ⟨(hfinX.image _).subset hsub, ?_⟩
      exact (Set.ncard_le_ncard hsub (hfinX.image _)).trans
        ((Set.ncard_image_le hfinX).trans hcardX)

/-- Sharp `≤ 2` bound for `(e325)` when `n = 1` and `m = 1`. -/
theorem bilinearSysE325_ncard_le_two_of_one_one {κ α β C : ℝ} (hκ : κ ≠ 0)
    (hne : α ≠ 0 ∨ β ≠ 0 ∨ C ≠ 0) :
    { p : ℝ × ℝ | BilinearSysE325 1 1 κ α β C p.1 p.2 }.Finite ∧
      { p : ℝ × ℝ | BilinearSysE325 1 1 κ α β C p.1 p.2 }.ncard ≤ 2 := by
  by_cases hdeg : α = 0 ∨ β = 0 ∨ C = 0
  · exact bilinearSysE325_ncard_le_two_of_degenerate le_rfl le_rfl hκ hne hdeg
  push Not at hdeg
  rcases hdeg with ⟨hα0, _, _⟩
  let S : Set (ℝ × ℝ) := { p | BilinearSysE325 1 1 κ α β C p.1 p.2 }
  let D : ℝ := (C * κ / (2 * α)) ^ 2 - β * κ / α
  let X : Set ℝ := { t : ℝ | t ^ 2 = D }
  have hsub : S ⊆ (fun t ↦ (t + C * κ / (2 * α), κ / (t + C * κ / (2 * α)))) '' X := by
    rintro ⟨x, y⟩ ⟨hpow, hlin⟩
    simp only [pow_one] at hpow
    have hx0 : x ≠ 0 := fun hx ↦ hκ (by rw [← hpow, hx, zero_mul])
    have hy : y = κ / x := eq_div_of_mul_eq hx0 (by linarith)
    have hquad : α * x ^ 2 - C * κ * x + β * κ = 0 := by
      have hm := congrArg (· * x) hlin
      calc α * x ^ 2 - C * κ * x + β * κ = (α * x + β * y) * x - C * (x * y) * x := by
            rw [← hpow]; ring
        _ = (C * x * y) * x - C * (x * y) * x := by rw [hm]
        _ = 0 := by ring
    refine ⟨x - C * κ / (2 * α), ?_, Prod.ext (by ring) (by dsimp only; rw [sub_add_cancel, hy])⟩
    dsimp only [X]
    have hsq : α * ((x - C * κ / (2 * α)) ^ 2 - D) = α * x ^ 2 - C * κ * x + β * κ := by
      dsimp only [D]; field_simp; ring
    have hzero : (x - C * κ / (2 * α)) ^ 2 - D = 0 :=
      (mul_eq_zero.mp (hsq.trans hquad)).resolve_left hα0
    exact sub_eq_zero.mp hzero
  obtain ⟨hfinX, hcardX⟩ := pow_eq_const_finite_and_ncard_le_two 2 (by decide) D
  refine ⟨(hfinX.image _).subset hsub, ?_⟩
  exact (Set.ncard_le_ncard hsub (hfinX.image _)).trans
    ((Set.ncard_image_le hfinX).trans hcardX)

private lemma e325_rat_hasDerivAt {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {β C x : ℝ}
    (hx : C * x - β ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t ^ (n + m) / (C * t - β) ^ m)
      (x ^ (n + m - 1) * (C * x - β) ^ (m - 1) *
        ((n : ℝ) * C * x - ((n : ℝ) + m) * β) / ((C * x - β) ^ m) ^ 2) x := by
  have hu : HasDerivAt (fun t : ℝ ↦ t ^ (n + m)) (((n + m : ℕ) : ℝ) * x ^ (n + m - 1) * 1) x :=
    (hasDerivAt_id x).pow (n + m)
  have hv0 : HasDerivAt (fun t : ℝ ↦ C * t - β) (C * 1 - 0) x :=
    ((hasDerivAt_id x).const_mul C).sub (hasDerivAt_const x β)
  have hv : HasDerivAt (fun t : ℝ ↦ (C * t - β) ^ m)
      ((m : ℝ) * (C * x - β) ^ (m - 1) * (C * 1 - 0)) x :=
    hv0.pow m
  have hdiv := hu.div hv (pow_ne_zero m hx)
  convert hdiv using 1
  have hpow_m : (C * x - β) ^ m = (C * x - β) * (C * x - β) ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  have hpow_nm : x ^ (n + m) = x * x ^ (n + m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n + m)]
  simp only [mul_one, sub_zero, Nat.cast_add]
  rw [hpow_m, hpow_nm]
  ring

private lemma e325_rat_continuousOn {n m : ℕ} {β C : ℝ} {s : Set ℝ}
    (hs : ∀ t ∈ s, C * t - β ≠ 0) :
    ContinuousOn (fun t : ℝ ↦ t ^ (n + m) / (C * t - β) ^ m) s := by
  refine ContinuousOn.div (continuous_pow (n + m)).continuousOn ?_
    (fun t ht ↦ pow_ne_zero m (hs t ht))
  exact (((continuous_const.mul continuous_id).sub continuous_const).pow m).continuousOn

private lemma card_le_one_of_rolle_no_zero {f f' : ℝ → ℝ} {A : Set ℝ} {val : ℝ}
    (hf : ∀ x ∈ A, f x = val)
    (hI : ∀ a b, a ∈ A → b ∈ A → a < b →
      ContinuousOn f (Set.Icc a b) ∧
      (∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t) ∧
      ∀ t ∈ Set.Ioo a b, f' t ≠ 0) :
    A.Finite ∧ A.ncard ≤ 1 := by
  have hsub : A.Subsingleton := by
    intro a ha b hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · rcases hI a b ha hb hab with ⟨hc, hd, hnz⟩
      rcases exists_hasDerivAt_eq_zero hab hc ((hf a ha).trans (hf b hb).symm) hd with
        ⟨c, hcI, hfc⟩
      exact hnz c hcI hfc
    · rcases hI b a hb ha hba with ⟨hc, hd, hnz⟩
      rcases exists_hasDerivAt_eq_zero hba hc ((hf b hb).trans (hf a ha).symm) hd with
        ⟨c, hcI, hfc⟩
      exact hnz c hcI hfc
  by_cases hA : A.Nonempty
  · rcases hA with ⟨x, hx⟩
    have heq : A = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦ hsub hy hx⟩
    rw [heq]
    exact ⟨Set.finite_singleton x, by simp⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hA
    rw [hA]
    exact ⟨Set.finite_empty, by simp⟩

private lemma card_le_two_of_no_three_chain {A : Set ℝ}
    (hno : ∀ x₁ x₂ x₃ : ℝ, x₁ ∈ A → x₂ ∈ A → x₃ ∈ A → x₁ < x₂ → x₂ < x₃ → False) :
    A.Finite ∧ A.ncard ≤ 2 := by
  by_cases hpair : ∃ x₁ ∈ A, ∃ x₂ ∈ A, x₁ < x₂
  · rcases hpair with ⟨x₁, hx₁, x₂, hx₂, h12⟩
    have hsub : A ⊆ ({x₁, x₂} : Set ℝ) := by
      intro y hy
      rcases lt_trichotomy y x₁ with hy1 | rfl | h1y
      · exact False.elim (hno y x₁ x₂ hy hx₁ hx₂ hy1 h12)
      · simp
      · rcases lt_trichotomy y x₂ with hy2 | rfl | h2y
        · exact False.elim (hno x₁ y x₂ hx₁ hy hx₂ h1y hy2)
        · simp
        · exact False.elim (hno x₁ x₂ y hx₁ hx₂ hy h12 h2y)
    have hfin2 : ({x₁, x₂} : Set ℝ).Finite := (Set.finite_singleton _).insert _
    exact ⟨hfin2.subset hsub, (Set.ncard_le_ncard hsub hfin2).trans
      ((Set.ncard_insert_le x₁ {x₂}).trans (by simp))⟩
  · have hsub : A.Subsingleton := by
      intro a ha b hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hab | hba
      · exact hpair ⟨a, ha, b, hb, hab⟩
      · exact hpair ⟨b, hb, a, ha, hba⟩
    by_cases hA : A.Nonempty
    · rcases hA with ⟨x, hx⟩
      have heq : A = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦ hsub hy hx⟩
      rw [heq]
      exact ⟨Set.finite_singleton x, by simp⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hA
      rw [hA]
      exact ⟨Set.finite_empty, by simp⟩

private lemma card_le_two_of_rolle_unique_zero {f f' : ℝ → ℝ} {A : Set ℝ} {val xStar : ℝ}
    (hf : ∀ x ∈ A, f x = val)
    (hI : ∀ a b, a ∈ A → b ∈ A → a < b →
      ContinuousOn f (Set.Icc a b) ∧
      (∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t) ∧
      ∀ t ∈ Set.Ioo a b, f' t = 0 → t = xStar) :
    A.Finite ∧ A.ncard ≤ 2 := by
  refine card_le_two_of_no_three_chain fun x₁ x₂ x₃ hx₁ hx₂ hx₃ h12 h23 ↦ ?_
  rcases hI x₁ x₂ hx₁ hx₂ h12 with ⟨hc1, hd1, hz1⟩
  rcases hI x₂ x₃ hx₂ hx₃ h23 with ⟨hc2, hd2, hz2⟩
  rcases exists_hasDerivAt_eq_zero h12 hc1 ((hf x₁ hx₁).trans (hf x₂ hx₂).symm) hd1 with
    ⟨c₁, hc1I, hfc1⟩
  rcases exists_hasDerivAt_eq_zero h23 hc2 ((hf x₂ hx₂).trans (hf x₃ hx₃).symm) hd2 with
    ⟨c₂, hc2I, hfc2⟩
  have heq1 : c₁ = xStar := hz1 c₁ hc1I hfc1
  have heq2 : c₂ = xStar := hz2 c₂ hc2I hfc2
  linarith [hc1I.2, hc2I.1]

private lemma union3_ncard_le_four {U A B D : Set ℝ} (hsub : U ⊆ A ∪ B ∪ D)
    (hA : A.Finite ∧ A.ncard ≤ 2) (hB : B.Finite ∧ B.ncard ≤ 1)
    (hD : D.Finite ∧ D.ncard ≤ 1) : U.Finite ∧ U.ncard ≤ 4 := by
  have hfin := (hA.1.union hB.1).union hD.1
  have h1 := Set.ncard_le_ncard hsub hfin
  have h2 := Set.ncard_union_le (A ∪ B) D
  have h3 := Set.ncard_union_le A B
  have hA2 := hA.2; have hB1 := hB.2; have hD1 := hD.2
  exact ⟨hfin.subset hsub, by omega⟩

/-- Repaired Claim 1 (finiteness and sharp bound `≤ 4`): system `(e325)` has at most 4 real
solutions for `1 ≤ n`, `1 ≤ m`, `κ ≠ 0`, and `(α, β, C) ≠ (0, 0, 0)`. -/
theorem bilinearSysE325_finite_and_ncard_le_four {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {κ α β C : ℝ} (hκ : κ ≠ 0) (hne : α ≠ 0 ∨ β ≠ 0 ∨ C ≠ 0) :
    { p : ℝ × ℝ | BilinearSysE325 n m κ α β C p.1 p.2 }.Finite ∧
      { p : ℝ × ℝ | BilinearSysE325 n m κ α β C p.1 p.2 }.ncard ≤ 4 := by
  by_cases hdeg : α = 0 ∨ β = 0 ∨ C = 0
  · obtain ⟨hfin, hcard⟩ := bilinearSysE325_ncard_le_two_of_degenerate hn hm hκ hne hdeg
    exact ⟨hfin, hcard.trans (by decide)⟩
  push Not at hdeg
  rcases hdeg with ⟨hα0, hβ0, hC0⟩
  let S : Set (ℝ × ℝ) := { p | BilinearSysE325 n m κ α β C p.1 p.2 }
  let p₀ : ℝ := β / C
  let xStar : ℝ := ((n : ℝ) + m) * β / ((n : ℝ) * C)
  let g : ℝ → ℝ := fun x ↦ x ^ (n + m) / (C * x - β) ^ m
  let g' : ℝ → ℝ := fun x ↦
    x ^ (n + m - 1) * (C * x - β) ^ (m - 1) * ((n : ℝ) * C * x - ((n : ℝ) + m) * β) /
      ((C * x - β) ^ m) ^ 2
  let U : Set ℝ := { x : ℝ | x ≠ 0 ∧ x ≠ p₀ ∧ g x = κ / α ^ m }
  have hp₀0 : p₀ ≠ 0 := div_ne_zero hβ0 hC0
  have hCx_ne : ∀ t : ℝ, t ≠ p₀ → C * t - β ≠ 0 := fun t ht h0 ↦
    ht (eq_div_of_mul_eq hC0 (by linarith))
  have hg'_zero : ∀ t : ℝ, t ≠ 0 → t ≠ p₀ → g' t = 0 → t = xStar := by
    intro t ht0 htp ht'
    have hCx := hCx_ne t htp
    have hnum : t ^ (n + m - 1) * (C * t - β) ^ (m - 1) *
        ((n : ℝ) * C * t - ((n : ℝ) + m) * β) = 0 :=
      (div_eq_zero_iff.mp ht').resolve_right (pow_ne_zero 2 (pow_ne_zero m hCx))
    have hlin : (n : ℝ) * C * t - ((n : ℝ) + m) * β = 0 := by
      rcases mul_eq_zero.mp hnum with hprod | hlin
      · rcases mul_eq_zero.mp hprod with ht1 | ht2
        · exact False.elim (pow_ne_zero (n + m - 1) ht0 ht1)
        · exact False.elim (pow_ne_zero (m - 1) hCx ht2)
      · exact hlin
    have hnC0 : (n : ℝ) * C ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hC0
    exact eq_div_of_mul_eq hnC0 (by linarith)
  have hpiece1 : ∀ {J : Set ℝ}, J ⊆ U →
      (∀ a ∈ J, ∀ b ∈ J, a < b → ∀ t ∈ Set.Icc a b, t ≠ 0 ∧ t ≠ p₀ ∧ t ≠ xStar) →
      J.Finite ∧ J.ncard ≤ 1 := fun hJU hJ ↦
    card_le_one_of_rolle_no_zero (f := g) (f' := g') (val := κ / α ^ m)
      (fun x hx ↦ (hJU hx).2.2) fun a b ha hb hab ↦
        ⟨e325_rat_continuousOn fun t ht ↦ hCx_ne t (hJ a ha b hb hab t ht).2.1,
          fun t ht ↦ e325_rat_hasDerivAt hn hm
            (hCx_ne t (hJ a ha b hb hab t ⟨ht.1.le, ht.2.le⟩).2.1),
          fun t ht h0 ↦ (hJ a ha b hb hab t ⟨ht.1.le, ht.2.le⟩).2.2
            (hg'_zero t (hJ a ha b hb hab t ⟨ht.1.le, ht.2.le⟩).1
              (hJ a ha b hb hab t ⟨ht.1.le, ht.2.le⟩).2.1 h0)⟩
  have hpiece2 : ∀ {J : Set ℝ}, J ⊆ U →
      (∀ a ∈ J, ∀ b ∈ J, a < b → ∀ t ∈ Set.Icc a b, t ≠ 0 ∧ t ≠ p₀) →
      J.Finite ∧ J.ncard ≤ 2 := fun hJU hJ ↦
    card_le_two_of_rolle_unique_zero (f := g) (f' := g') (val := κ / α ^ m) (xStar := xStar)
      (fun x hx ↦ (hJU hx).2.2) fun a b ha hb hab ↦
        ⟨e325_rat_continuousOn fun t ht ↦ hCx_ne t (hJ a ha b hb hab t ht).2,
          fun t ht ↦ e325_rat_hasDerivAt hn hm
            (hCx_ne t (hJ a ha b hb hab t ⟨ht.1.le, ht.2.le⟩).2),
          fun t ht ↦ hg'_zero t (hJ a ha b hb hab t ⟨ht.1.le, ht.2.le⟩).1
            (hJ a ha b hb hab t ⟨ht.1.le, ht.2.le⟩).2⟩
  have hU_card : U.Finite ∧ U.ncard ≤ 4 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hdiff : xStar - p₀ = ((m : ℝ) / (n : ℝ)) * p₀ := by
      dsimp only [xStar, p₀]; field_simp [hn_pos.ne', hC0]; ring
    rcases lt_or_gt_of_ne hp₀0 with hp₀_neg | hp₀_pos
    · have hxp : xStar < p₀ := by
        have : ((m : ℝ) / (n : ℝ)) * p₀ < 0 :=
          mul_neg_of_pos_of_neg (div_pos hm_pos hn_pos) hp₀_neg
        linarith
      refine union3_ncard_le_four (A := U ∩ Set.Iio p₀) (B := U ∩ Set.Ioo p₀ 0)
        (D := U ∩ Set.Ioi 0) (fun x hx ↦ by
          rcases lt_trichotomy x p₀ with h1 | h1 | h1
          · exact Or.inl (Or.inl ⟨hx, h1⟩)
          · exact False.elim (hx.2.1 h1)
          · rcases lt_trichotomy x 0 with h2 | h2 | h2
            · exact Or.inl (Or.inr ⟨hx, h1, h2⟩)
            · exact False.elim (hx.1 h2)
            · exact Or.inr ⟨hx, h2⟩)
        (hpiece2 (Set.inter_subset_left) fun a _ b hb _ t ht ↦
          by have : t < p₀ := ht.2.trans_lt hb.2; exact ⟨by linarith, by linarith⟩)
        (hpiece1 (Set.inter_subset_left) fun a ha b hb _ t ht ↦
          by have := ha.2.1; have := hb.2.2
             exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩)
        (hpiece1 (Set.inter_subset_left) fun a ha b _ _ t ht ↦
          by have ha2 : 0 < a := ha.2
             exact ⟨by linarith [ht.1], by linarith [ht.1], by linarith [ht.1]⟩)
    · have hpx : p₀ < xStar := by
        have : 0 < ((m : ℝ) / (n : ℝ)) * p₀ :=
          mul_pos (div_pos hm_pos hn_pos) hp₀_pos
        linarith
      refine union3_ncard_le_four (A := U ∩ Set.Ioi p₀) (B := U ∩ Set.Iio 0)
        (D := U ∩ Set.Ioo 0 p₀) (fun x hx ↦ by
          rcases lt_trichotomy x 0 with h1 | h1 | h1
          · exact Or.inl (Or.inr ⟨hx, h1⟩)
          · exact False.elim (hx.1 h1)
          · rcases lt_trichotomy x p₀ with h2 | h2 | h2
            · exact Or.inr ⟨hx, h1, h2⟩
            · exact False.elim (hx.2.1 h2)
            · exact Or.inl (Or.inl ⟨hx, h2⟩))
        (hpiece2 (Set.inter_subset_left) fun a ha b _ _ t ht ↦
          by have : p₀ < t := ha.2.trans_le ht.1; exact ⟨by linarith, by linarith⟩)
        (hpiece1 (Set.inter_subset_left) fun a _ b hb _ t ht ↦
          by have hb2 : b < 0 := hb.2
             exact ⟨by linarith [ht.2], by linarith [ht.2], by linarith [ht.2]⟩)
        (hpiece1 (Set.inter_subset_left) fun a ha b hb _ t ht ↦
          by have := ha.2.1; have := hb.2.2
             exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩)
  have hS_to_U : ∀ p ∈ S, p.1 ∈ U ∧ p.2 = α * p.1 / (C * p.1 - β) := by
    rintro ⟨x, y⟩ ⟨hpow, hlin⟩
    have hx0 : x ≠ 0 := fun hx ↦ hκ (by rw [← hpow, hx, zero_pow (by omega), zero_mul])
    have hmul : (C * x - β) * y = α * x := by linarith
    have hCx0 : C * x - β ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hmul
      exact mul_ne_zero hα0 hx0 hmul.symm
    have hy : y = α * x / (C * x - β) := eq_div_of_mul_eq hCx0 (by linarith)
    have hxp₀ : x ≠ p₀ := fun h0 ↦ hCx0 (by dsimp only [p₀] at h0; rw [h0]; field_simp; ring)
    have hg : g x = κ / α ^ m := by
      dsimp only [g]
      refine eq_div_of_mul_eq (pow_ne_zero m hα0) ?_
      calc (x ^ (n + m) / (C * x - β) ^ m) * α ^ m
          = x ^ n * (α * x / (C * x - β)) ^ m := by
            rw [pow_add, div_pow, mul_pow]; field_simp [pow_ne_zero m hCx0]
        _ = x ^ n * y ^ m := by rw [← hy]
        _ = κ := hpow
    exact ⟨⟨hx0, hxp₀, hg⟩, hy⟩
  have hS_sub : S ⊆ (fun x ↦ (x, α * x / (C * x - β))) '' U := fun p hp ↦
    ⟨p.1, (hS_to_U p hp).1, Prod.ext rfl (hS_to_U p hp).2.symm⟩
  have hS_inj : Set.InjOn Prod.fst S := by
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hfst
    dsimp only at hfst
    exact Prod.ext hfst ((hS_to_U _ h₁).2.trans (by rw [hfst]; exact (hS_to_U _ h₂).2.symm))
  refine ⟨(hU_card.1.image _).subset hS_sub, ?_⟩
  exact (Set.ncard_le_ncard_of_injOn Prod.fst (fun p hp ↦ (hS_to_U p hp).1) hS_inj hU_card.1).trans
    hU_card.2

/-- Finiteness of the solution set of `(e325)` (Repaired Claim 1). -/
theorem bilinearSysE325_finite {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {κ α β C : ℝ}
    (hκ : κ ≠ 0) (hne : α ≠ 0 ∨ β ≠ 0 ∨ C ≠ 0) :
    { p : ℝ × ℝ | BilinearSysE325 n m κ α β C p.1 p.2 }.Finite :=
  (bilinearSysE325_finite_and_ncard_le_four hn hm hκ hne).1

/-- Sharp upper bound `≤ 4` on the number of real solutions of `(e325)` (Repaired Claim 1). -/
theorem bilinearSysE325_ncard_le_four {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {κ α β C : ℝ}
    (hκ : κ ≠ 0) (hne : α ≠ 0 ∨ β ≠ 0 ∨ C ≠ 0) :
    { p : ℝ × ℝ | BilinearSysE325 n m κ α β C p.1 p.2 }.ncard ≤ 4 :=
  (bilinearSysE325_finite_and_ncard_le_four hn hm hκ hne).2

end RepairedClaim1

end Papers.arxiv_2310_18337
