module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuni Iwamasa, "Characterizations of the set
   of integer points in an integral bisubmodular polyhedron", arXiv:2303.06320 (v1),
   https://arxiv.org/abs/2303.06320v1. Original paper copyright (c) 2023 Yuni Iwamasa, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.LinearProgramming.StandardForm

/-!
# Half-Integral Vectors, Bidirected Matrices, and Nonsingular Square Systems

Foundational definitions and nonsingular square-system half-integrality toward the Appa–Kotnyek
half-integrality theorem for bidirected standard-form linear programs, used in Yuni Iwamasa,
*Characterizations of the set of integer points in an integral bisubmodular polyhedron*
(`arXiv:2303.06320v1`, Section 3.2):

1. **Half-integral vectors and bidirected matrices**: `IsHalfIntegralVec` and
   `IsBidirectedMatrix`, with their definitional characterizations, closure lemmas, and lattice
   bridge `isHalfIntegralVec_iff_two_smul_mem_intPoints`.
2. **Nonsingular square bidirected systems**: `isHalfIntegralVec_of_bidirected_mulVec_injective`,
   proved by induction on matrix size via row-sum pigeonhole and integer-preserving Gaussian row
   elimination.

## Main declarations

- `Papers.arxiv_2303_06320.IsHalfIntegralVec`,
  `Papers.arxiv_2303_06320.isHalfIntegralVec_def`,
  `Papers.arxiv_2303_06320.isHalfIntegralVec_iff`,
  `Papers.arxiv_2303_06320.isHalfIntegralVec_zero`,
  `Papers.arxiv_2303_06320.isHalfIntegralVec_of_mem_intPoints`,
  `Papers.arxiv_2303_06320.isHalfIntegralVec_iff_two_smul_mem_intPoints`,
  `Papers.arxiv_2303_06320.isHalfIntegralVec_neg`,
  `Papers.arxiv_2303_06320.isHalfIntegralVec_add`,
  `Papers.arxiv_2303_06320.isHalfIntegralVec_comp`,
  `Papers.arxiv_2303_06320.isHalfIntegralVec_equiv`.
- `Papers.arxiv_2303_06320.IsBidirectedMatrix`,
  `Papers.arxiv_2303_06320.isBidirectedMatrix_def`,
  `Papers.arxiv_2303_06320.isBidirectedMatrix_iff`,
  `Papers.arxiv_2303_06320.IsBidirectedMatrix.col_natAbs_sum_le`,
  `Papers.arxiv_2303_06320.IsBidirectedMatrix.submatrix_of_injective`,
  `Papers.arxiv_2303_06320.isBidirectedMatrix_zero`,
  `Papers.arxiv_2303_06320.IsBidirectedMatrix.neg`.
- `Papers.arxiv_2303_06320.isHalfIntegralVec_of_bidirected_mulVec_injective_fin`,
  `Papers.arxiv_2303_06320.isHalfIntegralVec_of_bidirected_mulVec_injective`.

## Source correspondence

- `arxiv.tex` (`arXiv:2303.06320v1`), Section 3.2
  (`\label{subsec:a=>c}`, lines 717–725), developing the square-nonsingular half-integrality step
  of Appa and Kotnyek (*Networks* 47(4), 2006, Theorem 20).

## Formalization notes

- In `arxiv.tex` (`arXiv:2303.06320v1`), Section 3.2
  (`arxiv.tex:719`) writes the columnwise $\ell^1$ condition for
  $A = (a_{ij}) \in \mathbb{Z}^{m \times n}$ as $\sum_{i=1}^n |a_{ij}| \le 2$, with upper
  summation index $n$ instead of the row count $m$. `IsBidirectedMatrix` uses the intended row
  sum $\sum_{i \in m} |a_{ij}| \le 2$.
-/

@[expose] public section

namespace Papers.arxiv_2303_06320

open scoped Matrix

/-! ### Half-integral vectors and bidirected matrices -/

section BasicDefs

/-- A real vector `x : n → ℝ` is *half-integral* if every coordinate `x j` equals `z / 2` for some
integer `z : ℤ`. -/
def IsHalfIntegralVec {n : Type*} (x : n → ℝ) : Prop :=
  ∀ j, ∃ z : ℤ, x j = (z : ℝ) / 2

/-- Definitional equality for `IsHalfIntegralVec`. -/
lemma isHalfIntegralVec_def {n : Type*} (x : n → ℝ) :
    IsHalfIntegralVec x = (∀ j, ∃ z : ℤ, x j = (z : ℝ) / 2) :=
  rfl

@[simp, grind =]
lemma isHalfIntegralVec_iff {n : Type*} {x : n → ℝ} :
    IsHalfIntegralVec x ↔ ∀ j, ∃ z : ℤ, x j = (z : ℝ) / 2 :=
  .rfl

/-- The zero vector in `n → ℝ` is half-integral. -/
theorem isHalfIntegralVec_zero {n : Type*} : IsHalfIntegralVec (0 : n → ℝ) :=
  fun _ ↦ ⟨0, by norm_num⟩

/-- Every integer point in `intPoints n` is half-integral. -/
theorem isHalfIntegralVec_of_mem_intPoints {n : Type*} {x : n → ℝ} (hx : x ∈ intPoints n) :
    IsHalfIntegralVec x := by
  intro j
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hx j
  exact ⟨2 * z, by rw [← hz]; push_cast; ring⟩

/-- A real vector `x : n → ℝ` is half-integral if and only if `2 • x` lies in `intPoints n`. -/
theorem isHalfIntegralVec_iff_two_smul_mem_intPoints {n : Type*} {x : n → ℝ} :
    IsHalfIntegralVec x ↔ (2 : ℝ) • x ∈ intPoints n := by
  rw [isHalfIntegralVec_iff, mem_intPoints_iff]
  refine forall_congr' fun j ↦ exists_congr fun z ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  constructor <;> intro h <;> linarith

/-- Negating a half-integral vector preserves half-integrality. -/
theorem isHalfIntegralVec_neg {n : Type*} {x : n → ℝ} (hx : IsHalfIntegralVec x) :
    IsHalfIntegralVec (-x) := by
  intro j
  obtain ⟨z, hz⟩ := hx j
  exact ⟨-z, by simp only [Pi.neg_apply, Int.cast_neg, hz]; ring⟩

/-- Adding two half-integral vectors preserves half-integrality. -/
theorem isHalfIntegralVec_add {n : Type*} {x y : n → ℝ} (hx : IsHalfIntegralVec x)
    (hy : IsHalfIntegralVec y) : IsHalfIntegralVec (x + y) := by
  intro j
  obtain ⟨zx, hzx⟩ := hx j
  obtain ⟨zy, hzy⟩ := hy j
  exact ⟨zx + zy, by simp only [Pi.add_apply, Int.cast_add, hzx, hzy]; ring⟩

/-- Precomposing a half-integral vector with any index map preserves half-integrality. -/
theorem isHalfIntegralVec_comp {m n : Type*} {x : n → ℝ} (hx : IsHalfIntegralVec x)
    (f : m → n) : IsHalfIntegralVec (x ∘ f) :=
  fun j ↦ hx (f j)

/-- Half-integrality is invariant under reindexing by an equivalence. -/
theorem isHalfIntegralVec_equiv {m n : Type*} (e : m ≃ n) {x : n → ℝ} :
    IsHalfIntegralVec (x ∘ e) ↔ IsHalfIntegralVec x :=
  ⟨fun h j ↦ by simpa using h (e.symm j), fun h ↦ isHalfIntegralVec_comp h e⟩

/-- An integer matrix `A : Matrix m n ℤ` is *bidirected* (has columnwise `ℓ¹` bound at most `2`)
if `∑ i, (A i j).natAbs ≤ 2` for every column index `j`. -/
def IsBidirectedMatrix {m n : Type*} [Fintype m] (A : Matrix m n ℤ) : Prop :=
  ∀ j, ∑ i, (A i j).natAbs ≤ 2

/-- Definitional equality for `IsBidirectedMatrix`. -/
lemma isBidirectedMatrix_def {m n : Type*} [Fintype m] (A : Matrix m n ℤ) :
    IsBidirectedMatrix A = (∀ j, ∑ i, (A i j).natAbs ≤ 2) :=
  rfl

@[simp, grind =]
lemma isBidirectedMatrix_iff {m n : Type*} [Fintype m] {A : Matrix m n ℤ} :
    IsBidirectedMatrix A ↔ ∀ j, ∑ i, (A i j).natAbs ≤ 2 :=
  .rfl

/-- Every column of a bidirected matrix has `natAbs` sum at most `2`. -/
theorem IsBidirectedMatrix.col_natAbs_sum_le {m n : Type*} [Fintype m] {A : Matrix m n ℤ}
    (hA : IsBidirectedMatrix A) (j : n) : ∑ i, (A i j).natAbs ≤ 2 :=
  hA j

/-- Restricting a bidirected matrix along an injective row map and arbitrary column map preserves
the bidirected column bound. -/
theorem IsBidirectedMatrix.submatrix_of_injective {m n m' n' : Type*} [Fintype m] [Fintype m']
    {A : Matrix m n ℤ} (hA : IsBidirectedMatrix A) {f : m' → m} (hf : Function.Injective f)
    (g : n' → n) : IsBidirectedMatrix (A.submatrix f g) := by
  intro j'
  have hmap : ∑ i' : m', (A.submatrix f g i' j').natAbs =
      ∑ i ∈ Finset.univ.map ⟨f, hf⟩, (A i (g j')).natAbs := by
    rw [Finset.sum_map]
    rfl
  rw [hmap]
  exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (hA (g j'))

/-- The zero integer matrix is bidirected. -/
theorem isBidirectedMatrix_zero {m n : Type*} [Fintype m] :
    IsBidirectedMatrix (0 : Matrix m n ℤ) :=
  fun _ ↦ by simp

/-- Negating a bidirected matrix preserves the bidirected column bound. -/
theorem IsBidirectedMatrix.neg {m n : Type*} [Fintype m] {A : Matrix m n ℤ}
    (hA : IsBidirectedMatrix A) : IsBidirectedMatrix (-A) := by
  intro j
  simpa [Int.natAbs_neg] using hA j

end BasicDefs

/-! ### Half-integrality of nonsingular square bidirected linear systems -/

section SquareNonsingular

/-- By pigeonhole on total `natAbs` mass, a `(k + 1) × (k + 1)` bidirected matrix has a row
whose `natAbs` sum is at most `2`. -/
private lemma exists_row_sum_natAbs_le_two {k : ℕ} {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hB : IsBidirectedMatrix B) :
    ∃ i₀ : Fin (k + 1), ∑ j, (B i₀ j).natAbs ≤ 2 := by
  by_contra hnone
  push Not at hnone
  have hlow : (k + 1) * 3 ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), (B i j).natAbs := by
    calc (k + 1) * 3
        = ∑ _i : Fin (k + 1), 3 := by simp
      _ ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), (B i j).natAbs :=
          Finset.sum_le_sum fun i _ ↦ hnone i
  have hup : ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), (B i j).natAbs ≤ (k + 1) * 2 := by
    rw [Finset.sum_comm]
    calc ∑ j : Fin (k + 1), ∑ i : Fin (k + 1), (B i j).natAbs
        ≤ ∑ _j : Fin (k + 1), 2 := Finset.sum_le_sum fun j _ ↦ hB j
      _ = (k + 1) * 2 := by simp
  omega

/-- An injective square real matrix `B.map Int.cast` cannot have an identically zero row. -/
private lemma exists_col_ne_zero_in_row {k : ℕ} {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hinj : Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec) (i₀ : Fin (k + 1)) :
    ∃ j₀ : Fin (k + 1), B i₀ j₀ ≠ 0 := by
  by_contra hzero
  push Not at hzero
  let B_ℝ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := B.map (Int.cast : ℤ → ℝ)
  have hsurj : Function.Surjective B_ℝ.mulVecLin :=
    LinearMap.surjective_of_injective (f := B_ℝ.mulVecLin) hinj
  obtain ⟨y, hy⟩ := hsurj (Pi.single i₀ (1 : ℝ))
  have hcoord := congrFun hy i₀
  have hrow0 : B_ℝ.mulVecLin y i₀ = 0 := by
    simp [B_ℝ, Matrix.mulVec, dotProduct, hzero]
  rw [hrow0, Pi.single_eq_same] at hcoord
  exact zero_ne_one hcoord

/-- In Case A (some entry `(i₀, j₀)` has `natAbs = 2` in a row with `natAbs` sum `≤ 2`), all
other entries in row `i₀` and column `j₀` vanish, `x j₀` is half-integral, and the `(i₀, j₀)`
minor inherits bidirectedness, injectivity, and the linear equation. -/
private lemma bidirected_step_caseA {k : ℕ} {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hB : IsBidirectedMatrix B)
    (hinj : Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec)
    {b : Fin (k + 1) → ℤ} {x : Fin (k + 1) → ℝ}
    (hx : (B.map (Int.cast : ℤ → ℝ)) *ᵥ x = fun i ↦ (b i : ℝ))
    {i₀ j₀ : Fin (k + 1)} (hrow : ∑ j, (B i₀ j).natAbs ≤ 2) (habs : (B i₀ j₀).natAbs = 2) :
    (∃ z₀ : ℤ, x j₀ = (z₀ : ℝ) / 2) ∧
      IsBidirectedMatrix (B.submatrix i₀.succAbove j₀.succAbove) ∧
      Function.Injective
        ((B.submatrix i₀.succAbove j₀.succAbove).map (Int.cast : ℤ → ℝ)).mulVec ∧
      ((B.submatrix i₀.succAbove j₀.succAbove).map (Int.cast : ℤ → ℝ)) *ᵥ (x ∘ j₀.succAbove) =
        fun r ↦ (b (i₀.succAbove r) : ℝ) := by
  have hrow_zero : ∀ j, j ≠ j₀ → B i₀ j = 0 := by
    intro j hj
    have hsplit := Fin.sum_univ_succAbove (fun t ↦ (B i₀ t).natAbs) j₀
    obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hj
    have hle : (B i₀ (j₀.succAbove c)).natAbs ≤ ∑ t : Fin k, (B i₀ (j₀.succAbove t)).natAbs :=
      Finset.single_le_sum (f := fun t ↦ (B i₀ (j₀.succAbove t)).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
    have hnat0 : (B i₀ (j₀.succAbove c)).natAbs = 0 := by omega
    exact Int.natAbs_eq_zero.mp hnat0
  have hcol_zero : ∀ i, i ≠ i₀ → B i j₀ = 0 := by
    intro i hi
    have hsplit := Fin.sum_univ_succAbove (fun t ↦ (B t j₀).natAbs) i₀
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
    have hle : (B (i₀.succAbove r) j₀).natAbs ≤ ∑ t : Fin k, (B (i₀.succAbove t) j₀).natAbs :=
      Finset.single_le_sum (f := fun t ↦ (B (i₀.succAbove t) j₀).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    have hcolj := hB j₀
    have hnat0 : (B (i₀.succAbove r) j₀).natAbs = 0 := by omega
    exact Int.natAbs_eq_zero.mp hnat0
  have hxj0 : ∃ z₀ : ℤ, x j₀ = (z₀ : ℝ) / 2 := by
    have hrow_eq := congrFun hx i₀
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hrow_eq
    rw [Fin.sum_univ_succAbove _ j₀] at hrow_eq
    have hrest : ∑ c : Fin k, (B i₀ (j₀.succAbove c) : ℝ) * x (j₀.succAbove c) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by simp [hrow_zero _ (Fin.succAbove_ne j₀ c)]
    rw [hrest, add_zero] at hrow_eq
    rcases Int.natAbs_eq_iff.mp habs with hpos | hneg
    · refine ⟨b i₀, ?_⟩
      rw [hpos] at hrow_eq
      norm_num at hrow_eq
      linarith
    · refine ⟨-b i₀, ?_⟩
      rw [hneg] at hrow_eq
      push_cast at hrow_eq ⊢
      linarith
  refine ⟨hxj0, hB.submatrix_of_injective Fin.succAbove_right_injective j₀.succAbove, ?_, ?_⟩
  · intro u v huv
    let B' := B.submatrix i₀.succAbove j₀.succAbove
    let B'_ℝ : Matrix (Fin k) (Fin k) ℝ := B'.map (Int.cast : ℤ → ℝ)
    let B_ℝ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := B.map (Int.cast : ℤ → ℝ)
    let w' : Fin k → ℝ := u - v
    have hw' : B'_ℝ *ᵥ w' = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    let w : Fin (k + 1) → ℝ := j₀.insertNth 0 w'
    have hw0 : B_ℝ *ᵥ w = 0 := by
      ext i
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succAbove _ j₀]
      simp only [B_ℝ, Matrix.map_apply, w, Fin.insertNth_apply_same, mul_zero, zero_add,
        Fin.insertNth_apply_succAbove]
      by_cases hi : i = i₀
      · subst hi
        exact Finset.sum_eq_zero fun c _ ↦ by simp [hrow_zero _ (Fin.succAbove_ne j₀ c)]
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
        simpa [B'_ℝ, B', Matrix.mulVec, dotProduct] using congrFun hw' r
    have hw_eq : w = 0 := hinj (hw0.trans (Matrix.mulVec_zero B_ℝ).symm)
    ext c
    have hwc : w (j₀.succAbove c) = 0 := congrFun hw_eq (j₀.succAbove c)
    simp only [w, Fin.insertNth_apply_succAbove, w', Pi.sub_apply, sub_eq_zero] at hwc
    exact hwc
  · ext r
    have hi_eq := congrFun hx (i₀.succAbove r)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply,
      Function.comp_apply] at hi_eq ⊢
    rw [Fin.sum_univ_succAbove _ j₀] at hi_eq
    rw [hcol_zero _ (Fin.succAbove_ne i₀ r)] at hi_eq
    simpa using hi_eq

/-- In Case B (every entry in row `i₀` has `natAbs ≤ 1`, and `(i₀, j₀)` has `natAbs = 1`),
eliminating column `j₀` using row `i₀` yields a `k × k` bidirected injective system satisfied by
`x ∘ j₀.succAbove`, and back-substitution makes `x j₀` half-integral. -/
private lemma bidirected_step_caseB {k : ℕ} {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hB : IsBidirectedMatrix B)
    (hinj : Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec)
    {b : Fin (k + 1) → ℤ} {x : Fin (k + 1) → ℝ}
    (hx : (B.map (Int.cast : ℤ → ℝ)) *ᵥ x = fun i ↦ (b i : ℝ))
    {i₀ j₀ : Fin (k + 1)} (hrow : ∑ j, (B i₀ j).natAbs ≤ 2)
    (hne2 : ∀ j, (B i₀ j).natAbs ≠ 2) (hj0_ne : B i₀ j₀ ≠ 0) :
    let B' : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun r c ↦
      B (i₀.succAbove r) (j₀.succAbove c) -
        B (i₀.succAbove r) j₀ * B i₀ j₀ * B i₀ (j₀.succAbove c)
    let b' : Fin k → ℤ := fun r ↦
      b (i₀.succAbove r) - B (i₀.succAbove r) j₀ * B i₀ j₀ * b i₀
    IsBidirectedMatrix B' ∧
      Function.Injective (B'.map (Int.cast : ℤ → ℝ)).mulVec ∧
      (B'.map (Int.cast : ℤ → ℝ)) *ᵥ (x ∘ j₀.succAbove) = (fun r ↦ (b' r : ℝ)) ∧
      (IsHalfIntegralVec (x ∘ j₀.succAbove) → ∃ z₀ : ℤ, x j₀ = (z₀ : ℝ) / 2) := by
  intro B' b'
  have hle1 : ∀ j, (B i₀ j).natAbs ≤ 1 := by
    intro j
    have hle2 : (B i₀ j).natAbs ≤ 2 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hrow
    have hne := hne2 j
    omega
  have hj0_abs : (B i₀ j₀).natAbs = 1 := by
    have hle := hle1 j₀
    have hpos : 0 < (B i₀ j₀).natAbs := Int.natAbs_pos.mpr hj0_ne
    omega
  have hpivot_int : B i₀ j₀ * B i₀ j₀ = 1 := by
    rcases Int.natAbs_eq_iff.mp hj0_abs with h1 | h1 <;> simp [h1]
  have hpivot_real : (B i₀ j₀ : ℝ) * (B i₀ j₀ : ℝ) = 1 := by
    exact_mod_cast hpivot_int
  have hB'_bidir : IsBidirectedMatrix B' := by
    intro c
    let j := j₀.succAbove c
    by_cases hzero : B i₀ j = 0
    · have hcol : ∀ r : Fin k, B' r c = B (i₀.succAbove r) j := fun r ↦ by
        simp [B', j, hzero]
      have hmap : ∑ r : Fin k, (B' r c).natAbs =
          ∑ i ∈ Finset.univ.map ⟨i₀.succAbove, Fin.succAbove_right_injective⟩,
            (B i j).natAbs := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun r _ ↦ by simp [hcol r]
      rw [hmap]
      exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (hB j)
    · have hj_abs : (B i₀ j).natAbs = 1 := by
        have hle := hle1 j
        have hpos : 0 < (B i₀ j).natAbs := Int.natAbs_pos.mpr hzero
        omega
      have hcol_j : ∑ r : Fin k, (B (i₀.succAbove r) j).natAbs ≤ 1 := by
        have hsplit := Fin.sum_univ_succAbove (fun i ↦ (B i j).natAbs) i₀
        have hBj := hB j
        omega
      have hcol_j0 : ∑ r : Fin k, (B (i₀.succAbove r) j₀).natAbs ≤ 1 := by
        have hsplit := Fin.sum_univ_succAbove (fun i ↦ (B i j₀).natAbs) i₀
        have hBj0 := hB j₀
        omega
      calc ∑ r : Fin k, (B' r c).natAbs
          ≤ ∑ r : Fin k, ((B (i₀.succAbove r) j).natAbs +
              (B (i₀.succAbove r) j₀ * B i₀ j₀ * B i₀ j).natAbs) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            exact Int.natAbs_sub_le _ _
        _ = ∑ r : Fin k, (B (i₀.succAbove r) j).natAbs +
              ∑ r : Fin k, (B (i₀.succAbove r) j₀).natAbs := by
            rw [Finset.sum_add_distrib]
            refine congrArg (_ + ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
            simp [Int.natAbs_mul, hj0_abs, hj_abs]
        _ ≤ 1 + 1 := add_le_add hcol_j hcol_j0
        _ = 2 := rfl
  have hB'_inj : Function.Injective (B'.map (Int.cast : ℤ → ℝ)).mulVec := by
    intro u v huv
    let B'_ℝ : Matrix (Fin k) (Fin k) ℝ := B'.map (Int.cast : ℤ → ℝ)
    let B_ℝ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := B.map (Int.cast : ℤ → ℝ)
    let w' : Fin k → ℝ := u - v
    have hw' : B'_ℝ *ᵥ w' = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    let wj0 : ℝ := -∑ c : Fin k, (B i₀ j₀ : ℝ) * (B i₀ (j₀.succAbove c) : ℝ) * w' c
    let w : Fin (k + 1) → ℝ := j₀.insertNth wj0 w'
    have hw0 : B_ℝ *ᵥ w = 0 := by
      ext i
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succAbove _ j₀]
      simp only [B_ℝ, Matrix.map_apply, w, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      by_cases hi : i = i₀
      · rw [hi]
        have hmul : (B i₀ j₀ : ℝ) * wj0 =
            -∑ c : Fin k, (B i₀ (j₀.succAbove c) : ℝ) * w' c := by
          simp only [wj0, mul_neg, Finset.mul_sum]
          refine congrArg Neg.neg (Finset.sum_congr rfl fun c _ ↦ ?_)
          calc (B i₀ j₀ : ℝ) * ((B i₀ j₀ : ℝ) * (B i₀ (j₀.succAbove c) : ℝ) * w' c)
              = ((B i₀ j₀ : ℝ) * (B i₀ j₀ : ℝ)) * (B i₀ (j₀.succAbove c) : ℝ) * w' c := by
                ring
            _ = (B i₀ (j₀.succAbove c) : ℝ) * w' c := by rw [hpivot_real, one_mul]
        rw [hmul, neg_add_cancel]
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
        have hrow_r := congrFun hw' r
        simp only [B'_ℝ, B', Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
          Int.cast_sub, Int.cast_mul, Pi.zero_apply] at hrow_r
        have hrewrite : (B (i₀.succAbove r) j₀ : ℝ) * wj0 +
            ∑ c : Fin k, (B (i₀.succAbove r) (j₀.succAbove c) : ℝ) * w' c =
            ∑ c : Fin k, ((B (i₀.succAbove r) (j₀.succAbove c) : ℝ) -
              (B (i₀.succAbove r) j₀ : ℝ) * (B i₀ j₀ : ℝ) * (B i₀ (j₀.succAbove c) : ℝ)) *
              w' c := by
          simp only [wj0, mul_neg, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
          rw [add_comm, sub_eq_add_neg]
          refine congrArg (_ + ·) (congrArg Neg.neg (Finset.sum_congr rfl fun c _ ↦ by ring))
        rw [hrewrite, hrow_r]
    have hw_eq : w = 0 := hinj (hw0.trans (Matrix.mulVec_zero B_ℝ).symm)
    ext c
    have hwc : w (j₀.succAbove c) = 0 := congrFun hw_eq (j₀.succAbove c)
    simp only [w, Fin.insertNth_apply_succAbove, w', Pi.sub_apply, sub_eq_zero] at hwc
    exact hwc
  have hB'_eq : (B'.map (Int.cast : ℤ → ℝ)) *ᵥ (x ∘ j₀.succAbove) = fun r ↦ (b' r : ℝ) := by
    ext r
    have hri := congrFun hx (i₀.succAbove r)
    have hr0 := congrFun hx i₀
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hri hr0
    rw [Fin.sum_univ_succAbove _ j₀] at hri hr0
    have hsum1 : ∑ c : Fin k, (B (i₀.succAbove r) (j₀.succAbove c) : ℝ) * x (j₀.succAbove c) =
        (b (i₀.succAbove r) : ℝ) - (B (i₀.succAbove r) j₀ : ℝ) * x j₀ := by
      linarith
    have hsum0 : ∑ c : Fin k, (B i₀ (j₀.succAbove c) : ℝ) * x (j₀.succAbove c) =
        (b i₀ : ℝ) - (B i₀ j₀ : ℝ) * x j₀ := by
      linarith
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, B', Matrix.of_apply, Int.cast_sub,
      Int.cast_mul, Function.comp_apply, b', sub_mul, Finset.sum_sub_distrib]
    have hfactor : ∑ c : Fin k,
        (B (i₀.succAbove r) j₀ : ℝ) * (B i₀ j₀ : ℝ) * (B i₀ (j₀.succAbove c) : ℝ) *
          x (j₀.succAbove c) =
        (B (i₀.succAbove r) j₀ : ℝ) * (B i₀ j₀ : ℝ) *
          ∑ c : Fin k, (B i₀ (j₀.succAbove c) : ℝ) * x (j₀.succAbove c) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hfactor, hsum1, hsum0]
    linear_combination (B (i₀.succAbove r) j₀ : ℝ) * x j₀ * hpivot_real
  have hback : IsHalfIntegralVec (x ∘ j₀.succAbove) → ∃ z₀ : ℤ, x j₀ = (z₀ : ℝ) / 2 := by
    intro htail
    choose z hz using htail
    refine ⟨B i₀ j₀ * (2 * b i₀ - ∑ c : Fin k, B i₀ (j₀.succAbove c) * z c), ?_⟩
    have hr0 := congrFun hx i₀
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hr0
    rw [Fin.sum_univ_succAbove _ j₀] at hr0
    have htail_sum : ∑ c : Fin k, (B i₀ (j₀.succAbove c) : ℝ) * x (j₀.succAbove c) =
        (∑ c : Fin k, (B i₀ (j₀.succAbove c) : ℝ) * (z c : ℝ)) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hzc : x (j₀.succAbove c) = (z c : ℝ) / 2 := hz c
      rw [hzc]
      ring
    rw [htail_sum] at hr0
    push_cast
    linear_combination (B i₀ j₀ : ℝ) * hr0 - x j₀ * hpivot_real
  exact ⟨hB'_bidir, hB'_inj, hB'_eq, hback⟩

/-- Any nonsingular square bidirected integer matrix equation `B *ᵥ x = b` over `Fin k` has a
half-integral solution `x`. -/
theorem isHalfIntegralVec_of_bidirected_mulVec_injective_fin :
    ∀ {k : ℕ} {B : Matrix (Fin k) (Fin k) ℤ}, IsBidirectedMatrix B →
      Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec →
      ∀ {b : Fin k → ℤ} {x : Fin k → ℝ},
        (B.map (Int.cast : ℤ → ℝ)) *ᵥ x = (fun i ↦ (b i : ℝ)) →
        IsHalfIntegralVec x
  | 0, _, _, _, _, _, _ => fun j ↦ Fin.elim0 j
  | k + 1, B, hB, hinj, b, x, hx => by
    obtain ⟨i₀, hrow⟩ := exists_row_sum_natAbs_le_two hB
    by_cases htwo : ∃ j₀ : Fin (k + 1), (B i₀ j₀).natAbs = 2
    · obtain ⟨j₀, hj0⟩ := htwo
      obtain ⟨hxj0, hB', hinj', hx'⟩ := bidirected_step_caseA hB hinj hx hrow hj0
      have htail := isHalfIntegralVec_of_bidirected_mulVec_injective_fin hB' hinj' hx'
      intro j
      by_cases hj : j = j₀
      · subst hj; exact hxj0
      · obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hj
        exact htail c
    · push Not at htwo
      obtain ⟨j₀, hj0_ne⟩ := exists_col_ne_zero_in_row hinj i₀
      obtain ⟨hB', hinj', hx', hback⟩ := bidirected_step_caseB hB hinj hx hrow htwo hj0_ne
      have htail := isHalfIntegralVec_of_bidirected_mulVec_injective_fin hB' hinj' hx'
      have hxj0 := hback htail
      intro j
      by_cases hj : j = j₀
      · subst hj; exact hxj0
      · obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hj
        exact htail c

/-- Any nonsingular square bidirected integer matrix equation `B *ᵥ x = b` over a finite index
type `n` has a half-integral solution `x`. -/
theorem isHalfIntegralVec_of_bidirected_mulVec_injective {n : Type*} [Fintype n]
    {B : Matrix n n ℤ} (hB : IsBidirectedMatrix B)
    (hinj : Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec)
    {b : n → ℤ} {x : n → ℝ}
    (hx : (B.map (Int.cast : ℤ → ℝ)) *ᵥ x = fun i ↦ (b i : ℝ)) :
    IsHalfIntegralVec x := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let B' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℤ := B.submatrix e e
  have hB' : IsBidirectedMatrix B' := hB.submatrix_of_injective e.injective e
  have hinj' : Function.Injective (B'.map (Int.cast : ℤ → ℝ)).mulVec := by
    intro u v huv
    have huv0 : (B.map (Int.cast : ℤ → ℝ)) *ᵥ (u ∘ e.symm) =
        (B.map (Int.cast : ℤ → ℝ)) *ᵥ (v ∘ e.symm) := by
      ext i
      have hi := congrFun huv (e.symm i)
      simpa only [B', Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply,
        Function.comp_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
        ← Fintype.sum_equiv e] using hi
    have hcomp := hinj huv0
    ext k
    simpa using congrFun hcomp (e k)
  have hx' : (B'.map (Int.cast : ℤ → ℝ)) *ᵥ (x ∘ e) = fun i ↦ (b (e i) : ℝ) := by
    ext i
    have hi := congrFun hx (e i)
    simpa only [B', Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply,
      Function.comp_apply, ← Fintype.sum_equiv e] using hi
  exact (isHalfIntegralVec_equiv e).mp
    (isHalfIntegralVec_of_bidirected_mulVec_injective_fin hB' hinj' hx')

end SquareNonsingular

end Papers.arxiv_2303_06320
