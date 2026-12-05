module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yael Eisenberg, Itamar Rot, and Muli Safra, "On the Shortest Lattice Vector vs. the Shortest
Basis", arXiv:2305.19777 (v1), https://arxiv.org/abs/2305.19777v1. Original paper copyright (c) 2023
Yael Eisenberg, Itamar Rot, and Muli Safra, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_19777.LatticeBases

/-!
# Analysis and Refutation of the Literal $18 \times 17$ Matrix on `intro.tex:107–126`

This module formalizes and analyzes the literal $18 \times 17$ display matrix `introMatrix` from
the introduction (`intro.tex:107–126`) of Yael Eisenberg, Itamar Rot, and Muli Safra, *On the
Shortest Lattice Vector vs. the Shortest Basis*, `arXiv:2305.19777v1`:
- `introVec`: the $17$-entry integer column `(6, 5, 2, 4, 7, 6, 3, 3, 5, 6, 3, 5, 5, 2, 2, 7, 1)`
  printed in column 17 of `intro.tex:107–126`;
- `introMatrix`: the literal $18 \times 17$ matrix on `intro.tex:107–126`;
- `isLatticeBasis_introMatrix`: `introMatrix` is a matrix basis of `colSubmodule introMatrix`;
- `lqSuccessiveMin_zero_introMatrix` & `introMatrix_isShortestBasis_contains_shortest`:
  refutation of the claim that no shortest basis of `colSubmodule introMatrix` contains a shortest
  nonzero vector—in fact `introMatrix` itself is a shortest $\ell^2$-basis of
  `colSubmodule introMatrix` and includes its unique shortest nonzero vector
  `introMatrix.col ⟨15, _⟩`.

## Main declarations

- **Matrix definitions**: `introVec`, `introVec_def`, `introMatrix`, `introMatrix_def`.
- **Basis and column norms**: `isLatticeBasis_introMatrix`, `introMatrix_col_norm_sq_lt_15`,
  `introMatrix_col15_norm_sq`, `introMatrix_col16_norm_sq`.
- **Disproof**: `lqSuccessiveMin_zero_introMatrix`, `introMatrix_isShortestBasis_contains_shortest`.

## Source correspondence

- `intro.tex:107–126` (literal $18 \times 17$ display matrix):
  `introVec`, `introMatrix`, `isLatticeBasis_introMatrix`, `lqSuccessiveMin_zero_introMatrix`,
  `introMatrix_isShortestBasis_contains_shortest`.

## Formalization Notes

- On `intro.tex:107–126`, the explicit $18 \times 17$ matrix `introMatrix` has $16$ initial
  coordinates in column 17 whose squares sum to `361 = 19^2` followed by `1` in row 17
  (`362` total), and `179 / (2000 * 19)` in row 18. Consequently column 17 is longer than
  column 16 (`19 e₁₆ + (1 / 2000) e₁₈`), `introMatrix` itself minimizes `maxColLqNorm 2` over all
  bases of `colSubmodule introMatrix`, and `introMatrix` includes the unique shortest nonzero vector
  `introMatrix.col ⟨15, _⟩` (`introMatrix_isShortestBasis_contains_shortest`).
- The repaired rank-18 matrix basis `repairedBasis19x18` (`19 × 18`) and full-rank 18-dimensional
  Euclidean counterexamples are formalized in `Papers/arxiv_2305_19777/ConcreteExamples.lean`.
-/

public section

open Finset Module Submodule
open scoped ENNReal Matrix NNReal Pointwise Topology

namespace Papers.arxiv_2305_19777

private def natAbsModIntro (p : ℕ) (a : ℤ) : ℕ :=
  min (a % (p : ℤ)).toNat (p - (a % (p : ℤ)).toNat)

private lemma absMod_intCast_eq_natAbsModIntro {p : ℕ} (hp : 0 < p) (a : ℤ) :
    absMod p (a : ℝ) = (natAbsModIntro p a : ℝ) := by
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne'
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
  let r : ℕ := (a % (p : ℤ)).toNat
  have hr_coe : (r : ℤ) = a % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hpZ)
  have hr_lt : r < p := by
    have : a % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos a hpZ_pos
    omega
  have hmod_r : a ≡ (r : ℤ) [ZMOD p] := by
    rw [Int.modEq_iff_dvd, hr_coe]
    exact ⟨-(a / (p : ℤ)), by linarith [Int.mul_ediv_add_emod a (p : ℤ)]⟩
  have hmod_pr : a ≡ -((p - r : ℕ) : ℤ) [ZMOD p] := by
    rw [Nat.cast_sub hr_lt.le]
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hmod_r
    exact Int.modEq_iff_dvd.mpr ⟨c - 1, by linear_combination hc⟩
  dsimp [natAbsModIntro]
  by_cases hle : r ≤ p - r
  · rw [min_eq_left hle]
    exact (absMod_intCast_eq_iff_modeq hp (Nat.cast_nonneg r) (by omega)).mpr (.inl hmod_r)
  · rw [min_eq_right (Nat.le_of_not_ge hle)]
    exact (absMod_intCast_eq_iff_modeq hp (Nat.cast_nonneg (p - r)) (by omega)).mpr (.inr hmod_pr)

private lemma sq_ge_natAbsModIntro_sq {p : ℕ} (hp : 0 < p) (w : ℤ) :
    (natAbsModIntro p w : ℝ) ^ 2 ≤ (w : ℝ) ^ 2 := by
  have h := absMod_le_abs (p : ℝ) (w : ℝ)
  rw [absMod_intCast_eq_natAbsModIntro hp] at h
  have hsq : ((natAbsModIntro p w : ℝ)) ^ 2 ≤ |(w : ℝ)| ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
  simpa [sq_abs] using hsq

/-! ## Definitions (`introVec` and `introMatrix`) -/

/-- The integer column vector `(6, 5, 2, 4, 7, 6, 3, 3, 5, 6, 3, 5, 5, 2, 2, 7, 1)` appearing in
column 17 of the display matrix on `intro.tex:107–126`. -/
def introVec : Fin 17 → ℤ :=
  ![6, 5, 2, 4, 7, 6, 3, 3, 5, 6, 3, 5, 5, 2, 2, 7, 1]

theorem introVec_def :
    introVec = ![6, 5, 2, 4, 7, 6, 3, 3, 5, 6, 3, 5, 5, 2, 2, 7, 1] := by rfl

/-- The literal `18 × 17` real matrix displayed on `intro.tex:107–126`. -/
noncomputable def introMatrix : Matrix (Fin 18) (Fin 17) ℝ :=
  Matrix.of fun i j ↦
    if j.val < 16 then
      if i.val = j.val then 19
      else if i.val = 17 then if j.val = 15 then (1 : ℝ) / 2000 else (1 : ℝ) / 1000
      else 0
    else
      if hi : i.val < 17 then (introVec ⟨i.val, hi⟩ : ℝ)
      else (179 : ℝ) / (2000 * 19)

theorem introMatrix_def :
    introMatrix = Matrix.of fun i j ↦
      if j.val < 16 then
        if i.val = j.val then 19
        else if i.val = 17 then if j.val = 15 then (1 : ℝ) / 2000 else (1 : ℝ) / 1000
        else 0
      else
        if hi : i.val < 17 then (introVec ⟨i.val, hi⟩ : ℝ)
        else (179 : ℝ) / (2000 * 19) := by rfl

private lemma introVec_bounds :
    ∀ i : Fin 16, 1 ≤ introVec ⟨i.val, by omega⟩ ∧ introVec ⟨i.val, by omega⟩ ≤ 7 := by
  decide

private lemma introVec_sum_sq_16 : (∑ i : Fin 16, introVec ⟨i.val, by omega⟩ ^ 2) = 361 := by
  decide

private lemma introVec_sum_15 : ∑ j : Fin 15, introVec ⟨j.val, by omega⟩ = 64 := by
  decide

private lemma introVec_15_eq : introVec ⟨15, by decide⟩ = 7 := by
  decide

private lemma introVec_mod19_ge_380 :
    ∀ s : Fin 19, s.val ≠ 0 → s.val ≠ 1 → s.val ≠ 18 →
      380 ≤ ∑ i : Fin 16, natAbsModIntro 19 ((s.val : ℤ) * introVec ⟨i.val, by omega⟩) ^ 2 := by
  decide

/-! ## Linear Independence and Column Norms -/

private lemma introMatrix_linearIndependent : LinearIndependent ℝ introMatrix.col := by
  refine Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_
  have h16 : c ⟨16, by decide⟩ = 0 := by
    have h := congrFun hc ⟨16, by decide⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [Finset.sum_eq_single ⟨16, by decide⟩] at h
    · have hentry : introMatrix.col ⟨16, by decide⟩ ⟨16, by decide⟩ = 1 := by
        simp [introMatrix, introVec]
      rw [hentry, mul_one] at h; exact h
    · intro r _ hr
      have hne : r.val ≠ 16 := fun hval ↦ hr (Fin.ext hval)
      have hne16 : r.val < 16 := by have := r.isLt; omega
      have h16_ne : (16 : ℕ) ≠ r.val := by omega
      have hentry : introMatrix.col r ⟨16, by decide⟩ = 0 := by
        simp [introMatrix, hne16, h16_ne]
      rw [hentry, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  by_cases hj : j.val = 16
  · exact (Fin.ext hj : j = ⟨16, by decide⟩) ▸ h16
  · have hj16 : j.val < 16 := by have := j.isLt; omega
    have h := congrFun hc ⟨j.val, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [Finset.sum_eq_single j] at h
    · have hentry : introMatrix.col j ⟨j.val, by omega⟩ = 19 := by
        simp [introMatrix, hj16]
      rw [hentry] at h; linarith
    · intro r _ hrj
      by_cases hr16 : r.val = 16
      · have hr_eq : r = ⟨16, by decide⟩ := Fin.ext hr16
        rw [hr_eq, h16, zero_mul]
      · have hr_lt : r.val < 16 := by have := r.isLt; omega
        have hne : j.val ≠ r.val := fun hval ↦ hrj (Fin.ext hval.symm)
        have hentry : introMatrix.col r ⟨j.val, by omega⟩ = 0 := by
          simp [introMatrix, hr_lt, hne, show j.val ≠ 17 by omega]
        rw [hentry, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot

/-- `introMatrix` is a matrix basis of `colSubmodule introMatrix` (`DiscreteTopology` holds). -/
theorem isLatticeBasis_introMatrix : IsLatticeBasis introMatrix (colSubmodule introMatrix) :=
  (isLatticeBasis_iff _ _).mpr ⟨introMatrix_linearIndependent, rfl⟩

private lemma lqNorm_two_sq_fin18 (x : Fin 18 → ℝ) :
    lqNorm 2 x ^ 2 =
      (∑ i : Fin 16, x ⟨i.val, by omega⟩ ^ 2) +
        x ⟨16, by decide⟩ ^ 2 + x ⟨17, by decide⟩ ^ 2 := by
  rw [lqNorm_pow_eq_sum (by decide : 1 ≤ 2)]
  let f : Fin 18 → ℝ := fun i ↦ x i ^ 2
  have hsq : ∑ i : Fin 18, |x i| ^ 2 = ∑ i : Fin 18, x i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ sq_abs (x i)
  rw [hsq]
  change ∑ i : Fin 18, f i = (∑ i : Fin 16, f ⟨i.val, by omega⟩) + f ⟨16, by decide⟩ +
    f ⟨17, by decide⟩
  have heq : ∑ i : Fin 18, f i = ∑ i : Fin (16 + 1 + 1), f ⟨i.val, i.isLt⟩ := rfl
  rw [heq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rfl

/-- Columns `0..14` of `introMatrix` have squared $\ell^2$ norm `361 + (1 / 1000) ^ 2`. -/
theorem introMatrix_col_norm_sq_lt_15 {j : Fin 17} (hj : j.val < 15) :
    lqNorm 2 (introMatrix.col j) ^ 2 = 361 + (1 / 1000 : ℝ) ^ 2 := by
  rw [lqNorm_two_sq_fin18]
  have hj16 : j.val < 16 := by omega
  have hj15 : j.val ≠ 15 := by omega
  have h16 : ∑ i : Fin 16, introMatrix.col j ⟨i.val, by omega⟩ ^ 2 = 361 := by
    rw [Finset.sum_eq_single ⟨j.val, hj16⟩]
    · simp [introMatrix, hj16]; norm_num
    · intro i _ hi
      have hne : i.val ≠ j.val := fun hval ↦ hi (Fin.ext hval)
      simp [introMatrix, hj16, hne, show i.val ≠ 17 by omega]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hrow16 : introMatrix.col j ⟨16, by decide⟩ = 0 := by
    simp [introMatrix, hj16, show (16 : ℕ) ≠ j.val by omega]
  have hrow17 : introMatrix.col j ⟨17, by decide⟩ = 1 / 1000 := by
    simp [introMatrix, hj16, hj15, show (17 : ℕ) ≠ j.val by omega]
  rw [h16, hrow16, hrow17]; norm_num

/-- Column `15` (`v₁₆`) of `introMatrix` has squared $\ell^2$ norm `361 + (1 / 2000) ^ 2`. -/
theorem introMatrix_col15_norm_sq :
    lqNorm 2 (introMatrix.col ⟨15, by decide⟩) ^ 2 = 361 + (1 / 2000 : ℝ) ^ 2 := by
  rw [lqNorm_two_sq_fin18]
  have h16 : ∑ i : Fin 16, introMatrix.col ⟨15, by decide⟩ ⟨i.val, by omega⟩ ^ 2 = 361 := by
    rw [Finset.sum_eq_single ⟨15, by decide⟩]
    · simp [introMatrix]; norm_num
    · intro i _ hi
      have hne : i.val ≠ 15 := fun hval ↦ hi (Fin.ext hval)
      simp [introMatrix, hne, show i.val ≠ 17 by omega]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hrow16 : introMatrix.col ⟨15, by decide⟩ ⟨16, by decide⟩ = 0 := by simp [introMatrix]
  have hrow17 : introMatrix.col ⟨15, by decide⟩ ⟨17, by decide⟩ = 1 / 2000 := by simp [introMatrix]
  rw [h16, hrow16, hrow17]; norm_num

/-- Column `16` (`v₁₇`) of `introMatrix` has squared $\ell^2$ norm `362 + (179 / 38000) ^ 2`. -/
theorem introMatrix_col16_norm_sq :
    lqNorm 2 (introMatrix.col ⟨16, by decide⟩) ^ 2 = 362 + (179 / (2000 * 19) : ℝ) ^ 2 := by
  rw [lqNorm_two_sq_fin18]
  have h16 : ∑ i : Fin 16, introMatrix.col ⟨16, by decide⟩ ⟨i.val, by omega⟩ ^ 2 = 361 := by
    calc ∑ i : Fin 16, introMatrix.col ⟨16, by decide⟩ ⟨i.val, by omega⟩ ^ 2
        = ∑ i : Fin 16, (introVec ⟨i.val, by omega⟩ : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp [introMatrix, show i.val < 17 by omega]
      _ = ((∑ i : Fin 16, introVec ⟨i.val, by omega⟩ ^ 2 : ℤ) : ℝ) := by
          simp only [Int.cast_sum, Int.cast_pow]
      _ = 361 := by rw [introVec_sum_sq_16]; norm_num
  have hrow16 : introMatrix.col ⟨16, by decide⟩ ⟨16, by decide⟩ = 1 := by
    simp [introMatrix, introVec]
  have hrow17 : introMatrix.col ⟨16, by decide⟩ ⟨17, by decide⟩ = 179 / (2000 * 19) := by
    simp [introMatrix]
  rw [h16, hrow16, hrow17]; norm_num

/-! ## Lattice Vector Lower Bounds and Shortest-Basis Refutation -/

private lemma introMatrix_mulVec_coord_lt_16 (z : Fin 17 → ℤ) (i : Fin 16) :
    (introMatrix *ᵥ fun j ↦ (z j : ℝ)) ⟨i.val, by omega⟩ =
      ((19 * z ⟨i.val, by omega⟩ + z ⟨16, by decide⟩ * introVec ⟨i.val, by omega⟩ : ℤ) : ℝ) := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∑ j : Fin 17, introMatrix ⟨i.val, by omega⟩ j * (z j : ℝ) =
      (∑ j : Fin 16, introMatrix ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ *
        (z ⟨j.val, by omega⟩ : ℝ)) +
        introMatrix ⟨i.val, by omega⟩ ⟨16, by decide⟩ * (z ⟨16, by decide⟩ : ℝ) :=
    Fin.sum_univ_castSucc (fun j : Fin 17 ↦ introMatrix ⟨i.val, by omega⟩ j * (z j : ℝ))
  have h16 : ∑ j : Fin 16, introMatrix ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ *
      (z ⟨j.val, by omega⟩ : ℝ) = 19 * (z ⟨i.val, by omega⟩ : ℝ) := by
    rw [Finset.sum_eq_single i]
    · simp [introMatrix, i.isLt]
    · intro r _ hr
      have hne : i.val ≠ r.val := fun hval ↦ hr (Fin.ext hval.symm)
      simp [introMatrix, r.isLt, hne, show i.val ≠ 17 by omega]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hlast : introMatrix ⟨i.val, by omega⟩ ⟨16, by decide⟩ =
      (introVec ⟨i.val, by omega⟩ : ℝ) := by
    simp [introMatrix, show i.val < 17 by omega]
  rw [hsplit, h16, hlast]; push_cast; ring

private lemma introMatrix_mulVec_coord_16 (z : Fin 17 → ℤ) :
    (introMatrix *ᵥ fun j ↦ (z j : ℝ)) ⟨16, by decide⟩ = (z ⟨16, by decide⟩ : ℝ) := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ⟨16, by decide⟩]
  · simp [introMatrix, introVec]
  · intro j _ hj
    have hj_ne : j.val ≠ 16 := fun hval ↦ hj (Fin.ext hval)
    have hj16 : j.val < 16 := by have := j.isLt; omega
    simp [introMatrix, hj16, hj_ne.symm]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma sum_fin17_split (f : Fin 17 → ℝ) :
    ∑ j : Fin 17, f j =
      (∑ j : Fin 15, f ⟨j.val, by omega⟩) + f ⟨15, by decide⟩ + f ⟨16, by decide⟩ := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl

private lemma introMatrix_mulVec_coord_17 (z : Fin 17 → ℤ) :
    (introMatrix *ᵥ fun j ↦ (z j : ℝ)) ⟨17, by decide⟩ =
      (∑ j : Fin 15, (z ⟨j.val, by omega⟩ : ℝ) / 1000) +
        (z ⟨15, by decide⟩ : ℝ) / 2000 +
        (z ⟨16, by decide⟩ : ℝ) * ((179 : ℝ) / (2000 * 19)) := by
  rw [Matrix.mulVec, dotProduct, sum_fin17_split]
  have h15 : ∑ j : Fin 15, introMatrix ⟨17, by decide⟩ ⟨j.val, by omega⟩ *
      (z ⟨j.val, by omega⟩ : ℝ) = ∑ j : Fin 15, (z ⟨j.val, by omega⟩ : ℝ) / 1000 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj16 : j.val < 16 := by omega
    have hj15 : j.val ≠ 15 := by omega
    simp [introMatrix, hj16, show (17 : ℕ) ≠ j.val by omega, hj15]; ring
  have hrow15 : introMatrix ⟨17, by decide⟩ ⟨15, by decide⟩ * (z ⟨15, by decide⟩ : ℝ) =
      (z ⟨15, by decide⟩ : ℝ) / 2000 := by
    simp [introMatrix]; ring
  have hrow16 : introMatrix ⟨17, by decide⟩ ⟨16, by decide⟩ * (z ⟨16, by decide⟩ : ℝ) =
      (z ⟨16, by decide⟩ : ℝ) * ((179 : ℝ) / (2000 * 19)) := by
    simp [introMatrix]; ring
  rw [h15, hrow15, hrow16]

private lemma introMatrix_mulVec_norm_lower (z : Fin 17 → ℤ) (hz : z ≠ 0) :
    ((19 ∣ z ⟨16, by decide⟩) →
      lqNorm 2 (introMatrix.col ⟨15, by decide⟩) ^ 2 ≤
        lqNorm 2 (introMatrix *ᵥ fun j ↦ (z j : ℝ)) ^ 2) ∧
    (¬ ((19 : ℤ) ∣ z ⟨16, by decide⟩) →
      lqNorm 2 (introMatrix.col ⟨16, by decide⟩) ^ 2 ≤
        lqNorm 2 (introMatrix *ᵥ fun j ↦ (z j : ℝ)) ^ 2) := by
  let x := introMatrix *ᵥ fun j ↦ (z j : ℝ)
  have hx_lt : ∀ i : Fin 16, x ⟨i.val, by omega⟩ =
      ((19 * z ⟨i.val, by omega⟩ + z ⟨16, by decide⟩ * introVec ⟨i.val, by omega⟩ : ℤ) : ℝ) :=
    introMatrix_mulVec_coord_lt_16 z
  have hx16 : x ⟨16, by decide⟩ = (z ⟨16, by decide⟩ : ℝ) := introMatrix_mulVec_coord_16 z
  have hx17 : x ⟨17, by decide⟩ =
      (∑ j : Fin 15, (z ⟨j.val, by omega⟩ : ℝ) / 1000) + (z ⟨15, by decide⟩ : ℝ) / 2000 +
        (z ⟨16, by decide⟩ : ℝ) * ((179 : ℝ) / (2000 * 19)) :=
    introMatrix_mulVec_coord_17 z
  have hx_sq : lqNorm 2 x ^ 2 =
      (∑ i : Fin 16, x ⟨i.val, by omega⟩ ^ 2) + x ⟨16, by decide⟩ ^ 2 + x ⟨17, by decide⟩ ^ 2 :=
    lqNorm_two_sq_fin18 x
  let k : ℤ := z ⟨16, by decide⟩
  have h15_sq : lqNorm 2 (introMatrix.col ⟨15, by decide⟩) ^ 2 = 361 + (1 / 2000 : ℝ) ^ 2 :=
    introMatrix_col15_norm_sq
  have h16_sq : lqNorm 2 (introMatrix.col ⟨16, by decide⟩) ^ 2 =
      362 + (179 / (2000 * 19) : ℝ) ^ 2 := introMatrix_col16_norm_sq
  change ((19 ∣ k) → _) ∧ (¬ ((19 : ℤ) ∣ k) → lqNorm 2 (introMatrix.col ⟨16, by decide⟩) ^ 2 ≤
    lqNorm 2 x ^ 2)
  constructor
  · intro hk_dvd
    obtain ⟨t, ht⟩ := hk_dvd
    by_cases ht0 : t = 0
    · have hk0 : k = 0 := by rw [ht, ht0, mul_zero]
      have hk_z : z ⟨16, by decide⟩ = 0 := hk0
      have hex : ∃ j : Fin 16, z ⟨j.val, by omega⟩ ≠ 0 := by
        by_contra hnone; push Not at hnone
        apply hz; ext j
        by_cases hj : j.val = 16
        · exact (Fin.ext hj : j = ⟨16, by decide⟩) ▸ hk_z
        · have := j.isLt; exact hnone ⟨j.val, by omega⟩
      obtain ⟨j₀, hj₀⟩ := hex
      by_cases hother : ∃ j₁ : Fin 16, j₁ ≠ j₀ ∧ z ⟨j₁.val, by omega⟩ ≠ 0
      · obtain ⟨j₁, hj₁_ne, hj₁⟩ := hother
        have h0_sq : (361 : ℝ) ≤ x ⟨j₀.val, by omega⟩ ^ 2 := by
          rw [hx_lt, hk_z, zero_mul, add_zero, Int.cast_mul, mul_pow, Int.cast_ofNat]
          have : (1 : ℝ) ≤ (z ⟨j₀.val, by omega⟩ : ℝ) ^ 2 := by
            have h1 := Int.one_le_abs hj₀
            exact_mod_cast (by nlinarith [sq_abs (z ⟨j₀.val, by omega⟩)])
          nlinarith
        have h1_sq : (361 : ℝ) ≤ x ⟨j₁.val, by omega⟩ ^ 2 := by
          rw [hx_lt, hk_z, zero_mul, add_zero, Int.cast_mul, mul_pow, Int.cast_ofNat]
          have : (1 : ℝ) ≤ (z ⟨j₁.val, by omega⟩ : ℝ) ^ 2 := by
            have h1 := Int.one_le_abs hj₁
            exact_mod_cast (by nlinarith [sq_abs (z ⟨j₁.val, by omega⟩)])
          nlinarith
        have hsum_ge : (722 : ℝ) ≤ ∑ i : Fin 16, x ⟨i.val, by omega⟩ ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj₁_ne, Finset.mem_univ j₁⟩)]
          have hnn : 0 ≤ ∑ i ∈ (Finset.univ.erase j₀).erase j₁, x ⟨i.val, by omega⟩ ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          linarith
        have hnn16 : 0 ≤ x ⟨16, by decide⟩ ^ 2 := sq_nonneg _
        have hnn17 : 0 ≤ x ⟨17, by decide⟩ ^ 2 := sq_nonneg _
        change lqNorm 2 (introMatrix.col ⟨15, by decide⟩) ^ 2 ≤ lqNorm 2 x ^ 2
        linarith
      · push Not at hother
        have hj₀_sq : (361 : ℝ) ≤ x ⟨j₀.val, by omega⟩ ^ 2 := by
          rw [hx_lt, hk_z, zero_mul, add_zero, Int.cast_mul, mul_pow, Int.cast_ofNat]
          have : (1 : ℝ) ≤ (z ⟨j₀.val, by omega⟩ : ℝ) ^ 2 := by
            have h1 := Int.one_le_abs hj₀
            exact_mod_cast (by nlinarith [sq_abs (z ⟨j₀.val, by omega⟩)])
          nlinarith
        have hsum_ge : (361 : ℝ) ≤ ∑ i : Fin 16, x ⟨i.val, by omega⟩ ^ 2 :=
          hj₀_sq.trans (Finset.single_le_sum (fun i _ ↦ sq_nonneg (x ⟨i.val, by omega⟩))
            (Finset.mem_univ j₀))
        have hrow17_ge : (1 / 2000 : ℝ) ^ 2 ≤ x ⟨17, by decide⟩ ^ 2 := by
          rw [hx17, hk_z, Int.cast_zero, zero_mul, add_zero]
          by_cases hj15 : j₀.val = 15
          · have hj15_eq : (⟨j₀.val, by omega⟩ : Fin 17) = ⟨15, by decide⟩ := Fin.ext hj15
            have hzero15 : ∑ j : Fin 15, (z ⟨j.val, by omega⟩ : ℝ) / 1000 = 0 :=
              Finset.sum_eq_zero fun j _ ↦ by
                have hne : (⟨j.val, by omega⟩ : Fin 16) ≠ j₀ := fun h ↦ by
                  have hv := congrArg Fin.val h; dsimp at hv; omega
                rw [hother _ hne, Int.cast_zero, zero_div]
            rw [hzero15, zero_add]
            have hz15 : (1 : ℝ) ≤ (z ⟨15, by decide⟩ : ℝ) ^ 2 := by
              have hne : z ⟨15, by decide⟩ ≠ 0 := hj15_eq ▸ hj₀
              have h1 := Int.one_le_abs hne
              exact_mod_cast (by nlinarith [sq_abs (z ⟨15, by decide⟩)])
            rw [div_pow]; nlinarith
          · have hz15_0 : z ⟨15, by decide⟩ = 0 :=
              hother ⟨15, by decide⟩ (fun h ↦ hj15 (congrArg Fin.val h).symm)
            have hsum15 : ∑ j : Fin 15, (z ⟨j.val, by omega⟩ : ℝ) / 1000 =
                (z ⟨j₀.val, by omega⟩ : ℝ) / 1000 := by
              rw [Finset.sum_eq_single ⟨j₀.val, by omega⟩]
              · exact fun j _ hjj0 ↦ by
                  have hne : (⟨j.val, by omega⟩ : Fin 16) ≠ j₀ := fun h ↦
                    hjj0 (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
                  rw [hother _ hne, Int.cast_zero, zero_div]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            rw [hz15_0, Int.cast_zero, zero_div, add_zero, hsum15, div_pow]
            have hz0 : (1 : ℝ) ≤ (z ⟨j₀.val, by omega⟩ : ℝ) ^ 2 := by
              have h1 := Int.one_le_abs hj₀
              exact_mod_cast (by nlinarith [sq_abs (z ⟨j₀.val, by omega⟩)])
            nlinarith
        have hnn16 : 0 ≤ x ⟨16, by decide⟩ ^ 2 := sq_nonneg _
        change lqNorm 2 (introMatrix.col ⟨15, by decide⟩) ^ 2 ≤ lqNorm 2 x ^ 2
        linarith
    · by_cases ht_abs : 2 ≤ t.natAbs
      · have hk_sq : (1444 : ℝ) ≤ x ⟨16, by decide⟩ ^ 2 := by
          rw [hx16, show z ⟨16, by decide⟩ = 19 * t from ht, Int.cast_mul, Int.cast_ofNat]
          have h1444 : (1444 : ℤ) ≤ (19 * t) ^ 2 := by
            have ht2 : (2 : ℤ) ≤ |t| := by rw [Int.abs_eq_natAbs]; exact_mod_cast ht_abs
            have h38 : (38 : ℤ) ^ 2 ≤ (19 * t) ^ 2 := by nlinarith [sq_abs t]
            linarith
          have h1444R : (1444 : ℝ) ≤ ((19 * t : ℤ) : ℝ) ^ 2 := by exact_mod_cast h1444
          push_cast at h1444R; exact h1444R
        have hnn1 : 0 ≤ ∑ i : Fin 16, x ⟨i.val, by omega⟩ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hnn17 : 0 ≤ x ⟨17, by decide⟩ ^ 2 := sq_nonneg _
        change lqNorm 2 (introMatrix.col ⟨15, by decide⟩) ^ 2 ≤ lqNorm 2 x ^ 2
        linarith
      · have ht_pm1 : t = 1 ∨ t = -1 := by omega
        have hk_sq : x ⟨16, by decide⟩ ^ 2 = 361 := by
          rw [hx16, show z ⟨16, by decide⟩ = 19 * t from ht]
          rcases ht_pm1 with rfl | rfl <;> norm_num
        by_cases hall0 : ∀ i : Fin 16, z ⟨i.val, by omega⟩ + t * introVec ⟨i.val, by omega⟩ = 0
        · have hz_eq : ∀ i : Fin 16, z ⟨i.val, by omega⟩ = -t * introVec ⟨i.val, by omega⟩ :=
            fun i ↦ by linarith [hall0 i]
          have h16_zero : ∑ i : Fin 16, x ⟨i.val, by omega⟩ ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            rw [hx_lt, show z ⟨16, by decide⟩ = 19 * t from ht, hz_eq i]
            have hz0 : 19 * (-t * introVec ⟨i.val, by omega⟩) +
                19 * t * introVec ⟨i.val, by omega⟩ = 0 := by ring
            rw [hz0, Int.cast_zero, sq, mul_zero]
          have hrow17_eq : x ⟨17, by decide⟩ = (t : ℝ) * (44 / 2000 : ℝ) := by
            rw [hx17, show z ⟨16, by decide⟩ = 19 * t from ht]
            have h15_sum : ∑ j : Fin 15, (z ⟨j.val, by omega⟩ : ℝ) / 1000 =
                -(t : ℝ) * ((64 : ℝ) / 1000) := by
              calc ∑ j : Fin 15, (z ⟨j.val, by omega⟩ : ℝ) / 1000
                  = ∑ j : Fin 15, -(t : ℝ) * (introVec ⟨j.val, by omega⟩ : ℝ) / 1000 :=
                    Finset.sum_congr rfl fun j _ ↦ by
                      rw [hz_eq ⟨j.val, by omega⟩]; push_cast; ring
                _ = -(t : ℝ) * (((∑ j : Fin 15, introVec ⟨j.val, by omega⟩ : ℤ) : ℝ) / 1000) := by
                    simp only [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, Int.cast_sum]
                _ = -(t : ℝ) * ((64 : ℝ) / 1000) := by rw [introVec_sum_15]; norm_num
            have hz15_val : (z ⟨15, by decide⟩ : ℝ) / 2000 = -(t : ℝ) * (7 / 2000 : ℝ) := by
              rw [hz_eq ⟨15, by decide⟩, introVec_15_eq]; push_cast; ring
            rw [h15_sum, hz15_val]; push_cast; ring
          have hrow17_sq : x ⟨17, by decide⟩ ^ 2 = (44 / 2000 : ℝ) ^ 2 := by
            rw [hrow17_eq]; rcases ht_pm1 with rfl | rfl <;> norm_num
          change lqNorm 2 (introMatrix.col ⟨15, by decide⟩) ^ 2 ≤ lqNorm 2 x ^ 2
          linarith
        · push Not at hall0
          obtain ⟨i₀, hi₀⟩ := hall0
          have hi₀_sq : (361 : ℝ) ≤ x ⟨i₀.val, by omega⟩ ^ 2 := by
            rw [hx_lt, show z ⟨16, by decide⟩ = 19 * t from ht]
            have hmul : 19 * z ⟨i₀.val, by omega⟩ + 19 * t * introVec ⟨i₀.val, by omega⟩ =
                19 * (z ⟨i₀.val, by omega⟩ + t * introVec ⟨i₀.val, by omega⟩) := by ring
            rw [hmul, Int.cast_mul, mul_pow, Int.cast_ofNat]
            have h1 : (1 : ℝ) ≤
                ((z ⟨i₀.val, by omega⟩ + t * introVec ⟨i₀.val, by omega⟩ : ℤ) : ℝ) ^ 2 := by
              have hne : (z ⟨i₀.val, by omega⟩ + t * introVec ⟨i₀.val, by omega⟩ : ℤ) ≠ 0 := hi₀
              have h1abs := Int.one_le_abs hne
              exact_mod_cast (by
                nlinarith [sq_abs (z ⟨i₀.val, by omega⟩ + t * introVec ⟨i₀.val, by omega⟩)])
            nlinarith
          have hsum_ge : (361 : ℝ) ≤ ∑ i : Fin 16, x ⟨i.val, by omega⟩ ^ 2 :=
            hi₀_sq.trans (Finset.single_le_sum (fun i _ ↦ sq_nonneg (x ⟨i.val, by omega⟩))
              (Finset.mem_univ i₀))
          have hnn17 : 0 ≤ x ⟨17, by decide⟩ ^ 2 := sq_nonneg _
          change lqNorm 2 (introMatrix.col ⟨15, by decide⟩) ^ 2 ≤ lqNorm 2 x ^ 2
          linarith
  · intro hk_ndvd
    by_cases hpm1 : ((19 : ℤ) ∣ k - 1) ∨ ((19 : ℤ) ∣ k + 1)
    · let s : ℤ := if (19 : ℤ) ∣ k - 1 then 1 else -1
      have hs_pm1 : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> [left; right] <;> rfl
      have hs_dvd : (19 : ℤ) ∣ k - s := by
        dsimp [s]; split_ifs with h
        · exact h
        · simpa using hpm1.resolve_left h
      obtain ⟨t, ht⟩ := hs_dvd
      have hk_eq : k = s + 19 * t := by linarith
      let shift : Fin 16 → ℤ := fun i ↦ z ⟨i.val, by omega⟩ + t * introVec ⟨i.val, by omega⟩
      have hx_eq : ∀ i : Fin 16,
          x ⟨i.val, by omega⟩ = ((19 * shift i + s * introVec ⟨i.val, by omega⟩ : ℤ) : ℝ) :=
        fun i ↦ by
          rw [hx_lt]
          change _ = ((19 * (z ⟨i.val, by omega⟩ + t * introVec ⟨i.val, by omega⟩) +
            s * introVec ⟨i.val, by omega⟩ : ℤ) : ℝ)
          have h : (19 * z ⟨i.val, by omega⟩ + z ⟨16, by decide⟩ * introVec ⟨i.val, by omega⟩ : ℤ) =
              19 * (z ⟨i.val, by omega⟩ + t * introVec ⟨i.val, by omega⟩) +
                s * introVec ⟨i.val, by omega⟩ := by
            change 19 * z ⟨i.val, by omega⟩ + k * introVec ⟨i.val, by omega⟩ = _
            rw [hk_eq]; ring
          rw [h]
      by_cases hall_shift : ∀ i : Fin 16, shift i = 0
      · by_cases ht0 : t = 0
        · have hk_val : k = s := by rw [hk_eq, ht0, mul_zero, add_zero]
          have hz_lt16 : ∀ i : Fin 16, z ⟨i.val, by omega⟩ = 0 := fun i ↦ by
            have := hall_shift i; dsimp [shift] at this; rw [ht0, zero_mul, add_zero] at this
            exact this
          have hz_eq_smul : (fun j : Fin 17 ↦ (z j : ℝ)) =
              (s : ℝ) • Pi.single ⟨16, by decide⟩ (1 : ℝ) := by
            ext j
            by_cases hj : j.val = 16
            · have hj_eq : j = ⟨16, by decide⟩ := Fin.ext hj
              have hz16 : z ⟨16, by decide⟩ = s := hk_val
              subst hj_eq; change (z ⟨16, by decide⟩ : ℝ) = _; rw [hz16]; simp
            · have hj16 : j.val < 16 := by have := j.isLt; omega
              have hne : j ≠ ⟨16, by decide⟩ := fun h ↦ hj (congrArg Fin.val h)
              have hzj : z j = 0 := by
                have hj_eq : j = ⟨(⟨j.val, hj16⟩ : Fin 16).val, by omega⟩ := Fin.ext rfl
                rw [hj_eq]; exact hz_lt16 ⟨j.val, hj16⟩
              rw [hzj, Int.cast_zero, Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero]
          have hx_col : x = (s : ℝ) • introMatrix.col ⟨16, by decide⟩ := by
            change introMatrix *ᵥ (fun j ↦ (z j : ℝ)) = _
            rw [hz_eq_smul, Matrix.mulVec_smul, Matrix.mulVec_single_one]
          have hnorm_eq : lqNorm 2 x = lqNorm 2 (introMatrix.col ⟨16, by decide⟩) := by
            rw [hx_col, lqNorm_smul (by decide : 1 ≤ 2)]
            rcases hs_pm1 with h | h <;> simp [h]
          rw [hnorm_eq]
        · have hk_sq : (324 : ℝ) ≤ x ⟨16, by decide⟩ ^ 2 := by
            rw [hx16]
            have h18 : (18 : ℤ) ^ 2 ≤ k ^ 2 := by
              rcases hs_pm1 with h | h <;> rw [hk_eq, h]
              · rcases le_or_gt 1 t with ht1 | ht0'
                · have : (18 : ℤ) ≤ 1 + 19 * t := by omega
                  nlinarith
                · have ht_le : t ≤ -1 := by omega
                  have : 1 + 19 * t ≤ -18 := by omega
                  nlinarith
              · rcases le_or_gt 1 t with ht1 | ht0'
                · have : (18 : ℤ) ≤ -1 + 19 * t := by omega
                  nlinarith
                · have ht_le : t ≤ -1 := by omega
                  have : -1 + 19 * t ≤ -18 := by omega
                  nlinarith
            have h324 : (324 : ℤ) ≤ k ^ 2 := by norm_num at h18; exact h18
            exact_mod_cast h324
          have hsum_361 : ∑ i : Fin 16, x ⟨i.val, by omega⟩ ^ 2 = 361 := by
            calc ∑ i : Fin 16, x ⟨i.val, by omega⟩ ^ 2
                = ∑ i : Fin 16, ((s * introVec ⟨i.val, by omega⟩ : ℤ) : ℝ) ^ 2 :=
                  Finset.sum_congr rfl fun i _ ↦ by rw [hx_eq i, hall_shift i, mul_zero, zero_add]
              _ = ∑ i : Fin 16, (introVec ⟨i.val, by omega⟩ : ℝ) ^ 2 :=
                  Finset.sum_congr rfl fun i _ ↦ by rcases hs_pm1 with h | h <;> simp [h]
              _ = ((∑ i : Fin 16, introVec ⟨i.val, by omega⟩ ^ 2 : ℤ) : ℝ) := by
                  simp only [Int.cast_sum, Int.cast_pow]
              _ = 361 := by rw [introVec_sum_sq_16]; norm_num
          have hnn17 : 0 ≤ x ⟨17, by decide⟩ ^ 2 := sq_nonneg _
          linarith
      · push Not at hall_shift
        obtain ⟨i₀, hi₀⟩ := hall_shift
        have h_term : ∀ i : Fin 16,
            (introVec ⟨i.val, by omega⟩ : ℝ) ^ 2 ≤ x ⟨i.val, by omega⟩ ^ 2 := fun i ↦ by
          rw [hx_eq i]
          have hmod_le : natAbsModIntro 19 (19 * shift i + s * introVec ⟨i.val, by omega⟩) =
              (introVec ⟨i.val, by omega⟩).natAbs := by
            have hmod_eq : (19 * shift i + s * introVec ⟨i.val, by omega⟩) % 19 =
                (s * introVec ⟨i.val, by omega⟩) % 19 := by omega
            dsimp [natAbsModIntro]; rw [hmod_eq]
            have hbu := introVec_bounds i
            rcases hs_pm1 with h | h <;> rw [h]
            · have h1 : (1 * introVec ⟨i.val, by omega⟩) % 19 = introVec ⟨i.val, by omega⟩ := by
                omega
              rw [h1]; omega
            · have h1 : (-1 * introVec ⟨i.val, by omega⟩) % 19 =
                  19 - introVec ⟨i.val, by omega⟩ := by omega
              rw [h1]; omega
          have hge := sq_ge_natAbsModIntro_sq (by decide : 0 < 19)
            (19 * shift i + s * introVec ⟨i.val, by omega⟩)
          rw [hmod_le, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs] at hge
          exact hge
        have hi₀_sq : (144 : ℝ) ≤ x ⟨i₀.val, by omega⟩ ^ 2 := by
          rw [hx_eq i₀]
          have hbu := introVec_bounds i₀
          have h12 : (144 : ℤ) ≤ (19 * shift i₀ + s * introVec ⟨i₀.val, by omega⟩) ^ 2 := by
            rcases hs_pm1 with h | h <;> rw [h]
            · rcases le_or_gt 1 (shift i₀) with hs | hs
              · have : 12 ≤ 19 * shift i₀ + 1 * introVec ⟨i₀.val, by omega⟩ := by omega
                nlinarith
              · have hle : shift i₀ ≤ -1 := by omega
                have : 19 * shift i₀ + 1 * introVec ⟨i₀.val, by omega⟩ ≤ -12 := by omega
                nlinarith
            · rcases le_or_gt 1 (shift i₀) with hs | hs
              · have : 12 ≤ 19 * shift i₀ + -1 * introVec ⟨i₀.val, by omega⟩ := by omega
                nlinarith
              · have hle : shift i₀ ≤ -1 := by omega
                have : 19 * shift i₀ + -1 * introVec ⟨i₀.val, by omega⟩ ≤ -12 := by omega
                nlinarith
          exact_mod_cast h12
        have hi₀_u : (introVec ⟨i₀.val, by omega⟩ : ℝ) ^ 2 ≤ 49 := by
          have hbu := introVec_bounds i₀
          have : introVec ⟨i₀.val, by omega⟩ ^ 2 ≤ 49 := by nlinarith
          exact_mod_cast this
        have hsum_361 : (361 : ℝ) = ∑ i : Fin 16, (introVec ⟨i.val, by omega⟩ : ℝ) ^ 2 := by
          have : (∑ i : Fin 16, (introVec ⟨i.val, by omega⟩ : ℝ) ^ 2) =
              ((∑ i : Fin 16, introVec ⟨i.val, by omega⟩ ^ 2 : ℤ) : ℝ) := by
            simp only [Int.cast_sum, Int.cast_pow]
          rw [this, introVec_sum_sq_16]; norm_num
        have hsum_diff : (95 : ℝ) ≤
            (∑ i : Fin 16, x ⟨i.val, by omega⟩ ^ 2) -
              (∑ i : Fin 16, (introVec ⟨i.val, by omega⟩ : ℝ) ^ 2) := by
          rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase i₀,
              (x ⟨i.val, by omega⟩ ^ 2 - (introVec ⟨i.val, by omega⟩ : ℝ) ^ 2) :=
            Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (h_term i)
          linarith
        have hrow16_ge : (1 : ℝ) ≤ x ⟨16, by decide⟩ ^ 2 := by
          rw [hx16]
          have hk0 : k ≠ 0 := fun h0 ↦ hk_ndvd (h0 ▸ dvd_zero _)
          exact_mod_cast (by have := Int.one_le_abs hk0; nlinarith [sq_abs k])
        have hnn17 : 0 ≤ x ⟨17, by decide⟩ ^ 2 := sq_nonneg _
        linarith
    · push Not at hpm1
      have hr_coe : ((k % 19).toNat : ℤ) = k % 19 :=
        Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))
      have hr_lt : (k % 19).toNat < 19 := by
        have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 19); omega
      let r : Fin 19 := ⟨(k % 19).toNat, hr_lt⟩
      have hr0 : r.val ≠ 0 := fun h0 ↦ hk_ndvd (Int.dvd_of_emod_eq_zero (by dsimp [r] at h0; omega))
      have hr1 : r.val ≠ 1 := fun h1 ↦ hpm1.1 (Int.dvd_of_emod_eq_zero (by dsimp [r] at h1; omega))
      have hr18 : r.val ≠ 18 := fun h18 ↦
        hpm1.2 (Int.dvd_of_emod_eq_zero (by dsimp [r] at h18; omega))
      have hmod_ge : ∀ i : Fin 16,
          (natAbsModIntro 19 ((r.val : ℤ) * introVec ⟨i.val, by omega⟩) : ℝ) ^ 2 ≤
            x ⟨i.val, by omega⟩ ^ 2 := fun i ↦ by
        rw [hx_lt]
        have heq_mod : natAbsModIntro 19
            (19 * z ⟨i.val, by omega⟩ + k * introVec ⟨i.val, by omega⟩) =
            natAbsModIntro 19 ((r.val : ℤ) * introVec ⟨i.val, by omega⟩) := by
          have hm1 : (19 * z ⟨i.val, by omega⟩ + k * introVec ⟨i.val, by omega⟩) % 19 =
              (k * introVec ⟨i.val, by omega⟩) % 19 := by omega
          have hm : (19 * z ⟨i.val, by omega⟩ + k * introVec ⟨i.val, by omega⟩) % 19 =
              ((r.val : ℤ) * introVec ⟨i.val, by omega⟩) % 19 := by
            rw [hm1, Int.mul_emod k _ 19, Int.mul_emod (r.val : ℤ) _ 19]
            dsimp [r]; rw [hr_coe, Int.emod_emod]
          dsimp [natAbsModIntro]; rw [hm]
        rw [← heq_mod]
        exact sq_ge_natAbsModIntro_sq (by decide : 0 < 19) _
      have hsum16_ge : (380 : ℝ) ≤ ∑ i : Fin 16, x ⟨i.val, by omega⟩ ^ 2 := by
        have h380 : (380 : ℝ) ≤ ∑ i : Fin 16,
            (natAbsModIntro 19 ((r.val : ℤ) * introVec ⟨i.val, by omega⟩) : ℝ) ^ 2 := by
          exact_mod_cast introVec_mod19_ge_380 r hr0 hr1 hr18
        exact h380.trans (Finset.sum_le_sum fun i _ ↦ hmod_ge i)
      have hrow16_ge : (1 : ℝ) ≤ x ⟨16, by decide⟩ ^ 2 := by
        rw [hx16]
        have hk0 : k ≠ 0 := fun h0 ↦ hk_ndvd (h0 ▸ dvd_zero _)
        exact_mod_cast (by have := Int.one_le_abs hk0; nlinarith [sq_abs k])
      have hnn17 : 0 ≤ x ⟨17, by decide⟩ ^ 2 := sq_nonneg _
      linarith

/-- The first $\ell^2$ successive minimum of `colSubmodule introMatrix` is attained by
`introMatrix.col ⟨15, _⟩` (`v₁₆`). -/
theorem lqSuccessiveMin_zero_introMatrix :
    lqSuccessiveMin 2 (colSubmodule introMatrix) 0 =
      lqNorm 2 (introMatrix.col ⟨15, by decide⟩) := by
  have hq2 : 1 ≤ 2 := by decide
  have hcol15_mem : introMatrix.col ⟨15, by decide⟩ ∈ colSubmodule introMatrix :=
    colSubmodule_def introMatrix ▸ Submodule.subset_span ⟨⟨15, by decide⟩, rfl⟩
  have hcol15_ne : introMatrix.col ⟨15, by decide⟩ ≠ 0 :=
    introMatrix_linearIndependent.ne_zero ⟨15, by decide⟩
  refine lqSuccessiveMin_zero_eq_of_min hq2 hcol15_mem hcol15_ne fun x hx hx0 ↦ ?_
  obtain ⟨z, hz⟩ := (mem_colSubmodule_iff introMatrix x).mp hx
  have hz0 : z ≠ 0 := fun h0 ↦ hx0 (by
    rw [← hz, h0]; simp only [Pi.zero_apply, Int.cast_zero]
    change introMatrix *ᵥ (0 : Fin 17 → ℝ) = 0; exact Matrix.mulVec_zero introMatrix)
  rw [← hz]
  refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (lqNorm_nonneg 2 _) ?_
  by_cases hdvd : (19 : ℤ) ∣ z ⟨16, by decide⟩
  · exact (introMatrix_mulVec_norm_lower z hz0).1 hdvd
  · have h15_lt_16 :
        lqNorm 2 (introMatrix.col ⟨15, by decide⟩) ^ 2 ≤
          lqNorm 2 (introMatrix.col ⟨16, by decide⟩) ^ 2 := by
      rw [introMatrix_col15_norm_sq, introMatrix_col16_norm_sq]; norm_num
    exact h15_lt_16.trans ((introMatrix_mulVec_norm_lower z hz0).2 hdvd)

/-- Refutation of the `introMatrix` claim on `intro.tex:107–126`: `introMatrix` is a shortest
$\ell^2$-basis of `colSubmodule introMatrix` and simultaneously includes its unique shortest nonzero
vector `introMatrix.col ⟨15, _⟩`. -/
theorem introMatrix_isShortestBasis_contains_shortest :
    IsLatticeBasis introMatrix (colSubmodule introMatrix) ∧
      IsShortestBasis 2 introMatrix (colSubmodule introMatrix) ∧
      lqNorm 2 (introMatrix.col ⟨15, by decide⟩) =
        lqSuccessiveMin 2 (colSubmodule introMatrix) 0 := by
  have hmax_intro : maxColLqNorm 2 introMatrix = lqNorm 2 (introMatrix.col ⟨16, by decide⟩) := by
    refine le_antisymm ?_ (lqNorm_col_le_maxColLqNorm 2 introMatrix ⟨16, by decide⟩)
    rw [maxColLqNorm_le_iff 2 introMatrix (lqNorm_nonneg _ _)]
    intro j
    refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (lqNorm_nonneg _ _) ?_
    by_cases hj15 : j.val < 15
    · rw [introMatrix_col_norm_sq_lt_15 hj15, introMatrix_col16_norm_sq]; norm_num
    · by_cases hj_eq : j.val = 15
      · have hj' : j = ⟨15, by decide⟩ := Fin.ext hj_eq
        rw [hj', introMatrix_col15_norm_sq, introMatrix_col16_norm_sq]; norm_num
      · have hj_lt : j.val < 17 := j.isLt
        have hj' : j = ⟨16, by decide⟩ := Fin.ext (show j.val = 16 by omega)
        rw [hj']
  refine ⟨isLatticeBasis_introMatrix, (isShortestBasis_iff 2 introMatrix _).mpr
    ⟨isLatticeBasis_introMatrix, fun {k'} M' hM' ↦ ?_⟩, lqSuccessiveMin_zero_introMatrix.symm⟩
  obtain ⟨hM'_lin, hM'_span⟩ := (isLatticeBasis_iff M' _).mp hM'
  have h16_mem : introMatrix.col ⟨16, by decide⟩ ∈ colSubmodule M' :=
    hM'_span.symm ▸ colSubmodule_def introMatrix ▸ Submodule.subset_span ⟨⟨16, by decide⟩, rfl⟩
  obtain ⟨c, hc⟩ := (mem_colSubmodule_iff M' _).mp h16_mem
  have hcol_mem : ∀ r : Fin k', ∃ z : Fin 17 → ℤ, z ≠ 0 ∧
      M'.col r = introMatrix *ᵥ (fun j ↦ (z j : ℝ)) := fun r ↦ by
    have hr_mem : M'.col r ∈ colSubmodule introMatrix :=
      hM'_span ▸ colSubmodule_def M' ▸ Submodule.subset_span ⟨r, rfl⟩
    obtain ⟨z, hz⟩ := (mem_colSubmodule_iff introMatrix (M'.col r)).mp hr_mem
    refine ⟨z, fun hz0 ↦ hM'_lin.ne_zero r ?_, hz.symm⟩
    rw [← hz, hz0]; simp only [Pi.zero_apply, Int.cast_zero]
    change introMatrix *ᵥ (0 : Fin 17 → ℝ) = 0; exact Matrix.mulVec_zero introMatrix
  choose z hz0 hcol_eq using hcol_mem
  have hex_ndvd : ∃ r : Fin k', ¬ ((19 : ℤ) ∣ z r ⟨16, by decide⟩) := by
    by_contra h_all; push Not at h_all
    choose t ht using h_all
    have heval := congrFun hc ⟨16, by decide⟩
    rw [Matrix.mulVec, dotProduct] at heval
    have hrow16_lhs : ∑ r : Fin k', M' ⟨16, by decide⟩ r * (c r : ℝ) =
        ((19 * ∑ r : Fin k', c r * t r : ℤ) : ℝ) := by
      have hsum : ∑ r : Fin k', M' ⟨16, by decide⟩ r * (c r : ℝ) =
          ∑ r : Fin k', ((19 * t r : ℤ) : ℝ) * (c r : ℝ) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr16 : M' ⟨16, by decide⟩ r = ((19 * t r : ℤ) : ℝ) := by
          have h := congrFun (hcol_eq r) ⟨16, by decide⟩
          rw [Matrix.col_apply] at h
          rw [h, introMatrix_mulVec_coord_16, ht r]
        rw [hr16]
      rw [hsum]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hrow16_rhs : introMatrix.col ⟨16, by decide⟩ ⟨16, by decide⟩ = 1 := by
      simp [introMatrix, introVec]
    rw [hrow16_lhs, hrow16_rhs] at heval
    have h19 : (19 * ∑ r : Fin k', c r * t r : ℤ) = 1 := by
      exact_mod_cast heval
    omega
  obtain ⟨r₀, hr₀⟩ := hex_ndvd
  have hnorm_ge : lqNorm 2 (introMatrix.col ⟨16, by decide⟩) ≤ lqNorm 2 (M'.col r₀) := by
    rw [hcol_eq r₀]
    refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (lqNorm_nonneg _ _) ?_
    exact (introMatrix_mulVec_norm_lower (z r₀) (hz0 r₀)).2 hr₀
  exact (hmax_intro ▸ hnorm_ge).trans (lqNorm_col_le_maxColLqNorm 2 M' r₀)

end Papers.arxiv_2305_19777
