module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeow Meng Chee, Quoc Tung Le, Hoang Ta, "On
   the Asymptotic Nonnegative Rank of Matrices and its Applications in Information Theory",
   arXiv:2308.07187 (v3), https://arxiv.org/abs/2308.07187v3. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.StrassenDuality
public import Papers.arxiv_2308_07187.SemiringOrder
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Subrank Characterization and Spectral Duality

This module formalizes Section 3.3 ("Asymptotic nonnegative rank and asymptotic nonnegative
subrank") of Chee–Le–Ta (`arXiv:2308.07187v3`):

1. **Induced matching lower bound (`prop:subrankbound`)**:
   `matrixInducedMatchingNumber_le_nonnegSubrank`, proving `γ(A) ≤ Q_+(A)` via `D^{-1/2}`.
2. **Product monotonicity (`prop:ordermatching`)**:
   `matrixInducedMatchingNumber_mul_le`, proving `γ(B * C) ≤ min (γ(B)) (γ(C))`.
3. **Exact subrank characterization (`thm:nonnegative_subrank`)**:
   `nonnegSubrank_eq_matrixInducedMatchingNumber`, proving `Q_+(A) = γ(A)`.
4. **Illustrative example**: `subrankExampleMat`, verifying `¬ IsMatrixInducedMatching` for the
   4-element subset, `IsMatrixInducedMatching` for `{(3, 0), (2, 1)}`, and
   `nonnegSubrank subrankExampleMat = 2`.
5. **Direct-sum additivity and 2-duplication**: `matrixInducedMatchingNumber_directSumMat`,
   `nonnegSubrank_directSum`, `nonnegSubrank_directSum_nsmul`, `asympNonnegRank_two_nsmul`, and
   `asympNonnegSubrank_two_nsmul`.
6. **Asymptotic subrank limit and spectral duality (`thm:duality`)**:
   `tendsto_nonnegSubrank_kronPow_rpow`, `nonnegMatrix_spectral_duality`,
   `asympNonnegRank_eq_sSup_spectrum`, and `asympNonnegSubrank_eq_sInf_spectrum`.

## Main declarations

- `matrixInducedMatchingNumber_le_nonnegSubrank`
- `matrixInducedMatchingNumber_mul_le`
- `nonnegSubrank_eq_matrixInducedMatchingNumber`
- `subrankExampleMat`, `nonnegSubrank_subrankExampleMat`
- `matrixInducedMatchingNumber_directSumMat`, `nonnegSubrank_directSum`,
  `nonnegSubrank_directSum_nsmul`, `asympNonnegRank_two_nsmul`, `asympNonnegSubrank_two_nsmul`
- `idMat_one_le_of_ne_zero`, `tendsto_nonnegSubrank_kronPow_rpow`,
  `nonnegMatrix_spectral_duality`, `asympNonnegRank_eq_sSup_spectrum`,
  `asympNonnegSubrank_eq_sInf_spectrum`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.07187v3`), Section
`\label{sec3:spectrum_nonnegative_matrices}`, Subsection
`\label{subsec: asymptotic_spectrum_matrices}` (Theorem `\label{thm:duality}`, Example,
Theorem `\label{thm:nonnegative_subrank}`, Proposition `\label{prop:subrankbound}`, and
Proposition `\label{prop:ordermatching}`).

## Formalization Notes

None.
-/

public section

open Filter Matrix Set

namespace Papers.arxiv_2308_07187

/-! ### 1. Induced Matching Lower Bound (`prop:subrankbound`) -/

section SubrankBound

/-- Induced matching lower bound on nonnegative subrank (`γ(A) ≤ Q_+(A)`). -/
theorem matrixInducedMatchingNumber_le_nonnegSubrank {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) : matrixInducedMatchingNumber A ≤ nonnegSubrank A := by
  let t := matrixInducedMatchingNumber A
  obtain ⟨Φ, hcard, hΦ⟩ := exists_finset_isMatrixInducedMatching_card_eq hA
  rw [isMatrixInducedMatching_iff] at hΦ
  let e : Fin t ≃ Φ := (Φ.equivFinOfCardEq hcard).symm
  let rIdx : Fin t → Fin m := fun k ↦ (e k).1.1
  let cIdx : Fin t → Fin n := fun k ↦ (e k).1.2
  have hpos : ∀ k : Fin t, 0 < A (rIdx k) (cIdx k) := fun k ↦ hΦ.1 _ (e k).2
  have hcross : ∀ ⦃k l : Fin t⦄, k ≠ l → A (rIdx k) (cIdx l) = 0 := fun k l hkl ↦ by
    have hne : (e k).1 ≠ (e l).1 := fun heq ↦ hkl (e.injective (Subtype.ext heq))
    exact (hΦ.2 (e k).2 (e l).2 hne).1
  have hrInj : Function.Injective rIdx := fun k l hkl ↦ by
    by_contra hne
    have h0 : A (rIdx l) (cIdx l) = 0 := by rw [← hkl]; exact hcross hne
    exact (hpos l).ne' h0
  have hcInj : Function.Injective cIdx := fun k l hkl ↦ by
    by_contra hne
    have h0 : A (rIdx k) (cIdx k) = 0 := by rw [hkl]; exact hcross hne
    exact (hpos k).ne' h0
  let X : Matrix (Fin t) (Fin m) ℝ :=
    Matrix.of fun k i ↦ if i = rIdx k then (Real.sqrt (A (rIdx k) (cIdx k)))⁻¹ else 0
  let Y : Matrix (Fin t) (Fin n) ℝ :=
    Matrix.of fun l j ↦ if j = cIdx l then (Real.sqrt (A (rIdx l) (cIdx l)))⁻¹ else 0
  have hX : X.IsEntrywiseNonneg := fun k i ↦ by
    dsimp only [X, Matrix.of_apply]; split_ifs
    · exact inv_nonneg.mpr (Real.sqrt_nonneg _)
    · exact le_rfl
  have hY : Y.IsEntrywiseNonneg := fun l j ↦ by
    dsimp only [Y, Matrix.of_apply]; split_ifs
    · exact inv_nonneg.mpr (Real.sqrt_nonneg _)
    · exact le_rfl
  refine (le_nonnegSubrank_iff hA).mpr ⟨X, Y, hX, hY, ?_⟩
  ext k l
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have hL : ∀ j : Fin n, (∑ i : Fin m, X k i * A i j) =
      (Real.sqrt (A (rIdx k) (cIdx k)))⁻¹ * A (rIdx k) j := fun j ↦ by
    have hterm : ∀ i : Fin m, X k i * A i j =
        if i = rIdx k then (Real.sqrt (A (rIdx k) (cIdx k)))⁻¹ * A (rIdx k) j else 0 :=
      fun i ↦ by
        dsimp only [X, Matrix.of_apply]
        split_ifs with hi
        · subst hi; rfl
        · simp
    simp [hterm]
  simp_rw [hL]
  have hR : ∀ j : Fin n,
      (Real.sqrt (A (rIdx k) (cIdx k)))⁻¹ * A (rIdx k) j * Y l j =
        if j = cIdx l then (Real.sqrt (A (rIdx k) (cIdx k)))⁻¹ * A (rIdx k) (cIdx l) *
          (Real.sqrt (A (rIdx l) (cIdx l)))⁻¹ else 0 := fun j ↦ by
    dsimp only [Y, Matrix.of_apply]
    split_ifs with hj
    · subst hj; rfl
    · simp
  simp_rw [hR]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hkl : k = l
  · subst hkl
    have hsq : Real.sqrt (A (rIdx k) (cIdx k)) ≠ 0 := (Real.sqrt_pos.mpr (hpos k)).ne'
    calc
      (1 : Matrix (Fin t) (Fin t) ℝ) k k = 1 := Matrix.one_apply_eq k
      _ = (Real.sqrt (A (rIdx k) (cIdx k)))⁻¹ *
            (Real.sqrt (A (rIdx k) (cIdx k)) * Real.sqrt (A (rIdx k) (cIdx k))) *
            (Real.sqrt (A (rIdx k) (cIdx k)))⁻¹ := by
          field_simp [hsq]
      _ = (Real.sqrt (A (rIdx k) (cIdx k)))⁻¹ * A (rIdx k) (cIdx k) *
            (Real.sqrt (A (rIdx k) (cIdx k)))⁻¹ := by
          rw [Real.mul_self_sqrt (hpos k).le]
  · simp [Matrix.one_apply_ne hkl, hcross hkl]

end SubrankBound

/-! ### 2. Product Monotonicity for Induced Matching Number (`prop:ordermatching`) -/

section OrderMatching

/-- Product monotonicity of matrix induced matching number:
`γ(B * C) ≤ min (γ(B)) (γ(C))` for entrywise nonnegative matrices `B, C`. -/
theorem matrixInducedMatchingNumber_mul_le {m k n : ℕ} {B : Matrix (Fin m) (Fin k) ℝ}
    {C : Matrix (Fin k) (Fin n) ℝ} (hB : B.IsEntrywiseNonneg) (hC : C.IsEntrywiseNonneg) :
    matrixInducedMatchingNumber (B * C) ≤
      min (matrixInducedMatchingNumber B) (matrixInducedMatchingNumber C) := by
  obtain ⟨Φ, hcard, hΦ⟩ :=
    exists_finset_isMatrixInducedMatching_card_eq (hB.mul hC)
  rw [isMatrixInducedMatching_iff] at hΦ
  have hpick : ∀ p : Φ, ∃ r : Fin k, 0 < B p.1.1 r ∧ 0 < C r p.1.2 := fun p ↦ by
    by_contra! hall
    have hsum : (B * C) p.1.1 p.1.2 ≤ 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_nonpos fun r _ ↦ ?_
      by_cases hBr : 0 < B p.1.1 r
      · have hCr : C r p.1.2 = 0 := le_antisymm (hall r hBr) (hC r p.1.2)
        simp [hCr]
      · have hB0 : B p.1.1 r = 0 := le_antisymm (not_lt.mp hBr) (hB p.1.1 r)
        simp [hB0]
    exact not_lt_of_ge hsum (hΦ.1 p.1 p.2)
  choose κ hκB hκC using hpick
  have hzeroB : ∀ ⦃p q : Φ⦄, p ≠ q → B p.1.1 (κ q) = 0 := fun p q hpq ↦ by
    have hne : (p : Fin m × Fin n) ≠ q := fun heq ↦ hpq (Subtype.ext heq)
    have hBC0 : (B * C) p.1.1 q.1.2 = 0 := (hΦ.2 p.2 q.2 hne).1
    have hle : B p.1.1 (κ q) * C (κ q) q.1.2 ≤ (B * C) p.1.1 q.1.2 := by
      rw [Matrix.mul_apply]
      exact Finset.single_le_sum (fun r _ ↦ mul_nonneg (hB _ r) (hC r _)) (Finset.mem_univ (κ q))
    have hprod0 : B p.1.1 (κ q) * C (κ q) q.1.2 = 0 :=
      le_antisymm (hBC0 ▸ hle) (mul_nonneg (hB _ _) (hC _ _))
    exact (mul_eq_zero.mp hprod0).resolve_right (hκC q).ne'
  have hzeroC : ∀ ⦃p q : Φ⦄, p ≠ q → C (κ q) p.1.2 = 0 := fun p q hpq ↦ by
    have hne : (p : Fin m × Fin n) ≠ q := fun heq ↦ hpq (Subtype.ext heq)
    have hBC0 : (B * C) q.1.1 p.1.2 = 0 := (hΦ.2 q.2 p.2 hne.symm).1
    have hle : B q.1.1 (κ q) * C (κ q) p.1.2 ≤ (B * C) q.1.1 p.1.2 := by
      rw [Matrix.mul_apply]
      exact Finset.single_le_sum (fun r _ ↦ mul_nonneg (hB _ r) (hC r _)) (Finset.mem_univ (κ q))
    have hprod0 : B q.1.1 (κ q) * C (κ q) p.1.2 = 0 :=
      le_antisymm (hBC0 ▸ hle) (mul_nonneg (hB _ _) (hC _ _))
    exact (mul_eq_zero.mp hprod0).resolve_left (hκB q).ne'
  have hleB : matrixInducedMatchingNumber (B * C) ≤ matrixInducedMatchingNumber B := by
    let fB : Φ → Fin m × Fin k := fun p ↦ (p.1.1, κ p)
    have hfB : Function.Injective fB := fun p q heq ↦ by
      by_contra hpq
      have h0 : B p.1.1 (κ q) = 0 := hzeroB hpq
      have hfst : p.1.1 = q.1.1 := (Prod.ext_iff.mp heq).1
      have h1 : B p.1.1 (κ q) = B q.1.1 (κ q) := by rw [hfst]
      exact (hκB q).ne' (h1.symm.trans h0)
    let ΦB : Finset (Fin m × Fin k) := Φ.attach.image fB
    have hΦB_match : IsMatrixInducedMatching B (ΦB : Set (Fin m × Fin k)) := by
      rw [isMatrixInducedMatching_iff]
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨p, -, rfl⟩
        exact hκB p
      · intro x y hx hy hne
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨p, -, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨q, -, rfl⟩
        have hpq : p ≠ q := fun heq ↦ hne (congrArg fB heq)
        exact ⟨hzeroB hpq, hzeroB hpq.symm⟩
    have hcardB : ΦB.card = matrixInducedMatchingNumber (B * C) := by
      rw [Finset.card_image_of_injective _ hfB, Finset.card_attach, hcard]
    rw [← hcardB]
    exact hΦB_match.card_le_matrixInducedMatchingNumber hB
  have hleC : matrixInducedMatchingNumber (B * C) ≤ matrixInducedMatchingNumber C := by
    let fC : Φ → Fin k × Fin n := fun p ↦ (κ p, p.1.2)
    have hfC : Function.Injective fC := fun p q heq ↦ by
      by_contra hpq
      have h0 : C (κ q) p.1.2 = 0 := hzeroC hpq
      have hsnd : p.1.2 = q.1.2 := (Prod.ext_iff.mp heq).2
      have h1 : C (κ q) p.1.2 = C (κ q) q.1.2 := by rw [hsnd]
      exact (hκC q).ne' (h1.symm.trans h0)
    let ΦC : Finset (Fin k × Fin n) := Φ.attach.image fC
    have hΦC_match : IsMatrixInducedMatching C (ΦC : Set (Fin k × Fin n)) := by
      rw [isMatrixInducedMatching_iff]
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨p, -, rfl⟩
        exact hκC p
      · intro x y hx hy hne
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨p, -, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨q, -, rfl⟩
        have hpq : p ≠ q := fun heq ↦ hne (congrArg fC heq)
        exact ⟨hzeroC hpq.symm, hzeroC hpq⟩
    have hcardC : ΦC.card = matrixInducedMatchingNumber (B * C) := by
      rw [Finset.card_image_of_injective _ hfC, Finset.card_attach, hcard]
    rw [← hcardC]
    exact hΦC_match.card_le_matrixInducedMatchingNumber hC
  exact le_min hleB hleC

end OrderMatching

/-! ### 3. Exact Subrank Characterization (`thm:nonnegative_subrank`) -/

section ExactCharacterization

@[simp] theorem matrixInducedMatchingNumber_one (n : ℕ) :
    matrixInducedMatchingNumber (1 : Matrix (Fin n) (Fin n) ℝ) = n := by
  apply le_antisymm
  · simpa using matrixInducedMatchingNumber_le_nonnegSubrank
      (Matrix.isEntrywiseNonneg_one (n := Fin n) (R := ℝ))
  · let Φ : Finset (Fin n × Fin n) := Finset.univ.image fun i : Fin n ↦ (i, i)
    have hΦ : IsMatrixInducedMatching (1 : Matrix (Fin n) (Fin n) ℝ)
        (Φ : Set (Fin n × Fin n)) := by
      rw [isMatrixInducedMatching_iff]
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, -, rfl⟩
        simp
      · intro x y hx hy hne
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, -, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨j, -, rfl⟩
        have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
        simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij.symm]
    have hcard : Φ.card = n := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
        Finset.card_univ, Fintype.card_fin]
    calc
      n = Φ.card := hcard.symm
      _ ≤ matrixInducedMatchingNumber (1 : Matrix (Fin n) (Fin n) ℝ) :=
        hΦ.card_le_matrixInducedMatchingNumber Matrix.isEntrywiseNonneg_one

@[simp] theorem matrixInducedMatchingNumber_zero (m n : ℕ) :
    matrixInducedMatchingNumber (0 : Matrix (Fin m) (Fin n) ℝ) = 0 :=
  Nat.eq_zero_of_le_zero <| by
    simpa using matrixInducedMatchingNumber_le_nonnegSubrank
      (Matrix.isEntrywiseNonneg_zero (m := Fin m) (n := Fin n) (R := ℝ))

/-- Exact combinatorial characterization of nonnegative subrank:
for every entrywise nonnegative matrix `A`, `Q_+(A) = γ(A)`. -/
theorem nonnegSubrank_eq_matrixInducedMatchingNumber {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) : nonnegSubrank A = matrixInducedMatchingNumber A := by
  apply le_antisymm _ (matrixInducedMatchingNumber_le_nonnegSubrank hA)
  obtain ⟨X, Y, hX, hY, hEq⟩ := (le_nonnegSubrank_iff hA).mp le_rfl
  calc
    nonnegSubrank A
        = matrixInducedMatchingNumber (1 : Matrix (Fin (nonnegSubrank A))
            (Fin (nonnegSubrank A)) ℝ) := (matrixInducedMatchingNumber_one _).symm
    _ = matrixInducedMatchingNumber ((X * A) * Yᵀ) := by rw [hEq]
    _ ≤ matrixInducedMatchingNumber (X * A) :=
        (matrixInducedMatchingNumber_mul_le (hX.mul hA) hY.transpose).trans (min_le_left _ _)
    _ ≤ matrixInducedMatchingNumber A :=
        (matrixInducedMatchingNumber_mul_le hX hA).trans (min_le_right _ _)

end ExactCharacterization

/-! ### 4. Example (`subrankExampleMat`) -/

section Example

/-- The `4 × 4` nonnegative matrix example from Section 3.3 of `arXiv:2308.07187v3`. -/
def subrankExampleMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 0 | 3, 2 | 3, 3 => 1
    | _, _ => 0

/-- Definitional expansion of `subrankExampleMat`. -/
theorem subrankExampleMat_def :
    subrankExampleMat = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 0 | 3, 2 | 3, 3 => 1
      | _, _ => 0 := by rfl

/-- `subrankExampleMat` is entrywise nonnegative. -/
theorem subrankExampleMat_nonneg : subrankExampleMat.IsEntrywiseNonneg := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [subrankExampleMat_def]

/-- In 0-indexed coordinates, `{(0, 0), (1, 2), (2, 1), (3, 3)}` is not an induced matching of
`subrankExampleMat` because `subrankExampleMat 1 0 = 1 ≠ 0`. -/
theorem not_isMatrixInducedMatching_subrankExampleMat :
    ¬ IsMatrixInducedMatching subrankExampleMat
      ({(0, 0), (1, 2), (2, 1), (3, 3)} : Set (Fin 4 × Fin 4)) := by
  rw [isMatrixInducedMatching_iff]
  intro ⟨_, hcross⟩
  have h10 := (hcross (by simp) (by simp) (by decide : ((0 : Fin 4), (0 : Fin 4)) ≠ (1, 2))).2
  simp [subrankExampleMat_def] at h10

/-- In 0-indexed coordinates, `{(3, 0), (2, 1)}` (1-indexed `{(4, 1), (3, 2)}`) is an induced
matching of `subrankExampleMat`. -/
theorem isMatrixInducedMatching_subrankExampleMat :
    IsMatrixInducedMatching subrankExampleMat
      ({(3, 0), (2, 1)} : Set (Fin 4 × Fin 4)) := by
  rw [isMatrixInducedMatching_iff, subrankExampleMat_def]
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases hp with rfl | rfl <;> simp
  · intro p q hp hq hne
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact absurd rfl hne
    · constructor <;> simp
    · constructor <;> simp
    · exact absurd rfl hne

/-- The nonnegative subrank of `subrankExampleMat` equals `2`. -/
theorem nonnegSubrank_subrankExampleMat : nonnegSubrank subrankExampleMat = 2 := by
  rw [nonnegSubrank_eq_matrixInducedMatchingNumber subrankExampleMat_nonneg]
  apply le_antisymm
  · rw [matrixInducedMatchingNumber_le_iff subrankExampleMat_nonneg]
    intro Φ hΦ
    rw [isMatrixInducedMatching_iff] at hΦ
    have hpos : ∀ p ∈ Φ, 0 < subrankExampleMat p.1 p.2 := hΦ.1
    have hcross : ∀ ⦃p q : Fin 4 × Fin 4⦄, p ∈ Φ → q ∈ Φ → p ≠ q →
        subrankExampleMat p.1 q.2 = 0 ∧ subrankExampleMat q.1 p.2 = 0 := hΦ.2
    have hrow : ∀ r : Fin 4,
        (Φ.filter fun p : Fin 4 × Fin 4 ↦ p.1 = r).card ≤ 1 := fun r ↦ by
      rw [Finset.card_le_one]
      intro p hp q hq
      rcases Finset.mem_filter.mp hp with ⟨hpΦ, hpr⟩
      rcases Finset.mem_filter.mp hq with ⟨hqΦ, hqr⟩
      by_contra hpq
      have h0 := (hcross hpΦ hqΦ hpq).1
      rw [hpr, ← hqr] at h0
      exact (hpos q hqΦ).ne' h0
    have h13_aux : ∀ p q : Fin 4 × Fin 4, p ∈ Φ → q ∈ Φ → p.1 = 1 → q.1 = 3 → False := by
      intro p q hpΦ hqΦ hp1 hq3
      have hpq : p ≠ q := fun heq ↦ by rw [heq, hq3] at hp1; cases hp1
      have h0 : subrankExampleMat 3 p.2 = 0 := by
        simpa [hq3] using (hcross hpΦ hqΦ hpq).2
      have hp_pos : 0 < subrankExampleMat 1 p.2 := by simpa [hp1] using hpos p hpΦ
      rw [subrankExampleMat_def] at h0 hp_pos
      rcases p with ⟨_, pj⟩
      fin_cases pj <;> first | (simp at h0; done) | simp at hp_pos
    have h13 : (Φ.filter fun p : Fin 4 × Fin 4 ↦ p.1 = 1 ∨ p.1 = 3).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p hp q hq
      rcases Finset.mem_filter.mp hp with ⟨hpΦ, hp13⟩
      rcases Finset.mem_filter.mp hq with ⟨hqΦ, hq13⟩
      by_contra hpq
      rcases hp13 with hp1 | hp3 <;> rcases hq13 with hq1 | hq3
      · have h0 := (hcross hpΦ hqΦ hpq).1
        rw [hp1, ← hq1] at h0
        exact (hpos q hqΦ).ne' h0
      · exact h13_aux p q hpΦ hqΦ hp1 hq3
      · exact h13_aux q p hqΦ hpΦ hq1 hp3
      · have h0 := (hcross hpΦ hqΦ hpq).1
        rw [hp3, ← hq3] at h0
        exact (hpos q hqΦ).ne' h0
    have h00_block : (0, 0) ∈ Φ →
        (Φ.filter fun p : Fin 4 × Fin 4 ↦ p.1 = 1 ∨ p.1 = 3) = ∅ := fun h00 ↦ by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpΦ, hp13⟩
      have hne : ((0 : Fin 4), (0 : Fin 4)) ≠ p := by rintro rfl; simp at hp13
      have h0 : subrankExampleMat p.1 0 = 0 := (hcross h00 hpΦ hne).2
      rw [subrankExampleMat_def] at h0
      rcases hp13 with hp1 | hp3
      · rw [hp1] at h0; simp at h0
      · rw [hp3] at h0; simp at h0
    have h02_block : (0, 1) ∈ Φ → (Φ.filter fun p : Fin 4 × Fin 4 ↦ p.1 = 2) = ∅ :=
      fun h01 ↦ by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpΦ, hp2⟩
        have hne : ((0 : Fin 4), (1 : Fin 4)) ≠ p := by rintro rfl; simp at hp2
        have h0 : subrankExampleMat 2 1 = 0 := by
          simpa [hp2] using (hcross h01 hpΦ hne).2
        simp [subrankExampleMat_def] at h0
    let Φ0 := Φ.filter fun p : Fin 4 × Fin 4 ↦ p.1 = 0
    let Φ2 := Φ.filter fun p : Fin 4 × Fin 4 ↦ p.1 = 2
    let Φ13 := Φ.filter fun p : Fin 4 × Fin 4 ↦ p.1 = 1 ∨ p.1 = 3
    have hpart : Φ.card = Φ0.card + Φ2.card + Φ13.card := by
      have hunion : Φ = Φ0 ∪ Φ2 ∪ Φ13 := by
        ext ⟨i, j⟩
        simp only [Φ0, Φ2, Φ13, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro h
          fin_cases i
          · exact Or.inl (Or.inl ⟨h, rfl⟩)
          · exact Or.inr ⟨h, Or.inl rfl⟩
          · exact Or.inl (Or.inr ⟨h, rfl⟩)
          · exact Or.inr ⟨h, Or.inr rfl⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have hd02 : Disjoint Φ0 Φ2 := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ by
        rw [h1] at h2; simp at h2
      have hd0213 : Disjoint (Φ0 ∪ Φ2) Φ13 := by
        rw [Finset.disjoint_left]
        intro p hp02 hp13
        rcases (Finset.mem_filter.mp hp13).2 with h1 | h3
        · rcases Finset.mem_union.mp hp02 with h0 | h2
          · rw [(Finset.mem_filter.mp h0).2] at h1; simp at h1
          · rw [(Finset.mem_filter.mp h2).2] at h1; simp at h1
        · rcases Finset.mem_union.mp hp02 with h0 | h2
          · rw [(Finset.mem_filter.mp h0).2] at h3; simp at h3
          · rw [(Finset.mem_filter.mp h2).2] at h3; simp at h3
      rw [hunion, Finset.card_union_of_disjoint hd0213, Finset.card_union_of_disjoint hd02]
    rw [hpart]
    by_cases h0ne : Φ0 = ∅
    · have h0c : Φ0.card = 0 := by rw [h0ne, Finset.card_empty]
      have h2c : Φ2.card ≤ 1 := hrow 2
      have h13c : Φ13.card ≤ 1 := h13
      omega
    · obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr h0ne
      rcases Finset.mem_filter.mp hp0 with ⟨hp0Φ, hp0r⟩
      have hp0_pos := hpos p0 hp0Φ
      rw [subrankExampleMat_def] at hp0_pos
      rcases p0 with ⟨p0i, p0j⟩
      dsimp only at hp0r; subst hp0r
      fin_cases p0j
      · have h00c : Φ0.card ≤ 1 := hrow 0
        have h2c : Φ2.card ≤ 1 := hrow 2
        have h13e : Φ13 = ∅ := h00_block hp0Φ
        rw [h13e, Finset.card_empty]; omega
      · have h01c : Φ0.card ≤ 1 := hrow 0
        have h2e : Φ2 = ∅ := h02_block hp0Φ
        have h13c : Φ13.card ≤ 1 := h13
        rw [h2e, Finset.card_empty]; omega
      · simp at hp0_pos
      · simp at hp0_pos
  · let Φ₀ : Finset (Fin 4 × Fin 4) := {(3, 0), (2, 1)}
    have hΦ₀ : IsMatrixInducedMatching subrankExampleMat (Φ₀ : Set (Fin 4 × Fin 4)) := by
      simpa [Φ₀] using isMatrixInducedMatching_subrankExampleMat
    have hcard : Φ₀.card = 2 := by decide
    rw [← hcard]
    exact hΦ₀.card_le_matrixInducedMatchingNumber subrankExampleMat_nonneg

end Example

/-! ### 5. Direct-Sum Additivity and Two-Fold Duplication -/

section DirectSumAndScaling

/-- Additivity of `matrixInducedMatchingNumber` under block direct sum:
`γ(X ⊕ Y) = γ(X) + γ(Y)`. -/
theorem matrixInducedMatchingNumber_directSumMat {m₁ n₁ m₂ n₂ : ℕ}
    {X : Matrix (Fin m₁) (Fin n₁) ℝ} {Y : Matrix (Fin m₂) (Fin n₂) ℝ}
    (hX : X.IsEntrywiseNonneg) (hY : Y.IsEntrywiseNonneg) :
    matrixInducedMatchingNumber (directSumMat X Y) =
      matrixInducedMatchingNumber X + matrixInducedMatchingNumber Y := by
  apply le_antisymm
  · obtain ⟨Φ, hcard, hΦ⟩ :=
      exists_finset_isMatrixInducedMatching_card_eq (directSumMat_nonneg hX hY)
    rw [isMatrixInducedMatching_iff] at hΦ
    let f₁ : Fin m₁ × Fin n₁ → Fin (m₁ + m₂) × Fin (n₁ + n₂) :=
      fun q ↦ (Fin.castAdd m₂ q.1, Fin.castAdd n₂ q.2)
    let f₂ : Fin m₂ × Fin n₂ → Fin (m₁ + m₂) × Fin (n₁ + n₂) :=
      fun q ↦ (Fin.natAdd m₁ q.1, Fin.natAdd n₁ q.2)
    let Φ₁ : Finset (Fin m₁ × Fin n₁) := Finset.univ.filter fun q ↦ f₁ q ∈ Φ
    let Φ₂ : Finset (Fin m₂ × Fin n₂) := Finset.univ.filter fun q ↦ f₂ q ∈ Φ
    have hΦ₁ : IsMatrixInducedMatching X (Φ₁ : Set (Fin m₁ × Fin n₁)) := by
      rw [isMatrixInducedMatching_iff]
      refine ⟨fun q hq ↦ ?_, fun p q hp hq hpq ↦ ?_⟩
      · have hp := hΦ.1 (f₁ q) (Finset.mem_filter.mp hq).2
        simpa [f₁] using hp
      · have hne : f₁ p ≠ f₁ q := fun heq ↦ hpq <| Prod.ext
          (Fin.castAdd_injective m₁ m₂ (Prod.ext_iff.mp heq).1)
          (Fin.castAdd_injective n₁ n₂ (Prod.ext_iff.mp heq).2)
        have h0 := hΦ.2 (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hne
        simpa [f₁] using h0
    have hΦ₂ : IsMatrixInducedMatching Y (Φ₂ : Set (Fin m₂ × Fin n₂)) := by
      rw [isMatrixInducedMatching_iff]
      refine ⟨fun q hq ↦ ?_, fun p q hp hq hpq ↦ ?_⟩
      · have hp := hΦ.1 (f₂ q) (Finset.mem_filter.mp hq).2
        simpa [f₂] using hp
      · have hne : f₂ p ≠ f₂ q := fun heq ↦ hpq <| Prod.ext
          (Fin.natAdd_injective m₂ m₁ (Prod.ext_iff.mp heq).1)
          (Fin.natAdd_injective n₂ n₁ (Prod.ext_iff.mp heq).2)
        have h0 := hΦ.2 (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hne
        simpa [f₂] using h0
    have hsub : Φ ⊆ Φ₁.image f₁ ∪ Φ₂.image f₂ := by
      intro p hp
      have hpos := hΦ.1 p hp
      rcases hsi : finSumFinEquiv.symm p.1 with i₁ | i₂ <;>
        rcases hsj : finSumFinEquiv.symm p.2 with j₁ | j₂
      · have hi : p.1 = Fin.castAdd m₂ i₁ := by
          rw [← finSumFinEquiv_apply_left i₁, ← hsi, finSumFinEquiv.apply_symm_apply]
        have hj : p.2 = Fin.castAdd n₂ j₁ := by
          rw [← finSumFinEquiv_apply_left j₁, ← hsj, finSumFinEquiv.apply_symm_apply]
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i₁, j₁), ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change (Fin.castAdd m₂ i₁, Fin.castAdd n₂ j₁) ∈ Φ; rwa [← hi, ← hj]⟩
        · exact Prod.ext hi.symm hj.symm
      · exfalso
        have hi : p.1 = Fin.castAdd m₂ i₁ := by
          rw [← finSumFinEquiv_apply_left i₁, ← hsi, finSumFinEquiv.apply_symm_apply]
        have hj : p.2 = Fin.natAdd n₁ j₂ := by
          rw [← finSumFinEquiv_apply_right j₂, ← hsj, finSumFinEquiv.apply_symm_apply]
        rw [hi, hj, directSumMat_castAdd_natAdd] at hpos
        exact lt_irrefl 0 hpos
      · exfalso
        have hi : p.1 = Fin.natAdd m₁ i₂ := by
          rw [← finSumFinEquiv_apply_right i₂, ← hsi, finSumFinEquiv.apply_symm_apply]
        have hj : p.2 = Fin.castAdd n₂ j₁ := by
          rw [← finSumFinEquiv_apply_left j₁, ← hsj, finSumFinEquiv.apply_symm_apply]
        rw [hi, hj, directSumMat_natAdd_castAdd] at hpos
        exact lt_irrefl 0 hpos
      · have hi : p.1 = Fin.natAdd m₁ i₂ := by
          rw [← finSumFinEquiv_apply_right i₂, ← hsi, finSumFinEquiv.apply_symm_apply]
        have hj : p.2 = Fin.natAdd n₁ j₂ := by
          rw [← finSumFinEquiv_apply_right j₂, ← hsj, finSumFinEquiv.apply_symm_apply]
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i₂, j₂), ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change (Fin.natAdd m₁ i₂, Fin.natAdd n₁ j₂) ∈ Φ; rwa [← hi, ← hj]⟩
        · exact Prod.ext hi.symm hj.symm
    calc
      matrixInducedMatchingNumber (directSumMat X Y)
          = Φ.card := hcard.symm
      _ ≤ (Φ₁.image f₁ ∪ Φ₂.image f₂).card := Finset.card_le_card hsub
      _ ≤ (Φ₁.image f₁).card + (Φ₂.image f₂).card := Finset.card_union_le _ _
      _ ≤ Φ₁.card + Φ₂.card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ matrixInducedMatchingNumber X + matrixInducedMatchingNumber Y :=
          Nat.add_le_add (hΦ₁.card_le_matrixInducedMatchingNumber hX)
            (hΦ₂.card_le_matrixInducedMatchingNumber hY)
  · obtain ⟨Φ₁, hcard₁, hΦ₁⟩ := exists_finset_isMatrixInducedMatching_card_eq hX
    obtain ⟨Φ₂, hcard₂, hΦ₂⟩ := exists_finset_isMatrixInducedMatching_card_eq hY
    rw [isMatrixInducedMatching_iff] at hΦ₁ hΦ₂
    let f₁ : Fin m₁ × Fin n₁ → Fin (m₁ + m₂) × Fin (n₁ + n₂) :=
      fun q ↦ (Fin.castAdd m₂ q.1, Fin.castAdd n₂ q.2)
    let f₂ : Fin m₂ × Fin n₂ → Fin (m₁ + m₂) × Fin (n₁ + n₂) :=
      fun q ↦ (Fin.natAdd m₁ q.1, Fin.natAdd n₁ q.2)
    have hf₁ : Function.Injective f₁ := fun p q heq ↦ Prod.ext
      (Fin.castAdd_injective m₁ m₂ (Prod.ext_iff.mp heq).1)
      (Fin.castAdd_injective n₁ n₂ (Prod.ext_iff.mp heq).2)
    have hf₂ : Function.Injective f₂ := fun p q heq ↦ Prod.ext
      (Fin.natAdd_injective m₂ m₁ (Prod.ext_iff.mp heq).1)
      (Fin.natAdd_injective n₂ n₁ (Prod.ext_iff.mp heq).2)
    have hdisj : Disjoint (Φ₁.image f₁) (Φ₂.image f₂) := by
      rw [Finset.disjoint_left]
      rintro _ hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨p, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨q, _, heq⟩
      have hfst := congrArg (fun x : Fin (m₁ + m₂) × Fin (n₁ + n₂) ↦ x.1.1) heq
      dsimp only [f₁, f₂, Fin.val_castAdd, Fin.val_natAdd] at hfst
      have := p.1.isLt; omega
    have hΦ_union : IsMatrixInducedMatching (directSumMat X Y)
        ((Φ₁.image f₁ ∪ Φ₂.image f₂ : Finset _) : Set (Fin (m₁ + m₂) × Fin (n₁ + n₂))) := by
      rw [isMatrixInducedMatching_iff]
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hp₁ | hp₂
        · rcases Finset.mem_image.mp hp₁ with ⟨p, hpΦ, rfl⟩
          simpa [f₁] using hΦ₁.1 p hpΦ
        · rcases Finset.mem_image.mp hp₂ with ⟨q, hqΦ, rfl⟩
          simpa [f₂] using hΦ₂.1 q hqΦ
      · intro x y hx hy hne
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hp₁ | hp₂ <;>
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hq₁ | hq₂
        · rcases Finset.mem_image.mp hp₁ with ⟨p, hpΦ, rfl⟩
          rcases Finset.mem_image.mp hq₁ with ⟨q, hqΦ, rfl⟩
          have hpq : p ≠ q := fun heq ↦ hne (congrArg f₁ heq)
          simpa [f₁] using hΦ₁.2 hpΦ hqΦ hpq
        · rcases Finset.mem_image.mp hp₁ with ⟨p, _, rfl⟩
          rcases Finset.mem_image.mp hq₂ with ⟨q, _, rfl⟩
          simp [f₁, f₂]
        · rcases Finset.mem_image.mp hp₂ with ⟨p, _, rfl⟩
          rcases Finset.mem_image.mp hq₁ with ⟨q, _, rfl⟩
          simp [f₁, f₂]
        · rcases Finset.mem_image.mp hp₂ with ⟨p, hpΦ, rfl⟩
          rcases Finset.mem_image.mp hq₂ with ⟨q, hqΦ, rfl⟩
          have hpq : p ≠ q := fun heq ↦ hne (congrArg f₂ heq)
          simpa [f₂] using hΦ₂.2 hpΦ hqΦ hpq
    calc
      matrixInducedMatchingNumber X + matrixInducedMatchingNumber Y
          = Φ₁.card + Φ₂.card := by rw [hcard₁, hcard₂]
      _ = (Φ₁.image f₁).card + (Φ₂.image f₂).card := by
          rw [Finset.card_image_of_injective _ hf₁, Finset.card_image_of_injective _ hf₂]
      _ = (Φ₁.image f₁ ∪ Φ₂.image f₂).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ matrixInducedMatchingNumber (directSumMat X Y) :=
          hΦ_union.card_le_matrixInducedMatchingNumber (directSumMat_nonneg hX hY)

/-- Additivity of `nonnegSubrank` under `NonnegMatrix.directSum`. -/
theorem nonnegSubrank_directSum (A B : NonnegMatrix) :
    nonnegSubrank (A ⊕ₘ B).val = nonnegSubrank A.val + nonnegSubrank B.val := by
  rw [nonnegSubrank_eq_matrixInducedMatchingNumber (A ⊕ₘ B).nonneg,
    nonnegSubrank_eq_matrixInducedMatchingNumber A.nonneg,
    nonnegSubrank_eq_matrixInducedMatchingNumber B.nonneg]
  exact matrixInducedMatchingNumber_directSumMat A.nonneg B.nonneg

/-- Additivity of `Order.semiringSubrank` on `NonnegMatrixQuot`. -/
theorem semiringSubrank_add (x y : NonnegMatrixQuot) :
    Order.semiringSubrank (x + y) = Order.semiringSubrank x + Order.semiringSubrank y := by
  rcases NonnegMatrixQuot.exists_rep x with ⟨A, rfl⟩
  rcases NonnegMatrixQuot.exists_rep y with ⟨B, rfl⟩
  rw [← toQuot_directSum, semiringSubrank_toQuot, semiringSubrank_toQuot, semiringSubrank_toQuot,
    nonnegSubrank_directSum]

/-- `Order.semiringSubrank (k • toQuot A) = k * nonnegSubrank A.val`. -/
theorem nonnegSubrank_directSum_nsmul (A : NonnegMatrix) (k : ℕ) :
    Order.semiringSubrank (k • toQuot A) = k * nonnegSubrank A.val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, semiringSubrank_add, ih, semiringSubrank_toQuot]
    ring

private lemma two_nsmul_pow_eq (x : NonnegMatrixQuot) (k : ℕ) :
    (x + x) ^ k = (2 ^ k) • (x ^ k) := by
  rw [← two_nsmul, nsmul_eq_mul, mul_pow, ← Nat.cast_pow, nsmul_eq_mul]

private lemma rpow_two_pow_mul {r : ℕ} {k : ℕ} (hk : 1 ≤ k) :
    (((2 ^ k * r : ℕ) : ℝ)) ^ (k : ℝ)⁻¹ = 2 * ((r : ℝ) ^ (k : ℝ)⁻¹) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hcast : ((2 ^ k * r : ℕ) : ℝ) = (2 : ℝ) ^ k * (r : ℝ) := by push_cast; rfl
  rw [hcast, Real.mul_rpow (pow_nonneg zero_le_two k) (Nat.cast_nonneg r),
    ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
    mul_inv_cancel₀ hk_pos.ne', Real.rpow_one]

/-- Doubling a matrix under direct sum doubles its asymptotic nonnegative rank:
`R̃_+(A ⊕ A) = 2 * R̃_+(A)`. -/
theorem asympNonnegRank_two_nsmul (A : NonnegMatrix) :
    asympNonnegRank (A ⊕ₘ A) = 2 * asympNonnegRank A := by
  rw [← asymptoticSemiringRank_toQuot, ← asymptoticSemiringRank_toQuot, toQuot_directSum,
    Order.asymptoticSemiringRank_def, Order.asymptoticSemiringRank_def]
  have heq : ((fun k : ℕ ↦ (Order.semiringRank ((toQuot A + toQuot A) ^ k) : ℝ) ^
      (k : ℝ)⁻¹) '' Set.Ici 1) =
      (fun z : ℝ ↦ 2 * z) ''
        ((fun k : ℕ ↦ (Order.semiringRank ((toQuot A) ^ k) : ℝ) ^ (k : ℝ)⁻¹) '' Set.Ici 1) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ici]
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨(Order.semiringRank ((toQuot A) ^ k) : ℝ) ^ (k : ℝ)⁻¹, ⟨k, hk, rfl⟩, ?_⟩
      rw [two_nsmul_pow_eq, ← toQuot_kronPow, nonnegRank_directSum_nsmul,
        semiringRank_toQuot, rpow_two_pow_mul hk]
    · rintro ⟨z, ⟨k, hk, rfl⟩, rfl⟩
      refine ⟨k, hk, ?_⟩
      rw [two_nsmul_pow_eq, ← toQuot_kronPow, nonnegRank_directSum_nsmul,
        semiringRank_toQuot, rpow_two_pow_mul hk]
  rw [heq]
  let S : Set ℝ :=
    (fun k : ℕ ↦ (Order.semiringRank ((toQuot A) ^ k) : ℝ) ^ (k : ℝ)⁻¹) '' Set.Ici 1
  have hSne : S.Nonempty := ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
  have hSbdd : BddBelow S :=
    ⟨0, by rintro _ ⟨k, -, rfl⟩; exact Real.rpow_nonneg (Nat.cast_nonneg _) _⟩
  have h2Sbdd : BddBelow ((fun z : ℝ ↦ 2 * z) '' S) :=
    ⟨0, by
      rintro _ ⟨w, ⟨k, -, rfl⟩, rfl⟩
      exact mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩
  apply le_antisymm
  · have hhalf : sInf ((fun z : ℝ ↦ 2 * z) '' S) * 2⁻¹ ≤ sInf S := by
      refine le_csInf hSne fun z hz ↦ ?_
      have hle : sInf ((fun z : ℝ ↦ 2 * z) '' S) ≤ 2 * z := csInf_le h2Sbdd ⟨z, hz, rfl⟩
      linarith
    linarith
  · refine le_csInf (hSne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hSbdd hz) zero_le_two

/-- Doubling a matrix under direct sum doubles its asymptotic nonnegative subrank:
`Q̃_+(A ⊕ A) = 2 * Q̃_+(A)`. -/
theorem asympNonnegSubrank_two_nsmul (A : NonnegMatrix) :
    asympNonnegSubrank (A ⊕ₘ A) = 2 * asympNonnegSubrank A := by
  rw [← asymptoticSemiringSubrank_toQuot, ← asymptoticSemiringSubrank_toQuot, toQuot_directSum,
    Order.asymptoticSemiringSubrank_def, Order.asymptoticSemiringSubrank_def]
  have heq : ((fun k : ℕ ↦ (Order.semiringSubrank ((toQuot A + toQuot A) ^ k) : ℝ) ^
      (k : ℝ)⁻¹) '' Set.Ici 1) =
      (fun z : ℝ ↦ 2 * z) ''
        ((fun k : ℕ ↦ (Order.semiringSubrank ((toQuot A) ^ k) : ℝ) ^ (k : ℝ)⁻¹) ''
          Set.Ici 1) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ici]
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨(Order.semiringSubrank ((toQuot A) ^ k) : ℝ) ^ (k : ℝ)⁻¹, ⟨k, hk, rfl⟩, ?_⟩
      rw [two_nsmul_pow_eq, ← toQuot_kronPow, nonnegSubrank_directSum_nsmul,
        semiringSubrank_toQuot, rpow_two_pow_mul hk]
    · rintro ⟨z, ⟨k, hk, rfl⟩, rfl⟩
      refine ⟨k, hk, ?_⟩
      rw [two_nsmul_pow_eq, ← toQuot_kronPow, nonnegSubrank_directSum_nsmul,
        semiringSubrank_toQuot, rpow_two_pow_mul hk]
  rw [heq]
  let S : Set ℝ :=
    (fun k : ℕ ↦ (Order.semiringSubrank ((toQuot A) ^ k) : ℝ) ^ (k : ℝ)⁻¹) '' Set.Ici 1
  have hSne : S.Nonempty := ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
  have hSbdd : BddAbove S := Order.bddAbove_semiringSubrank_rpow (toQuot A)
  obtain ⟨M, hM⟩ := hSbdd
  have h2Sbdd : BddAbove ((fun z : ℝ ↦ 2 * z) '' S) :=
    ⟨2 * M, by rintro _ ⟨w, hw, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hw) zero_le_two⟩
  apply le_antisymm
  · refine csSup_le (hSne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup ⟨M, hM⟩ hz) zero_le_two
  · have hhalf : sSup S ≤ sSup ((fun z : ℝ ↦ 2 * z) '' S) * 2⁻¹ := by
      refine csSup_le hSne fun z hz ↦ ?_
      have hle : 2 * z ≤ sSup ((fun z : ℝ ↦ 2 * z) '' S) := le_csSup h2Sbdd ⟨z, hz, rfl⟩
      linarith
    linarith

end DirectSumAndScaling

/-! ### 6. Main Spectral Duality Theorem (`thm:duality`) -/

section SpectralDuality

/-- Every nonzero element `toQuot A ≠ 0` in `NonnegMatrixQuot` satisfies `1 ≤ toQuot A`. -/
theorem idMat_one_le_of_ne_zero {A : NonnegMatrix} (hA : toQuot A ≠ 0) :
    (1 : NonnegMatrixQuot) ≤ toQuot A := by
  obtain ⟨i, j, hij⟩ := toQuot_ne_zero_iff.mp hA
  have hmatch : IsMatrixInducedMatching A.val ({(i, j)} : Set (Fin A.rows × Fin A.cols)) := by
    rw [isMatrixInducedMatching_iff]
    refine ⟨?_, ?_⟩
    · intro p hp; rw [Set.mem_singleton_iff.mp hp]; exact hij
    · intro p q hp hq hpq
      rw [Set.mem_singleton_iff.mp hp, Set.mem_singleton_iff.mp hq] at hpq
      exact absurd rfl hpq
  have hcard : ({(i, j)} : Finset (Fin A.rows × Fin A.cols)).card = 1 := Finset.card_singleton _
  have h1 : 1 ≤ matrixInducedMatchingNumber A.val := by
    rw [← hcard]
    exact IsMatrixInducedMatching.card_le_matrixInducedMatchingNumber A.nonneg
      (by simpa using hmatch)
  rw [← nonnegSubrank_eq_matrixInducedMatchingNumber A.nonneg, ← semiringSubrank_toQuot] at h1
  simpa using Order.le_semiringSubrank_iff.mp h1

/-- If `toQuot A = 0`, then `asympNonnegRank A = 0`. -/
theorem asympNonnegRank_zero_eq {A : NonnegMatrix} (hA : toQuot A = 0) :
    asympNonnegRank A = 0 := by
  rw [← asymptoticSemiringRank_toQuot, hA, Order.asymptoticSemiringRank_def]
  have himg : ((fun k : ℕ ↦ (Order.semiringRank ((0 : NonnegMatrixQuot) ^ k) : ℝ) ^
      (k : ℝ)⁻¹) '' Set.Ici 1) = {0} := by
    ext y
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk_pos : 0 < k := hk
      rw [zero_pow hk_pos.ne', Order.semiringRank_zero, Nat.cast_zero,
        Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hk_pos.ne'))]
    · rintro rfl
      refine ⟨1, le_rfl, ?_⟩
      simp
  rw [himg, csInf_singleton]

/-- If `toQuot A = 0`, then `asympNonnegSubrank A = 0`. -/
theorem asympNonnegSubrank_zero_eq {A : NonnegMatrix} (hA : toQuot A = 0) :
    asympNonnegSubrank A = 0 := by
  rw [← asymptoticSemiringSubrank_toQuot, hA, Order.asymptoticSemiringSubrank_def]
  have himg : ((fun k : ℕ ↦ (Order.semiringSubrank ((0 : NonnegMatrixQuot) ^ k) : ℝ) ^
      (k : ℝ)⁻¹) '' Set.Ici 1) = {0} := by
    ext y
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk_pos : 0 < k := hk
      rw [zero_pow hk_pos.ne', Order.semiringSubrank_zero, Nat.cast_zero,
        Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hk_pos.ne'))]
    · rintro rfl
      refine ⟨1, le_rfl, ?_⟩
      simp
  rw [himg, csSup_singleton]

/-- Fekete convergence for nonnegative subrank:
`Q_+(A^{\otimes k})^{1/k} → Q̃_+(A)` as `k → ∞` for every `A : NonnegMatrix`. -/
theorem tendsto_nonnegSubrank_kronPow_rpow (A : NonnegMatrix) :
    Filter.Tendsto (fun k : ℕ ↦ (nonnegSubrank (A.kronPow k).val : ℝ) ^ (k : ℝ)⁻¹)
      Filter.atTop (nhds (asympNonnegSubrank A)) := by
  by_cases hA : toQuot A = 0
  · rw [asympNonnegSubrank_zero_eq hA]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : 0 < k := hk
    have hk_eq : nonnegSubrank (A.kronPow k).val = 0 := by
      rw [← semiringSubrank_toQuot, toQuot_kronPow, hA, zero_pow hk_pos.ne',
        Order.semiringSubrank_zero]
    rw [hk_eq, Nat.cast_zero,
      Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hk_pos.ne'))]
  · have h := Order.tendsto_semiringSubrank_rpow (idMat_one_le_of_ne_zero hA)
    simpa only [← toQuot_kronPow, semiringSubrank_toQuot, asymptoticSemiringSubrank_toQuot]
      using h

/-- Main spectral duality theorem for nonnegative matrices (`thm:duality`):
`R̃_+(A) = max_{φ ∈ X(𝕄₊, ≤₊)} φ([A])` and `Q̃_+(A) = min_{φ ∈ X(𝕄₊, ≤₊)} φ([A])`. -/
theorem nonnegMatrix_spectral_duality (A : NonnegMatrix) :
    IsGreatest
        (Set.range fun φ : Order.AsymptoticSpectrum NonnegMatrixQuot ↦ (φ (toQuot A) : ℝ))
        (asympNonnegRank A) ∧
      IsLeast
        (Set.range fun φ : Order.AsymptoticSpectrum NonnegMatrixQuot ↦ (φ (toQuot A) : ℝ))
        (asympNonnegSubrank A) := by
  by_cases hA : toQuot A = 0
  · obtain ⟨φ₀⟩ := Order.nonempty_asymptoticSpectrum (S := NonnegMatrixQuot)
    have hval : ∀ φ : Order.AsymptoticSpectrum NonnegMatrixQuot, (φ (toQuot A) : ℝ) = 0 :=
      fun φ ↦ by simp [hA]
    rw [asympNonnegRank_zero_eq hA, asympNonnegSubrank_zero_eq hA]
    refine ⟨⟨⟨φ₀, hval φ₀⟩, ?_⟩, ⟨⟨φ₀, hval φ₀⟩, ?_⟩⟩
    · rintro _ ⟨φ, rfl⟩; simp [hval φ]
    · rintro _ ⟨φ, rfl⟩; simp [hval φ]
  · have h1A : (1 : NonnegMatrixQuot) ≤ toQuot A := idMat_one_le_of_ne_zero hA
    have h2B : (2 : NonnegMatrixQuot) ≤ toQuot (A ⊕ₘ A) := by
      rw [toQuot_directSum]
      calc
        (2 : NonnegMatrixQuot) = 1 + 1 := by norm_num
        _ ≤ toQuot A + toQuot A := Order.IsStrassenPreorder.add_le_add h1A h1A
    have h1B : (1 : NonnegMatrixQuot) ≤ toQuot (A ⊕ₘ A) :=
      le_trans (by simpa using (Order.IsStrassenPreorder.natCast_le_natCast_iff
        (S := NonnegMatrixQuot) 1 2).mpr (by omega)) h2B
    have hspec := Order.strassen_asymptotic_spectrum_theorem (S := NonnegMatrixQuot)
      h1B ⟨1, by simpa using h2B⟩
    rw [asymptoticSemiringRank_toQuot, asymptoticSemiringSubrank_toQuot,
      asympNonnegRank_two_nsmul, asympNonnegSubrank_two_nsmul] at hspec
    have hmap : ∀ φ : Order.AsymptoticSpectrum NonnegMatrixQuot,
        (φ (toQuot (A ⊕ₘ A)) : ℝ) = 2 * (φ (toQuot A) : ℝ) := fun φ ↦ by
      simp only [toQuot_directSum, Order.AsymptoticSpectrum.map_add, NNReal.coe_add]
      ring
    rcases hspec with ⟨⟨⟨φmax, hφmax⟩, hub⟩, ⟨⟨φmin, hφmin⟩, hlb⟩⟩
    dsimp only at hφmax hφmin
    refine ⟨⟨⟨φmax, ?_⟩, ?_⟩, ⟨⟨φmin, ?_⟩, ?_⟩⟩
    · dsimp only; rw [hmap] at hφmax; linarith
    · rintro _ ⟨φ, rfl⟩
      have hle := hub ⟨φ, rfl⟩
      dsimp only at hle ⊢; rw [hmap] at hle; linarith
    · dsimp only; rw [hmap] at hφmin; linarith
    · rintro _ ⟨φ, rfl⟩
      have hge := hlb ⟨φ, rfl⟩
      dsimp only at hge ⊢; rw [hmap] at hge; linarith

/-- `R̃_+(A)` equals the supremum of `φ([A])` over `φ ∈ X(𝕄₊, ≤₊)`. -/
theorem asympNonnegRank_eq_sSup_spectrum (A : NonnegMatrix) :
    asympNonnegRank A =
      sSup (Set.range fun φ : Order.AsymptoticSpectrum NonnegMatrixQuot ↦ (φ (toQuot A) : ℝ)) :=
  (nonnegMatrix_spectral_duality A).1.csSup_eq.symm

/-- `Q̃_+(A)` equals the infimum of `φ([A])` over `φ ∈ X(𝕄₊, ≤₊)`. -/
theorem asympNonnegSubrank_eq_sInf_spectrum (A : NonnegMatrix) :
    asympNonnegSubrank A =
      sInf (Set.range fun φ : Order.AsymptoticSpectrum NonnegMatrixQuot ↦ (φ (toQuot A) : ℝ)) :=
  (nonnegMatrix_spectral_duality A).2.csInf_eq.symm

end SpectralDuality

end Papers.arxiv_2308_07187
