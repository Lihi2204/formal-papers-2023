module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shoichi Kamada, "On the construction of a family of sets of positive integers closed under taking
subsets", arXiv:2306.10895v2, https://arxiv.org/abs/2306.10895. Original paper copyright (c) 2023
Shoichi Kamada, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2306_10895.GeneralInverse
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Linear Equations: Disjunction and Conjunction Operators and Fixed Points

This module formalizes Subsection 5.1 ("A finite set of linear equations") of Shoichi Kamada,
*On the construction of a family of sets of positive integers closed under taking subsets*
(`arXiv:2306.10895v2`, lines 711–773).

## Main declarations

- `Papers.arxiv_2306_10895.HomLinEq`, `Papers.arxiv_2306_10895.twoMulEq`: single
  homogeneous linear equation with nonzero integer coefficients and the equation `x - 2y = 0`.
- `Papers.arxiv_2306_10895.linEqOp`, `Papers.arxiv_2306_10895.disjLinEqsOp`,
  `Papers.arxiv_2306_10895.conjLinEqsOp`: operators for single linear equations, finite
  disjunctions, and finite conjunctions, with emptiness, monotonicity, finiteness, and
  co-infiniteness properties.
- `Papers.arxiv_2306_10895.disjLinEqsFamily`,
  `Papers.arxiv_2306_10895.disjLinEqsHomeomorph`,
  `Papers.arxiv_2306_10895.isCantorSpace_disjLinEqsFamily`,
  `Papers.arxiv_2306_10895.conjLinEqsFamily`,
  `Papers.arxiv_2306_10895.isLowerSet_conjLinEqsFamily`: forbidden-structure families,
  Condition `(I)`, and Cantor-space homeomorphism for `disjLinEqsOp L` and `conjLinEqsOp L`.
- `Papers.arxiv_2306_10895.fixedPoint_finite_and_lt_two_mul_of_two_mul`,
  `Papers.arxiv_2306_10895.fixedPoint_disjLinEqsOp_finite_and_lt_two_mul`,
  `Papers.arxiv_2306_10895.greedyF_two_mul_last_ge`,
  `Papers.arxiv_2306_10895.greedyF_disjLinEqsOp_two_mul_last_ge`,
  `Papers.arxiv_2306_10895.disjLinEqsOp_twoMulEq_singleton_witness`: fixed-point bound and
  doubleton greedy image for operators satisfying `a ∈ S → 2 * a ∈ J S`.
- `Papers.arxiv_2306_10895.conjLinEqsOp_fixedPoint_counterexample`: counterexample showing that
  the fixed-point proposition fails for logical conjunctions containing `x₀ - 2x₁ = 0`.

## Source correspondence

- `Construction2025.tex` (Subsection 5.1, lines 711–773):
  - Lines 715–745: `HomLinEq`, `linEqOp`, `disjLinEqsOp`, `conjLinEqsOp`,
    `disjLinEqsFamily`, `disjLinEqsHomeomorph`, `conjLinEqsFamily`,
    `isLowerSet_conjLinEqsFamily`.
  - Proposition and Eq. `(5.1)`,
    lines 746–773: `fixedPoint_disjLinEqsOp_finite_and_lt_two_mul`,
    `greedyF_disjLinEqsOp_two_mul_last_ge`, `disjLinEqsOp_twoMulEq_singleton_witness`.

## Formalization notes

- While Subsection 5.1 (lines 741–755) states Proposition `\label{prop:fixed_point}` for both
  logical conjunction and disjunction of a finite set of linear equations containing `x - 2y = 0`,
  the proposition holds for disjunction (`fixedPoint_disjLinEqsOp_finite_and_lt_two_mul`) and
  fails for conjunction (`conjLinEqsOp_fixedPoint_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2306_10895

open Filter PaperLib Set Topology

private theorem finite_Iic_pnat (n : ℕ+) : (Set.Iic n).Finite :=
  (Set.finite_Iic (n : ℕ)).preimage PNat.coe_injective.injOn

private theorem finite_Iio_pnat (n : ℕ+) : (Set.Iio n).Finite :=
  (Set.finite_Iio (n : ℕ)).preimage PNat.coe_injective.injOn

private theorem pnat_one_le (a : ℕ+) : (1 : ℕ+) ≤ a :=
  Nat.succ_le_of_lt a.2

private theorem pnat_lt_two_mul (a : ℕ+) : a < 2 * a := by
  change (a : ℕ) < ((2 * a : ℕ+) : ℕ)
  rw [PNat.mul_coe]
  exact lt_mul_of_one_lt_left a.2 Nat.one_lt_two

/-! ### 1. Homogeneous Linear Equations and Operators -/

/-- A single homogeneous linear equation `∑ j, coeffs j * x_j = 0` in `arity` variables with
nonzero integer coefficients. -/
@[ext]
structure HomLinEq where
  /-- Number of variables in the homogeneous linear equation. -/
  arity : ℕ
  /-- Integer coefficients of the variables. -/
  coeffs : Fin arity → ℤ
  /-- Every variable in the equation has nonzero coefficient. -/
  coeffs_ne_zero : ∀ j, coeffs j ≠ 0

/-- The homogeneous linear equation `x - 2y = 0`. -/
def twoMulEq : HomLinEq where
  arity := 2
  coeffs := ![1, -2]
  coeffs_ne_zero j := by fin_cases j <;> norm_num

@[simp]
theorem twoMulEq_arity : twoMulEq.arity = 2 :=
  rfl

@[simp]
theorem twoMulEq_coeffs : twoMulEq.coeffs = ![1, -2] :=
  rfl

/-- Forbidden-extension operator associated with a single homogeneous linear equation `E`. -/
def linEqOp (E : HomLinEq) (A : Set ℕ+) : Set ℕ+ :=
  {x : ℕ+ | ∃ i : Fin E.arity, ∃ v : Fin E.arity → ℕ+,
    v i = x ∧ (∀ j, j ≠ i → v j ∈ A) ∧ ∑ j, E.coeffs j * (v j : ℤ) = 0}

/-- Definitional equality for `Papers.arxiv_2306_10895.linEqOp`. -/
theorem linEqOp_def (E : HomLinEq) (A : Set ℕ+) :
    linEqOp E A = {x : ℕ+ | ∃ i : Fin E.arity, ∃ v : Fin E.arity → ℕ+,
      v i = x ∧ (∀ j, j ≠ i → v j ∈ A) ∧ ∑ j, E.coeffs j * (v j : ℤ) = 0} :=
  rfl

@[simp]
theorem mem_linEqOp_iff {E : HomLinEq} {A : Set ℕ+} {x : ℕ+} :
    x ∈ linEqOp E A ↔ ∃ i : Fin E.arity, ∃ v : Fin E.arity → ℕ+,
      v i = x ∧ (∀ j, j ≠ i → v j ∈ A) ∧ ∑ j, E.coeffs j * (v j : ℤ) = 0 :=
  Iff.rfl

/-- Forbidden-extension operator for the logical disjunction of a finite set `L` of homogeneous
linear equations. -/
def disjLinEqsOp (L : Finset HomLinEq) (A : Set ℕ+) : Set ℕ+ :=
  ⋃ E ∈ L, linEqOp E A

/-- Definitional equality for `Papers.arxiv_2306_10895.disjLinEqsOp`. -/
theorem disjLinEqsOp_def (L : Finset HomLinEq) (A : Set ℕ+) :
    disjLinEqsOp L A = ⋃ E ∈ L, linEqOp E A :=
  rfl

@[simp]
theorem mem_disjLinEqsOp_iff {L : Finset HomLinEq} {A : Set ℕ+} {x : ℕ+} :
    x ∈ disjLinEqsOp L A ↔ ∃ E ∈ L, x ∈ linEqOp E A := by
  simp only [disjLinEqsOp_def, Set.mem_iUnion, exists_prop]

/-- Forbidden-extension operator for the logical conjunction of a finite system `L` of
homogeneous linear equations in `N` variables. -/
def conjLinEqsOp {N : ℕ} (L : Finset (Fin N → ℤ)) (A : Set ℕ+) : Set ℕ+ :=
  {x : ℕ+ | ∃ i : Fin N, ∃ v : Fin N → ℕ+,
    v i = x ∧ (∀ j, j ≠ i → v j ∈ A) ∧ ∀ c ∈ L, ∑ j, c j * (v j : ℤ) = 0}

/-- Definitional equality for `Papers.arxiv_2306_10895.conjLinEqsOp`. -/
theorem conjLinEqsOp_def {N : ℕ} (L : Finset (Fin N → ℤ)) (A : Set ℕ+) :
    conjLinEqsOp L A = {x : ℕ+ | ∃ i : Fin N, ∃ v : Fin N → ℕ+,
      v i = x ∧ (∀ j, j ≠ i → v j ∈ A) ∧ ∀ c ∈ L, ∑ j, c j * (v j : ℤ) = 0} :=
  rfl

@[simp]
theorem mem_conjLinEqsOp_iff {N : ℕ} {L : Finset (Fin N → ℤ)} {A : Set ℕ+} {x : ℕ+} :
    x ∈ conjLinEqsOp L A ↔ ∃ i : Fin N, ∃ v : Fin N → ℕ+,
      v i = x ∧ (∀ j, j ≠ i → v j ∈ A) ∧ ∀ c ∈ L, ∑ j, c j * (v j : ℤ) = 0 :=
  Iff.rfl

@[simp]
theorem linEqOp_empty (E : HomLinEq) : linEqOp E ∅ = ∅ := by
  ext x
  simp only [mem_linEqOp_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro i v _ hv hsum
  have h_eq : ∀ j : Fin E.arity, j = i := fun j ↦ by
    by_contra hne
    exact hv j hne
  have huniv : (Finset.univ : Finset (Fin E.arity)) = {i} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ i, fun j _ ↦ h_eq j⟩
  rw [huniv, Finset.sum_singleton] at hsum
  exact mul_ne_zero (E.coeffs_ne_zero i) (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (v i).2)) hsum

/-- Monotonicity of `Papers.arxiv_2306_10895.linEqOp E` under set inclusion. -/
theorem linEqOp_mono (E : HomLinEq) : Monotone (linEqOp E) := by
  intro A B hAB x hx
  obtain ⟨i, v, hvi, hvA, hsum⟩ := mem_linEqOp_iff.mp hx
  exact mem_linEqOp_iff.mpr ⟨i, v, hvi, fun j hj ↦ hAB (hvA j hj), hsum⟩

/-- Finiteness of `linEqOp E A` whenever `A : Set ℕ+` is finite. -/
theorem linEqOp_finite_of_finite {E : HomLinEq} {A : Set ℕ+} (hA : A.Finite) :
    (linEqOp E A).Finite := by
  let S : Finset ℕ+ := hA.toFinset
  let sumA : ℕ := ∑ a ∈ S, (a : ℕ)
  let coeffSum : ℕ := ∑ j : Fin E.arity, (E.coeffs j).natAbs
  let bound : ℕ+ := ⟨coeffSum * sumA + 1, Nat.succ_pos _⟩
  refine (finite_Iic_pnat bound).subset fun x hx ↦ ?_
  obtain ⟨i, v, rfl, hvA, hsum⟩ := mem_linEqOp_iff.mp hx
  have hvi_eq : E.coeffs i * (v i : ℤ) =
      - ∑ j ∈ Finset.univ.erase i, E.coeffs j * (v j : ℤ) := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [Finset.add_sum_erase Finset.univ (fun j ↦ E.coeffs j * (v j : ℤ)) (Finset.mem_univ i)]
    exact hsum
  have h1 : (1 : ℤ) ≤ |E.coeffs i| := Int.one_le_abs (E.coeffs_ne_zero i)
  have hvi0 : (0 : ℤ) ≤ (v i : ℤ) := Nat.cast_nonneg _
  have hle : (v i : ℤ) ≤ (coeffSum : ℤ) * (sumA : ℤ) := calc
    (v i : ℤ) ≤ |E.coeffs i| * (v i : ℤ) := by nlinarith
    _ = |E.coeffs i * (v i : ℤ)| := by rw [abs_mul, abs_of_nonneg hvi0]
    _ = |∑ j ∈ Finset.univ.erase i, E.coeffs j * (v j : ℤ)| := by rw [hvi_eq, abs_neg]
    _ ≤ ∑ j ∈ Finset.univ.erase i, |E.coeffs j| * (v j : ℤ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [abs_mul, show |(v j : ℤ)| = (v j : ℤ) from abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ ∑ j ∈ Finset.univ.erase i, |E.coeffs j| * (sumA : ℤ) :=
      Finset.sum_le_sum fun j hj ↦ by
        have hvj : v j ∈ S := hA.mem_toFinset.mpr (hvA j (Finset.mem_erase.mp hj).1)
        have hle_sum : (v j : ℤ) ≤ (sumA : ℤ) := by
          exact_mod_cast Finset.single_le_sum (f := fun a : ℕ+ ↦ (a : ℕ))
            (fun _ _ ↦ Nat.zero_le _) hvj
        exact mul_le_mul_of_nonneg_left hle_sum (abs_nonneg _)
    _ ≤ ∑ j : Fin E.arity, |E.coeffs j| * (sumA : ℤ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by positivity
    _ = (coeffSum : ℤ) * (sumA : ℤ) := by
      rw [← Finset.sum_mul]
      simp only [coeffSum, Nat.cast_sum, Int.natCast_natAbs]
  have hnat : (v i : ℕ) ≤ coeffSum * sumA := by exact_mod_cast hle
  exact hnat.trans (Nat.le_succ _)

@[simp]
theorem disjLinEqsOp_empty (L : Finset HomLinEq) : disjLinEqsOp L ∅ = ∅ := by
  ext x
  simp [linEqOp_empty]

/-- Monotonicity of `Papers.arxiv_2306_10895.disjLinEqsOp L` under set inclusion. -/
theorem disjLinEqsOp_mono (L : Finset HomLinEq) : Monotone (disjLinEqsOp L) := by
  intro A B hAB x hx
  obtain ⟨E, hEL, hxE⟩ := mem_disjLinEqsOp_iff.mp hx
  exact mem_disjLinEqsOp_iff.mpr ⟨E, hEL, linEqOp_mono E hAB hxE⟩

/-- Finiteness of `disjLinEqsOp L A` whenever `A : Set ℕ+` is finite. -/
theorem disjLinEqsOp_finite_of_finite (L : Finset HomLinEq) {A : Set ℕ+} (hA : A.Finite) :
    (disjLinEqsOp L A).Finite := by
  rw [disjLinEqsOp_def]
  exact L.finite_toSet.biUnion fun E _ ↦ linEqOp_finite_of_finite hA

/-- Co-infiniteness of `disjLinEqsOp L` on every finite subset of `ℕ+`. -/
theorem coInfiniteOnFinset_disjLinEqsOp (L : Finset HomLinEq) :
    CoInfiniteOnFinset (disjLinEqsOp L) :=
  fun S ↦ (disjLinEqsOp_finite_of_finite L S.finite_toSet).infinite_compl

/-- Monotonicity of `Papers.arxiv_2306_10895.conjLinEqsOp L` under set inclusion. -/
theorem conjLinEqsOp_mono {N : ℕ} (L : Finset (Fin N → ℤ)) : Monotone (conjLinEqsOp L) := by
  intro A B hAB x hx
  obtain ⟨i, v, hvi, hvA, hsum⟩ := mem_conjLinEqsOp_iff.mp hx
  exact mem_conjLinEqsOp_iff.mpr ⟨i, v, hvi, fun j hj ↦ hAB (hvA j hj), hsum⟩

/-- For `2 ≤ N`, evaluating `conjLinEqsOp L` at `∅` yields `∅`. -/
theorem conjLinEqsOp_empty {N : ℕ} (hN : 2 ≤ N) (L : Finset (Fin N → ℤ)) :
    conjLinEqsOp L ∅ = ∅ := by
  ext x
  simp only [mem_conjLinEqsOp_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro i v _ hv _
  let j : Fin N := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : j ≠ i := by
    dsimp [j]
    split_ifs with hi
    · intro h
      have hv1 := congrArg Fin.val h
      simp [hi] at hv1
    · intro h
      have hv0 := congrArg Fin.val h
      exact hi hv0.symm
  exact hv j hij

/-- If `a ∈ A`, then `2 * a ∈ linEqOp twoMulEq A`. -/
theorem two_mul_mem_linEqOp_twoMulEq {a : ℕ+} {A : Set ℕ+} (ha : a ∈ A) :
    2 * a ∈ linEqOp twoMulEq A := by
  refine mem_linEqOp_iff.mpr ⟨⟨0, by decide⟩, fun j ↦ if j.val = 0 then 2 * a else a, rfl,
    fun j hj ↦ ?_, ?_⟩
  · have hne : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    change (if j.val = 0 then 2 * a else a) ∈ A
    rw [ite_eq_right hne]
    exact ha
  · have hsum : (∑ j : Fin twoMulEq.arity,
        twoMulEq.coeffs j * ((if j.val = 0 then 2 * a else a : ℕ+) : ℤ)) =
        ∑ j : Fin 2, (![1, -2] j) * ((if j.val = 0 then 2 * a else a : ℕ+) : ℤ) := rfl
    rw [hsum, Fin.sum_univ_two]
    simp [PNat.mul_coe]

/-- If `twoMulEq ∈ L` and `a ∈ A`, then `2 * a ∈ disjLinEqsOp L A`. -/
theorem two_mul_mem_disjLinEqsOp {L : Finset HomLinEq} (h2 : twoMulEq ∈ L)
    {a : ℕ+} {A : Set ℕ+} (ha : a ∈ A) : 2 * a ∈ disjLinEqsOp L A :=
  mem_disjLinEqsOp_iff.mpr ⟨twoMulEq, h2, two_mul_mem_linEqOp_twoMulEq ha⟩

/-! ### 2. Disjunction Family and Cantor-Space Homeomorphism -/

/-- Forbidden-structure family associated with the disjunction operator `disjLinEqsOp L`. -/
def disjLinEqsFamily (L : Finset HomLinEq) : Set (Set ℕ+) :=
  forbFamily (disjLinEqsOp L)

/-- Definitional equality for `Papers.arxiv_2306_10895.disjLinEqsFamily`. -/
theorem disjLinEqsFamily_def (L : Finset HomLinEq) :
    disjLinEqsFamily L = forbFamily (disjLinEqsOp L) :=
  rfl

@[simp]
theorem mem_disjLinEqsFamily_iff {L : Finset HomLinEq} {A : Set ℕ+} :
    A ∈ disjLinEqsFamily L ↔ A ∈ forbFamily (disjLinEqsOp L) :=
  Iff.rfl

/-- `disjLinEqsFamily L` satisfies Condition (I) (is a lower set, closed under subsets). -/
theorem isLowerSet_disjLinEqsFamily (L : Finset HomLinEq) : IsLowerSet (disjLinEqsFamily L) :=
  disjLinEqsFamily_def L ▸ isLowerSet_forbFamily (disjLinEqsOp_mono L)

/-- `disjLinEqsFamily L` is a perfect subset of `(Set ℕ+, ρ)`. -/
theorem perfect_disjLinEqsFamily (L : Finset HomLinEq) : Perfect (disjLinEqsFamily L) :=
  disjLinEqsFamily_def L ▸
    perfect_forbFamily (disjLinEqsOp_mono L) (coInfiniteOnFinset_disjLinEqsOp L)

/-- Homeomorphism `(ℕ+ → Fin 2) ≃ₜ disjLinEqsFamily L` for `disjLinEqsOp L`. -/
noncomputable def disjLinEqsHomeomorph (L : Finset HomLinEq) :
    (ℕ+ → Fin 2) ≃ₜ disjLinEqsFamily L :=
  forbFamilyHomeomorph (disjLinEqsOp_empty L) (disjLinEqsOp_mono L)
    (coInfiniteOnFinset_disjLinEqsOp L)

/-- Definitional equality for `Papers.arxiv_2306_10895.disjLinEqsHomeomorph`. -/
theorem disjLinEqsHomeomorph_def (L : Finset HomLinEq) :
    disjLinEqsHomeomorph L =
      forbFamilyHomeomorph (disjLinEqsOp_empty L) (disjLinEqsOp_mono L)
        (coInfiniteOnFinset_disjLinEqsOp L) :=
  rfl

@[simp]
theorem disjLinEqsHomeomorph_apply (L : Finset HomLinEq) (σ : ℕ+ → Fin 2) :
    (disjLinEqsHomeomorph L σ : Set ℕ+) = greedyF (disjLinEqsOp L) σ :=
  forbFamilyHomeomorph_apply _ _ _ σ

@[simp]
theorem disjLinEqsHomeomorph_symm_apply (L : Finset HomLinEq) (A : disjLinEqsFamily L) :
    (disjLinEqsHomeomorph L).symm A = greedyG (disjLinEqsOp L) A.1 :=
  forbFamilyHomeomorph_symm_apply _ _ _ A

/-- `disjLinEqsFamily L` is a Cantor space. -/
theorem isCantorSpace_disjLinEqsFamily (L : Finset HomLinEq) :
    IsCantorSpace (disjLinEqsFamily L) :=
  IsCantorSpace.of_homeomorph (toNatHomeomorph.symm.trans (disjLinEqsHomeomorph L))

/-- Forbidden-structure family associated with the conjunction operator `conjLinEqsOp L`. -/
def conjLinEqsFamily {N : ℕ} (L : Finset (Fin N → ℤ)) : Set (Set ℕ+) :=
  forbFamily (conjLinEqsOp L)

/-- Definitional equality for `Papers.arxiv_2306_10895.conjLinEqsFamily`. -/
theorem conjLinEqsFamily_def {N : ℕ} (L : Finset (Fin N → ℤ)) :
    conjLinEqsFamily L = forbFamily (conjLinEqsOp L) :=
  rfl

@[simp]
theorem mem_conjLinEqsFamily_iff {N : ℕ} {L : Finset (Fin N → ℤ)} {A : Set ℕ+} :
    A ∈ conjLinEqsFamily L ↔ A ∈ forbFamily (conjLinEqsOp L) :=
  Iff.rfl

/-- `conjLinEqsFamily L` satisfies Condition (I) (is a lower set, closed under subsets). -/
theorem isLowerSet_conjLinEqsFamily {N : ℕ} (L : Finset (Fin N → ℤ)) :
    IsLowerSet (conjLinEqsFamily L) :=
  conjLinEqsFamily_def L ▸ isLowerSet_forbFamily (conjLinEqsOp_mono L)

/-! ### 3. Fixed Points and Eq. `(5.1)` -/

private lemma strictMono_sub_le {f : ℕ+ → ℕ+} (hf : StrictMono f) :
    ∀ (d : ℕ) (u v : ℕ+), (u : ℕ) + d = (v : ℕ) →
      (f u : ℕ) + d ≤ (f v : ℕ) := by
  intro d
  induction d with
  | zero =>
    intro u v huv
    have heq : u = v := PNat.coe_injective (by simpa using huv)
    subst heq
    simp
  | succ d ih =>
    intro u v huv
    let w : ℕ+ := ⟨(u : ℕ) + d, Nat.add_pos_left u.2 d⟩
    have hwv : w < v := by
      change (u : ℕ) + d < (v : ℕ)
      exact huv ▸ Nat.lt_succ_self ((u : ℕ) + d)
    have h1 := ih u w rfl
    have h2 : (f w : ℕ) < (f v : ℕ) := hf hwv
    omega

private lemma eq_of_strictMono_id_le_of_le {f : ℕ+ → ℕ+} (hf : StrictMono f)
    (hle : ∀ n : ℕ+, n ≤ f n) {u v : ℕ+} (huv : u ≤ v) (hv : f v = v) : f u = u := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le huv
  have hsub : (f u : ℕ) + d ≤ (u : ℕ) + d := hd ▸ hv ▸ strictMono_sub_le hf d u v hd.symm
  exact PNat.coe_injective (le_antisymm (Nat.add_le_add_iff_right.mp hsub) (hle u))

/-- General fixed-point bound: if `J` is monotone, co-infinite on
finite sets, and satisfies `a ∈ S → 2 * a ∈ J S`, then every nonempty fixed point `A ∈ forbFamily J`
of `greedyF J` with minimum `a₁` is finite and contained in `Set.Iio (2 * a₁)`. -/
theorem fixedPoint_finite_and_lt_two_mul_of_two_mul {J : Set ℕ+ → Set ℕ+}
    (hmono : Monotone J) (hcoinf : CoInfiniteOnFinset J)
    (h2 : ∀ {S : Set ℕ+} {a : ℕ+}, a ∈ S → 2 * a ∈ J S)
    {A : Set ℕ+} (hAJ : A ∈ forbFamily J) {a₁ : ℕ+} (ha₁ : IsLeast A a₁)
    (hfix : greedyF J (charEquiv A) = A) :
    A.Finite ∧ ∀ a ∈ A, a < 2 * a₁ := by
  let σ : ℕ+ → Fin 2 := charEquiv A
  let e : ℕ+ → ℕ+ := greedyElem J σ
  have hstrict : StrictMono e := strictMono_greedyElem hmono hcoinf σ
  have hle : ∀ n : ℕ+, n ≤ e n := le_greedyElem hmono hcoinf σ
  have he_self : ∀ x : ℕ+, x ∈ A → e x = x := by
    intro x hxA
    induction hxn : (x : ℕ) using Nat.strong_induction_on generalizing x with
    | ind m ih =>
      have hxF : x ∈ greedyF J σ := hfix.symm ▸ hxA
      rw [mem_greedyF_iff] at hxF
      obtain ⟨n, hnx, hn1⟩ := hxF
      have hnA : n ∈ A := (charEquiv_eq_one_iff A n).mp hn1
      have hnx' : e n = x := hnx
      rcases (hnx' ▸ hle n).eq_or_lt with rfl | hlt
      · exact hnx'
      · exact absurd ((ih (n : ℕ) (hxn ▸ hlt) n hnA rfl).symm.trans hnx') (ne_of_lt hlt)
  have hlt_two : ∀ a ∈ A, a < 2 * a₁ := by
    intro a haA
    by_contra! hge
    rcases hge.eq_or_lt with rfl | hgt
    · have ha1_mem : a₁ ∈ A ∩ Set.Iio (2 * a₁) := ⟨ha₁.1, pnat_lt_two_mul a₁⟩
      exact (mem_forbFamily_iff.mp hAJ) (2 * a₁) haA (h2 ha1_mem)
    · have he2a : e (2 * a₁) = 2 * a₁ :=
        eq_of_strictMono_id_le_of_le hstrict hle hgt.le (he_self a haA)
      have ha1_le : (a₁ : ℕ) ≤ (2 * a₁).natPred := by
        have h1 : 1 ≤ (a₁ : ℕ) := a₁.2
        have hmul : ((2 * a₁ : ℕ+) : ℕ) = 2 * (a₁ : ℕ) := rfl
        rw [PNat.natPred, hmul]
        omega
      have ha1_greedyA : a₁ ∈ (greedyA J σ (2 * a₁).natPred : Set ℕ+) := by
        rw [Finset.mem_coe, mem_greedyA_iff]
        exact ⟨a₁, ha1_le, he_self a₁ ha₁.1, (charEquiv_eq_one_iff A a₁).mpr ha₁.1⟩
      have h2a_not := greedyElem_notMem_J hcoinf σ (2 * a₁)
      rw [show greedyElem J σ (2 * a₁) = e (2 * a₁) from rfl, he2a] at h2a_not
      exact h2a_not (h2 ha1_greedyA)
  exact ⟨(finite_Iio_pnat (2 * a₁)).subset hlt_two, hlt_two⟩

/-- Specialization of `fixedPoint_finite_and_lt_two_mul_of_two_mul` to `disjLinEqsOp L` when
`twoMulEq ∈ L`. -/
theorem fixedPoint_disjLinEqsOp_finite_and_lt_two_mul {L : Finset HomLinEq}
    (h2 : twoMulEq ∈ L) {A : Set ℕ+} (hAL : A ∈ disjLinEqsFamily L)
    {a₁ : ℕ+} (ha₁ : IsLeast A a₁)
    (hfix : greedyF (disjLinEqsOp L) (charEquiv A) = A) :
    A.Finite ∧ ∀ a ∈ A, a < 2 * a₁ :=
  fixedPoint_finite_and_lt_two_mul_of_two_mul (disjLinEqsOp_mono L)
    (coInfiniteOnFinset_disjLinEqsOp L) (fun ha ↦ two_mul_mem_disjLinEqsOp h2 ha)
    hAL ha₁ hfix

private lemma greedyNext_eq_of_cover {J : Set ℕ+ → Set ℕ+} (hcoinf : CoInfiniteOnFinset J)
    {A B : Finset ℕ+} {c : ℕ+}
    (hcov : ∀ x < c, x ∈ (A : Set ℕ+) ∪ J (A : Set ℕ+) ∪ (B : Set ℕ+))
    (hcA : c ∉ A) (hcB : c ∉ B) (hcJ : c ∉ J (A : Set ℕ+)) :
    greedyNext J A B = c := by
  apply le_antisymm
  · refine (isLeast_greedyNext hcoinf A B).2 ?_
    rintro ((h | h) | h)
    · exact hcA h
    · exact hcJ h
    · exact hcB h
  · by_contra! hlt
    exact greedyNext_notMem hcoinf A B (hcov _ hlt)

private lemma insert_succPNat_le (n : ℕ) :
    insert n.succPNat {x : ℕ+ | (x : ℕ) ≤ n} = {x : ℕ+ | (x : ℕ) ≤ n + 1} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim (fun h' ↦ h' ▸ le_rfl) Nat.le_succ_of_le, fun h ↦
    (Nat.lt_or_eq_of_le h).elim (fun h' ↦ Or.inr (Nat.lt_succ_iff.mp h'))
      (fun h' ↦ Or.inl (PNat.coe_injective h'))⟩

private lemma greedyPairs_prefix_empty {J : Set ℕ+ → Set ℕ+} (h0 : J ∅ = ∅)
    (hcoinf : CoInfiniteOnFinset J) {σ : ℕ+ → Fin 2} {a₁ : ℕ+}
    (hlt : ∀ n < a₁, σ n ≠ 1) :
    ∀ m < (a₁ : ℕ),
      greedyA J σ m = ∅ ∧ (greedyB J σ m : Set ℕ+) = {x : ℕ+ | (x : ℕ) ≤ m} := by
  intro m hm
  induction m with
  | zero =>
    simp only [greedyA_zero, greedyB_zero, Finset.coe_empty, true_and]
    ext x; simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff, not_le]; exact x.2
  | succ m ih =>
    obtain ⟨ihA, ihB⟩ := ih (Nat.lt_of_succ_lt hm)
    have helem : greedyElem J σ m.succPNat = m.succPNat := by
      rw [greedyElem_def, Nat.natPred_succPNat]
      refine greedyNext_eq_of_cover hcoinf (fun x hx ↦ Or.inr (by
        rw [ihB, Set.mem_ofPred_eq]; change (x : ℕ) < m + 1 at hx; omega)) ?_ ?_ ?_
      · rw [ihA]; exact Finset.notMem_empty _
      · rw [← Finset.mem_coe, ihB, Set.mem_ofPred_eq, Nat.succPNat_coe]; omega
      · rw [ihA, Finset.coe_empty, h0]; exact id
    have hnot1 : σ m.succPNat ≠ 1 := hlt m.succPNat hm
    rw [greedyA_succ, greedyB_succ, helem, ite_eq_right hnot1, ite_eq_right hnot1, ihA,
      Finset.coe_insert, ihB, insert_succPNat_le]
    exact ⟨rfl, rfl⟩

private lemma greedyElem_at_least_eq_self {J : Set ℕ+ → Set ℕ+} (h0 : J ∅ = ∅)
    (hcoinf : CoInfiniteOnFinset J) {σ : ℕ+ → Fin 2} {a₁ : ℕ+}
    (hlt : ∀ n < a₁, σ n ≠ 1) :
    greedyElem J σ a₁ = a₁ := by
  have h1 : 1 ≤ (a₁ : ℕ) := a₁.2
  have hpre := greedyPairs_prefix_empty h0 hcoinf hlt a₁.natPred (by rw [PNat.natPred]; omega)
  rw [greedyElem_def]
  refine greedyNext_eq_of_cover hcoinf (fun x hx ↦ Or.inr (by
    rw [hpre.2, Set.mem_ofPred_eq, PNat.natPred]; change (x : ℕ) < (a₁ : ℕ) at hx; omega)) ?_ ?_ ?_
  · rw [hpre.1]; exact Finset.notMem_empty _
  · rw [← Finset.mem_coe, hpre.2, Set.mem_ofPred_eq, PNat.natPred]; omega
  · rw [hpre.1, Finset.coe_empty, h0]; exact id

/-- Version 2 Eq. `(5.1)`: for any `S` with minimum `a₁` and maximum
`2 * a₁`, `greedyF J (charEquiv S)` has minimum `a₁` and maximum `b ≥ 2 * a₁ + 1`. -/
theorem greedyF_two_mul_last_ge {J : Set ℕ+ → Set ℕ+} (h0 : J ∅ = ∅)
    (hmono : Monotone J) (hcoinf : CoInfiniteOnFinset J)
    (h2 : ∀ {S : Set ℕ+} {a : ℕ+}, a ∈ S → 2 * a ∈ J S)
    {S : Set ℕ+} {a₁ : ℕ+} (hmin : IsLeast S a₁) (hmax : IsGreatest S (2 * a₁)) :
    ∃ b : ℕ+, 2 * a₁ + 1 ≤ b ∧
      IsLeast (greedyF J (charEquiv S)) a₁ ∧
      IsGreatest (greedyF J (charEquiv S)) b := by
  let σ : ℕ+ → Fin 2 := charEquiv S
  have hstrict : StrictMono (greedyElem J σ) := strictMono_greedyElem hmono hcoinf σ
  have hle : ∀ n : ℕ+, n ≤ greedyElem J σ n := le_greedyElem hmono hcoinf σ
  have hlt : ∀ n < a₁, σ n ≠ 1 := fun n hn h1 ↦
    not_lt_of_ge (hmin.2 ((charEquiv_eq_one_iff S n).mp h1)) hn
  have he_a1 : greedyElem J σ a₁ = a₁ := greedyElem_at_least_eq_self h0 hcoinf hlt
  have ha1_F : a₁ ∈ greedyF J σ :=
    (mem_greedyF_iff σ).mpr ⟨a₁, he_a1, (charEquiv_eq_one_iff S a₁).mpr hmin.1⟩
  have h2a1_F : greedyElem J σ (2 * a₁) ∈ greedyF J σ :=
    (mem_greedyF_iff σ).mpr ⟨2 * a₁, rfl, (charEquiv_eq_one_iff S (2 * a₁)).mpr hmax.1⟩
  have ha1_le : (a₁ : ℕ) ≤ (2 * a₁).natPred := by
    have h1 : 1 ≤ (a₁ : ℕ) := a₁.2
    have hmul : ((2 * a₁ : ℕ+) : ℕ) = 2 * (a₁ : ℕ) := rfl
    rw [PNat.natPred, hmul]; omega
  have ha1_greedyA : a₁ ∈ (greedyA J σ (2 * a₁).natPred : Set ℕ+) := by
    rw [Finset.mem_coe, mem_greedyA_iff]
    exact ⟨a₁, ha1_le, he_a1, (charEquiv_eq_one_iff S a₁).mpr hmin.1⟩
  have h2a_ne : greedyElem J σ (2 * a₁) ≠ 2 * a₁ := fun heq ↦ by
    have hnot := greedyElem_notMem_J hcoinf σ (2 * a₁)
    rw [heq] at hnot; exact hnot (h2 ha1_greedyA)
  have h2a_gt : 2 * a₁ < greedyElem J σ (2 * a₁) :=
    lt_of_le_of_ne (hle (2 * a₁)) h2a_ne.symm
  refine ⟨greedyElem J σ (2 * a₁), PNat.add_one_le_iff.mpr h2a_gt, ⟨ha1_F, ?_⟩, ⟨h2a1_F, ?_⟩⟩
  · intro x hx
    obtain ⟨n, rfl, hn1⟩ := (mem_greedyF_iff σ).mp hx
    exact he_a1 ▸ hstrict.monotone (hmin.2 ((charEquiv_eq_one_iff S n).mp hn1))
  · intro x hx
    obtain ⟨n, rfl, hn1⟩ := (mem_greedyF_iff σ).mp hx
    exact hstrict.monotone (hmax.2 ((charEquiv_eq_one_iff S n).mp hn1))

/-- Specialization of `greedyF_two_mul_last_ge` to `disjLinEqsOp L` when `twoMulEq ∈ L`. -/
theorem greedyF_disjLinEqsOp_two_mul_last_ge {L : Finset HomLinEq} (h2 : twoMulEq ∈ L)
    {S : Set ℕ+} {a₁ : ℕ+} (hmin : IsLeast S a₁) (hmax : IsGreatest S (2 * a₁)) :
    ∃ b : ℕ+, 2 * a₁ + 1 ≤ b ∧
      IsLeast (greedyF (disjLinEqsOp L) (charEquiv S)) a₁ ∧
      IsGreatest (greedyF (disjLinEqsOp L) (charEquiv S)) b :=
  greedyF_two_mul_last_ge (disjLinEqsOp_empty L) (disjLinEqsOp_mono L)
    (coInfiniteOnFinset_disjLinEqsOp L) (fun ha ↦ two_mul_mem_disjLinEqsOp h2 ha)
    hmin hmax

/-- Positive witness: `{1} ∈ disjLinEqsFamily {twoMulEq}` and
`greedyF (disjLinEqsOp {twoMulEq}) (charEquiv {1}) = {1}`. -/
theorem disjLinEqsOp_twoMulEq_singleton_witness :
    ({1} : Set ℕ+) ∈ disjLinEqsFamily {twoMulEq} ∧
      greedyF (disjLinEqsOp {twoMulEq}) (charEquiv ({1} : Set ℕ+)) = {1} := by
  refine ⟨?_, ?_⟩
  · rw [mem_disjLinEqsFamily_iff, mem_forbFamily_iff]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    have hIio : ({1} : Set ℕ+) ∩ Set.Iio 1 = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Iio,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      exact lt_irrefl 1
    rw [hIio, disjLinEqsOp_empty]
    exact id
  · let σ : ℕ+ → Fin 2 := charEquiv ({1} : Set ℕ+)
    have hlt : ∀ n < (1 : ℕ+), σ n ≠ 1 := fun n hn ↦
      (not_lt_of_ge (pnat_one_le n) hn).elim
    have he1 : greedyElem (disjLinEqsOp {twoMulEq}) σ 1 = 1 :=
      greedyElem_at_least_eq_self (disjLinEqsOp_empty _) (coInfiniteOnFinset_disjLinEqsOp _) hlt
    ext x
    rw [mem_greedyF_iff]
    simp only [charEquiv_eq_one_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, hnx, rfl⟩
      exact hnx.symm.trans he1
    · rintro rfl
      exact ⟨1, he1, rfl⟩

/-! ### 4. Conjunction Counterexample for Proposition `\label{prop:fixed_point}` -/

private lemma conjLinEqsOp_counter_eqs (L : Finset (Fin 3 → ℤ))
    (h1 : ![1, -2, 0] ∈ L) (h2 : ![1, 1, -4] ∈ L) {v : Fin 3 → ℕ+}
    (hsum : ∀ c ∈ L, ∑ j, c j * (v j : ℤ) = 0) :
    (v 0 : ℤ) = 2 * (v 1 : ℤ) ∧ (v 0 : ℤ) + (v 1 : ℤ) = 4 * (v 2 : ℤ) := by
  have hs1 := hsum ![1, -2, 0] h1
  have hs2 := hsum ![1, 1, -4] h2
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hs1 hs2
  constructor <;> linarith

private lemma conjLinEqsOp_counter_finite (L : Finset (Fin 3 → ℤ))
    (h1 : ![1, -2, 0] ∈ L) (h2 : ![1, 1, -4] ∈ L) (S : Finset ℕ+) :
    (conjLinEqsOp L (S : Set ℕ+)).Finite := by
  let M : ℕ := ∑ s ∈ S, (s : ℕ)
  let bound : ℕ+ := ⟨2 * M + 1, Nat.succ_pos _⟩
  refine (finite_Iic_pnat bound).subset fun x hx ↦ ?_
  obtain ⟨i, v, rfl, hvS, hsum⟩ := mem_conjLinEqsOp_iff.mp hx
  obtain ⟨heq1, heq2⟩ := conjLinEqsOp_counter_eqs L h1 h2 hsum
  have hv_le : ∀ j, j ≠ i → (v j : ℕ) ≤ M := fun j hj ↦
    Finset.single_le_sum (f := fun a : ℕ+ ↦ (a : ℕ)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_coe.mp (hvS j hj))
  have hv01 : (v 0 : ℕ) = 2 * (v 1 : ℕ) := by exact_mod_cast heq1
  have hv2 : (v 0 : ℕ) + (v 1 : ℕ) = 4 * (v 2 : ℕ) := by exact_mod_cast heq2
  have hle_nat : (v i : ℕ) ≤ 2 * M := by
    fin_cases i <;> dsimp
    · have := hv_le 1 (by decide); omega
    · have := hv_le 0 (by decide); omega
    · have := hv_le 0 (by decide); have := hv_le 1 (by decide); omega
  exact hle_nat.trans (Nat.le_succ _)

private lemma conjLinEqsOp_counter_eq_empty_of_subset_odd (L : Finset (Fin 3 → ℤ))
    (h1 : ![1, -2, 0] ∈ L) (h2 : ![1, 1, -4] ∈ L) {S : Set ℕ+}
    (hS : S ⊆ {a : ℕ+ | (a : ℕ) % 2 = 1}) :
    conjLinEqsOp L S = ∅ := by
  ext x
  simp only [mem_conjLinEqsOp_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro i v _ hvS hsum
  obtain ⟨heq1, heq2⟩ := conjLinEqsOp_counter_eqs L h1 h2 hsum
  have hv0_even : (v 0 : ℕ) % 2 = 0 := by
    have : (v 0 : ℕ) = 2 * (v 1 : ℕ) := by exact_mod_cast heq1
    omega
  have hv1_even : (v 1 : ℕ) % 2 = 0 := by
    have : 3 * (v 1 : ℕ) = 4 * (v 2 : ℕ) := by
      exact_mod_cast (by linarith : 3 * (v 1 : ℤ) = 4 * (v 2 : ℤ))
    omega
  fin_cases i
  · have : (v 1 : ℕ) % 2 = 1 := hS (hvS 1 (by decide)); omega
  · have : (v 0 : ℕ) % 2 = 1 := hS (hvS 0 (by decide)); omega
  · have : (v 0 : ℕ) % 2 = 1 := hS (hvS 0 (by decide)); omega

private lemma greedyElem_eq_self_of_J_empty {J : Set ℕ+ → Set ℕ+}
    (hcoinf : CoInfiniteOnFinset J) {A : Set ℕ+}
    (hJsub : ∀ S : Set ℕ+, S ⊆ A → J S = ∅) (σ : ℕ+ → Fin 2)
    (hσ : ∀ k : ℕ+, σ k = 1 → k ∈ A) :
    ∀ n : ℕ, (greedyA J σ n : Set ℕ+) ⊆ A ∧
      (greedyA J σ n : Set ℕ+) ∪ (greedyB J σ n : Set ℕ+) = {x : ℕ+ | (x : ℕ) ≤ n} ∧
      greedyElem J σ n.succPNat = n.succPNat := by
  have hstep : ∀ (n : ℕ) (ihA : (greedyA J σ n : Set ℕ+) ⊆ A)
      (ihAB : (greedyA J σ n : Set ℕ+) ∪ (greedyB J σ n : Set ℕ+) = {x : ℕ+ | (x : ℕ) ≤ n}),
      greedyElem J σ n.succPNat = n.succPNat := by
    intro n ihA ihAB
    rw [greedyElem_def, Nat.natPred_succPNat]
    refine greedyNext_eq_of_cover hcoinf (fun x hx ↦ ?_) ?_ ?_ ?_
    · have hx' : x ∈ (greedyA J σ n : Set ℕ+) ∪ (greedyB J σ n : Set ℕ+) := by
        rw [ihAB, Set.mem_ofPred_eq]; change (x : ℕ) < n + 1 at hx; omega
      exact hx'.elim (fun h ↦ Or.inl (Or.inl h)) Or.inr
    · intro h
      have hm : n.succPNat ∈ (greedyA J σ n : Set ℕ+) ∪ (greedyB J σ n : Set ℕ+) := Or.inl h
      rw [ihAB, Set.mem_ofPred_eq, Nat.succPNat_coe] at hm; omega
    · intro h
      have hm : n.succPNat ∈ (greedyA J σ n : Set ℕ+) ∪ (greedyB J σ n : Set ℕ+) := Or.inr h
      rw [ihAB, Set.mem_ofPred_eq, Nat.succPNat_coe] at hm; omega
    · rw [hJsub _ ihA]; exact id
  have hinv : ∀ n : ℕ, (greedyA J σ n : Set ℕ+) ⊆ A ∧
      (greedyA J σ n : Set ℕ+) ∪ (greedyB J σ n : Set ℕ+) = {x : ℕ+ | (x : ℕ) ≤ n} := by
    intro n
    induction n with
    | zero =>
      simp only [greedyA_zero, greedyB_zero, Finset.coe_empty, Set.empty_union]
      refine ⟨Set.empty_subset A, ?_⟩
      ext x; simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff, not_le]; exact x.2
    | succ n ih =>
      rw [greedyA_succ, greedyB_succ, hstep n ih.1 ih.2]
      by_cases h1 : σ n.succPNat = 1
      · rw [ite_eq_left h1, ite_eq_left h1, Finset.coe_insert, Set.insert_union, ih.2,
          insert_succPNat_le]
        exact ⟨Set.insert_subset_iff.mpr ⟨hσ n.succPNat h1, ih.1⟩, rfl⟩
      · rw [ite_eq_right h1, ite_eq_right h1, Finset.coe_insert, Set.union_insert, ih.2,
          insert_succPNat_le]
        exact ⟨ih.1, rfl⟩
  exact fun n ↦ ⟨(hinv n).1, (hinv n).2, hstep n (hinv n).1 (hinv n).2⟩

/-- Conjunction counterexample for Proposition `\label{prop:fixed_point}` (lines 741–755):
`L = {![1, -2, 0], ![1, 1, -4]}` contains `x₀ - 2x₁ = 0`, admits a positive solution `![8, 4, 3]`,
and yields a monotone, co-infinite operator with `conjLinEqsOp L ∅ = ∅`, yet the set `A` of odd
positive integers belongs to `forbFamily (conjLinEqsOp L)`, satisfies `greedyF (conjLinEqsOp L)
(charEquiv A) = A` with minimum `1`, and is infinite (containing `3 ≥ 2 * 1`). -/
theorem conjLinEqsOp_fixedPoint_counterexample :
    let L : Finset (Fin 3 → ℤ) := {![1, -2, 0], ![1, 1, -4]}
    let A : Set ℕ+ := {a : ℕ+ | (a : ℕ) % 2 = 1}
    ![1, -2, 0] ∈ L ∧ ![1, 1, -4] ∈ L ∧
      (∃ v : Fin 3 → ℕ+, ∀ c ∈ L, ∑ j, c j * (v j : ℤ) = 0) ∧
      conjLinEqsOp L ∅ = ∅ ∧ Monotone (conjLinEqsOp L) ∧
      CoInfiniteOnFinset (conjLinEqsOp L) ∧ A ∈ forbFamily (conjLinEqsOp L) ∧
      IsLeast A 1 ∧ greedyF (conjLinEqsOp L) (charEquiv A) = A ∧
      A.Infinite ∧ ((3 : ℕ+) ∈ A ∧ ¬ ((3 : ℕ+) < 2 * 1)) := by
  intro L A
  have h1 : ![1, -2, 0] ∈ L := Finset.mem_insert_self _ _
  have h2 : ![1, 1, -4] ∈ L := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hsol : ∃ v : Fin 3 → ℕ+, ∀ c ∈ L, ∑ j, c j * (v j : ℤ) = 0 :=
    ⟨![8, 4, 3], fun c hc ↦ by
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · simp [Fin.sum_univ_three]
      · rw [Finset.mem_singleton.mp hc']; simp [Fin.sum_univ_three]⟩
  have hcoinf : CoInfiniteOnFinset (conjLinEqsOp L) :=
    fun S ↦ (conjLinEqsOp_counter_finite L h1 h2 S).infinite_compl
  have hJsub : ∀ S : Set ℕ+, S ⊆ A → conjLinEqsOp L S = ∅ :=
    fun _ hS ↦ conjLinEqsOp_counter_eq_empty_of_subset_odd L h1 h2 hS
  have hforb : A ∈ forbFamily (conjLinEqsOp L) := by
    rw [mem_forbFamily_iff]; intro x _; rw [hJsub _ Set.inter_subset_left]; exact id
  have helem_id : ∀ k : ℕ+, greedyElem (conjLinEqsOp L) (charEquiv A) k = k := fun k ↦ by
    have hk := (greedyElem_eq_self_of_J_empty hcoinf hJsub (charEquiv A)
      (fun m hm ↦ (charEquiv_eq_one_iff A m).mp hm) k.natPred).2.2
    rwa [PNat.succPNat_natPred] at hk
  have hfix : greedyF (conjLinEqsOp L) (charEquiv A) = A := by
    ext x; rw [mem_greedyF_iff]; simp only [charEquiv_eq_one_iff]
    exact ⟨fun ⟨k, hkx, hkA⟩ ↦ (helem_id k ▸ hkx) ▸ hkA, fun hxA ↦ ⟨x, helem_id x, hxA⟩⟩
  have hAinf : A.Infinite := by
    let f : ℕ → ℕ+ := fun k ↦ ⟨2 * k + 1, Nat.succ_pos _⟩
    refine (Set.infinite_range_of_injective (f := f) fun k₁ k₂ hk ↦ by
      have hcoe := congrArg (fun p : ℕ+ ↦ (p : ℕ)) hk
      change 2 * k₁ + 1 = 2 * k₂ + 1 at hcoe; omega).mono ?_
    rintro _ ⟨k, rfl⟩; change (2 * k + 1) % 2 = 1; omega
  refine ⟨h1, h2, hsol, conjLinEqsOp_empty (by norm_num : 2 ≤ 3) L, conjLinEqsOp_mono L,
    hcoinf, hforb, ⟨by change (1 : ℕ) % 2 = 1; norm_num, fun a _ ↦ pnat_one_le a⟩,
    hfix, hAinf, ⟨by change (3 : ℕ) % 2 = 1; norm_num, by decide⟩⟩

end Papers.arxiv_2306_10895
