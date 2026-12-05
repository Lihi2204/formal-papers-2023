module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amrita Mandal, Bibhas Adhikari, "A
   characterization of orthogonal permutative matrices of order 4", arXiv:2303.06467v1,
   https://arxiv.org/abs/2303.06467v1, DOI: https://doi.org/10.1016/j.laa.2022.08.032. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06467.Defs
public import Mathlib.Analysis.Complex.Basic

/-!
# Chains of Orthogonal Permutative Matrix Groups of Order 4

Subgroup structures and inclusion chains inside `Matrix.orthogonalGroup (Fin 4) R` built from the
parametric orthogonal permutative matrix (OPM) subfamilies `𝒳_j`, `𝒴_j`, `𝒵_j` (`j = 1, 2, 3, 4`)
for Mandal and Adhikari, *A characterization of orthogonal permutative matrices of order 4*
(`arXiv:2303.06467`), together with commutativity and cyclic-permutation polynomial representations
of `P_{(34)} 𝒳_3`, `P_{(24)} 𝒴_3`, `P_{(23)} 𝒵_3`, and the explicit counterexample showing that
order-`4` OPMs are not closed under matrix multiplication, all proved under standard Lean axioms.

## Main declarations

- Subgroup carriers in `Subgroup (Matrix.orthogonalGroup (Fin 4) R)` over any `[CommRing R]`:
  - `𝒳`-family: `opmSubgroupP34X₃`, `opmSubgroupP34X₃UnionP34X`, `opmSubgroupP34X₃UnionX`,
    `opmSubgroupFourX`, plus `mem_*_iff`, orthogonality, and `IsOrthogonalPermutative` lemmas.
  - `𝒴`-family: `opmSubgroupP24Y₃`, `opmSubgroupP24Y₃UnionP24Y`, `opmSubgroupP24Y₃UnionY`,
    `opmSubgroupFourY`, plus `mem_*_iff`, orthogonality, and `IsOrthogonalPermutative` lemmas.
  - `𝒵`-family: `opmSubgroupP23Z₃`, `opmSubgroupP23Z₃UnionP23Z`, `opmSubgroupP23Z₃UnionZ`,
    `opmSubgroupFourZ`, plus `mem_*_iff`, orthogonality, and `IsOrthogonalPermutative` lemmas.
- Subgroup chains (`\label{prop:complex gp}` and real/rational specializations):
  `opmSubgroupChainX_left`, `opmSubgroupChainX_right`, `opmSubgroupChainY_left`,
  `opmSubgroupChainY_right`, `opmSubgroupChainZ_left`, `opmSubgroupChainZ_right`, and explicit
  complex, real, and rational chain theorems `opmSubgroupChains_complex`,
  `opmSubgroupChains_real`, `opmSubgroupChains_rat`.
- Commutativity, polynomial representation, and non-group witness (Remark 2.4):
  `mul_comm_opmSubgroupP34X₃`, `mul_comm_opmSubgroupP24Y₃`, `mul_comm_opmSubgroupP23Z₃`,
  `commGroupOpmSubgroupP34X₃`, `commGroupOpmSubgroupP24Y₃`,
  `commGroupOpmSubgroupP23Z₃`, `exists_poly_permFour1324_of_mem_P34X₃`,
  `exists_poly_permFour1234_of_mem_P24Y₃`, `exists_poly_permFour1342_of_mem_P23Z₃`,
  `remarkOpmWitnessA`, `remarkOpmWitnessB`, `remarkOpmWitness_mul_eq`,
  `not_isPermutative_remarkOpmWitness_mul`, `not_isOrthogonalPermutative_remarkOpmWitness_mul`,
  `not_mul_closed_isOrthogonalPermutative_real`, `not_mul_closed_isOrthogonalPermutative_complex`.

## Source correspondence

Corresponds to `main.tex`, Section 2:
- Theorem (`\label{prop:complex gp}`, lines 388–483) and real/rational subgroup chain remark
  (line 544).
- Remark (lines 488–500): parts (1) and (2).
-/

public section

namespace Papers.arxiv_2303_06467

open Matrix

/-! ### 1. Cyclic group-ring helper `c4` and coset decomposition of `P_{(34)} 𝒳_j` and `𝒳_j` -/

section CyclicFourAlgebra

variable {R : Type*} [CommRing R]

private def c4 (x y z w : R) : Matrix (Fin 4) (Fin 4) R :=
  x • (1 : Matrix (Fin 4) (Fin 4) R) + y • permFour12_34.permMatrix R +
    z • permFour1324.permMatrix R + w • permFour1423.permMatrix R

private lemma permMatrix_apply_eq_ite {n S : Type*} [DecidableEq n] [Zero S] [One S]
    (σ : Equiv.Perm n) (i j : n) :
    σ.permMatrix S i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

private lemma c4_eq_of (x y z w : R) :
    c4 x y z w = Matrix.of ![![x, y, z, w], ![y, x, w, z], ![w, z, x, y], ![z, w, y, x]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [c4]

private lemma c4_one : c4 (1 : R) 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [c4_eq_of]

private lemma c4_neg (x y z w : R) : -c4 x y z w = c4 (-x) (-y) (-z) (-w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [c4_eq_of]

private lemma c4_transpose (x y z w : R) : (c4 x y z w)ᵀ = c4 x y w z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [c4_eq_of]

private lemma c4_mul (x₁ y₁ z₁ w₁ x₂ y₂ z₂ w₂ : R) :
    c4 x₁ y₁ z₁ w₁ * c4 x₂ y₂ z₂ w₂ =
      c4 (x₁ * x₂ + y₁ * y₂ + z₁ * w₂ + w₁ * z₂)
        (x₁ * y₂ + y₁ * x₂ + z₁ * z₂ + w₁ * w₂)
        (x₁ * z₂ + y₁ * w₂ + z₁ * x₂ + w₁ * y₂)
        (x₁ * w₂ + y₁ * z₂ + z₁ * y₂ + w₁ * x₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [c4_eq_of, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma c4_mul_comm (x₁ y₁ z₁ w₁ x₂ y₂ z₂ w₂ : R) :
    c4 x₁ y₁ z₁ w₁ * c4 x₂ y₂ z₂ w₂ = c4 x₂ y₂ z₂ w₂ * c4 x₁ y₁ z₁ w₁ := by
  rw [c4_mul, c4_mul]
  congr 1 <;> ring

private lemma c4_isPermutative (x y z w : R) : (c4 x y z w).IsPermutative := by
  rw [isPermutative_iff_row_zero]
  intro i
  fin_cases i
  · refine ⟨1, fun j ↦ ?_⟩
    fin_cases j <;> simp [c4_eq_of]
  · refine ⟨permFour12_34, fun j ↦ ?_⟩
    fin_cases j <;> simp [c4_eq_of]
  · refine ⟨permFour1423, fun j ↦ ?_⟩
    fin_cases j <;> simp [c4_eq_of]
  · refine ⟨permFour1324, fun j ↦ ?_⟩
    fin_cases j <;> simp [c4_eq_of]

private lemma permFour34_mul_self :
    permFour34.permMatrix R * permFour34.permMatrix R = 1 := by
  ext i j
  rw [permMatrix_mul_apply, permMatrix_apply_eq_ite]
  fin_cases i <;> fin_cases j <;> simp

private lemma permFour23_mul_self :
    permFour23.permMatrix R * permFour23.permMatrix R = 1 := by
  ext i j
  rw [permMatrix_mul_apply, permMatrix_apply_eq_ite]
  fin_cases i <;> fin_cases j <;> simp

private lemma permFour24_mul_self :
    permFour24.permMatrix R * permFour24.permMatrix R = 1 := by
  ext i j
  rw [permMatrix_mul_apply, permMatrix_apply_eq_ite]
  fin_cases i <;> fin_cases j <;> simp

private lemma permFour34_transpose :
    (permFour34.permMatrix R)ᵀ = permFour34.permMatrix R := by
  ext i j
  rw [transpose_apply, permMatrix_apply_eq_ite, permMatrix_apply_eq_ite]
  fin_cases i <;> fin_cases j <;> simp

private lemma permFour34_conj_c4 (x y z w : R) :
    permFour34.permMatrix R * c4 x y z w * permFour34.permMatrix R = c4 x y w z := by
  ext i j
  rw [mul_permMatrix_apply, permMatrix_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [c4_eq_of]

private lemma permFour1324_eq_c4 : permFour1324.permMatrix R = c4 0 0 1 0 := by
  ext i j
  rw [permMatrix_apply_eq_ite]
  fin_cases i <;> fin_cases j <;> simp [c4_eq_of]

private lemma permFour12_34_eq_c4 : permFour12_34.permMatrix R = c4 0 1 0 0 := by
  ext i j
  rw [permMatrix_apply_eq_ite]
  fin_cases i <;> fin_cases j <;> simp [c4_eq_of]

private lemma permFour1423_eq_c4 : permFour1423.permMatrix R = c4 0 0 0 1 := by
  ext i j
  rw [permMatrix_apply_eq_ite]
  fin_cases i <;> fin_cases j <;> simp [c4_eq_of]

private lemma permFour1324_pow_two :
    (permFour1324.permMatrix R) ^ 2 = permFour12_34.permMatrix R := by
  rw [sq, permFour1324_eq_c4, permFour12_34_eq_c4, c4_mul]
  simp

private lemma permFour1324_pow_three :
    (permFour1324.permMatrix R) ^ 3 = permFour1423.permMatrix R := by
  rw [pow_succ, permFour1324_pow_two, permFour12_34_eq_c4, permFour1324_eq_c4,
    permFour1423_eq_c4, c4_mul]
  simp

private lemma c4_eq_poly_permFour1324 (x y z w : R) :
    c4 x y z w = x • (1 : Matrix (Fin 4) (Fin 4) R) + z • permFour1324.permMatrix R +
      y • (permFour1324.permMatrix R) ^ 2 + w • (permFour1324.permMatrix R) ^ 3 := by
  rw [permFour1324_pow_two, permFour1324_pow_three]
  simp only [c4]
  abel

private lemma permFour34_mul_opmMatMPlus (x z : R) :
    permFour34.permMatrix R * opmMatMPlus x z = c4 x (-x) z (1 - z) := by
  ext i j
  rw [permMatrix_mul_apply, opmMatMPlus_eq, c4_eq_of]
  fin_cases i <;> fin_cases j <;> simp

private lemma permFour34_mul_opmMatMMinus (x z : R) :
    permFour34.permMatrix R * opmMatMMinus x z = c4 x (-x) z (-1 - z) := by
  ext i j
  rw [permMatrix_mul_apply, opmMatMMinus_eq, c4_eq_of]
  fin_cases i <;> fin_cases j <;> simp

private lemma permFour34_mul_opmMatNPlus (x z : R) :
    permFour34.permMatrix R * opmMatNPlus x z = c4 x (1 - x) z (-z) := by
  ext i j
  rw [permMatrix_mul_apply, opmMatNPlus_eq, c4_eq_of]
  fin_cases i <;> fin_cases j <;> simp

private lemma permFour34_mul_opmMatNMinus (x z : R) :
    permFour34.permMatrix R * opmMatNMinus x z = c4 x (-1 - x) z (-z) := by
  ext i j
  rw [permMatrix_mul_apply, opmMatNMinus_eq, c4_eq_of]
  fin_cases i <;> fin_cases j <;> simp

variable (R)

private def cosetRepX : Fin 4 → Matrix (Fin 4) (Fin 4) R
  | 0 => permFour1324.permMatrix R
  | 1 => -permFour1324.permMatrix R
  | 2 => 1
  | 3 => -1

private def p34SetX₃ : Set (Matrix (Fin 4) (Fin 4) R) :=
  {M | ∃ B ∈ opmFourX₃ R, M = permFour34.permMatrix R * B}

private def p34SetXSub (j : Fin 4) : Set (Matrix (Fin 4) (Fin 4) R) :=
  {M | ∃ B ∈ opmFourXSub R j, M = permFour34.permMatrix R * B}

variable {R}

private lemma mem_p34SetX₃_iff_c4 {M : Matrix (Fin 4) (Fin 4) R} :
    M ∈ p34SetX₃ R ↔ ∃ x z : R, x ^ 2 + z ^ 2 - x = 0 ∧ M = c4 x (1 - x) z (-z) := by
  dsimp only [p34SetX₃]
  simp only [Set.mem_ofPred_eq, mem_opmFourX₃_iff]
  constructor
  · rintro ⟨_, ⟨x, z, hxz, rfl⟩, rfl⟩
    exact ⟨x, z, hxz, permFour34_mul_opmMatNPlus x z⟩
  · rintro ⟨x, z, hxz, rfl⟩
    exact ⟨opmMatNPlus x z, ⟨x, z, hxz, rfl⟩, (permFour34_mul_opmMatNPlus x z).symm⟩

private lemma one_mem_p34SetX₃ : (1 : Matrix (Fin 4) (Fin 4) R) ∈ p34SetX₃ R :=
  mem_p34SetX₃_iff_c4.mpr ⟨1, 0, by ring, by simpa using c4_one.symm⟩

private lemma permFour12_34_mem_p34SetX₃ : permFour12_34.permMatrix R ∈ p34SetX₃ R :=
  mem_p34SetX₃_iff_c4.mpr ⟨0, 0, by ring, by simpa using permFour12_34_eq_c4⟩

private lemma transpose_mem_p34SetX₃ {M : Matrix (Fin 4) (Fin 4) R} (hM : M ∈ p34SetX₃ R) :
    Mᵀ ∈ p34SetX₃ R := by
  obtain ⟨x, z, hxz, rfl⟩ := mem_p34SetX₃_iff_c4.mp hM
  rw [c4_transpose]
  exact mem_p34SetX₃_iff_c4.mpr ⟨x, -z, by linear_combination hxz, by simp⟩

private lemma mul_mem_p34SetX₃ {M₁ M₂ : Matrix (Fin 4) (Fin 4) R}
    (h₁ : M₁ ∈ p34SetX₃ R) (h₂ : M₂ ∈ p34SetX₃ R) :
    M₁ * M₂ ∈ p34SetX₃ R := by
  obtain ⟨x₁, z₁, hx₁, rfl⟩ := mem_p34SetX₃_iff_c4.mp h₁
  obtain ⟨x₂, z₂, hx₂, rfl⟩ := mem_p34SetX₃_iff_c4.mp h₂
  rw [c4_mul]
  refine mem_p34SetX₃_iff_c4.mpr
    ⟨x₁ * x₂ + (1 - x₁) * (1 - x₂) + z₁ * -z₂ + -z₁ * z₂,
      x₁ * z₂ + (1 - x₁) * -z₂ + z₁ * x₂ + -z₁ * (1 - x₂),
      by linear_combination (4 * (x₁ ^ 2 + z₁ ^ 2 - x₁) + 1) * hx₂ + hx₁, ?_⟩
  congr 1 <;> ring

private lemma mul_comm_of_mem_p34SetX₃ {M₁ M₂ : Matrix (Fin 4) (Fin 4) R}
    (h₁ : M₁ ∈ p34SetX₃ R) (h₂ : M₂ ∈ p34SetX₃ R) :
    M₁ * M₂ = M₂ * M₁ := by
  obtain ⟨x₁, z₁, _, rfl⟩ := mem_p34SetX₃_iff_c4.mp h₁
  obtain ⟨x₂, z₂, _, rfl⟩ := mem_p34SetX₃_iff_c4.mp h₂
  exact c4_mul_comm _ _ _ _ _ _ _ _

private lemma isOrthogonalPermutative_of_mem_p34SetX₃ {M : Matrix (Fin 4) (Fin 4) R}
    (hM : M ∈ p34SetX₃ R) : M.IsOrthogonalPermutative := by
  obtain ⟨x, z, hxz, rfl⟩ := mem_p34SetX₃_iff_c4.mp hM
  rw [isOrthogonalPermutative_iff]
  refine ⟨(mem_orthogonalGroup_iff (Fin 4) R).mpr ?_, c4_isPermutative _ _ _ _⟩
  rw [c4_transpose, c4_mul, ← c4_one]
  congr 1
  · linear_combination 2 * hxz
  · linear_combination -2 * hxz
  · ring
  · ring

private lemma cosetRepX_eq_c4 (j : Fin 4) :
    ∃ a b c d : R, cosetRepX R j = c4 a b c d := by
  fin_cases j
  · exact ⟨0, 0, 1, 0, permFour1324_eq_c4⟩
  · refine ⟨0, 0, -1, 0, ?_⟩
    change -permFour1324.permMatrix R = c4 0 0 (-1) 0
    rw [permFour1324_eq_c4, c4_neg]; simp
  · exact ⟨1, 0, 0, 0, c4_one.symm⟩
  · refine ⟨-1, 0, 0, 0, ?_⟩
    change -(1 : Matrix (Fin 4) (Fin 4) R) = c4 (-1) 0 0 0
    rw [← c4_one, c4_neg]; simp

private lemma cosetRepX_comm_c4 (j : Fin 4) (x y z w : R) :
    cosetRepX R j * c4 x y z w = c4 x y z w * cosetRepX R j := by
  obtain ⟨a, b, c, d, h⟩ := cosetRepX_eq_c4 (R := R) j
  rw [h, c4_mul_comm]

private lemma cosetRepX_comm_mem_p34SetX₃ (j : Fin 4) {H : Matrix (Fin 4) (Fin 4) R}
    (hH : H ∈ p34SetX₃ R) : cosetRepX R j * H = H * cosetRepX R j := by
  obtain ⟨x, z, _, rfl⟩ := mem_p34SetX₃_iff_c4.mp hH
  exact cosetRepX_comm_c4 j _ _ _ _

private lemma cosetRepX_sq_mem_p34SetX₃ (j : Fin 4) :
    cosetRepX R j * cosetRepX R j ∈ p34SetX₃ R := by
  fin_cases j
  · change permFour1324.permMatrix R * permFour1324.permMatrix R ∈ p34SetX₃ R
    rw [← sq, permFour1324_pow_two]
    exact permFour12_34_mem_p34SetX₃
  · change (-permFour1324.permMatrix R) * (-permFour1324.permMatrix R) ∈ p34SetX₃ R
    rw [neg_mul_neg, ← sq, permFour1324_pow_two]
    exact permFour12_34_mem_p34SetX₃
  · simpa [cosetRepX] using one_mem_p34SetX₃ (R := R)
  · change (-1 : Matrix (Fin 4) (Fin 4) R) * (-1) ∈ p34SetX₃ R
    simpa using one_mem_p34SetX₃ (R := R)

private lemma cosetRepX_isOrthogonalPermutative (j : Fin 4) :
    (cosetRepX R j).IsOrthogonalPermutative := by
  fin_cases j
  · exact isOrthogonalPermutative_permMatrix permFour1324
  · exact (isOrthogonalPermutative_permMatrix permFour1324).neg
  · exact isOrthogonalPermutative_one
  · exact isOrthogonalPermutative_one.neg

private lemma mem_p34SetXSub_iff_coset (j : Fin 4) {M : Matrix (Fin 4) (Fin 4) R} :
    M ∈ p34SetXSub R j ↔ ∃ H ∈ p34SetX₃ R, M = cosetRepX R j * H := by
  fin_cases j
  · change M ∈ p34SetXSub R 0 ↔ ∃ H ∈ p34SetX₃ R, M = permFour1324.permMatrix R * H
    dsimp only [p34SetXSub]
    simp only [Set.mem_ofPred_eq, opmFourXSub_zero, mem_opmFourX₁_iff]
    constructor
    · rintro ⟨_, ⟨x, z, hxz, rfl⟩, rfl⟩
      refine ⟨c4 z (1 - z) (-x) x, mem_p34SetX₃_iff_c4.mpr ⟨z, -x, by linear_combination hxz,
        by simp⟩, ?_⟩
      rw [permFour34_mul_opmMatMPlus, permFour1324_eq_c4, c4_mul]
      congr 1 <;> ring
    · rintro ⟨H, hH, rfl⟩
      obtain ⟨a, b, hab, rfl⟩ := mem_p34SetX₃_iff_c4.mp hH
      refine ⟨opmMatMPlus (-b) a, ⟨-b, a, by linear_combination hab, rfl⟩, ?_⟩
      rw [permFour34_mul_opmMatMPlus, permFour1324_eq_c4, c4_mul]
      congr 1 <;> ring
  · change M ∈ p34SetXSub R 1 ↔ ∃ H ∈ p34SetX₃ R, M = (-permFour1324.permMatrix R) * H
    dsimp only [p34SetXSub]
    simp only [Set.mem_ofPred_eq, opmFourXSub_one, mem_opmFourX₂_iff]
    constructor
    · rintro ⟨_, ⟨x, z, hxz, rfl⟩, rfl⟩
      refine ⟨c4 (-z) (1 - -z) x (-x), mem_p34SetX₃_iff_c4.mpr ⟨-z, x, by linear_combination hxz,
        rfl⟩, ?_⟩
      rw [permFour34_mul_opmMatMMinus, permFour1324_eq_c4, c4_neg, c4_mul]
      congr 1 <;> ring
    · rintro ⟨H, hH, rfl⟩
      obtain ⟨a, b, hab, rfl⟩ := mem_p34SetX₃_iff_c4.mp hH
      refine ⟨opmMatMMinus b (-a), ⟨b, -a, by linear_combination hab, rfl⟩, ?_⟩
      rw [permFour34_mul_opmMatMMinus, permFour1324_eq_c4, c4_neg, c4_mul]
      congr 1 <;> ring
  · change M ∈ p34SetXSub R 2 ↔ ∃ H ∈ p34SetX₃ R, M = 1 * H
    simp [p34SetXSub, p34SetX₃]
  · change M ∈ p34SetXSub R 3 ↔ ∃ H ∈ p34SetX₃ R, M = (-1 : Matrix (Fin 4) (Fin 4) R) * H
    dsimp only [p34SetXSub]
    simp only [Set.mem_ofPred_eq, opmFourXSub_three, mem_opmFourX₄_iff]
    constructor
    · rintro ⟨_, ⟨x, z, hxz, rfl⟩, rfl⟩
      refine ⟨c4 (-x) (1 - -x) (-z) z, mem_p34SetX₃_iff_c4.mpr ⟨-x, -z, by linear_combination hxz,
        by simp⟩, ?_⟩
      rw [permFour34_mul_opmMatNMinus, neg_one_mul, c4_neg]
      congr 1 <;> ring
    · rintro ⟨H, hH, rfl⟩
      obtain ⟨a, b, hab, rfl⟩ := mem_p34SetX₃_iff_c4.mp hH
      refine ⟨opmMatNMinus (-a) (-b), ⟨-a, -b, by linear_combination hab, rfl⟩, ?_⟩
      rw [permFour34_mul_opmMatNMinus, neg_one_mul, c4_neg]
      congr 1; ring

private lemma mem_opmFourXSub_iff_p34 (j : Fin 4) {M : Matrix (Fin 4) (Fin 4) R} :
    M ∈ opmFourXSub R j ↔ permFour34.permMatrix R * M ∈ p34SetXSub R j := by
  dsimp only [p34SetXSub]
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨M, h, rfl⟩, fun ⟨B, hB, heq⟩ ↦ ?_⟩
  have h1 := congrArg (permFour34.permMatrix R * ·) heq
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, permFour34_mul_self, Matrix.one_mul,
    Matrix.one_mul] at h1
  exact h1 ▸ hB

private lemma mem_opmFourXSub_iff_coset (j : Fin 4) {M : Matrix (Fin 4) (Fin 4) R} :
    M ∈ opmFourXSub R j ↔
      ∃ H ∈ p34SetX₃ R, M = permFour34.permMatrix R * (cosetRepX R j * H) := by
  rw [mem_opmFourXSub_iff_p34, mem_p34SetXSub_iff_coset]
  constructor
  · rintro ⟨H, hH, heq⟩
    refine ⟨H, hH, ?_⟩
    have h1 := congrArg (permFour34.permMatrix R * ·) heq
    rwa [← Matrix.mul_assoc, permFour34_mul_self, Matrix.one_mul] at h1
  · rintro ⟨H, hH, rfl⟩
    exact ⟨H, hH, by rw [← Matrix.mul_assoc, permFour34_mul_self, Matrix.one_mul]⟩

private lemma isOrthogonalPermutative_of_mem_p34SetXSub {j : Fin 4} {M : Matrix (Fin 4) (Fin 4) R}
    (hM : M ∈ p34SetXSub R j) : M.IsOrthogonalPermutative := by
  obtain ⟨H, hH, rfl⟩ := (mem_p34SetXSub_iff_coset j).mp hM
  have hOH := isOrthogonalPermutative_of_mem_p34SetX₃ hH
  have hOu := cosetRepX_isOrthogonalPermutative (R := R) j
  obtain ⟨a, b, c, d, hu⟩ := cosetRepX_eq_c4 (R := R) j
  obtain ⟨x, z, _, hHc⟩ := mem_p34SetX₃_iff_c4.mp hH
  rw [isOrthogonalPermutative_iff]
  refine ⟨Submonoid.mul_mem _ hOu.mem_orthogonalGroup hOH.mem_orthogonalGroup, ?_⟩
  rw [hu, hHc, c4_mul]
  exact c4_isPermutative _ _ _ _

private lemma isOrthogonalPermutative_of_mem_opmFourXSub {j : Fin 4} {M : Matrix (Fin 4) (Fin 4) R}
    (hM : M ∈ opmFourXSub R j) : M.IsOrthogonalPermutative := by
  obtain ⟨H, hH, rfl⟩ := (mem_opmFourXSub_iff_coset j).mp hM
  exact (isOrthogonalPermutative_of_mem_p34SetXSub
    ((mem_p34SetXSub_iff_coset j).mpr ⟨H, hH, rfl⟩)).permMatrix_mul permFour34

private lemma transpose_eq_self_of_mem_opmFourXSub {j : Fin 4} {M : Matrix (Fin 4) (Fin 4) R}
    (hM : M ∈ opmFourXSub R j) : Mᵀ = M := by
  fin_cases j
  · change M ∈ opmFourXSub R 0 at hM
    rw [opmFourXSub_zero, mem_opmFourX₁_iff] at hM
    obtain ⟨x, z, _, rfl⟩ := hM
    ext r s; fin_cases r <;> fin_cases s <;> simp [opmMatMPlus_eq]
  · change M ∈ opmFourXSub R 1 at hM
    rw [opmFourXSub_one, mem_opmFourX₂_iff] at hM
    obtain ⟨x, z, _, rfl⟩ := hM
    ext r s; fin_cases r <;> fin_cases s <;> simp [opmMatMMinus_eq]
  · change M ∈ opmFourXSub R 2 at hM
    rw [opmFourXSub_two, mem_opmFourX₃_iff] at hM
    obtain ⟨x, z, _, rfl⟩ := hM
    ext r s; fin_cases r <;> fin_cases s <;> simp [opmMatNPlus_eq]
  · change M ∈ opmFourXSub R 3 at hM
    rw [opmFourXSub_three, mem_opmFourX₄_iff] at hM
    obtain ⟨x, z, _, rfl⟩ := hM
    ext r s; fin_cases r <;> fin_cases s <;> simp [opmMatNMinus_eq]

private lemma permFour34_conj_eq_transpose_of_mem_p34SetXSub {j : Fin 4}
    {M : Matrix (Fin 4) (Fin 4) R} (hM : M ∈ p34SetXSub R j) :
    permFour34.permMatrix R * M * permFour34.permMatrix R = Mᵀ := by
  obtain ⟨H, hH, rfl⟩ := (mem_p34SetXSub_iff_coset j).mp hM
  obtain ⟨a, b, c, d, hu⟩ := cosetRepX_eq_c4 (R := R) j
  obtain ⟨x, z, _, hHc⟩ := mem_p34SetX₃_iff_c4.mp hH
  rw [hu, hHc, c4_mul, permFour34_conj_c4, c4_transpose]

private lemma transpose_mem_p34SetXSub {j : Fin 4} {M : Matrix (Fin 4) (Fin 4) R}
    (hM : M ∈ p34SetXSub R j) : Mᵀ ∈ p34SetXSub R j := by
  obtain ⟨H, hH, rfl⟩ := (mem_p34SetXSub_iff_coset j).mp hM
  have hOrthU := (cosetRepX_isOrthogonalPermutative (R := R) j).mem_orthogonalGroup
  have hUtU : (cosetRepX R j)ᵀ * cosetRepX R j = 1 :=
    (mem_orthogonalGroup_iff' (Fin 4) R).mp hOrthU
  have hsq : cosetRepX R j * cosetRepX R j ∈ p34SetX₃ R := cosetRepX_sq_mem_p34SetX₃ j
  have hOrthSq := (isOrthogonalPermutative_of_mem_p34SetX₃ hsq).mem_orthogonalGroup
  have hSqInv := (mem_orthogonalGroup_iff (Fin 4) R).mp hOrthSq
  have hUt : (cosetRepX R j)ᵀ = cosetRepX R j * (cosetRepX R j * cosetRepX R j)ᵀ := by
    calc
      (cosetRepX R j)ᵀ =
          (cosetRepX R j)ᵀ * ((cosetRepX R j * cosetRepX R j) *
            (cosetRepX R j * cosetRepX R j)ᵀ) := by rw [hSqInv, Matrix.mul_one]
      _ = ((cosetRepX R j)ᵀ * cosetRepX R j * cosetRepX R j) *
            (cosetRepX R j * cosetRepX R j)ᵀ := by simp only [Matrix.mul_assoc]
      _ = cosetRepX R j * (cosetRepX R j * cosetRepX R j)ᵀ := by rw [hUtU, Matrix.one_mul]
  have hrew : (cosetRepX R j * H)ᵀ =
      cosetRepX R j * (Hᵀ * (cosetRepX R j * cosetRepX R j)ᵀ) := by
    calc
      (cosetRepX R j * H)ᵀ = Hᵀ * (cosetRepX R j * (cosetRepX R j * cosetRepX R j)ᵀ) := by
        rw [transpose_mul, hUt]
      _ = (Hᵀ * cosetRepX R j) * (cosetRepX R j * cosetRepX R j)ᵀ := by
        rw [Matrix.mul_assoc]
      _ = (cosetRepX R j * Hᵀ) * (cosetRepX R j * cosetRepX R j)ᵀ := by
        rw [← cosetRepX_comm_mem_p34SetX₃ j (transpose_mem_p34SetX₃ hH)]
      _ = cosetRepX R j * (Hᵀ * (cosetRepX R j * cosetRepX R j)ᵀ) := by
        rw [Matrix.mul_assoc]
  rw [hrew]
  exact (mem_p34SetXSub_iff_coset j).mpr
    ⟨Hᵀ * (cosetRepX R j * cosetRepX R j)ᵀ,
      mul_mem_p34SetX₃ (transpose_mem_p34SetX₃ hH) (transpose_mem_p34SetX₃ hsq), rfl⟩

private lemma mul_mem_p34SetX₃_union_p34SetXSub {j : Fin 4} {M₁ M₂ : Matrix (Fin 4) (Fin 4) R}
    (h₁ : M₁ ∈ p34SetX₃ R ∪ p34SetXSub R j) (h₂ : M₂ ∈ p34SetX₃ R ∪ p34SetXSub R j) :
    M₁ * M₂ ∈ p34SetX₃ R ∪ p34SetXSub R j := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Or.inl (mul_mem_p34SetX₃ h₁ h₂)
  · obtain ⟨H₂, hH₂, rfl⟩ := (mem_p34SetXSub_iff_coset j).mp h₂
    refine Or.inr ((mem_p34SetXSub_iff_coset j).mpr ⟨M₁ * H₂, mul_mem_p34SetX₃ h₁ hH₂, ?_⟩)
    rw [← Matrix.mul_assoc, ← cosetRepX_comm_mem_p34SetX₃ j h₁, Matrix.mul_assoc]
  · obtain ⟨H₁, hH₁, rfl⟩ := (mem_p34SetXSub_iff_coset j).mp h₁
    exact Or.inr ((mem_p34SetXSub_iff_coset j).mpr
      ⟨H₁ * M₂, mul_mem_p34SetX₃ hH₁ h₂, Matrix.mul_assoc _ _ _⟩)
  · obtain ⟨H₁, hH₁, rfl⟩ := (mem_p34SetXSub_iff_coset j).mp h₁
    obtain ⟨H₂, hH₂, rfl⟩ := (mem_p34SetXSub_iff_coset j).mp h₂
    refine Or.inl ?_
    have hrew : cosetRepX R j * H₁ * (cosetRepX R j * H₂) =
        (cosetRepX R j * cosetRepX R j) * (H₁ * H₂) := by
      calc
        cosetRepX R j * H₁ * (cosetRepX R j * H₂) =
            cosetRepX R j * (H₁ * cosetRepX R j) * H₂ := by simp only [Matrix.mul_assoc]
        _ = cosetRepX R j * (cosetRepX R j * H₁) * H₂ := by
            rw [← cosetRepX_comm_mem_p34SetX₃ j hH₁]
        _ = (cosetRepX R j * cosetRepX R j) * (H₁ * H₂) := by simp only [Matrix.mul_assoc]
    rw [hrew]
    exact mul_mem_p34SetX₃ (cosetRepX_sq_mem_p34SetX₃ j) (mul_mem_p34SetX₃ hH₁ hH₂)

private lemma mul_mem_p34SetX₃_union_opmFourXSub {j : Fin 4} {M₁ M₂ : Matrix (Fin 4) (Fin 4) R}
    (h₁ : M₁ ∈ p34SetX₃ R ∪ opmFourXSub R j) (h₂ : M₂ ∈ p34SetX₃ R ∪ opmFourXSub R j) :
    M₁ * M₂ ∈ p34SetX₃ R ∪ opmFourXSub R j := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Or.inl (mul_mem_p34SetX₃ h₁ h₂)
  · refine Or.inr ?_
    rw [mem_opmFourXSub_iff_p34] at h₂ ⊢
    have h₁_sub : M₁ ∈ p34SetXSub R 2 := by simpa [p34SetXSub, p34SetX₃] using h₁
    have hconj := permFour34_conj_eq_transpose_of_mem_p34SetXSub h₁_sub
    have hrew : permFour34.permMatrix R * (M₁ * M₂) =
        M₁ᵀ * (permFour34.permMatrix R * M₂) := by
      calc
        permFour34.permMatrix R * (M₁ * M₂) =
            (permFour34.permMatrix R * M₁ * permFour34.permMatrix R) *
              (permFour34.permMatrix R * M₂) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (permFour34.permMatrix R) (permFour34.permMatrix R) M₂,
            permFour34_mul_self, Matrix.one_mul]
        _ = M₁ᵀ * (permFour34.permMatrix R * M₂) := by rw [hconj]
    rw [hrew]
    obtain ⟨H₂, hH₂, hM₂⟩ := (mem_p34SetXSub_iff_coset j).mp h₂
    rw [hM₂]
    refine (mem_p34SetXSub_iff_coset j).mpr
      ⟨M₁ᵀ * H₂, mul_mem_p34SetX₃ (transpose_mem_p34SetX₃ h₁) hH₂, ?_⟩
    rw [← Matrix.mul_assoc, ← cosetRepX_comm_mem_p34SetX₃ j (transpose_mem_p34SetX₃ h₁),
      Matrix.mul_assoc]
  · refine Or.inr ?_
    rw [mem_opmFourXSub_iff_p34] at h₁ ⊢
    obtain ⟨H₁, hH₁, hM₁⟩ := (mem_p34SetXSub_iff_coset j).mp h₁
    rw [← Matrix.mul_assoc, hM₁, Matrix.mul_assoc]
    exact (mem_p34SetXSub_iff_coset j).mpr ⟨H₁ * M₂, mul_mem_p34SetX₃ hH₁ h₂, rfl⟩
  · refine Or.inl ?_
    have hsymm₁ := transpose_eq_self_of_mem_opmFourXSub h₁
    obtain ⟨H₁, hH₁, rfl⟩ := (mem_opmFourXSub_iff_coset j).mp h₁
    obtain ⟨H₂, hH₂, rfl⟩ := (mem_opmFourXSub_iff_coset j).mp h₂
    have hrew : permFour34.permMatrix R * (cosetRepX R j * H₁) *
        (permFour34.permMatrix R * (cosetRepX R j * H₂)) = H₁ᵀ * H₂ := by
      calc
        permFour34.permMatrix R * (cosetRepX R j * H₁) *
            (permFour34.permMatrix R * (cosetRepX R j * H₂)) =
            (permFour34.permMatrix R * (cosetRepX R j * H₁))ᵀ *
              (permFour34.permMatrix R * (cosetRepX R j * H₂)) := by rw [hsymm₁]
        _ = H₁ᵀ * (cosetRepX R j)ᵀ *
              (permFour34.permMatrix R * permFour34.permMatrix R) *
              (cosetRepX R j * H₂) := by
            simp only [transpose_mul, permFour34_transpose, Matrix.mul_assoc]
        _ = H₁ᵀ * ((cosetRepX R j)ᵀ * cosetRepX R j) * H₂ := by
            rw [permFour34_mul_self, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = H₁ᵀ * H₂ := by
            rw [(mem_orthogonalGroup_iff' (Fin 4) R).mp
              (cosetRepX_isOrthogonalPermutative (R := R) j).mem_orthogonalGroup, Matrix.mul_one]
    rw [hrew]
    exact mul_mem_p34SetX₃ (transpose_mem_p34SetX₃ hH₁) hH₂

variable (R) in
private def fullSetX (j : Fin 4) : Set (Matrix (Fin 4) (Fin 4) R) :=
  {M | (∃ B ∈ opmFourX₃ R ∪ opmFourXSub R j, M = permFour34.permMatrix R * B) ∨
    M ∈ opmFourX₃ R ∪ opmFourXSub R j}

private lemma mem_fullSetX_iff_semidirect (j : Fin 4) {M : Matrix (Fin 4) (Fin 4) R} :
    M ∈ fullSetX R j ↔
      M ∈ p34SetX₃ R ∪ p34SetXSub R j ∨
        permFour34.permMatrix R * M ∈ p34SetX₃ R ∪ p34SetXSub R j := by
  dsimp only [fullSetX, p34SetX₃, p34SetXSub]
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro (⟨B, hB | hB, rfl⟩ | (hM | hM))
    · exact Or.inl (Or.inl ⟨B, hB, rfl⟩)
    · exact Or.inl (Or.inr ⟨B, hB, rfl⟩)
    · exact Or.inr (Or.inl ⟨M, hM, rfl⟩)
    · exact Or.inr (Or.inr ⟨M, hM, rfl⟩)
  · rintro ((⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩) | (⟨B, hB, heq⟩ | ⟨B, hB, heq⟩))
    · exact Or.inl ⟨B, Or.inl hB, rfl⟩
    · exact Or.inl ⟨B, Or.inr hB, rfl⟩
    · have h1 := congrArg (permFour34.permMatrix R * ·) heq
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, permFour34_mul_self, Matrix.one_mul,
        Matrix.one_mul] at h1
      exact Or.inr (Or.inl (h1 ▸ hB))
    · have h1 := congrArg (permFour34.permMatrix R * ·) heq
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, permFour34_mul_self, Matrix.one_mul,
        Matrix.one_mul] at h1
      exact Or.inr (Or.inr (h1 ▸ hB))

private lemma permFour34_conj_eq_transpose_of_mem_union {j : Fin 4}
    {M : Matrix (Fin 4) (Fin 4) R} (hM : M ∈ p34SetX₃ R ∪ p34SetXSub R j) :
    permFour34.permMatrix R * M * permFour34.permMatrix R = Mᵀ := by
  rcases hM with hM | hM
  · exact permFour34_conj_eq_transpose_of_mem_p34SetXSub (j := 2)
      (by simpa [p34SetXSub, p34SetX₃] using hM)
  · exact permFour34_conj_eq_transpose_of_mem_p34SetXSub hM

private lemma transpose_mem_union_p34SetX {j : Fin 4} {M : Matrix (Fin 4) (Fin 4) R}
    (hM : M ∈ p34SetX₃ R ∪ p34SetXSub R j) : Mᵀ ∈ p34SetX₃ R ∪ p34SetXSub R j := by
  rcases hM with hM | hM
  · exact Or.inl (transpose_mem_p34SetX₃ hM)
  · exact Or.inr (transpose_mem_p34SetXSub hM)

private lemma transpose_mem_fullSetX {j : Fin 4} {M : Matrix (Fin 4) (Fin 4) R}
    (hM : M ∈ fullSetX R j) : Mᵀ ∈ fullSetX R j := by
  rcases hM with ⟨B, hB, rfl⟩ | (hM | hM)
  · rw [mem_fullSetX_iff_semidirect]
    refine Or.inl (transpose_mem_union_p34SetX ?_)
    rcases hB with hB | hB
    · exact Or.inl ⟨B, hB, rfl⟩
    · exact Or.inr ⟨B, hB, rfl⟩
  · have hsymm : Mᵀ = M :=
      transpose_eq_self_of_mem_opmFourXSub (j := 2) (by simpa using hM)
    rw [hsymm]
    exact Or.inr (Or.inl hM)
  · rw [transpose_eq_self_of_mem_opmFourXSub hM]
    exact Or.inr (Or.inr hM)

private lemma mul_mem_fullSetX {j : Fin 4} {M₁ M₂ : Matrix (Fin 4) (Fin 4) R}
    (h₁ : M₁ ∈ fullSetX R j) (h₂ : M₂ ∈ fullSetX R j) :
    M₁ * M₂ ∈ fullSetX R j := by
  rw [mem_fullSetX_iff_semidirect] at h₁ h₂ ⊢
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Or.inl (mul_mem_p34SetX₃_union_p34SetXSub h₁ h₂)
  · refine Or.inr ?_
    have hrew : permFour34.permMatrix R * (M₁ * M₂) =
        M₁ᵀ * (permFour34.permMatrix R * M₂) := by
      calc
        permFour34.permMatrix R * (M₁ * M₂) =
            (permFour34.permMatrix R * M₁ * permFour34.permMatrix R) *
              (permFour34.permMatrix R * M₂) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (permFour34.permMatrix R) (permFour34.permMatrix R) M₂,
            permFour34_mul_self, Matrix.one_mul]
        _ = M₁ᵀ * (permFour34.permMatrix R * M₂) := by
          rw [permFour34_conj_eq_transpose_of_mem_union h₁]
    rw [hrew]
    exact mul_mem_p34SetX₃_union_p34SetXSub (transpose_mem_union_p34SetX h₁) h₂
  · refine Or.inr ?_
    rw [← Matrix.mul_assoc]
    exact mul_mem_p34SetX₃_union_p34SetXSub h₁ h₂
  · refine Or.inl ?_
    have hrew : M₁ * M₂ =
        (permFour34.permMatrix R * M₁)ᵀ * (permFour34.permMatrix R * M₂) := by
      have hconj := permFour34_conj_eq_transpose_of_mem_union h₁
      calc
        M₁ * M₂ = (permFour34.permMatrix R * (permFour34.permMatrix R * M₁) *
            permFour34.permMatrix R) * (permFour34.permMatrix R * M₂) := by
          simp only [← Matrix.mul_assoc, permFour34_mul_self, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (permFour34.permMatrix R) (permFour34.permMatrix R) M₂,
            permFour34_mul_self, Matrix.one_mul]
        _ = (permFour34.permMatrix R * M₁)ᵀ * (permFour34.permMatrix R * M₂) := by rw [hconj]
    rw [hrew]
    exact mul_mem_p34SetX₃_union_p34SetXSub (transpose_mem_union_p34SetX h₁) h₂

private lemma inv_coe_orthogonalGroup (g : Matrix.orthogonalGroup (Fin 4) R) :
    ((g⁻¹ : Matrix.orthogonalGroup (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) =
      (g : Matrix (Fin 4) (Fin 4) R)ᵀ :=
  rfl

private lemma permFour23_conj_permFour24 :
    permFour23.permMatrix R * permFour24.permMatrix R * permFour23.permMatrix R =
      permFour34.permMatrix R := by
  ext i j
  rw [mul_permMatrix_apply, permMatrix_mul_apply, permMatrix_apply_eq_ite, permMatrix_apply_eq_ite]
  fin_cases i <;> fin_cases j <;> simp

private lemma permFour24_conj_permFour23 :
    permFour24.permMatrix R * permFour23.permMatrix R * permFour24.permMatrix R =
      permFour34.permMatrix R := by
  ext i j
  rw [mul_permMatrix_apply, permMatrix_mul_apply, permMatrix_apply_eq_ite, permMatrix_apply_eq_ite]
  fin_cases i <;> fin_cases j <;> simp

private lemma conj_self_cancel {C : Matrix (Fin 4) (Fin 4) R} (hC2 : C * C = 1)
    (A : Matrix (Fin 4) (Fin 4) R) : C * (C * A * C) * C = A := by
  calc
    C * (C * A * C) * C = (C * C) * A * (C * C) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [hC2, Matrix.one_mul, Matrix.mul_one]

private lemma conj_mul_distrib {C : Matrix (Fin 4) (Fin 4) R} (hC2 : C * C = 1)
    (X Y : Matrix (Fin 4) (Fin 4) R) : C * (X * Y) * C = (C * X * C) * (C * Y * C) := by
  calc
    C * (X * Y) * C = C * X * (C * C) * Y * C := by
      rw [hC2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (C * X * C) * (C * Y * C) := by simp only [Matrix.mul_assoc]

private lemma mem_opmFourYSub_iff_conj_opmFourXSub (j : Fin 4) {M : Matrix (Fin 4) (Fin 4) R} :
    M ∈ opmFourYSub R j ↔
      permFour23.permMatrix R * M * permFour23.permMatrix R ∈ opmFourXSub R j := by
  have hcancel (A B : Matrix (Fin 4) (Fin 4) R) :
      A = permFour23.permMatrix R * B * permFour23.permMatrix R ↔
        permFour23.permMatrix R * A * permFour23.permMatrix R = B :=
    ⟨fun h ↦ h ▸ conj_self_cancel permFour23_mul_self B,
      fun h ↦ h ▸ (conj_self_cancel permFour23_mul_self A).symm⟩
  fin_cases j
  · change M ∈ opmFourYSub R 0 ↔
      permFour23.permMatrix R * M * permFour23.permMatrix R ∈ opmFourXSub R 0
    simp only [opmFourYSub_zero, opmFourXSub_zero, mem_opmFourY₁_iff, mem_opmFourX₁_iff, hcancel]
  · change M ∈ opmFourYSub R 1 ↔
      permFour23.permMatrix R * M * permFour23.permMatrix R ∈ opmFourXSub R 1
    simp only [opmFourYSub_one, opmFourXSub_one, mem_opmFourY₂_iff, mem_opmFourX₂_iff, hcancel]
  · change M ∈ opmFourYSub R 2 ↔
      permFour23.permMatrix R * M * permFour23.permMatrix R ∈ opmFourXSub R 2
    simp only [opmFourYSub_two, opmFourXSub_two, mem_opmFourY₃_iff, mem_opmFourX₃_iff, hcancel]
  · change M ∈ opmFourYSub R 3 ↔
      permFour23.permMatrix R * M * permFour23.permMatrix R ∈ opmFourXSub R 3
    simp only [opmFourYSub_three, opmFourXSub_three, mem_opmFourY₄_iff, mem_opmFourX₄_iff, hcancel]

private lemma mem_opmFourZSub_iff_conj_opmFourXSub (j : Fin 4) {M : Matrix (Fin 4) (Fin 4) R} :
    M ∈ opmFourZSub R j ↔
      permFour24.permMatrix R * M * permFour24.permMatrix R ∈ opmFourXSub R j := by
  have hcancel (A B : Matrix (Fin 4) (Fin 4) R) :
      A = permFour24.permMatrix R * B * permFour24.permMatrix R ↔
        permFour24.permMatrix R * A * permFour24.permMatrix R = B :=
    ⟨fun h ↦ h ▸ conj_self_cancel permFour24_mul_self B,
      fun h ↦ h ▸ (conj_self_cancel permFour24_mul_self A).symm⟩
  fin_cases j
  · change M ∈ opmFourZSub R 0 ↔
      permFour24.permMatrix R * M * permFour24.permMatrix R ∈ opmFourXSub R 0
    simp only [opmFourZSub_zero, opmFourXSub_zero, mem_opmFourZ₁_iff, mem_opmFourX₁_iff, hcancel]
  · change M ∈ opmFourZSub R 1 ↔
      permFour24.permMatrix R * M * permFour24.permMatrix R ∈ opmFourXSub R 1
    simp only [opmFourZSub_one, opmFourXSub_one, mem_opmFourZ₂_iff, mem_opmFourX₂_iff, hcancel]
  · change M ∈ opmFourZSub R 2 ↔
      permFour24.permMatrix R * M * permFour24.permMatrix R ∈ opmFourXSub R 2
    simp only [opmFourZSub_two, opmFourXSub_two, mem_opmFourZ₃_iff, mem_opmFourX₃_iff, hcancel]
  · change M ∈ opmFourZSub R 3 ↔
      permFour24.permMatrix R * M * permFour24.permMatrix R ∈ opmFourXSub R 3
    simp only [opmFourZSub_three, opmFourXSub_three, mem_opmFourZ₄_iff, mem_opmFourX₄_iff, hcancel]

private lemma exists_perm_mul_iff_conj {C P : Matrix (Fin 4) (Fin 4) R}
    (hC2 : C * C = 1) (hCP : C * P * C = permFour34.permMatrix R)
    {S : Set (Matrix (Fin 4) (Fin 4) R)} (j : Fin 4)
    (hS : ∀ M, M ∈ S ↔ C * M * C ∈ opmFourXSub R j) {M : Matrix (Fin 4) (Fin 4) R} :
    (∃ B ∈ S, M = P * B) ↔ C * M * C ∈ p34SetXSub R j := by
  dsimp only [p34SetXSub]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact ⟨C * B * C, (hS B).mp hB, by rw [conj_mul_distrib hC2, hCP]⟩
  · rintro ⟨B, hB, heq⟩
    refine ⟨C * B * C, (hS _).mpr (by rwa [conj_self_cancel hC2]), ?_⟩
    have h1 := congrArg (fun X ↦ C * X * C) heq
    have hPC : C * permFour34.permMatrix R * C = P := by
      rw [← hCP, conj_self_cancel hC2]
    rwa [conj_self_cancel hC2, conj_mul_distrib hC2, hPC] at h1

private lemma exists_p24_opmFourYSub_iff_conj (j : Fin 4) {M : Matrix (Fin 4) (Fin 4) R} :
    (∃ B ∈ opmFourYSub R j, M = permFour24.permMatrix R * B) ↔
      permFour23.permMatrix R * M * permFour23.permMatrix R ∈ p34SetXSub R j :=
  exists_perm_mul_iff_conj permFour23_mul_self permFour23_conj_permFour24 j
    fun _ ↦ mem_opmFourYSub_iff_conj_opmFourXSub j

private lemma exists_p23_opmFourZSub_iff_conj (j : Fin 4) {M : Matrix (Fin 4) (Fin 4) R} :
    (∃ B ∈ opmFourZSub R j, M = permFour23.permMatrix R * B) ↔
      permFour24.permMatrix R * M * permFour24.permMatrix R ∈ p34SetXSub R j :=
  exists_perm_mul_iff_conj permFour24_mul_self permFour24_conj_permFour23 j
    fun _ ↦ mem_opmFourZSub_iff_conj_opmFourXSub j

private lemma permFour23_conj_mul (M₁ M₂ : Matrix (Fin 4) (Fin 4) R) :
    permFour23.permMatrix R * (M₁ * M₂) * permFour23.permMatrix R =
      (permFour23.permMatrix R * M₁ * permFour23.permMatrix R) *
        (permFour23.permMatrix R * M₂ * permFour23.permMatrix R) :=
  conj_mul_distrib permFour23_mul_self M₁ M₂

private lemma permFour24_conj_mul (M₁ M₂ : Matrix (Fin 4) (Fin 4) R) :
    permFour24.permMatrix R * (M₁ * M₂) * permFour24.permMatrix R =
      (permFour24.permMatrix R * M₁ * permFour24.permMatrix R) *
        (permFour24.permMatrix R * M₂ * permFour24.permMatrix R) :=
  conj_mul_distrib permFour24_mul_self M₁ M₂

end CyclicFourAlgebra

/-! ### 2. Twelve OPM subgroups of `O_4(R)` and the six inclusion chains -/

section OpmSubgroupChains

/-- The subgroup `P_{(34)} 𝒳_3 ≤ O_4(R)`. -/
def opmSubgroupP34X₃ (R : Type*) [CommRing R] :
    Subgroup (Matrix.orthogonalGroup (Fin 4) R) where
  carrier := {g | ∃ B ∈ opmFourX₃ R,
    (g : Matrix (Fin 4) (Fin 4) R) = permFour34.permMatrix R * B}
  mul_mem' {a b} ha hb := mul_mem_p34SetX₃ ha hb
  one_mem' := one_mem_p34SetX₃
  inv_mem' {a} ha := by
    change ((a⁻¹ : Matrix.orthogonalGroup (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) ∈ p34SetX₃ R
    rw [inv_coe_orthogonalGroup]
    exact transpose_mem_p34SetX₃ ha

/-- The subgroup `P_{(34)} 𝒳_3 ∪ P_{(34)} 𝒳_{j+1} ≤ O_4(R)`. -/
def opmSubgroupP34X₃UnionP34X (R : Type*) [CommRing R] (j : Fin 4) :
    Subgroup (Matrix.orthogonalGroup (Fin 4) R) where
  carrier := {g | ∃ B ∈ opmFourX₃ R ∪ opmFourXSub R j,
    (g : Matrix (Fin 4) (Fin 4) R) = permFour34.permMatrix R * B}
  mul_mem' {a b} ha hb := by
    have to_u {M : Matrix (Fin 4) (Fin 4) R} :
        (∃ B ∈ opmFourX₃ R ∪ opmFourXSub R j, M = permFour34.permMatrix R * B) ↔
          M ∈ p34SetX₃ R ∪ p34SetXSub R j :=
      ⟨fun ⟨B, hB, hM⟩ ↦ hB.elim (fun h ↦ Or.inl ⟨B, h, hM⟩) (fun h ↦ Or.inr ⟨B, h, hM⟩),
        fun h ↦ h.elim (fun ⟨B, hB, hM⟩ ↦ ⟨B, Or.inl hB, hM⟩)
          (fun ⟨B, hB, hM⟩ ↦ ⟨B, Or.inr hB, hM⟩)⟩
    exact to_u.mpr (mul_mem_p34SetX₃_union_p34SetXSub (to_u.mp ha) (to_u.mp hb))
  one_mem' := by
    obtain ⟨B, hB, h1⟩ := one_mem_p34SetX₃ (R := R)
    exact ⟨B, Or.inl hB, h1⟩
  inv_mem' {a} ha := by
    rcases ha with ⟨B, hB | hB, hM⟩
    · obtain ⟨B', hB', hT⟩ := transpose_mem_p34SetX₃ ⟨B, hB, hM⟩
      exact ⟨B', Or.inl hB', (inv_coe_orthogonalGroup a).trans hT⟩
    · obtain ⟨B', hB', hT⟩ := transpose_mem_p34SetXSub (j := j) ⟨B, hB, hM⟩
      exact ⟨B', Or.inr hB', (inv_coe_orthogonalGroup a).trans hT⟩

/-- The subgroup `P_{(34)} 𝒳_3 ∪ 𝒳_{j+1} ≤ O_4(R)`. -/
def opmSubgroupP34X₃UnionX (R : Type*) [CommRing R] (j : Fin 4) :
    Subgroup (Matrix.orthogonalGroup (Fin 4) R) where
  carrier := {g | (∃ B ∈ opmFourX₃ R,
    (g : Matrix (Fin 4) (Fin 4) R) = permFour34.permMatrix R * B) ∨
    (g : Matrix (Fin 4) (Fin 4) R) ∈ opmFourXSub R j}
  mul_mem' {a b} ha hb := mul_mem_p34SetX₃_union_opmFourXSub ha hb
  one_mem' := Or.inl one_mem_p34SetX₃
  inv_mem' {a} ha := by
    rcases ha with ha | ha
    · refine Or.inl ?_
      change ((a⁻¹ : Matrix.orthogonalGroup (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) ∈ p34SetX₃ R
      rw [inv_coe_orthogonalGroup]
      exact transpose_mem_p34SetX₃ ha
    · refine Or.inr ?_
      rw [inv_coe_orthogonalGroup, transpose_eq_self_of_mem_opmFourXSub ha]
      exact ha

/-- The subgroup `P_{(34)} 𝒳_3 ∪ P_{(34)} 𝒳_{j+1} ∪ 𝒳_3 ∪ 𝒳_{j+1} ≤ O_4(R)`. -/
def opmSubgroupFourX (R : Type*) [CommRing R] (j : Fin 4) :
    Subgroup (Matrix.orthogonalGroup (Fin 4) R) where
  carrier := {g | (∃ B ∈ opmFourX₃ R ∪ opmFourXSub R j,
    (g : Matrix (Fin 4) (Fin 4) R) = permFour34.permMatrix R * B) ∨
    (g : Matrix (Fin 4) (Fin 4) R) ∈ opmFourX₃ R ∪ opmFourXSub R j}
  mul_mem' {a b} ha hb := mul_mem_fullSetX ha hb
  one_mem' := by
    obtain ⟨B, hB, h1⟩ := one_mem_p34SetX₃ (R := R)
    exact Or.inl ⟨B, Or.inl hB, h1⟩
  inv_mem' {a} ha := by
    change ((a⁻¹ : Matrix.orthogonalGroup (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) ∈ fullSetX R j
    rw [inv_coe_orthogonalGroup]
    exact transpose_mem_fullSetX ha

private def conjOrth23 (R : Type*) [CommRing R] :
    Matrix.orthogonalGroup (Fin 4) R →* Matrix.orthogonalGroup (Fin 4) R where
  toFun g :=
    ⟨permFour23.permMatrix R * (g : Matrix (Fin 4) (Fin 4) R) * permFour23.permMatrix R,
      Submonoid.mul_mem _
        (Submonoid.mul_mem _ (permMatrix_mem_orthogonalGroup R permFour23) g.2)
        (permMatrix_mem_orthogonalGroup R permFour23)⟩
  map_one' := Subtype.ext (by simp [permFour23_mul_self])
  map_mul' a b := Subtype.ext (permFour23_conj_mul _ _)

private def conjOrth24 (R : Type*) [CommRing R] :
    Matrix.orthogonalGroup (Fin 4) R →* Matrix.orthogonalGroup (Fin 4) R where
  toFun g :=
    ⟨permFour24.permMatrix R * (g : Matrix (Fin 4) (Fin 4) R) * permFour24.permMatrix R,
      Submonoid.mul_mem _
        (Submonoid.mul_mem _ (permMatrix_mem_orthogonalGroup R permFour24) g.2)
        (permMatrix_mem_orthogonalGroup R permFour24)⟩
  map_one' := Subtype.ext (by simp [permFour24_mul_self])
  map_mul' a b := Subtype.ext (permFour24_conj_mul _ _)

private lemma exists_p24_opmFourY₃_iff_conj {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} :
    (∃ B ∈ opmFourY₃ R, M = permFour24.permMatrix R * B) ↔
      permFour23.permMatrix R * M * permFour23.permMatrix R ∈ p34SetX₃ R := by
  rw [← opmFourYSub_two R, exists_p24_opmFourYSub_iff_conj]
  simp [p34SetXSub, p34SetX₃, opmFourXSub_two]

private lemma exists_p23_opmFourZ₃_iff_conj {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} :
    (∃ B ∈ opmFourZ₃ R, M = permFour23.permMatrix R * B) ↔
      permFour24.permMatrix R * M * permFour24.permMatrix R ∈ p34SetX₃ R := by
  rw [← opmFourZSub_two R, exists_p23_opmFourZSub_iff_conj]
  simp [p34SetXSub, p34SetX₃, opmFourXSub_two]

private lemma mem_opmFourY₃_iff_conj {R : Type*} [CommRing R] {M : Matrix (Fin 4) (Fin 4) R} :
    M ∈ opmFourY₃ R ↔
      permFour23.permMatrix R * M * permFour23.permMatrix R ∈ opmFourX₃ R := by
  rw [← opmFourYSub_two R, mem_opmFourYSub_iff_conj_opmFourXSub, opmFourXSub_two]

private lemma mem_opmFourZ₃_iff_conj {R : Type*} [CommRing R] {M : Matrix (Fin 4) (Fin 4) R} :
    M ∈ opmFourZ₃ R ↔
      permFour24.permMatrix R * M * permFour24.permMatrix R ∈ opmFourX₃ R := by
  rw [← opmFourZSub_two R, mem_opmFourZSub_iff_conj_opmFourXSub, opmFourXSub_two]

private lemma exists_p24_union_iff {R : Type*} [CommRing R] (j : Fin 4)
    {M : Matrix (Fin 4) (Fin 4) R} :
    (∃ B ∈ opmFourY₃ R ∪ opmFourYSub R j, M = permFour24.permMatrix R * B) ↔
      ∃ B ∈ opmFourX₃ R ∪ opmFourXSub R j,
        permFour23.permMatrix R * M * permFour23.permMatrix R = permFour34.permMatrix R * B := by
  constructor
  · rintro ⟨B, hB | hB, hM⟩
    · obtain ⟨B', hB', hM'⟩ := exists_p24_opmFourY₃_iff_conj.mp ⟨B, hB, hM⟩
      exact ⟨B', Or.inl hB', hM'⟩
    · obtain ⟨B', hB', hM'⟩ := (exists_p24_opmFourYSub_iff_conj j).mp ⟨B, hB, hM⟩
      exact ⟨B', Or.inr hB', hM'⟩
  · rintro ⟨B, hB | hB, hM⟩
    · obtain ⟨B', hB', hM'⟩ := exists_p24_opmFourY₃_iff_conj.mpr ⟨B, hB, hM⟩
      exact ⟨B', Or.inl hB', hM'⟩
    · obtain ⟨B', hB', hM'⟩ := (exists_p24_opmFourYSub_iff_conj j).mpr ⟨B, hB, hM⟩
      exact ⟨B', Or.inr hB', hM'⟩

private lemma exists_p23_union_iff {R : Type*} [CommRing R] (j : Fin 4)
    {M : Matrix (Fin 4) (Fin 4) R} :
    (∃ B ∈ opmFourZ₃ R ∪ opmFourZSub R j, M = permFour23.permMatrix R * B) ↔
      ∃ B ∈ opmFourX₃ R ∪ opmFourXSub R j,
        permFour24.permMatrix R * M * permFour24.permMatrix R = permFour34.permMatrix R * B := by
  constructor
  · rintro ⟨B, hB | hB, hM⟩
    · obtain ⟨B', hB', hM'⟩ := exists_p23_opmFourZ₃_iff_conj.mp ⟨B, hB, hM⟩
      exact ⟨B', Or.inl hB', hM'⟩
    · obtain ⟨B', hB', hM'⟩ := (exists_p23_opmFourZSub_iff_conj j).mp ⟨B, hB, hM⟩
      exact ⟨B', Or.inr hB', hM'⟩
  · rintro ⟨B, hB | hB, hM⟩
    · obtain ⟨B', hB', hM'⟩ := exists_p23_opmFourZ₃_iff_conj.mpr ⟨B, hB, hM⟩
      exact ⟨B', Or.inl hB', hM'⟩
    · obtain ⟨B', hB', hM'⟩ := (exists_p23_opmFourZSub_iff_conj j).mpr ⟨B, hB, hM⟩
      exact ⟨B', Or.inr hB', hM'⟩

/-- The subgroup `P_{(24)} 𝒴_3 ≤ O_4(R)`. -/
def opmSubgroupP24Y₃ (R : Type*) [CommRing R] :
    Subgroup (Matrix.orthogonalGroup (Fin 4) R) :=
  ((opmSubgroupP34X₃ R).comap (conjOrth23 R)).copy
    {g | ∃ B ∈ opmFourY₃ R, (g : Matrix (Fin 4) (Fin 4) R) = permFour24.permMatrix R * B}
    (by ext g; exact exists_p24_opmFourY₃_iff_conj)

/-- The subgroup `P_{(24)} 𝒴_3 ∪ P_{(24)} 𝒴_{j+1} ≤ O_4(R)`. -/
def opmSubgroupP24Y₃UnionP24Y (R : Type*) [CommRing R] (j : Fin 4) :
    Subgroup (Matrix.orthogonalGroup (Fin 4) R) :=
  ((opmSubgroupP34X₃UnionP34X R j).comap (conjOrth23 R)).copy
    {g | ∃ B ∈ opmFourY₃ R ∪ opmFourYSub R j,
      (g : Matrix (Fin 4) (Fin 4) R) = permFour24.permMatrix R * B}
    (by ext g; exact exists_p24_union_iff j)

/-- The subgroup `P_{(24)} 𝒴_3 ∪ 𝒴_{j+1} ≤ O_4(R)`. -/
def opmSubgroupP24Y₃UnionY (R : Type*) [CommRing R] (j : Fin 4) :
    Subgroup (Matrix.orthogonalGroup (Fin 4) R) :=
  ((opmSubgroupP34X₃UnionX R j).comap (conjOrth23 R)).copy
    {g | (∃ B ∈ opmFourY₃ R,
      (g : Matrix (Fin 4) (Fin 4) R) = permFour24.permMatrix R * B) ∨
      (g : Matrix (Fin 4) (Fin 4) R) ∈ opmFourYSub R j}
    (by ext g; exact or_congr exists_p24_opmFourY₃_iff_conj
          (mem_opmFourYSub_iff_conj_opmFourXSub j))

/-- The subgroup `P_{(24)} 𝒴_3 ∪ P_{(24)} 𝒴_{j+1} ∪ 𝒴_3 ∪ 𝒴_{j+1} ≤ O_4(R)`. -/
def opmSubgroupFourY (R : Type*) [CommRing R] (j : Fin 4) :
    Subgroup (Matrix.orthogonalGroup (Fin 4) R) :=
  ((opmSubgroupFourX R j).comap (conjOrth23 R)).copy
    {g | (∃ B ∈ opmFourY₃ R ∪ opmFourYSub R j,
      (g : Matrix (Fin 4) (Fin 4) R) = permFour24.permMatrix R * B) ∨
      (g : Matrix (Fin 4) (Fin 4) R) ∈ opmFourY₃ R ∪ opmFourYSub R j}
    (by ext g; exact or_congr (exists_p24_union_iff j)
          (or_congr mem_opmFourY₃_iff_conj (mem_opmFourYSub_iff_conj_opmFourXSub j)))

/-- The subgroup `P_{(23)} 𝒵_3 ≤ O_4(R)`. -/
def opmSubgroupP23Z₃ (R : Type*) [CommRing R] :
    Subgroup (Matrix.orthogonalGroup (Fin 4) R) :=
  ((opmSubgroupP34X₃ R).comap (conjOrth24 R)).copy
    {g | ∃ B ∈ opmFourZ₃ R, (g : Matrix (Fin 4) (Fin 4) R) = permFour23.permMatrix R * B}
    (by ext g; exact exists_p23_opmFourZ₃_iff_conj)

/-- The subgroup `P_{(23)} 𝒵_3 ∪ P_{(23)} 𝒵_{j+1} ≤ O_4(R)`. -/
def opmSubgroupP23Z₃UnionP23Z (R : Type*) [CommRing R] (j : Fin 4) :
    Subgroup (Matrix.orthogonalGroup (Fin 4) R) :=
  ((opmSubgroupP34X₃UnionP34X R j).comap (conjOrth24 R)).copy
    {g | ∃ B ∈ opmFourZ₃ R ∪ opmFourZSub R j,
      (g : Matrix (Fin 4) (Fin 4) R) = permFour23.permMatrix R * B}
    (by ext g; exact exists_p23_union_iff j)

/-- The subgroup `P_{(23)} 𝒵_3 ∪ 𝒵_{j+1} ≤ O_4(R)`. -/
def opmSubgroupP23Z₃UnionZ (R : Type*) [CommRing R] (j : Fin 4) :
    Subgroup (Matrix.orthogonalGroup (Fin 4) R) :=
  ((opmSubgroupP34X₃UnionX R j).comap (conjOrth24 R)).copy
    {g | (∃ B ∈ opmFourZ₃ R,
      (g : Matrix (Fin 4) (Fin 4) R) = permFour23.permMatrix R * B) ∨
      (g : Matrix (Fin 4) (Fin 4) R) ∈ opmFourZSub R j}
    (by ext g; exact or_congr exists_p23_opmFourZ₃_iff_conj
          (mem_opmFourZSub_iff_conj_opmFourXSub j))

/-- The subgroup `P_{(23)} 𝒵_3 ∪ P_{(23)} 𝒵_{j+1} ∪ 𝒵_3 ∪ 𝒵_{j+1} ≤ O_4(R)`. -/
def opmSubgroupFourZ (R : Type*) [CommRing R] (j : Fin 4) :
    Subgroup (Matrix.orthogonalGroup (Fin 4) R) :=
  ((opmSubgroupFourX R j).comap (conjOrth24 R)).copy
    {g | (∃ B ∈ opmFourZ₃ R ∪ opmFourZSub R j,
      (g : Matrix (Fin 4) (Fin 4) R) = permFour23.permMatrix R * B) ∨
      (g : Matrix (Fin 4) (Fin 4) R) ∈ opmFourZ₃ R ∪ opmFourZSub R j}
    (by ext g; exact or_congr (exists_p23_union_iff j)
          (or_congr mem_opmFourZ₃_iff_conj (mem_opmFourZSub_iff_conj_opmFourXSub j)))

section MembershipAndChains

variable {R : Type*} [CommRing R]

@[simp, grind =] theorem mem_opmSubgroupP34X₃_iff {g : Matrix.orthogonalGroup (Fin 4) R} :
    g ∈ opmSubgroupP34X₃ R ↔
      ∃ B ∈ opmFourX₃ R, (g : Matrix (Fin 4) (Fin 4) R) = permFour34.permMatrix R * B := by rfl

@[simp, grind =] theorem mem_opmSubgroupP34X₃UnionP34X_iff {j : Fin 4}
    {g : Matrix.orthogonalGroup (Fin 4) R} :
    g ∈ opmSubgroupP34X₃UnionP34X R j ↔
      ∃ B ∈ opmFourX₃ R ∪ opmFourXSub R j,
        (g : Matrix (Fin 4) (Fin 4) R) = permFour34.permMatrix R * B := by rfl

@[simp, grind =] theorem mem_opmSubgroupP34X₃UnionX_iff {j : Fin 4}
    {g : Matrix.orthogonalGroup (Fin 4) R} :
    g ∈ opmSubgroupP34X₃UnionX R j ↔
      (∃ B ∈ opmFourX₃ R, (g : Matrix (Fin 4) (Fin 4) R) = permFour34.permMatrix R * B) ∨
        (g : Matrix (Fin 4) (Fin 4) R) ∈ opmFourXSub R j := by rfl

@[simp, grind =] theorem mem_opmSubgroupFourX_iff {j : Fin 4}
    {g : Matrix.orthogonalGroup (Fin 4) R} :
    g ∈ opmSubgroupFourX R j ↔
      (∃ B ∈ opmFourX₃ R ∪ opmFourXSub R j,
        (g : Matrix (Fin 4) (Fin 4) R) = permFour34.permMatrix R * B) ∨
        (g : Matrix (Fin 4) (Fin 4) R) ∈ opmFourX₃ R ∪ opmFourXSub R j := by rfl

@[simp, grind =] theorem mem_opmSubgroupP24Y₃_iff {g : Matrix.orthogonalGroup (Fin 4) R} :
    g ∈ opmSubgroupP24Y₃ R ↔
      ∃ B ∈ opmFourY₃ R, (g : Matrix (Fin 4) (Fin 4) R) = permFour24.permMatrix R * B := by rfl

@[simp, grind =] theorem mem_opmSubgroupP24Y₃UnionP24Y_iff {j : Fin 4}
    {g : Matrix.orthogonalGroup (Fin 4) R} :
    g ∈ opmSubgroupP24Y₃UnionP24Y R j ↔
      ∃ B ∈ opmFourY₃ R ∪ opmFourYSub R j,
        (g : Matrix (Fin 4) (Fin 4) R) = permFour24.permMatrix R * B := by rfl

@[simp, grind =] theorem mem_opmSubgroupP24Y₃UnionY_iff {j : Fin 4}
    {g : Matrix.orthogonalGroup (Fin 4) R} :
    g ∈ opmSubgroupP24Y₃UnionY R j ↔
      (∃ B ∈ opmFourY₃ R, (g : Matrix (Fin 4) (Fin 4) R) = permFour24.permMatrix R * B) ∨
        (g : Matrix (Fin 4) (Fin 4) R) ∈ opmFourYSub R j := by rfl

@[simp, grind =] theorem mem_opmSubgroupFourY_iff {j : Fin 4}
    {g : Matrix.orthogonalGroup (Fin 4) R} :
    g ∈ opmSubgroupFourY R j ↔
      (∃ B ∈ opmFourY₃ R ∪ opmFourYSub R j,
        (g : Matrix (Fin 4) (Fin 4) R) = permFour24.permMatrix R * B) ∨
        (g : Matrix (Fin 4) (Fin 4) R) ∈ opmFourY₃ R ∪ opmFourYSub R j := by rfl

@[simp, grind =] theorem mem_opmSubgroupP23Z₃_iff {g : Matrix.orthogonalGroup (Fin 4) R} :
    g ∈ opmSubgroupP23Z₃ R ↔
      ∃ B ∈ opmFourZ₃ R, (g : Matrix (Fin 4) (Fin 4) R) = permFour23.permMatrix R * B := by rfl

@[simp, grind =] theorem mem_opmSubgroupP23Z₃UnionP23Z_iff {j : Fin 4}
    {g : Matrix.orthogonalGroup (Fin 4) R} :
    g ∈ opmSubgroupP23Z₃UnionP23Z R j ↔
      ∃ B ∈ opmFourZ₃ R ∪ opmFourZSub R j,
        (g : Matrix (Fin 4) (Fin 4) R) = permFour23.permMatrix R * B := by rfl

@[simp, grind =] theorem mem_opmSubgroupP23Z₃UnionZ_iff {j : Fin 4}
    {g : Matrix.orthogonalGroup (Fin 4) R} :
    g ∈ opmSubgroupP23Z₃UnionZ R j ↔
      (∃ B ∈ opmFourZ₃ R, (g : Matrix (Fin 4) (Fin 4) R) = permFour23.permMatrix R * B) ∨
        (g : Matrix (Fin 4) (Fin 4) R) ∈ opmFourZSub R j := by rfl

@[simp, grind =] theorem mem_opmSubgroupFourZ_iff {j : Fin 4}
    {g : Matrix.orthogonalGroup (Fin 4) R} :
    g ∈ opmSubgroupFourZ R j ↔
      (∃ B ∈ opmFourZ₃ R ∪ opmFourZSub R j,
        (g : Matrix (Fin 4) (Fin 4) R) = permFour23.permMatrix R * B) ∨
        (g : Matrix (Fin 4) (Fin 4) R) ∈ opmFourZ₃ R ∪ opmFourZSub R j := by rfl

/-- Every matrix in `𝒳_{j+1}` is an orthogonal permutative matrix (hence in `O_4(R)`). -/
theorem isOrthogonalPermutative_mem_opmFourXSub {j : Fin 4} {M : Matrix (Fin 4) (Fin 4) R}
    (hM : M ∈ opmFourXSub R j) : M.IsOrthogonalPermutative :=
  isOrthogonalPermutative_of_mem_opmFourXSub hM

/-- Every matrix in `𝒴_{j+1}` is an orthogonal permutative matrix (hence in `O_4(R)`). -/
theorem isOrthogonalPermutative_mem_opmFourYSub {j : Fin 4} {M : Matrix (Fin 4) (Fin 4) R}
    (hM : M ∈ opmFourYSub R j) : M.IsOrthogonalPermutative := by
  have hO :=
    ((isOrthogonalPermutative_of_mem_opmFourXSub
      ((mem_opmFourYSub_iff_conj_opmFourXSub j).mp hM)).permMatrix_mul permFour23).mul_permMatrix
      permFour23
  rwa [conj_self_cancel permFour23_mul_self] at hO

/-- Every matrix in `𝒵_{j+1}` is an orthogonal permutative matrix (hence in `O_4(R)`). -/
theorem isOrthogonalPermutative_mem_opmFourZSub {j : Fin 4} {M : Matrix (Fin 4) (Fin 4) R}
    (hM : M ∈ opmFourZSub R j) : M.IsOrthogonalPermutative := by
  have hO :=
    ((isOrthogonalPermutative_of_mem_opmFourXSub
      ((mem_opmFourZSub_iff_conj_opmFourXSub j).mp hM)).permMatrix_mul permFour24).mul_permMatrix
      permFour24
  rwa [conj_self_cancel permFour24_mul_self] at hO

/-- Every matrix in the underlying carrier of `opmSubgroupFourX R j` is an OPM in `O_4(R)`. -/
theorem isOrthogonalPermutative_of_mem_carrier_opmSubgroupFourX {j : Fin 4}
    {M : Matrix (Fin 4) (Fin 4) R}
    (hM : (∃ B ∈ opmFourX₃ R ∪ opmFourXSub R j, M = permFour34.permMatrix R * B) ∨
      M ∈ opmFourX₃ R ∪ opmFourXSub R j) :
    M.IsOrthogonalPermutative ∧ M ∈ Matrix.orthogonalGroup (Fin 4) R := by
  have hO : M.IsOrthogonalPermutative := by
    rcases hM with ⟨B, hB | hB, rfl⟩ | (hM | hM)
    · exact (isOrthogonalPermutative_mem_opmFourXSub (j := 2)
        ((opmFourXSub_two R).symm ▸ hB)).permMatrix_mul permFour34
    · exact (isOrthogonalPermutative_mem_opmFourXSub hB).permMatrix_mul permFour34
    · exact isOrthogonalPermutative_mem_opmFourXSub (j := 2) ((opmFourXSub_two R).symm ▸ hM)
    · exact isOrthogonalPermutative_mem_opmFourXSub hM
  exact ⟨hO, hO.mem_orthogonalGroup⟩

/-- Every matrix in the underlying carrier of `opmSubgroupFourY R j` is an OPM in `O_4(R)`. -/
theorem isOrthogonalPermutative_of_mem_carrier_opmSubgroupFourY {j : Fin 4}
    {M : Matrix (Fin 4) (Fin 4) R}
    (hM : (∃ B ∈ opmFourY₃ R ∪ opmFourYSub R j, M = permFour24.permMatrix R * B) ∨
      M ∈ opmFourY₃ R ∪ opmFourYSub R j) :
    M.IsOrthogonalPermutative ∧ M ∈ Matrix.orthogonalGroup (Fin 4) R := by
  have hO : M.IsOrthogonalPermutative := by
    rcases hM with ⟨B, hB | hB, rfl⟩ | (hM | hM)
    · exact (isOrthogonalPermutative_mem_opmFourYSub (j := 2)
        ((opmFourYSub_two R).symm ▸ hB)).permMatrix_mul permFour24
    · exact (isOrthogonalPermutative_mem_opmFourYSub hB).permMatrix_mul permFour24
    · exact isOrthogonalPermutative_mem_opmFourYSub (j := 2) ((opmFourYSub_two R).symm ▸ hM)
    · exact isOrthogonalPermutative_mem_opmFourYSub hM
  exact ⟨hO, hO.mem_orthogonalGroup⟩

/-- Every matrix in the underlying carrier of `opmSubgroupFourZ R j` is an OPM in `O_4(R)`. -/
theorem isOrthogonalPermutative_of_mem_carrier_opmSubgroupFourZ {j : Fin 4}
    {M : Matrix (Fin 4) (Fin 4) R}
    (hM : (∃ B ∈ opmFourZ₃ R ∪ opmFourZSub R j, M = permFour23.permMatrix R * B) ∨
      M ∈ opmFourZ₃ R ∪ opmFourZSub R j) :
    M.IsOrthogonalPermutative ∧ M ∈ Matrix.orthogonalGroup (Fin 4) R := by
  have hO : M.IsOrthogonalPermutative := by
    rcases hM with ⟨B, hB | hB, rfl⟩ | (hM | hM)
    · exact (isOrthogonalPermutative_mem_opmFourZSub (j := 2)
        ((opmFourZSub_two R).symm ▸ hB)).permMatrix_mul permFour23
    · exact (isOrthogonalPermutative_mem_opmFourZSub hB).permMatrix_mul permFour23
    · exact isOrthogonalPermutative_mem_opmFourZSub (j := 2) ((opmFourZSub_two R).symm ▸ hM)
    · exact isOrthogonalPermutative_mem_opmFourZSub hM
  exact ⟨hO, hO.mem_orthogonalGroup⟩

variable (R)

/-- First `𝒳`-chain of subgroups in `Matrix.orthogonalGroup (Fin 4) R`. -/
theorem opmSubgroupChainX_left (j : Fin 4) :
    (⊥ : Subgroup (Matrix.orthogonalGroup (Fin 4) R)) ≤ opmSubgroupP34X₃ R ∧
      opmSubgroupP34X₃ R ≤ opmSubgroupP34X₃UnionP34X R j ∧
      opmSubgroupP34X₃UnionP34X R j ≤ opmSubgroupFourX R j ∧ opmSubgroupFourX R j ≤ ⊤ :=
  ⟨bot_le, fun _ ⟨B, hB, h⟩ ↦ ⟨B, Or.inl hB, h⟩, fun _ h ↦ Or.inl h, le_top⟩

/-- Second `𝒳`-chain of subgroups in `Matrix.orthogonalGroup (Fin 4) R`. -/
theorem opmSubgroupChainX_right (j : Fin 4) :
    (⊥ : Subgroup (Matrix.orthogonalGroup (Fin 4) R)) ≤ opmSubgroupP34X₃ R ∧
      opmSubgroupP34X₃ R ≤ opmSubgroupP34X₃UnionX R j ∧
      opmSubgroupP34X₃UnionX R j ≤ opmSubgroupFourX R j ∧ opmSubgroupFourX R j ≤ ⊤ :=
  ⟨bot_le, fun _ h ↦ Or.inl h,
    fun _ h ↦ h.elim (fun ⟨B, hB, hM⟩ ↦ Or.inl ⟨B, Or.inl hB, hM⟩) (fun hM ↦ Or.inr (Or.inr hM)),
    le_top⟩

/-- First `𝒴`-chain of subgroups in `Matrix.orthogonalGroup (Fin 4) R`. -/
theorem opmSubgroupChainY_left (j : Fin 4) :
    (⊥ : Subgroup (Matrix.orthogonalGroup (Fin 4) R)) ≤ opmSubgroupP24Y₃ R ∧
      opmSubgroupP24Y₃ R ≤ opmSubgroupP24Y₃UnionP24Y R j ∧
      opmSubgroupP24Y₃UnionP24Y R j ≤ opmSubgroupFourY R j ∧ opmSubgroupFourY R j ≤ ⊤ :=
  ⟨bot_le, fun _ ⟨B, hB, h⟩ ↦ ⟨B, Or.inl hB, h⟩, fun _ h ↦ Or.inl h, le_top⟩

/-- Second `𝒴`-chain of subgroups in `Matrix.orthogonalGroup (Fin 4) R`. -/
theorem opmSubgroupChainY_right (j : Fin 4) :
    (⊥ : Subgroup (Matrix.orthogonalGroup (Fin 4) R)) ≤ opmSubgroupP24Y₃ R ∧
      opmSubgroupP24Y₃ R ≤ opmSubgroupP24Y₃UnionY R j ∧
      opmSubgroupP24Y₃UnionY R j ≤ opmSubgroupFourY R j ∧ opmSubgroupFourY R j ≤ ⊤ :=
  ⟨bot_le, fun _ h ↦ Or.inl h,
    fun _ h ↦ h.elim (fun ⟨B, hB, hM⟩ ↦ Or.inl ⟨B, Or.inl hB, hM⟩) (fun hM ↦ Or.inr (Or.inr hM)),
    le_top⟩

/-- First `𝒵`-chain of subgroups in `Matrix.orthogonalGroup (Fin 4) R`. -/
theorem opmSubgroupChainZ_left (j : Fin 4) :
    (⊥ : Subgroup (Matrix.orthogonalGroup (Fin 4) R)) ≤ opmSubgroupP23Z₃ R ∧
      opmSubgroupP23Z₃ R ≤ opmSubgroupP23Z₃UnionP23Z R j ∧
      opmSubgroupP23Z₃UnionP23Z R j ≤ opmSubgroupFourZ R j ∧ opmSubgroupFourZ R j ≤ ⊤ :=
  ⟨bot_le, fun _ ⟨B, hB, h⟩ ↦ ⟨B, Or.inl hB, h⟩, fun _ h ↦ Or.inl h, le_top⟩

/-- Second `𝒵`-chain of subgroups in `Matrix.orthogonalGroup (Fin 4) R`. -/
theorem opmSubgroupChainZ_right (j : Fin 4) :
    (⊥ : Subgroup (Matrix.orthogonalGroup (Fin 4) R)) ≤ opmSubgroupP23Z₃ R ∧
      opmSubgroupP23Z₃ R ≤ opmSubgroupP23Z₃UnionZ R j ∧
      opmSubgroupP23Z₃UnionZ R j ≤ opmSubgroupFourZ R j ∧ opmSubgroupFourZ R j ≤ ⊤ :=
  ⟨bot_le, fun _ h ↦ Or.inl h,
    fun _ h ↦ h.elim (fun ⟨B, hB, hM⟩ ↦ Or.inl ⟨B, Or.inl hB, hM⟩) (fun hM ↦ Or.inr (Or.inr hM)),
    le_top⟩

/-- All six chains of complex orthogonal matrix subgroups (`O_4(ℂ)`). -/
theorem opmSubgroupChains_complex (j : Fin 4) :
    ((⊥ ≤ opmSubgroupP34X₃ ℂ ∧ opmSubgroupP34X₃ ℂ ≤ opmSubgroupP34X₃UnionP34X ℂ j ∧
        opmSubgroupP34X₃UnionP34X ℂ j ≤ opmSubgroupFourX ℂ j ∧ opmSubgroupFourX ℂ j ≤ ⊤) ∧
      (⊥ ≤ opmSubgroupP34X₃ ℂ ∧ opmSubgroupP34X₃ ℂ ≤ opmSubgroupP34X₃UnionX ℂ j ∧
        opmSubgroupP34X₃UnionX ℂ j ≤ opmSubgroupFourX ℂ j ∧ opmSubgroupFourX ℂ j ≤ ⊤)) ∧
    ((⊥ ≤ opmSubgroupP24Y₃ ℂ ∧ opmSubgroupP24Y₃ ℂ ≤ opmSubgroupP24Y₃UnionP24Y ℂ j ∧
        opmSubgroupP24Y₃UnionP24Y ℂ j ≤ opmSubgroupFourY ℂ j ∧ opmSubgroupFourY ℂ j ≤ ⊤) ∧
      (⊥ ≤ opmSubgroupP24Y₃ ℂ ∧ opmSubgroupP24Y₃ ℂ ≤ opmSubgroupP24Y₃UnionY ℂ j ∧
        opmSubgroupP24Y₃UnionY ℂ j ≤ opmSubgroupFourY ℂ j ∧ opmSubgroupFourY ℂ j ≤ ⊤)) ∧
    ((⊥ ≤ opmSubgroupP23Z₃ ℂ ∧ opmSubgroupP23Z₃ ℂ ≤ opmSubgroupP23Z₃UnionP23Z ℂ j ∧
        opmSubgroupP23Z₃UnionP23Z ℂ j ≤ opmSubgroupFourZ ℂ j ∧ opmSubgroupFourZ ℂ j ≤ ⊤) ∧
      (⊥ ≤ opmSubgroupP23Z₃ ℂ ∧ opmSubgroupP23Z₃ ℂ ≤ opmSubgroupP23Z₃UnionZ ℂ j ∧
        opmSubgroupP23Z₃UnionZ ℂ j ≤ opmSubgroupFourZ ℂ j ∧ opmSubgroupFourZ ℂ j ≤ ⊤)) :=
  ⟨⟨opmSubgroupChainX_left ℂ j, opmSubgroupChainX_right ℂ j⟩,
    ⟨opmSubgroupChainY_left ℂ j, opmSubgroupChainY_right ℂ j⟩,
    ⟨opmSubgroupChainZ_left ℂ j, opmSubgroupChainZ_right ℂ j⟩⟩

/-- All six chains of real orthogonal matrix subgroups (`O_4(ℝ)`). -/
theorem opmSubgroupChains_real (j : Fin 4) :
    ((⊥ ≤ opmSubgroupP34X₃ ℝ ∧ opmSubgroupP34X₃ ℝ ≤ opmSubgroupP34X₃UnionP34X ℝ j ∧
        opmSubgroupP34X₃UnionP34X ℝ j ≤ opmSubgroupFourX ℝ j ∧ opmSubgroupFourX ℝ j ≤ ⊤) ∧
      (⊥ ≤ opmSubgroupP34X₃ ℝ ∧ opmSubgroupP34X₃ ℝ ≤ opmSubgroupP34X₃UnionX ℝ j ∧
        opmSubgroupP34X₃UnionX ℝ j ≤ opmSubgroupFourX ℝ j ∧ opmSubgroupFourX ℝ j ≤ ⊤)) ∧
    ((⊥ ≤ opmSubgroupP24Y₃ ℝ ∧ opmSubgroupP24Y₃ ℝ ≤ opmSubgroupP24Y₃UnionP24Y ℝ j ∧
        opmSubgroupP24Y₃UnionP24Y ℝ j ≤ opmSubgroupFourY ℝ j ∧ opmSubgroupFourY ℝ j ≤ ⊤) ∧
      (⊥ ≤ opmSubgroupP24Y₃ ℝ ∧ opmSubgroupP24Y₃ ℝ ≤ opmSubgroupP24Y₃UnionY ℝ j ∧
        opmSubgroupP24Y₃UnionY ℝ j ≤ opmSubgroupFourY ℝ j ∧ opmSubgroupFourY ℝ j ≤ ⊤)) ∧
    ((⊥ ≤ opmSubgroupP23Z₃ ℝ ∧ opmSubgroupP23Z₃ ℝ ≤ opmSubgroupP23Z₃UnionP23Z ℝ j ∧
        opmSubgroupP23Z₃UnionP23Z ℝ j ≤ opmSubgroupFourZ ℝ j ∧ opmSubgroupFourZ ℝ j ≤ ⊤) ∧
      (⊥ ≤ opmSubgroupP23Z₃ ℝ ∧ opmSubgroupP23Z₃ ℝ ≤ opmSubgroupP23Z₃UnionZ ℝ j ∧
        opmSubgroupP23Z₃UnionZ ℝ j ≤ opmSubgroupFourZ ℝ j ∧ opmSubgroupFourZ ℝ j ≤ ⊤)) :=
  ⟨⟨opmSubgroupChainX_left ℝ j, opmSubgroupChainX_right ℝ j⟩,
    ⟨opmSubgroupChainY_left ℝ j, opmSubgroupChainY_right ℝ j⟩,
    ⟨opmSubgroupChainZ_left ℝ j, opmSubgroupChainZ_right ℝ j⟩⟩

/-- All six chains of rational orthogonal matrix subgroups (`O_4(ℚ)`). -/
theorem opmSubgroupChains_rat (j : Fin 4) :
    ((⊥ ≤ opmSubgroupP34X₃ ℚ ∧ opmSubgroupP34X₃ ℚ ≤ opmSubgroupP34X₃UnionP34X ℚ j ∧
        opmSubgroupP34X₃UnionP34X ℚ j ≤ opmSubgroupFourX ℚ j ∧ opmSubgroupFourX ℚ j ≤ ⊤) ∧
      (⊥ ≤ opmSubgroupP34X₃ ℚ ∧ opmSubgroupP34X₃ ℚ ≤ opmSubgroupP34X₃UnionX ℚ j ∧
        opmSubgroupP34X₃UnionX ℚ j ≤ opmSubgroupFourX ℚ j ∧ opmSubgroupFourX ℚ j ≤ ⊤)) ∧
    ((⊥ ≤ opmSubgroupP24Y₃ ℚ ∧ opmSubgroupP24Y₃ ℚ ≤ opmSubgroupP24Y₃UnionP24Y ℚ j ∧
        opmSubgroupP24Y₃UnionP24Y ℚ j ≤ opmSubgroupFourY ℚ j ∧ opmSubgroupFourY ℚ j ≤ ⊤) ∧
      (⊥ ≤ opmSubgroupP24Y₃ ℚ ∧ opmSubgroupP24Y₃ ℚ ≤ opmSubgroupP24Y₃UnionY ℚ j ∧
        opmSubgroupP24Y₃UnionY ℚ j ≤ opmSubgroupFourY ℚ j ∧ opmSubgroupFourY ℚ j ≤ ⊤)) ∧
    ((⊥ ≤ opmSubgroupP23Z₃ ℚ ∧ opmSubgroupP23Z₃ ℚ ≤ opmSubgroupP23Z₃UnionP23Z ℚ j ∧
        opmSubgroupP23Z₃UnionP23Z ℚ j ≤ opmSubgroupFourZ ℚ j ∧ opmSubgroupFourZ ℚ j ≤ ⊤) ∧
      (⊥ ≤ opmSubgroupP23Z₃ ℚ ∧ opmSubgroupP23Z₃ ℚ ≤ opmSubgroupP23Z₃UnionZ ℚ j ∧
        opmSubgroupP23Z₃UnionZ ℚ j ≤ opmSubgroupFourZ ℚ j ∧ opmSubgroupFourZ ℚ j ≤ ⊤)) :=
  ⟨⟨opmSubgroupChainX_left ℚ j, opmSubgroupChainX_right ℚ j⟩,
    ⟨opmSubgroupChainY_left ℚ j, opmSubgroupChainY_right ℚ j⟩,
    ⟨opmSubgroupChainZ_left ℚ j, opmSubgroupChainZ_right ℚ j⟩⟩

end MembershipAndChains

end OpmSubgroupChains

/-! ### 3. Commutativity, cyclic-permutation polynomials, and non-group witness (Remark 2.4) -/

section RemarkObservations

section CommutativityAndPolynomials

variable {R : Type*} [CommRing R]

/-- `opmSubgroupP34X₃ R` is commutative. -/
theorem mul_comm_opmSubgroupP34X₃ (g h : opmSubgroupP34X₃ R) : g * h = h * g := by
  apply Subtype.ext
  apply Subtype.ext
  exact mul_comm_of_mem_p34SetX₃ g.2 h.2

/-- `opmSubgroupP24Y₃ R` is commutative. -/
theorem mul_comm_opmSubgroupP24Y₃ (g h : opmSubgroupP24Y₃ R) : g * h = h * g := by
  apply Subtype.ext; apply Subtype.ext
  have hcomm := mul_comm_of_mem_p34SetX₃ (exists_p24_opmFourY₃_iff_conj.mp g.2)
    (exists_p24_opmFourY₃_iff_conj.mp h.2)
  have h1 : permFour23.permMatrix R * ((g.1 : Matrix (Fin 4) (Fin 4) R) * h.1) *
      permFour23.permMatrix R =
      permFour23.permMatrix R * ((h.1 : Matrix (Fin 4) (Fin 4) R) * g.1) *
        permFour23.permMatrix R := by
    rw [permFour23_conj_mul, permFour23_conj_mul, hcomm]
  have h2 := congrArg (fun X ↦ permFour23.permMatrix R * X * permFour23.permMatrix R) h1
  rwa [conj_self_cancel permFour23_mul_self, conj_self_cancel permFour23_mul_self] at h2

/-- `opmSubgroupP23Z₃ R` is commutative. -/
theorem mul_comm_opmSubgroupP23Z₃ (g h : opmSubgroupP23Z₃ R) : g * h = h * g := by
  apply Subtype.ext; apply Subtype.ext
  have hcomm := mul_comm_of_mem_p34SetX₃ (exists_p23_opmFourZ₃_iff_conj.mp g.2)
    (exists_p23_opmFourZ₃_iff_conj.mp h.2)
  have h1 : permFour24.permMatrix R * ((g.1 : Matrix (Fin 4) (Fin 4) R) * h.1) *
      permFour24.permMatrix R =
      permFour24.permMatrix R * ((h.1 : Matrix (Fin 4) (Fin 4) R) * g.1) *
        permFour24.permMatrix R := by
    rw [permFour24_conj_mul, permFour24_conj_mul, hcomm]
  have h2 := congrArg (fun X ↦ permFour24.permMatrix R * X * permFour24.permMatrix R) h1
  rwa [conj_self_cancel permFour24_mul_self, conj_self_cancel permFour24_mul_self] at h2

variable (R)

/-- Commutative group structure on `opmSubgroupP34X₃ R`. -/
@[instance_reducible]
def commGroupOpmSubgroupP34X₃ : CommGroup (opmSubgroupP34X₃ R) :=
  { (inferInstance : Group (opmSubgroupP34X₃ R)) with mul_comm := mul_comm_opmSubgroupP34X₃ }

/-- Commutative group structure on `opmSubgroupP24Y₃ R`. -/
@[instance_reducible]
def commGroupOpmSubgroupP24Y₃ : CommGroup (opmSubgroupP24Y₃ R) :=
  { (inferInstance : Group (opmSubgroupP24Y₃ R)) with mul_comm := mul_comm_opmSubgroupP24Y₃ }

/-- Commutative group structure on `opmSubgroupP23Z₃ R`. -/
@[instance_reducible]
def commGroupOpmSubgroupP23Z₃ : CommGroup (opmSubgroupP23Z₃ R) :=
  { (inferInstance : Group (opmSubgroupP23Z₃ R)) with mul_comm := mul_comm_opmSubgroupP23Z₃ }

variable {R}

/-- Every `M ∈ P_{(34)} 𝒳_3` has the form `x • 1 + y • P + z • P^2 + w • P^3` with
`P = permFour1324.permMatrix R`. -/
theorem exists_poly_permFour1324_of_mem_P34X₃ {M : Matrix (Fin 4) (Fin 4) R}
    (hM : ∃ B ∈ opmFourX₃ R, M = permFour34.permMatrix R * B) :
    ∃ x y z w : R, M = x • (1 : Matrix (Fin 4) (Fin 4) R) + y • permFour1324.permMatrix R +
      z • (permFour1324.permMatrix R) ^ 2 + w • (permFour1324.permMatrix R) ^ 3 := by
  obtain ⟨x₀, z₀, _, rfl⟩ := mem_p34SetX₃_iff_c4.mp hM
  exact ⟨x₀, z₀, 1 - x₀, -z₀, c4_eq_poly_permFour1324 _ _ _ _⟩

private lemma permFour23_conj_permFour1324 :
    permFour23.permMatrix R * permFour1324.permMatrix R * permFour23.permMatrix R =
      permFour1234.permMatrix R := by
  ext i j
  rw [mul_permMatrix_apply, permMatrix_mul_apply, permMatrix_apply_eq_ite, permMatrix_apply_eq_ite]
  fin_cases i <;> fin_cases j <;> simp

private lemma permFour24_conj_permFour1324 :
    permFour24.permMatrix R * permFour1324.permMatrix R * permFour24.permMatrix R =
      permFour1342.permMatrix R := by
  ext i j
  rw [mul_permMatrix_apply, permMatrix_mul_apply, permMatrix_apply_eq_ite, permMatrix_apply_eq_ite]
  fin_cases i <;> fin_cases j <;> simp

/-- Every `M ∈ P_{(24)} 𝒴_3` has the form `x • 1 + y • P + z • P^2 + w • P^3` with
`P = permFour1234.permMatrix R`. -/
theorem exists_poly_permFour1234_of_mem_P24Y₃ {M : Matrix (Fin 4) (Fin 4) R}
    (hM : ∃ B ∈ opmFourY₃ R, M = permFour24.permMatrix R * B) :
    ∃ x y z w : R, M = x • (1 : Matrix (Fin 4) (Fin 4) R) + y • permFour1234.permMatrix R +
      z • (permFour1234.permMatrix R) ^ 2 + w • (permFour1234.permMatrix R) ^ 3 := by
  obtain ⟨x, y, z, w, hpoly⟩ :=
    exists_poly_permFour1324_of_mem_P34X₃ (exists_p24_opmFourY₃_iff_conj.mp hM)
  refine ⟨x, y, z, w, ?_⟩
  have h1 := congrArg (fun X ↦ permFour23.permMatrix R * X * permFour23.permMatrix R) hpoly
  have hP2 : permFour23.permMatrix R * (permFour1324.permMatrix R) ^ 2 * permFour23.permMatrix R =
      (permFour1234.permMatrix R) ^ 2 := by
    rw [sq, permFour23_conj_mul, permFour23_conj_permFour1324, ← sq]
  have hP3 : permFour23.permMatrix R * (permFour1324.permMatrix R) ^ 3 * permFour23.permMatrix R =
      (permFour1234.permMatrix R) ^ 3 := by
    rw [pow_succ, permFour23_conj_mul, hP2, permFour23_conj_permFour1324, ← pow_succ]
  rw [conj_self_cancel permFour23_mul_self] at h1
  simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, permFour23_mul_self,
    permFour23_conj_permFour1324, hP2, hP3] using h1

/-- Every `M ∈ P_{(23)} 𝒵_3` has the form `x • 1 + y • P + z • P^2 + w • P^3` with
`P = permFour1342.permMatrix R`. -/
theorem exists_poly_permFour1342_of_mem_P23Z₃ {M : Matrix (Fin 4) (Fin 4) R}
    (hM : ∃ B ∈ opmFourZ₃ R, M = permFour23.permMatrix R * B) :
    ∃ x y z w : R, M = x • (1 : Matrix (Fin 4) (Fin 4) R) + y • permFour1342.permMatrix R +
      z • (permFour1342.permMatrix R) ^ 2 + w • (permFour1342.permMatrix R) ^ 3 := by
  obtain ⟨x, y, z, w, hpoly⟩ :=
    exists_poly_permFour1324_of_mem_P34X₃ (exists_p23_opmFourZ₃_iff_conj.mp hM)
  refine ⟨x, y, z, w, ?_⟩
  have h1 := congrArg (fun X ↦ permFour24.permMatrix R * X * permFour24.permMatrix R) hpoly
  have hP2 : permFour24.permMatrix R * (permFour1324.permMatrix R) ^ 2 * permFour24.permMatrix R =
      (permFour1342.permMatrix R) ^ 2 := by
    rw [sq, permFour24_conj_mul, permFour24_conj_permFour1324, ← sq]
  have hP3 : permFour24.permMatrix R * (permFour1324.permMatrix R) ^ 3 * permFour24.permMatrix R =
      (permFour1342.permMatrix R) ^ 3 := by
    rw [pow_succ, permFour24_conj_mul, hP2, permFour24_conj_permFour1324, ← pow_succ]
  rw [conj_self_cancel permFour24_mul_self] at h1
  simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, permFour24_mul_self,
    permFour24_conj_permFour1324, hP2, hP3] using h1

end CommutativityAndPolynomials

section NonGroupWitness

/-- Explicit orthogonal permutative matrix `A = M^+_{2/5, 4/5} ∈ 𝒳_1(ℝ)` witnessing
non-closure of `𝒪𝒫_4` under matrix multiplication. -/
noncomputable def remarkOpmWitnessA : Matrix (Fin 4) (Fin 4) ℝ :=
  opmMatMPlus (2 / 5 : ℝ) (4 / 5 : ℝ)

/-- Explicit orthogonal permutative matrix `B = P_{(23)} M^+_{√2/3, 2/3} P_{(23)} ∈ 𝒴_1(ℝ)`
witnessing non-closure of `𝒪𝒫_4` under matrix multiplication. -/
noncomputable def remarkOpmWitnessB : Matrix (Fin 4) (Fin 4) ℝ :=
  permFour23.permMatrix ℝ * opmMatMPlus (Real.sqrt 2 / 3) (2 / 3) * permFour23.permMatrix ℝ

theorem remarkOpmWitnessA_def : remarkOpmWitnessA = opmMatMPlus (2 / 5 : ℝ) (4 / 5 : ℝ) := by rfl

theorem remarkOpmWitnessB_def :
    remarkOpmWitnessB =
      permFour23.permMatrix ℝ * opmMatMPlus (Real.sqrt 2 / 3) (2 / 3) * permFour23.permMatrix ℝ :=
  by rfl

theorem remarkOpmWitnessA_mem_opmFourX₁ : remarkOpmWitnessA ∈ opmFourX₁ ℝ :=
  (mem_opmFourX₁_iff ℝ).mpr ⟨2 / 5, 4 / 5, by norm_num, rfl⟩

theorem remarkOpmWitnessB_mem_opmFourY₁ : remarkOpmWitnessB ∈ opmFourY₁ ℝ :=
  (mem_opmFourY₁_iff ℝ).mpr ⟨Real.sqrt 2 / 3, 2 / 3, by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination hsq / 9, rfl⟩

theorem isOrthogonalPermutative_remarkOpmWitnessA : remarkOpmWitnessA.IsOrthogonalPermutative :=
  isOrthogonalPermutative_mem_opmFourXSub (j := 0)
    ((opmFourXSub_zero ℝ).symm ▸ remarkOpmWitnessA_mem_opmFourX₁)

theorem isOrthogonalPermutative_remarkOpmWitnessB : remarkOpmWitnessB.IsOrthogonalPermutative :=
  isOrthogonalPermutative_mem_opmFourYSub (j := 0)
    ((opmFourYSub_zero ℝ).symm ▸ remarkOpmWitnessB_mem_opmFourY₁)

/-- Exact `4 × 4` product formula for `remarkOpmWitnessA * remarkOpmWitnessB` (`main.tex` L494). -/
theorem remarkOpmWitness_mul_eq :
    remarkOpmWitnessA * remarkOpmWitnessB = Matrix.of
      ![![-(2 * Real.sqrt 2 / 15) - 1 / 5, 8 / 15 + Real.sqrt 2 / 5,
          2 * Real.sqrt 2 / 15, 2 / 3 - Real.sqrt 2 / 5],
        ![-(Real.sqrt 2 / 5) + 8 / 15, -(1 / 5) + 2 * Real.sqrt 2 / 15,
          Real.sqrt 2 / 5 + 2 / 3, -(2 * Real.sqrt 2 / 15)],
        ![2 * Real.sqrt 2 / 5 + 4 / 15, 2 / 5 + Real.sqrt 2 / 15,
          -(2 * Real.sqrt 2 / 5) + 1 / 3, -(Real.sqrt 2 / 15)],
        ![-(Real.sqrt 2 / 15) + 2 / 5, 4 / 15 - 2 * Real.sqrt 2 / 5,
          Real.sqrt 2 / 15, 1 / 3 + 2 * Real.sqrt 2 / 5]] := by
  ext i j
  rw [remarkOpmWitnessA_def, remarkOpmWitnessB_def, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [opmMatMPlus_eq, mul_permMatrix_apply, permMatrix_mul_apply] <;> ring

/-- The product `remarkOpmWitnessA * remarkOpmWitnessB` is not permutative. -/
theorem not_isPermutative_remarkOpmWitness_mul :
    ¬ (remarkOpmWitnessA * remarkOpmWitnessB).IsPermutative := by
  intro hperm
  obtain ⟨σ, hσ⟩ := (isPermutative_iff _).mp hperm 0 2
  have h23 := hσ 3
  rw [remarkOpmWitness_mul_eq] at h23
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  generalize hk : σ 3 = k at h23
  fin_cases k <;> simp at h23 <;> linarith

/-- The product `remarkOpmWitnessA * remarkOpmWitnessB` is not an OPM. -/
theorem not_isOrthogonalPermutative_remarkOpmWitness_mul :
    ¬ (remarkOpmWitnessA * remarkOpmWitnessB).IsOrthogonalPermutative :=
  fun h ↦ not_isPermutative_remarkOpmWitness_mul h.isPermutative

/-- The set `OP_4(ℝ)` of real `4 × 4` OPMs is not closed under matrix multiplication. -/
theorem not_mul_closed_isOrthogonalPermutative_real :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ,
      A.IsOrthogonalPermutative ∧ B.IsOrthogonalPermutative ∧
        ¬ (A * B).IsOrthogonalPermutative :=
  ⟨remarkOpmWitnessA, remarkOpmWitnessB, isOrthogonalPermutative_remarkOpmWitnessA,
    isOrthogonalPermutative_remarkOpmWitnessB, not_isOrthogonalPermutative_remarkOpmWitness_mul⟩

/-- The set `OP_4(ℂ)` of complex `4 × 4` OPMs is not closed under matrix multiplication. -/
theorem not_mul_closed_isOrthogonalPermutative_complex :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ,
      A.IsOrthogonalPermutative ∧ B.IsOrthogonalPermutative ∧
        ¬ (A * B).IsOrthogonalPermutative := by
  have hmul_map (X Y : Matrix (Fin 4) (Fin 4) ℝ) :
      X.map (algebraMap ℝ ℂ) * Y.map (algebraMap ℝ ℂ) = (X * Y).map (algebraMap ℝ ℂ) := by
    ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hmap (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : M.IsOrthogonalPermutative) :
      (M.map (algebraMap ℝ ℂ)).IsOrthogonalPermutative := by
    rw [isOrthogonalPermutative_iff]
    refine ⟨(mem_orthogonalGroup_iff (Fin 4) ℂ).mpr ?_, hM.isPermutative.map _⟩
    have htr : (M.map (algebraMap ℝ ℂ))ᵀ = Mᵀ.map (algebraMap ℝ ℂ) := by ext i j; rfl
    rw [htr, hmul_map, (mem_orthogonalGroup_iff (Fin 4) ℝ).mp hM.mem_orthogonalGroup]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨remarkOpmWitnessA.map (algebraMap ℝ ℂ), remarkOpmWitnessB.map (algebraMap ℝ ℂ),
    hmap _ isOrthogonalPermutative_remarkOpmWitnessA,
    hmap _ isOrthogonalPermutative_remarkOpmWitnessB, fun hAB ↦ ?_⟩
  apply not_isPermutative_remarkOpmWitness_mul
  rw [isPermutative_iff]
  intro i₁ i₂
  obtain ⟨σ, hσ⟩ := (isPermutative_iff _).mp hAB.isPermutative i₁ i₂
  refine ⟨σ, fun j ↦ Complex.ofReal_inj.mp ?_⟩
  have h := hσ j
  rw [hmul_map] at h
  simpa using h

end NonGroupWitness

end RemarkObservations

end Papers.arxiv_2303_06467
