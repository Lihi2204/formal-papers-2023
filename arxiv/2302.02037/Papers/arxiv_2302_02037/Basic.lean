module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Welington Santos, "Bounds on Binary
   Niederreiter-Rosenbloom-Tsfasman LCD codes", arXiv:2302.02037 (v1),
   https://arxiv.org/abs/2302.02037. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ArrayCode
public import PaperLib.InformationTheory.Coding.LCD
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Preliminaries on Niederreiter-Rosenbloom-Tsfasman LCD Codes

This module formalizes Section 2 of Welington Santos,
*Bounds on Binary Niederreiter-Rosenbloom-Tsfasman LCD codes* (`arXiv:2302.02037v1`), establishing
the Niederreiter-Rosenbloom-Tsfasman (NRT) weight and metric on `Matrix (Fin n) (Fin s) F`,
minimum NRT distance, the NRT Singleton bound, NRT maximum distance separable (MDS) codes, the
NRT bilinear form and NRT dual code, NRT linear complementary dual (NRT-LCD) codes, matrix flip
and dagger operations, the generator-matrix characterization `IsUnit (G * G†)`, worked examples
separating Euclidean LCD codes from NRT-LCD codes, and `maxNRTLCDDist n s k` (`LCD[n × s, k]`).

## Main declarations

* `rowNrtWeight`, `nrtWeight`, `nrtDist`: row and matrix NRT weights and the NRT metric on
  `Matrix (Fin n) (Fin s) F`, together with `hammingWeight_le_nrtWeight`.
* `nrtMinDist`, `nrtSingletonBound`, `IsNRTMDS`: minimum NRT distance of a linear code, the NRT
  Singleton bound `Module.finrank F C + nrtMinDist C ≤ n * s + 1`, and NRT-MDS codes.
* `nrtInner`, `nrtDual`, `IsNRTLCD`, `finrank_add_finrank_nrtDual`, `nrtDual_nrtDual`,
  `isNRTMDS_one_row_nrtDual_iff`: NRT inner product, NRT dual code, NRT-LCD codes, dimension
  complementarity, double-dual involution, and duality preservation of one-row NRT-MDS codes.
* `matrixFlattenEquiv`, `blockCode`, `oneRowBlockMatrix`, `flipMatrix`, `circMatrix`,
  `orderedFlip`, `daggerMatrix`, `isUnit_mul_daggerMatrix_iff`: block generator matrices, flip
  and dagger operations, and the NRT-LCD criterion `IsUnit (G * daggerMatrix G)`.
* `example1_circMatrix`, `example1_daggerMatrix`, `example2_isLCD_not_isNRTLCD`,
  `example3_not_isLCD_isNRTLCD`: worked examples from Section 2.2.
* `maxNRTLCDDist`, `maxNRTLCDDist_le_singleton`: `LCD[n × s, k]` and its Singleton upper bound.

## Source correspondence

* `main.tex`:
  * Equations (1)–(4), Definition 1: `rowNrtWeight`, `nrtWeight`, `nrtDist`,
    `hammingWeight_le_nrtWeight`, `nrtMinDist`, `nrtSingletonBound`, `IsNRTMDS`.
  * Equations (5)–(9), Definitions 2–5: `nrtInner`, `nrtDual`, `IsNRTLCD`, `flipMatrix`,
    `circMatrix`, `orderedFlip`, `daggerMatrix`.
  * Example 1: `example1_circMatrix`, `example1_daggerMatrix`.
  * Lemma 1: `isUnit_mul_daggerMatrix_iff`.
  * Examples 2–3: `example2_isLCD_not_isNRTLCD`, `example3_not_isLCD_isNRTLCD`.
  * Equation (10), Definition 6: `maxNRTLCDDist`, `maxNRTLCDDist_le_singleton`.
-/

@[expose] public section

open scoped Matrix
open TauCeti

namespace Papers.arxiv_2302_02037

/-! ### 1. NRT weight and NRT metric -/

section NrtMetric

variable {F : Type*} {n s : ℕ}

/-- The Niederreiter-Rosenbloom-Tsfasman (NRT) weight of a row vector `v : Fin s → F`, equal to the
1-based index of its rightmost nonzero entry when `v ≠ 0` and `0` when `v = 0`. -/
noncomputable def rowNrtWeight [Zero F] (v : Fin s → F) : ℕ := by
  classical
  exact if h : ∃ j : Fin s, v j ≠ 0 then
    ((Finset.univ.filter fun j : Fin s ↦ v j ≠ 0).max'
      ⟨h.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.choose_spec⟩⟩).val + 1
  else 0

/-- The row NRT weight of the zero vector is `0`. -/
@[simp]
theorem rowNrtWeight_zero [Zero F] : rowNrtWeight (0 : Fin s → F) = 0 := by
  simp [rowNrtWeight]

/-- A row vector has NRT weight `0` if and only if it is the zero vector. -/
@[simp]
theorem rowNrtWeight_eq_zero_iff [Zero F] (v : Fin s → F) : rowNrtWeight v = 0 ↔ v = 0 := by
  classical
  constructor
  · intro hv
    by_cases h : ∃ j : Fin s, v j ≠ 0
    · simp [rowNrtWeight, h] at hv
    · ext j
      push Not at h
      exact h j
  · rintro rfl
    exact rowNrtWeight_zero

/-- The row NRT weight of any vector in `Fin s → F` is at most `s`. -/
theorem rowNrtWeight_le [Zero F] (v : Fin s → F) : rowNrtWeight v ≤ s := by
  classical
  unfold rowNrtWeight
  split_ifs with h
  · set S := Finset.univ.filter fun j : Fin s ↦ v j ≠ 0
    have hne : S.Nonempty :=
      ⟨h.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.choose_spec⟩⟩
    exact (S.max' hne).isLt
  · exact Nat.zero_le s

/-- If `v j ≠ 0`, then `j.val + 1 ≤ rowNrtWeight v`. -/
theorem le_rowNrtWeight_of_ne_zero [Zero F] {v : Fin s → F} {j : Fin s} (hj : v j ≠ 0) :
    j.val + 1 ≤ rowNrtWeight v := by
  classical
  have hex : ∃ i : Fin s, v i ≠ 0 := ⟨j, hj⟩
  unfold rowNrtWeight
  split_ifs
  set S := Finset.univ.filter fun i : Fin s ↦ v i ≠ 0
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  exact Nat.succ_le_succ (Finset.le_max' S j hjS)

/-- `rowNrtWeight v ≤ m` if and only if `v j = 0` for all coordinates `j` with `m ≤ j.val`. -/
theorem rowNrtWeight_le_iff [Zero F] (v : Fin s → F) (m : ℕ) :
    rowNrtWeight v ≤ m ↔ ∀ j : Fin s, m ≤ j.val → v j = 0 := by
  classical
  constructor
  · intro hvm j hmj
    by_contra hvj
    have := le_rowNrtWeight_of_ne_zero hvj
    omega
  · intro hall
    unfold rowNrtWeight
    split_ifs with hex
    · set S := Finset.univ.filter fun i : Fin s ↦ v i ≠ 0
      set jmax := S.max' ⟨hex.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec⟩⟩
      have hjmax : v jmax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
      by_contra hlt
      push Not at hlt
      exact hjmax (hall jmax (by omega))
    · exact Nat.zero_le m

/-- Characterization of `rowNrtWeight v = m` for `1 ≤ m ≤ s`. -/
theorem rowNrtWeight_eq_iff [Zero F] (v : Fin s → F) {m : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) :
    rowNrtWeight v = m ↔
      v ⟨m - 1, by omega⟩ ≠ 0 ∧ ∀ j : Fin s, m ≤ j.val → v j = 0 := by
  constructor
  · intro h
    refine ⟨?_, (rowNrtWeight_le_iff v m).mp (le_of_eq h)⟩
    intro hz
    have hle : rowNrtWeight v ≤ m - 1 := by
      rw [rowNrtWeight_le_iff]
      intro j hmj
      by_cases heq : j.val = m - 1
      · have : j = ⟨m - 1, by omega⟩ := Fin.ext heq
        simpa [this] using hz
      · exact (rowNrtWeight_le_iff v m).mp (le_of_eq h) j (by omega)
    omega
  · rintro ⟨hne, hall⟩
    have h1 : rowNrtWeight v ≤ m := (rowNrtWeight_le_iff v m).mpr hall
    have h2 : (m - 1) + 1 ≤ rowNrtWeight v := le_rowNrtWeight_of_ne_zero hne
    omega

/-- Negation preserves `rowNrtWeight`. -/
@[simp]
theorem rowNrtWeight_neg [AddGroup F] (v : Fin s → F) : rowNrtWeight (-v) = rowNrtWeight v := by
  apply le_antisymm
  · rw [rowNrtWeight_le_iff]
    intro j hj
    simp [(rowNrtWeight_le_iff v _).mp le_rfl j hj]
  · rw [rowNrtWeight_le_iff]
    intro j hj
    have := (rowNrtWeight_le_iff (-v) _).mp le_rfl j hj
    simpa using this

/-- Ultrametric inequality for `rowNrtWeight`. -/
theorem rowNrtWeight_add_le [AddZeroClass F] (u v : Fin s → F) :
    rowNrtWeight (u + v) ≤ max (rowNrtWeight u) (rowNrtWeight v) := by
  rw [rowNrtWeight_le_iff]
  intro j hj
  have hu : u j = 0 := (rowNrtWeight_le_iff u _).mp (le_max_left _ _) j hj
  have hv : v j = 0 := (rowNrtWeight_le_iff v _).mp (le_max_right _ _) j hj
  simp [hu, hv]

/-- Nonzero scalar multiplication preserves `rowNrtWeight`. -/
@[simp]
theorem rowNrtWeight_smul [Field F] {c : F} (hc : c ≠ 0) (v : Fin s → F) :
    rowNrtWeight (c • v) = rowNrtWeight v := by
  apply le_antisymm
  · rw [rowNrtWeight_le_iff]
    intro j hj
    simp [(rowNrtWeight_le_iff v _).mp le_rfl j hj]
  · rw [rowNrtWeight_le_iff]
    intro j hj
    have h0 := (rowNrtWeight_le_iff (c • v) _).mp le_rfl j hj
    simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or] at h0
    exact h0

/-- The row NRT weight of a single nonzero entry `Pi.single j c` is `j.val + 1`. -/
theorem rowNrtWeight_single [Zero F] [DecidableEq (Fin s)] (j : Fin s) {c : F} (hc : c ≠ 0) :
    rowNrtWeight (Pi.single j c : Fin s → F) = j.val + 1 := by
  rw [rowNrtWeight_eq_iff _ (by omega) j.isLt]
  refine ⟨?_, ?_⟩
  · have hidx : (⟨(j.val + 1) - 1, by omega⟩ : Fin s) = j := Fin.ext (by simp)
    rw [hidx, Pi.single_eq_same]
    exact hc
  · intro i hi
    apply Pi.single_eq_of_ne
    intro h
    subst h
    omega

/-- The Niederreiter-Rosenbloom-Tsfasman (NRT) weight `ρ(v) = ∑ i, ρ(v i)` of an `n × s` matrix
`v : Matrix (Fin n) (Fin s) F`. -/
noncomputable def nrtWeight [Zero F] (v : Matrix (Fin n) (Fin s) F) : ℕ :=
  ∑ i : Fin n, rowNrtWeight (v i)

/-- Definitional equation for `nrtWeight`. -/
theorem nrtWeight_def [Zero F] (v : Matrix (Fin n) (Fin s) F) :
    nrtWeight v = ∑ i : Fin n, rowNrtWeight (v i) := rfl

/-- The NRT weight of the zero matrix is `0`. -/
@[simp]
theorem nrtWeight_zero [Zero F] : nrtWeight (0 : Matrix (Fin n) (Fin s) F) = 0 := by
  unfold nrtWeight
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have : (0 : Matrix (Fin n) (Fin s) F) i = 0 := rfl
  rw [this, rowNrtWeight_zero]

/-- A matrix has NRT weight `0` if and only if it is the zero matrix. -/
@[simp]
theorem nrtWeight_eq_zero_iff [Zero F] (v : Matrix (Fin n) (Fin s) F) :
    nrtWeight v = 0 ↔ v = 0 := by
  simp only [nrtWeight, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies,
    rowNrtWeight_eq_zero_iff]
  constructor
  · intro h
    ext i j
    exact congrFun (h i) j
  · rintro rfl i
    rfl

/-- The NRT weight of any `n × s` matrix is at most `n * s`. -/
theorem nrtWeight_le [Zero F] (v : Matrix (Fin n) (Fin s) F) : nrtWeight v ≤ n * s := by
  calc nrtWeight v = ∑ _i : Fin n, rowNrtWeight (v _) := rfl
    _ ≤ ∑ _i : Fin n, s := Finset.sum_le_sum fun i _ ↦ rowNrtWeight_le (v i)
    _ = n * s := by simp

/-- Negation preserves `nrtWeight`. -/
@[simp]
theorem nrtWeight_neg [AddGroup F] (v : Matrix (Fin n) (Fin s) F) :
    nrtWeight (-v) = nrtWeight v := by
  unfold nrtWeight
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : (-v) i = -v i := rfl
  rw [this, rowNrtWeight_neg]

/-- Triangle inequality for `nrtWeight`. -/
theorem nrtWeight_add_le [AddZeroClass F] (u v : Matrix (Fin n) (Fin s) F) :
    nrtWeight (u + v) ≤ nrtWeight u + nrtWeight v := by
  rw [nrtWeight, nrtWeight, nrtWeight, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow : (u + v) i = u i + v i := rfl
  rw [hrow]
  calc rowNrtWeight (u i + v i) ≤ max (rowNrtWeight (u i)) (rowNrtWeight (v i)) :=
        rowNrtWeight_add_le (u i) (v i)
    _ ≤ rowNrtWeight (u i) + rowNrtWeight (v i) := by omega

/-- Nonzero scalar multiplication preserves `nrtWeight`. -/
@[simp]
theorem nrtWeight_smul [Field F] {c : F} (hc : c ≠ 0) (v : Matrix (Fin n) (Fin s) F) :
    nrtWeight (c • v) = nrtWeight v := by
  unfold nrtWeight
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : (c • v) i = c • v i := rfl
  rw [this, rowNrtWeight_smul hc]

/-- The Hamming weight of a flattened matrix is at most its NRT weight (`d_H ≤ d_N`). -/
theorem hammingWeight_le_nrtWeight [Zero F] [DecidableEq F] (v : Matrix (Fin n) (Fin s) F) :
    hammingNorm (Function.uncurry v) ≤ nrtWeight v := by
  classical
  have hnorm : hammingNorm (Function.uncurry v) =
      ∑ i : Fin n, (Finset.univ.filter fun j : Fin s ↦ v i j ≠ 0).card := by
    simp only [hammingNorm, ne_eq, Finset.card_filter, Fintype.sum_prod_type]
    rfl
  rw [hnorm, nrtWeight]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : v i = 0
  · simp [hi]
  · have hex : ∃ j : Fin s, v i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hi (funext h)
    have hne : (Finset.univ.filter fun j : Fin s ↦ v i j ≠ 0).Nonempty :=
      ⟨hex.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec⟩⟩
    have hsub : (Finset.univ.filter fun j : Fin s ↦ v i j ≠ 0) ⊆
        Finset.Iic ((Finset.univ.filter fun j : Fin s ↦ v i j ≠ 0).max' hne) :=
      fun j hj ↦ Finset.mem_Iic.mpr (Finset.le_max' _ j hj)
    calc (Finset.univ.filter fun j : Fin s ↦ v i j ≠ 0).card
        ≤ (Finset.Iic ((Finset.univ.filter fun j : Fin s ↦ v i j ≠ 0).max' hne)).card :=
          Finset.card_le_card hsub
      _ = ((Finset.univ.filter fun j : Fin s ↦ v i j ≠ 0).max' hne).val + 1 := by
          simp [Fin.card_Iic]
      _ = rowNrtWeight (v i) := by
          unfold rowNrtWeight
          split_ifs
          congr 3
          ext j
          simp

/-- The NRT metric `d_N(u, v) = ρ(u - v)` on `Matrix (Fin n) (Fin s) F`. -/
noncomputable def nrtDist [Sub F] [Zero F] (u v : Matrix (Fin n) (Fin s) F) : ℕ :=
  nrtWeight (u - v)

/-- Definitional equation for `nrtDist`. -/
theorem nrtDist_def [Sub F] [Zero F] (u v : Matrix (Fin n) (Fin s) F) :
    nrtDist u v = nrtWeight (u - v) := rfl

/-- `nrtDist u u = 0`. -/
@[simp]
theorem nrtDist_self [AddGroup F] (u : Matrix (Fin n) (Fin s) F) : nrtDist u u = 0 := by
  simp [nrtDist]

/-- `nrtDist u v = 0` if and only if `u = v`. -/
@[simp]
theorem nrtDist_eq_zero_iff [AddGroup F] (u v : Matrix (Fin n) (Fin s) F) :
    nrtDist u v = 0 ↔ u = v := by
  simp [nrtDist, sub_eq_zero]

/-- Symmetry of `nrtDist`. -/
theorem nrtDist_comm [AddGroup F] (u v : Matrix (Fin n) (Fin s) F) :
    nrtDist u v = nrtDist v u := by
  rw [nrtDist, nrtDist, ← neg_sub, nrtWeight_neg]

/-- Triangle inequality for `nrtDist`. -/
theorem nrtDist_triangle [AddGroup F] (u v w : Matrix (Fin n) (Fin s) F) :
    nrtDist u w ≤ nrtDist u v + nrtDist v w := by
  rw [nrtDist, nrtDist, nrtDist, ← sub_add_sub_cancel u v w]
  exact nrtWeight_add_le _ _

end NrtMetric

/-! ### 2. Minimum NRT distance, NRT Singleton bound, and NRT-MDS codes -/

section SingletonAndMDS

variable {F : Type*} [Field F] {n s : ℕ}

/-- Minimum NRT distance `d_N(C)` of a linear code `C ≤ Matrix (Fin n) (Fin s) F`, defined as the
minimum NRT weight of a nonzero codeword in `C` (and `0` when `C = ⊥`). -/
noncomputable def nrtMinDist (C : Submodule F (Matrix (Fin n) (Fin s) F)) : ℕ :=
  sInf { d : ℕ | ∃ v ∈ C, v ≠ 0 ∧ nrtWeight v = d }

/-- Definitional equation for `nrtMinDist`. -/
theorem nrtMinDist_def (C : Submodule F (Matrix (Fin n) (Fin s) F)) :
    nrtMinDist C = sInf { d : ℕ | ∃ v ∈ C, v ≠ 0 ∧ nrtWeight v = d } := rfl

/-- The minimum NRT distance of the zero code is `0`. -/
@[simp]
theorem nrtMinDist_bot : nrtMinDist (⊥ : Submodule F (Matrix (Fin n) (Fin s) F)) = 0 := by
  have hemp : { d : ℕ | ∃ v ∈ (⊥ : Submodule F (Matrix (Fin n) (Fin s) F)),
      v ≠ 0 ∧ nrtWeight v = d } = ∅ := by
    ext d
    simp
  rw [nrtMinDist, hemp]
  exact Nat.sInf_empty

/-- Every nonzero codeword `v ∈ C` has NRT weight at least `nrtMinDist C`. -/
theorem nrtMinDist_le_of_mem_ne_zero {C : Submodule F (Matrix (Fin n) (Fin s) F)}
    {v : Matrix (Fin n) (Fin s) F} (hv : v ∈ C) (hv0 : v ≠ 0) :
    nrtMinDist C ≤ nrtWeight v :=
  Nat.sInf_le ⟨v, hv, hv0, rfl⟩

/-- A nonzero code `C ≠ ⊥` attains its minimum NRT distance at some nonzero codeword. -/
theorem exists_mem_ne_zero_nrtWeight_eq_nrtMinDist
    {C : Submodule F (Matrix (Fin n) (Fin s) F)} (hC : C ≠ ⊥) :
    ∃ v ∈ C, v ≠ 0 ∧ nrtWeight v = nrtMinDist C := by
  obtain ⟨v₀, hv₀, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hne : { d : ℕ | ∃ v ∈ C, v ≠ 0 ∧ nrtWeight v = d }.Nonempty :=
    ⟨nrtWeight v₀, v₀, hv₀, hv₀_ne, rfl⟩
  exact Nat.sInf_mem hne

/-- The minimum NRT distance of any nonzero linear code is at least `1`. -/
theorem one_le_nrtMinDist {C : Submodule F (Matrix (Fin n) (Fin s) F)} (hC : C ≠ ⊥) :
    1 ≤ nrtMinDist C := by
  obtain ⟨v, _, hv0, hvd⟩ := exists_mem_ne_zero_nrtWeight_eq_nrtMinDist hC
  rw [← hvd]
  by_contra hlt
  have h0 : nrtWeight v = 0 := by omega
  exact hv0 ((nrtWeight_eq_zero_iff v).mp h0)

/-- Characterization of `d ≤ nrtMinDist C` for a nonzero linear code `C`. -/
theorem le_nrtMinDist_iff {C : Submodule F (Matrix (Fin n) (Fin s) F)} (hC : C ≠ ⊥) (d : ℕ) :
    d ≤ nrtMinDist C ↔ ∀ v ∈ C, v ≠ 0 → d ≤ nrtWeight v := by
  constructor
  · intro hd v hv hv0
    exact le_trans hd (nrtMinDist_le_of_mem_ne_zero hv hv0)
  · intro hall
    obtain ⟨v, hv, hv0, hvd⟩ := exists_mem_ne_zero_nrtWeight_eq_nrtMinDist hC
    rw [← hvd]
    exact hall v hv hv0

/-- Minimum NRT distance agrees with the minimum nonzero pairwise NRT distance (Equation (3)). -/
theorem nrtMinDist_eq_sInf_nrtDist (C : Submodule F (Matrix (Fin n) (Fin s) F)) :
    nrtMinDist C =
      sInf { d : ℕ | ∃ u ∈ C, ∃ v ∈ C, nrtDist u v ≠ 0 ∧ nrtDist u v = d } := by
  unfold nrtMinDist
  congr 1
  ext d
  constructor
  · rintro ⟨v, hv, hv0, rfl⟩
    refine ⟨v, hv, 0, C.zero_mem, ?_, ?_⟩
    · simp [nrtDist, hv0]
    · simp [nrtDist]
  · rintro ⟨u, hu, v, hv, hd0, rfl⟩
    refine ⟨u - v, C.sub_mem hu hv, ?_, rfl⟩
    intro hsub
    exact hd0 (by simp [nrtDist, hsub])

/-- **NRT Singleton bound** (Equation (4)): for a nonzero linear code
`C ≤ Matrix (Fin n) (Fin s) F`, `Module.finrank F C + nrtMinDist C ≤ n * s + 1`. -/
theorem nrtSingletonBound {C : Submodule F (Matrix (Fin n) (Fin s) F)} (hC : C ≠ ⊥) :
    Module.finrank F C + nrtMinDist C ≤ n * s + 1 := by
  classical
  set d := nrtMinDist C
  have hd1 : 1 ≤ d := one_le_nrtMinDist hC
  obtain ⟨v₀, _, _, hvd₀⟩ := exists_mem_ne_zero_nrtWeight_eq_nrtMinDist hC
  have hdns : d ≤ n * s := by
    have := nrtWeight_le v₀
    omega
  let idx : Fin n × Fin s → ℕ := fun p ↦ p.1.val * s + p.2.val
  have hidx_inj : Function.Injective idx := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have hi : i₁.val = i₂.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : (i₁.val + 1) * s ≤ i₂.val * s := Nat.mul_le_mul_right s hlt
        have : idx (i₁, j₁) < idx (i₂, j₂) := by
          dsimp [idx]
          linarith [j₁.isLt]
        omega
      · have hmul : (i₂.val + 1) * s ≤ i₁.val * s := Nat.mul_le_mul_right s hgt
        have : idx (i₂, j₂) < idx (i₁, j₁) := by
          dsimp [idx]
          linarith [j₂.isLt]
        omega
    have hj : j₁.val = j₂.val := by
      simp only [idx, hi] at h
      omega
    exact Prod.ext (Fin.ext hi) (Fin.ext hj)
  let S : Finset (Fin n × Fin s) := Finset.univ.filter fun p ↦ idx p < d - 1
  have hScard : S.card = d - 1 := by
    have hmap : (S.image idx).card = S.card := Finset.card_image_of_injective S hidx_inj
    have heq : S.image idx = Finset.range (d - 1) := by
      ext m
      simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact hp
      · intro hm
        have hmns : m < n * s := by omega
        have hs0 : 0 < s := Nat.pos_of_ne_zero fun hs ↦ by simp [hs] at hmns
        refine ⟨(⟨m / s, (Nat.div_lt_iff_lt_mul hs0).mpr hmns⟩, ⟨m % s, Nat.mod_lt m hs0⟩), ?_, ?_⟩
        · dsimp [idx]
          rw [Nat.mul_comm, Nat.div_add_mod]
          exact hm
        · dsimp [idx]
          rw [Nat.mul_comm]
          exact Nat.div_add_mod m s
    rw [← hmap, heq, Finset.card_range]
  let proj : Matrix (Fin n) (Fin s) F →ₗ[F] ({p : Fin n × Fin s // p ∉ S} → F) :=
    { toFun := fun v p ↦ v p.1.1 p.1.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective (proj.domRestrict C) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, hv⟩ hzero
    ext1
    by_contra hv0
    have hvw : nrtWeight v ≤ d - 1 := by
      have hrow : ∀ i : Fin n, rowNrtWeight (v i) ≤
          (Finset.univ.filter fun j : Fin s ↦ (i, j) ∈ S).card := by
        intro i
        set Si := Finset.univ.filter fun j : Fin s ↦ (i, j) ∈ S
        rw [rowNrtWeight_le_iff]
        intro j hmj
        have hjnot : (i, j) ∉ S := by
          intro hjS
          have hsub : Finset.Iic j ⊆ Si := by
            intro j' hj'
            simp only [Si, S, idx, Finset.mem_filter, Finset.mem_univ, true_and] at hjS ⊢
            have hjle : j'.val ≤ j.val := Fin.le_def.mp (Finset.mem_Iic.mp hj')
            omega
          have hcard := Finset.card_le_card hsub
          simp only [Fin.card_Iic] at hcard
          omega
        exact congrFun hzero ⟨(i, j), hjnot⟩
      have hsum :
          ∑ i : Fin n, (Finset.univ.filter fun j : Fin s ↦ (i, j) ∈ S).card = S.card := by
        have hScard_sum : S.card = ∑ p : Fin n × Fin s, if p ∈ S then 1 else 0 := by
          simp
        rw [hScard_sum, Fintype.sum_prod_type]
        simp
      calc nrtWeight v = ∑ i : Fin n, rowNrtWeight (v i) := rfl
        _ ≤ ∑ i : Fin n, (Finset.univ.filter fun j : Fin s ↦ (i, j) ∈ S).card :=
          Finset.sum_le_sum fun i _ ↦ hrow i
        _ = S.card := hsum
        _ ≤ d - 1 := le_of_eq hScard
    have hdle : d ≤ nrtWeight v := nrtMinDist_le_of_mem_ne_zero hv hv0
    omega
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card] at hfin
  have hcard_compl : Fintype.card {p : Fin n × Fin s // p ∉ S} = n * s - S.card := by
    simp [Fintype.card_subtype_compl]
  have hfin' : Module.finrank F ↥C ≤ n * s - S.card := hcard_compl ▸ hfin
  have hScard_ns : S.card ≤ n * s := by
    simpa [Fintype.card_prod] using S.card_le_univ
  have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel hd1
  omega

/-- An `[n × s, k, d_N]` NRT metric code is *maximum distance separable* (*NRT-MDS*) when it is
nonzero and attains the NRT Singleton bound `Module.finrank F C + nrtMinDist C = n * s + 1`. -/
def IsNRTMDS (C : Submodule F (Matrix (Fin n) (Fin s) F)) : Prop :=
  C ≠ ⊥ ∧ Module.finrank F C + nrtMinDist C = n * s + 1

end SingletonAndMDS

/-! ### 3. NRT inner product, NRT dual code, and NRT-LCD codes -/

section NRTDuality

variable {F : Type*} {n s : ℕ}

/-- The NRT bilinear pairing `⟨u, v⟩_N = ∑ i, ∑ j, u_{i,j} v_{i, s - j + 1}` on
`Matrix (Fin n) (Fin s) F` (Equation (5)). -/
def nrtInner [CommSemiring F] (u v : Matrix (Fin n) (Fin s) F) : F :=
  ∑ i : Fin n, ∑ j : Fin s, u i j * v i (Fin.rev j)

/-- Definitional equation for `nrtInner`. -/
theorem nrtInner_def [CommSemiring F] (u v : Matrix (Fin n) (Fin s) F) :
    nrtInner u v = ∑ i : Fin n, ∑ j : Fin s, u i j * v i (Fin.rev j) := rfl

/-- Symmetry of `nrtInner` over a commutative semiring. -/
theorem nrtInner_comm [CommSemiring F] (u v : Matrix (Fin n) (Fin s) F) :
    nrtInner u v = nrtInner v u := by
  unfold nrtInner
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Fintype.sum_equiv ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ _ _ fun j ↦ ?_
  simp [mul_comm]

/-- Bridge between `nrtInner` and Euclidean `dotProduct` on `Fin n × Fin s → F`. -/
theorem nrtInner_eq_dotProduct [CommSemiring F] (u v : Matrix (Fin n) (Fin s) F) :
    nrtInner u v =
      (Function.uncurry u) ⬝ᵥ (fun p : Fin n × Fin s ↦ v p.1 (Fin.rev p.2)) := by
  unfold nrtInner dotProduct
  rw [Fintype.sum_prod_type]
  rfl

/-- The NRT dual code `C^{⊥_N} = { u | ∀ v ∈ C, ⟨u, v⟩_N = 0 }` (Definition 2). -/
def nrtDual [CommSemiring F] (C : Submodule F (Matrix (Fin n) (Fin s) F)) :
    Submodule F (Matrix (Fin n) (Fin s) F) where
  carrier := { u | ∀ v ∈ C, nrtInner u v = 0 }
  zero_mem' := fun v _ ↦ by simp [nrtInner]
  add_mem' := by
    intro u₁ u₂ h₁ h₂ v hv
    have hsum : nrtInner (u₁ + u₂) v = nrtInner u₁ v + nrtInner u₂ v := by
      unfold nrtInner
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.add_apply, add_mul]
    rw [hsum, h₁ v hv, h₂ v hv, add_zero]
  smul_mem' := by
    intro c u hu v hv
    have hsmul : nrtInner (c • u) v = c * nrtInner u v := by
      unfold nrtInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
    rw [hsmul, hu v hv, mul_zero]

/-- Membership characterization for `nrtDual C`. -/
@[simp]
theorem mem_nrtDual [CommSemiring F] {C : Submodule F (Matrix (Fin n) (Fin s) F)}
    {u : Matrix (Fin n) (Fin s) F} :
    u ∈ nrtDual C ↔ ∀ v ∈ C, nrtInner u v = 0 :=
  Iff.rfl

/-- A linear code `C ≤ Matrix (Fin n) (Fin s) F` is *NRT linear complementary dual* (*NRT-LCD*) if
`C ⊓ nrtDual C = ⊥` (Definition 3). -/
def IsNRTLCD [CommSemiring F] (C : Submodule F (Matrix (Fin n) (Fin s) F)) : Prop :=
  Disjoint C (nrtDual C)

/-- `IsNRTLCD C` is equivalent to `C ⊓ nrtDual C = ⊥`. -/
theorem isNRTLCD_iff_inf_eq_bot [CommSemiring F] (C : Submodule F (Matrix (Fin n) (Fin s) F)) :
    IsNRTLCD C ↔ C ⊓ nrtDual C = ⊥ :=
  disjoint_iff

/-- Linear equivalence reversing column indices within every row of `Matrix (Fin n) (Fin s) F`. -/
def revColsEquiv (F : Type*) [Semiring F] (n s : ℕ) :
    Matrix (Fin n) (Fin s) F ≃ₗ[F] (Fin n × Fin s → F) where
  toFun v p := v p.1 (Fin.rev p.2)
  invFun w := Matrix.of fun i j ↦ w (i, Fin.rev j)
  left_inv v := by ext i j; simp
  right_inv w := by ext ⟨i, j⟩; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Flattening linear equivalence `Matrix (Fin n) (Fin s) F ≃ₗ[F] (Fin n × Fin s → F)`. -/
def matrixFlattenEquiv (F : Type*) [Semiring F] (n s : ℕ) :
    Matrix (Fin n) (Fin s) F ≃ₗ[F] (Fin n × Fin s → F) where
  toFun := Function.uncurry
  invFun := Function.curry
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `matrixFlattenEquiv`. -/
@[simp]
theorem matrixFlattenEquiv_apply (F : Type*) [Semiring F] (n s : ℕ)
    (v : Matrix (Fin n) (Fin s) F) (p : Fin n × Fin s) :
    matrixFlattenEquiv F n s v p = v p.1 p.2 := rfl

/-- Evaluation of `(matrixFlattenEquiv F n s).symm`. -/
@[simp]
theorem matrixFlattenEquiv_symm_apply (F : Type*) [Semiring F] (n s : ℕ)
    (w : Fin n × Fin s → F) (i : Fin n) (j : Fin s) :
    (matrixFlattenEquiv F n s).symm w i j = w (i, j) := rfl

/-- `nrtDual C` is the pullback along `revColsEquiv` of the Euclidean dual of the flattened code. -/
theorem nrtDual_eq_comap_euclideanDual [CommSemiring F]
    (C : Submodule F (Matrix (Fin n) (Fin s) F)) :
    nrtDual C = (Submodule.euclideanDual
      (C.map (matrixFlattenEquiv F n s).toLinearMap)).comap (revColsEquiv F n s).toLinearMap := by
  ext u
  simp only [mem_nrtDual, Submodule.mem_comap, LinearEquiv.coe_coe, Submodule.mem_euclideanDual,
    Submodule.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h v hv
    have hdot : (matrixFlattenEquiv F n s) v ⬝ᵥ (revColsEquiv F n s) u = nrtInner v u :=
      (nrtInner_eq_dotProduct v u).symm
    rw [hdot, nrtInner_comm]
    exact h v hv
  · intro h v hv
    have hdot : (matrixFlattenEquiv F n s) v ⬝ᵥ (revColsEquiv F n s) u = nrtInner v u :=
      (nrtInner_eq_dotProduct v u).symm
    rw [nrtInner_comm, ← hdot]
    exact h v hv

/-- Over a field, `finrank C + finrank (nrtDual C) = n * s`. -/
theorem finrank_add_finrank_nrtDual [Field F] (C : Submodule F (Matrix (Fin n) (Fin s) F)) :
    Module.finrank F C + Module.finrank F (nrtDual C) = n * s := by
  rw [nrtDual_eq_comap_euclideanDual]
  set E := (Submodule.euclideanDual (C.map (matrixFlattenEquiv F n s).toLinearMap))
  have h1 : Module.finrank F ↥(E.comap (revColsEquiv F n s).toLinearMap) =
      Module.finrank F ↥E := by
    have hmap : E.comap (revColsEquiv F n s).toLinearMap =
        E.map (revColsEquiv F n s).symm.toLinearMap :=
      Submodule.comap_equiv_eq_map_symm (revColsEquiv F n s) E
    rw [hmap]
    exact (LinearEquiv.finrank_eq ((revColsEquiv F n s).symm.submoduleMap E)).symm
  have h2 : Module.finrank F ↥(C.map (matrixFlattenEquiv F n s).toLinearMap) =
      Module.finrank F C :=
    (LinearEquiv.finrank_eq ((matrixFlattenEquiv F n s).submoduleMap C)).symm
  rw [h1, ← h2, Submodule.finrank_add_finrank_euclideanDual]
  simp

/-- Over a field, `nrtDual (nrtDual C) = C`. -/
@[simp]
theorem nrtDual_nrtDual [Field F] (C : Submodule F (Matrix (Fin n) (Fin s) F)) :
    nrtDual (nrtDual C) = C := by
  refine (Submodule.eq_of_le_of_finrank_eq
    (fun v hv u hu ↦ (nrtInner_comm v u).trans (hu v hv)) ?_).symm
  have h1 := finrank_add_finrank_nrtDual C
  have h2 := finrank_add_finrank_nrtDual (nrtDual C)
  omega

/-- Over a field, `nrtDual C` is NRT-LCD if and only if `C` is NRT-LCD. -/
@[simp]
theorem isNRTLCD_nrtDual_iff [Field F] (C : Submodule F (Matrix (Fin n) (Fin s) F)) :
    IsNRTLCD (nrtDual C) ↔ IsNRTLCD C := by
  rw [IsNRTLCD, IsNRTLCD, nrtDual_nrtDual, disjoint_comm]

/-- For `s = 1`, the NRT weight of `v : Matrix (Fin n) (Fin 1) F` coincides with the Hamming
weight of its flattened vector (Section 2.1). -/
theorem nrtWeight_one_col_eq_hammingNorm [Zero F] [DecidableEq F]
    (v : Matrix (Fin n) (Fin 1) F) :
    nrtWeight v = hammingNorm (Function.uncurry v) := by
  classical
  have hnorm : hammingNorm (Function.uncurry v) =
      ∑ i : Fin n, (Finset.univ.filter fun j : Fin 1 ↦ v i j ≠ 0).card := by
    simp only [hammingNorm, ne_eq, Finset.card_filter, Fintype.sum_prod_type]
    rfl
  rw [nrtWeight_def, hnorm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hv : v i 0 = 0
  · have hrow : v i = 0 := by ext j; fin_cases j; exact hv
    simp [hrow]
  · have hw : rowNrtWeight (v i) = 1 :=
      (rowNrtWeight_eq_iff (v i) le_rfl le_rfl).mpr ⟨hv, fun j hj ↦ absurd j.isLt (by omega)⟩
    have hc : (Finset.univ.filter fun j : Fin 1 ↦ v i j ≠ 0).card = 1 := by
      have heq : (Finset.univ.filter fun j : Fin 1 ↦ v i j ≠ 0) = {0} := by
        ext j; fin_cases j; simp [hv]
      rw [heq, Finset.card_singleton]
    omega

/-- The minimum Hamming distance of a flattened linear code is at most its minimum NRT distance
(`d_H(C) ≤ d_N(C)`, Section 2.1). -/
theorem hammingMinDist_le_nrtMinDist [Field F] [DecidableEq F]
    (C : Submodule F (Matrix (Fin n) (Fin s) F)) :
    Set.hammingMinDist
        ((C.map (matrixFlattenEquiv F n s).toLinearMap : Submodule F (Fin n × Fin s → F)) :
          Set (Fin n × Fin s → F)) ≤
      nrtMinDist C := by
  by_cases hC : C = ⊥
  · subst hC
    rw [Submodule.map_bot, Set.hammingMinDist_eq_zero_of_subsingleton]
    · exact Nat.zero_le _
    · intro x hx y hy
      rw [SetLike.mem_coe, Submodule.mem_bot] at hx hy
      exact hx.trans hy.symm
  · obtain ⟨v, hvC, hv0, hvd⟩ := exists_mem_ne_zero_nrtWeight_eq_nrtMinDist hC
    have hf0 : matrixFlattenEquiv F n s v ≠ 0 := fun h ↦
      hv0 ((matrixFlattenEquiv F n s).injective (h.trans (map_zero _).symm))
    have hmem : matrixFlattenEquiv F n s v ∈
        (C.map (matrixFlattenEquiv F n s).toLinearMap : Submodule F (Fin n × Fin s → F)) :=
      ⟨v, hvC, rfl⟩
    calc Set.hammingMinDist
            ((C.map (matrixFlattenEquiv F n s).toLinearMap : Submodule F (Fin n × Fin s → F)) :
              Set (Fin n × Fin s → F))
        ≤ hammingNorm (matrixFlattenEquiv F n s v) :=
          Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hmem hf0
      _ ≤ nrtWeight v := hammingWeight_le_nrtWeight v
      _ = nrtMinDist C := hvd

/-- For `s = 1`, an `[n × 1, k]` NRT code is NRT-LCD if and only if its flattened `[n, k]` code
is Euclidean LCD (Remark 1, Section 2.2). -/
theorem isNRTLCD_one_col_iff_isLCD [CommSemiring F]
    (C : Submodule F (Matrix (Fin n) (Fin 1) F)) :
    IsNRTLCD C ↔ (C.map (matrixFlattenEquiv F n 1).toLinearMap).IsLCD := by
  have heq : revColsEquiv F n 1 = matrixFlattenEquiv F n 1 := by
    ext v ⟨i, j⟩
    fin_cases j
    rfl
  rw [isNRTLCD_iff_inf_eq_bot, nrtDual_eq_comap_euclideanDual, heq]
  set E := C.map (matrixFlattenEquiv F n 1).toLinearMap
  have hcomap : (Submodule.euclideanDual E).comap (matrixFlattenEquiv F n 1).toLinearMap =
      (Submodule.euclideanDual E).map (matrixFlattenEquiv F n 1).symm.toLinearMap :=
    Submodule.comap_equiv_eq_map_symm (matrixFlattenEquiv F n 1) (Submodule.euclideanDual E)
  rw [hcomap, Submodule.isLCD_iff_inf_eq_bot]
  constructor
  · intro h
    have hmap := congrArg (Submodule.map (matrixFlattenEquiv F n 1).toLinearMap) h
    have hdist : (C ⊓ (Submodule.euclideanDual E).map
        (matrixFlattenEquiv F n 1).symm.toLinearMap).map (matrixFlattenEquiv F n 1).toLinearMap =
        E ⊓ Submodule.euclideanDual E := by
      ext x
      simp only [Submodule.mem_map, LinearEquiv.coe_coe, Submodule.mem_inf]
      constructor
      · rintro ⟨v, ⟨hvC, ⟨w, hw, hwv⟩⟩, rfl⟩
        refine ⟨⟨v, hvC, rfl⟩, ?_⟩
        rw [← hwv]
        simpa using hw
      · rintro ⟨⟨u, hu, rfl⟩, hx⟩
        refine ⟨u, ⟨hu, ⟨matrixFlattenEquiv F n 1 u, hx, ?_⟩⟩, rfl⟩
        exact LinearEquiv.symm_apply_apply _ _
    rw [hdist, Submodule.map_bot] at hmap
    exact hmap
  · intro h
    rw [eq_bot_iff]
    rintro v ⟨hvC, hvD⟩
    rw [Submodule.mem_bot]
    have hmem : matrixFlattenEquiv F n 1 v ∈ E ⊓ Submodule.euclideanDual E := by
      refine ⟨⟨v, hvC, rfl⟩, ?_⟩
      obtain ⟨w, hw, hwv⟩ := hvD
      rw [← hwv]
      simpa using hw
    rw [h, Submodule.mem_bot] at hmem
    exact (matrixFlattenEquiv F n 1).injective (hmem.trans (map_zero _).symm)

/-- For a one-row linear code `C ≤ Matrix (Fin 1) (Fin s) F` with `0 < finrank C < s`, `C` is
NRT-MDS if and only if its NRT dual `nrtDual C` is NRT-MDS. -/
theorem isNRTMDS_one_row_nrtDual_iff [Field F] {C : Submodule F (Matrix (Fin 1) (Fin s) F)}
    (hk0 : 0 < Module.finrank F C) (hks : Module.finrank F C < s) :
    IsNRTMDS (nrtDual C) ↔ IsNRTMDS C := by
  classical
  suffices h : ∀ D : Submodule F (Matrix (Fin 1) (Fin s) F),
      0 < Module.finrank F D → Module.finrank F D < s → IsNRTMDS D → IsNRTMDS (nrtDual D) by
    refine ⟨fun hdual ↦ ?_, h C hk0 hks⟩
    have hdim := finrank_add_finrank_nrtDual C
    have h1 := h (nrtDual C) (by omega) (by omega) hdual
    rwa [nrtDual_nrtDual] at h1
  intro D hD0 hDs ⟨_, hMDS⟩
  have hdimD := finrank_add_finrank_nrtDual D
  set k := Module.finrank F D
  have hdual_ne : nrtDual D ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdimD
    omega
  refine ⟨hdual_ne, ?_⟩
  have hub := nrtSingletonBound hdual_ne
  suffices hlb : k + 1 ≤ nrtMinDist (nrtDual D) by omega
  rw [le_nrtMinDist_iff hdual_ne]
  intro u hu hu0
  by_contra hlt
  push Not at hlt
  have hurot : rowNrtWeight (u 0) ≤ k := by
    have : nrtWeight u = rowNrtWeight (u 0) := by simp [nrtWeight]
    omega
  have huzero : ∀ j : Fin s, k ≤ j.val → u 0 j = 0 :=
    (rowNrtWeight_le_iff (u 0) k).mp hurot
  let projTail : D →ₗ[F] (Fin k → F) :=
    { toFun := fun v i ↦ v.1 0 ⟨s - k + i.val, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective projTail := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have hker : LinearMap.ker projTail = ⊥ := by
      rw [eq_bot_iff]
      rintro ⟨v, hv⟩ hvk
      rw [Submodule.mem_bot]
      ext1
      by_contra hv0
      have hvrow : rowNrtWeight (v 0) ≤ s - k := by
        rw [rowNrtWeight_le_iff]
        intro j hmj
        have hjlt : j.val - (s - k) < k := by omega
        have hp : projTail ⟨v, hv⟩ ⟨j.val - (s - k), hjlt⟩ = 0 :=
          congrFun hvk ⟨j.val - (s - k), hjlt⟩
        have hidx : (⟨s - k + (j.val - (s - k)), by omega⟩ : Fin s) = j := by
          ext
          dsimp only
          omega
        change v 0 ⟨s - k + (j.val - (s - k)), by omega⟩ = 0 at hp
        rwa [hidx] at hp
      have hvw : nrtWeight v ≤ s - k := by simpa [nrtWeight] using hvrow
      have hmin : s - k + 1 ≤ nrtMinDist D := by omega
      have := nrtMinDist_le_of_mem_ne_zero hv hv0
      omega
    have hrk := LinearMap.finrank_range_add_finrank_ker projTail
    rw [hker, finrank_bot, add_zero] at hrk
    rw [hrk, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hu_all : ∀ j : Fin s, u 0 j = 0 := by
    intro j
    by_cases hjk : k ≤ j.val
    · exact huzero j hjk
    · set idx : Fin k := ⟨k - 1 - j.val, by omega⟩
      obtain ⟨⟨v, hv⟩, hproj⟩ := hsurj (Pi.single idx 1)
      have hv0 := mem_nrtDual.mp hu v hv
      simp only [nrtInner, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hv0
      have hsum : ∑ l : Fin s, u 0 l * v 0 (Fin.rev l) = u 0 j := by
        rw [Finset.sum_eq_single j]
        · have hrev : Fin.rev j = ⟨s - k + idx.val, by omega⟩ := by
            ext; simp [Fin.rev, idx]; omega
          rw [hrev]
          have hp := congrFun hproj idx
          change v 0 ⟨s - k + idx.val, by omega⟩ =
            Pi.single (M := fun _ : Fin k ↦ F) idx 1 idx at hp
          rw [Pi.single_eq_same] at hp
          rw [hp, mul_one]
        · intro l _ hlj
          by_cases hlk : k ≤ l.val
          · rw [huzero l hlk, zero_mul]
          · set idx' : Fin k := ⟨k - 1 - l.val, by omega⟩
            have hrev : Fin.rev l = ⟨s - k + idx'.val, by omega⟩ := by
              ext; simp [Fin.rev, idx']; omega
            rw [hrev]
            have hp := congrFun hproj idx'
            change v 0 ⟨s - k + idx'.val, by omega⟩ =
              Pi.single (M := fun _ : Fin k ↦ F) idx 1 idx' at hp
            have hne : idx' ≠ idx := by
              intro heq
              have := congrArg Fin.val heq
              simp only [idx', idx] at this
              exact hlj (Fin.ext (by omega))
            rw [Pi.single_eq_of_ne hne] at hp
            rw [hp, mul_zero]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      rw [hsum] at hv0
      exact hv0
  apply hu0
  ext i j
  fin_cases i
  exact hu_all j

end NRTDuality

/-! ### 4. Matrix flip, ordered flip, dagger, and the `G * G†` NRT-LCD criterion -/

section FlipAndDagger

variable {F : Type*} {κ : Type*} {n s : ℕ}

/-- Horizontal reversal (`flip(A)`) of a matrix `A : Matrix κ (Fin s) F` (Definition 4). -/
def flipMatrix (A : Matrix κ (Fin s) F) : Matrix κ (Fin s) F :=
  Matrix.of fun i j ↦ A i (Fin.rev j)

/-- Transpose of `flip(A)`, denoted `A^∘` in Definition 4. -/
def circMatrix (A : Matrix κ (Fin s) F) : Matrix (Fin s) κ F :=
  (flipMatrix A)ᵀ

/-- Entry of `circMatrix A`. -/
@[simp]
theorem circMatrix_apply (A : Matrix κ (Fin s) F) (j : Fin s) (i : κ) :
    circMatrix A j i = A i (Fin.rev j) := rfl

/-- Ordered blockwise flip `Oflip(G)` of `G : Matrix κ (Fin n × Fin s) F` (Definition 5). -/
def orderedFlip (G : Matrix κ (Fin n × Fin s) F) : Matrix κ (Fin n × Fin s) F :=
  Matrix.of fun r p ↦ G r (p.1, Fin.rev p.2)

/-- Transpose of `Oflip(G)`, denoted `G^†` in Definition 5 (Equation (9)). -/
def daggerMatrix (G : Matrix κ (Fin n × Fin s) F) : Matrix (Fin n × Fin s) κ F :=
  (orderedFlip G)ᵀ

/-- Entry of `daggerMatrix G`. -/
@[simp]
theorem daggerMatrix_apply (G : Matrix κ (Fin n × Fin s) F) (p : Fin n × Fin s) (r : κ) :
    daggerMatrix G p r = G r (p.1, Fin.rev p.2) := rfl

/-- Embedding of a `κ × s` generator matrix into `κ × (1 × s)` block form. -/
def oneRowBlockMatrix (G : Matrix κ (Fin s) F) : Matrix κ (Fin 1 × Fin s) F :=
  Matrix.of fun r p ↦ G r p.2

/-- Entry of `oneRowBlockMatrix G`. -/
@[simp]
theorem oneRowBlockMatrix_apply (G : Matrix κ (Fin s) F) (r : κ) (p : Fin 1 × Fin s) :
    oneRowBlockMatrix G r p = G r p.2 := rfl

/-- Product identity
`(oneRowBlockMatrix G) * daggerMatrix (oneRowBlockMatrix G) = G * circMatrix G`. -/
theorem oneRowBlockMatrix_mul_daggerMatrix [NonUnitalNonAssocSemiring F]
    (G : Matrix κ (Fin s) F) :
    oneRowBlockMatrix G * daggerMatrix (oneRowBlockMatrix G) = G * circMatrix G := by
  ext i j
  simp only [Matrix.mul_apply, oneRowBlockMatrix, daggerMatrix_apply, circMatrix_apply,
    Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  simp

/-- The linear code in `Matrix (Fin n) (Fin s) F` generated by the rows of a block generator
matrix `G : Matrix κ (Fin n × Fin s) F`. -/
def blockCode [Field F] [Fintype κ] (G : Matrix κ (Fin n × Fin s) F) :
    Submodule F (Matrix (Fin n) (Fin s) F) :=
  G.generatedBy.comap (matrixFlattenEquiv F n s).toLinearMap

/-- Dimension of `blockCode G` when the rows of `G` are linearly independent. -/
theorem finrank_blockCode [Field F] [Fintype κ] {G : Matrix κ (Fin n × Fin s) F}
    (hli : LinearIndependent F G.row) :
    Module.finrank F (blockCode G) = Fintype.card κ := by
  have h1 : Module.finrank F ↥(blockCode G) = Module.finrank F ↥G.generatedBy := by
    have hmap : blockCode G = G.generatedBy.map (matrixFlattenEquiv F n s).symm.toLinearMap :=
      Submodule.comap_equiv_eq_map_symm (matrixFlattenEquiv F n s) G.generatedBy
    rw [hmap]
    exact (LinearEquiv.finrank_eq ((matrixFlattenEquiv F n s).symm.submoduleMap G.generatedBy)).symm
  rw [h1, ← TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (by simp : G.generatedBy.IsGeneratorMatrix G) hli]

/-- **Lemma 1** (`\label{GGo}`, Xu–Xu–Du): a block generator matrix `G : Matrix κ (Fin n × Fin s) F`
has linearly independent rows and generates an NRT-LCD code if and only if `G * G†` is a unit. -/
theorem isUnit_mul_daggerMatrix_iff [Field F] [Fintype κ] [DecidableEq κ]
    (G : Matrix κ (Fin n × Fin s) F) :
    IsUnit (G * daggerMatrix G) ↔ LinearIndependent F G.row ∧ IsNRTLCD (blockCode G) := by
  rw [← Matrix.mulVec_injective_iff_isUnit, ← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
  constructor
  · intro hinj
    have hli : LinearIndependent F G.row := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have ha0 : a = 0 := hinj a (by
        have harow : a ᵥ* G = 0 := by
          ext p
          simpa [Matrix.vecMul, dotProduct] using congrFun ha p
        change (G * daggerMatrix G) *ᵥ a = 0
        rw [← Matrix.mulVec_mulVec]
        have hda : daggerMatrix G *ᵥ a = 0 := by
          ext p
          have h1 : (a ᵥ* G) (p.1, Fin.rev p.2) = 0 := congrFun harow _
          simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using h1
        rw [hda, Matrix.mulVec_zero])
      intro i
      exact congrFun ha0 i
    refine ⟨hli, ?_⟩
    rw [isNRTLCD_iff_inf_eq_bot, eq_bot_iff]
    rintro v ⟨hvC, hvD⟩
    rw [Submodule.mem_bot]
    have hvC' : (matrixFlattenEquiv F n s) v ∈ G.generatedBy := hvC
    rw [Matrix.mem_generatedBy_iff] at hvC'
    obtain ⟨a, ha⟩ := hvC'
    have ha0 : a = 0 := by
      apply hinj
      ext r
      have hinner : nrtInner (Matrix.of fun i j ↦ G r (i, j)) v = 0 := by
        rw [nrtInner_comm]
        refine mem_nrtDual.mp hvD _ ?_
        change (matrixFlattenEquiv F n s) (Matrix.of fun i j ↦ G r (i, j)) ∈ G.generatedBy
        rw [Matrix.mem_generatedBy_iff]
        refine ⟨Pi.single r 1, ?_⟩
        ext ⟨i, j⟩
        simp only [Matrix.vecMul, dotProduct, matrixFlattenEquiv_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single r]
        · simp
        · intro l _ hlr
          simp [Pi.single_eq_of_ne hlr]
        · intro hr
          exact absurd (Finset.mem_univ r) hr
      have hentry : ((G * daggerMatrix G) *ᵥ a) r =
          nrtInner (Matrix.of fun i j ↦ G r (i, j)) v := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, daggerMatrix_apply, nrtInner,
          Matrix.of_apply, Finset.sum_mul, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hvp : ∑ l : κ, a l * G l (i, Fin.rev j) = v i (Fin.rev j) :=
          congrFun ha (i, Fin.rev j)
        rw [← hvp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      change ((G * daggerMatrix G) *ᵥ a) r = 0
      rw [hentry, hinner]
    subst ha0
    ext i j
    have := congrFun ha (i, j)
    simpa using this.symm
  · rintro ⟨hli, hlcd⟩ a ha
    have hvmem : (matrixFlattenEquiv F n s).symm (a ᵥ* G) ∈ blockCode G := by
      change (matrixFlattenEquiv F n s) ((matrixFlattenEquiv F n s).symm (a ᵥ* G)) ∈ G.generatedBy
      rw [LinearEquiv.apply_symm_apply]
      exact Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩
    have hvdual : (matrixFlattenEquiv F n s).symm (a ᵥ* G) ∈ nrtDual (blockCode G) := by
      rw [mem_nrtDual]
      intro w hw
      have hw' : (matrixFlattenEquiv F n s) w ∈ G.generatedBy := hw
      rw [Matrix.mem_generatedBy_iff] at hw'
      obtain ⟨b, hb⟩ := hw'
      have hdot : b ⬝ᵥ ((G * daggerMatrix G) *ᵥ a) =
          nrtInner ((matrixFlattenEquiv F n s).symm (a ᵥ* G)) w := by
        have h1 : b ⬝ᵥ ((G * daggerMatrix G) *ᵥ a) =
            (b ᵥ* G) ⬝ᵥ (daggerMatrix G *ᵥ a) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        rw [h1, dotProduct, Fintype.sum_prod_type]
        unfold nrtInner
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine (Fintype.sum_equiv ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ _ _ fun j ↦ ?_).symm
        simp only [Equiv.coe_fn_mk]
        have hwp : (b ᵥ* G) (i, Fin.rev j) = w i (Fin.rev j) := congrFun hb (i, Fin.rev j)
        have hda : (daggerMatrix G *ᵥ a) (i, Fin.rev j) = (a ᵥ* G) (i, j) := by
          simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
        rw [hda, hwp, mul_comm, matrixFlattenEquiv_symm_apply]
      have ha' : (G * daggerMatrix G) *ᵥ a = 0 := ha
      rw [← hdot, ha', dotProduct_zero]
    have hv0 : (matrixFlattenEquiv F n s).symm (a ᵥ* G) = 0 :=
      (Submodule.mem_bot F).mp ((isNRTLCD_iff_inf_eq_bot _).mp hlcd ▸ ⟨hvmem, hvdual⟩)
    have haG : a ᵥ* G = 0 := by
      have := congrArg (matrixFlattenEquiv F n s) hv0
      simpa using this
    rw [Fintype.linearIndependent_iff] at hli
    ext r
    refine hli a ?_ r
    ext p
    simpa [Matrix.vecMul, dotProduct] using congrFun haG p

/-- Determinant criterion equivalent to `isUnit_mul_daggerMatrix_iff`. -/
theorem det_mul_daggerMatrix_ne_zero_iff [Field F] [Fintype κ] [DecidableEq κ]
    (G : Matrix κ (Fin n × Fin s) F) :
    (G * daggerMatrix G).det ≠ 0 ↔ LinearIndependent F G.row ∧ IsNRTLCD (blockCode G) := by
  have hu : IsUnit (G * daggerMatrix G) ↔ (G * daggerMatrix G).det ≠ 0 := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [← hu, isUnit_mul_daggerMatrix_iff]

end FlipAndDagger

/-! ### 5. Worked examples from Section 2.2 -/

section Examples

/-- **Example 1** (part 1): explicit `3 × 4` matrix `A` and its `circMatrix A = (flip(A))^T`. -/
theorem example1_circMatrix {F : Type*} (a : Fin 3 → Fin 4 → F) :
    circMatrix (Matrix.of a) =
      Matrix.of fun j i ↦ a i ⟨3 - j.val, by omega⟩ := by
  ext j i
  simp [circMatrix, flipMatrix, Fin.rev]

/-- **Example 1** (part 2): explicit `3 × 4` matrix partitioned into `2 × 2` blocks and its
`daggerMatrix`. -/
theorem example1_daggerMatrix {F : Type*} (a : Fin 3 → Fin 2 × Fin 2 → F) :
    daggerMatrix (Matrix.of a) =
      Matrix.of fun p r ↦ a r (p.1, ⟨1 - p.2.val, by omega⟩) := by
  ext ⟨i, j⟩ r
  simp [daggerMatrix, orderedFlip, Fin.rev]

/-- **Example 2**: generator matrix of a binary `[1 × 4, 2]` code that is Euclidean LCD
(`IsUnit (G * Gᵀ)`) yet not NRT-LCD (`G * G^∘ = 0`). -/
def example2Gen : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 | 0, 2 | 0, 3 | 1, 1 | 1, 2 | 1, 3 => 1
    | _, _ => 0

/-- **Example 2**: `example2Gen` generates a Euclidean LCD code that is not NRT-LCD. -/
theorem example2_isLCD_not_isNRTLCD :
    example2Gen.generatedBy.IsLCD ∧ ¬ IsNRTLCD (blockCode (oneRowBlockMatrix example2Gen)) := by
  refine ⟨?_, ?_⟩
  · have hu : IsUnit (example2Gen * example2Genᵀ) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hdet : (example2Gen * example2Genᵀ).det = 1 := by decide
      rw [hdet]
      exact isUnit_one
    exact (Matrix.isUnit_mul_transpose_iff_linearIndependent_and_isLCD example2Gen).mp hu |>.2
  · intro hlcd
    have hmul :
        oneRowBlockMatrix example2Gen * daggerMatrix (oneRowBlockMatrix example2Gen) = 0 := by
      decide
    have hli : LinearIndependent (ZMod 2) (oneRowBlockMatrix example2Gen).row := by
      rw [Fintype.linearIndependent_iff]
      decide
    have hu := (isUnit_mul_daggerMatrix_iff (oneRowBlockMatrix example2Gen)).mpr ⟨hli, hlcd⟩
    rw [hmul] at hu
    exact not_isUnit_zero hu

/-- **Example 3**: generator matrix of a binary `[1 × 4, 2]` code that is not Euclidean LCD
(`det (G * Gᵀ) = 0`) yet is NRT-LCD (`det (G * G^∘) = 1`). -/
def example3Gen : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 | 1, 2 | 1, 3 => 1
    | _, _ => 0

/-- **Example 3**: `example3Gen` generates an NRT-LCD code that is not Euclidean LCD. -/
theorem example3_not_isLCD_isNRTLCD :
    ¬ example3Gen.generatedBy.IsLCD ∧ IsNRTLCD (blockCode (oneRowBlockMatrix example3Gen)) := by
  refine ⟨?_, ?_⟩
  · intro hlcd
    have hli : LinearIndependent (ZMod 2) example3Gen.row := by
      rw [Fintype.linearIndependent_iff]
      decide
    have hu := (Matrix.isUnit_mul_transpose_iff_linearIndependent_and_isLCD example3Gen).mpr
      ⟨hli, hlcd⟩
    rw [Matrix.isUnit_iff_isUnit_det] at hu
    have hdet : (example3Gen * example3Genᵀ).det = 0 := by decide
    rw [hdet] at hu
    exact not_isUnit_zero hu
  · have hu : IsUnit (oneRowBlockMatrix example3Gen *
        daggerMatrix (oneRowBlockMatrix example3Gen)) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hdet : (oneRowBlockMatrix example3Gen *
          daggerMatrix (oneRowBlockMatrix example3Gen)).det = 1 := by decide
      rw [hdet]
      exact isUnit_one
    exact (isUnit_mul_daggerMatrix_iff (oneRowBlockMatrix example3Gen)).mp hu |>.2

end Examples

/-! ### 6. Maximum minimum NRT distance `LCD[n × s, k]` (Definition 6) -/

section MaxNRTLCDDist

/-- `maxNRTLCDDist n s k` (`LCD[n × s, k]` in Definition 6): the maximum minimum NRT distance
among all binary `[n × s, k]` NRT-LCD codes `C ≤ Matrix (Fin n) (Fin s) (ZMod 2)` (and `0` if
no such code exists). -/
noncomputable def maxNRTLCDDist (n s k : ℕ) : ℕ :=
  sSup { d : ℕ | ∃ C : Submodule (ZMod 2) (Matrix (Fin n) (Fin s) (ZMod 2)),
    Module.finrank (ZMod 2) C = k ∧ IsNRTLCD C ∧ nrtMinDist C = d }

/-- `maxNRTLCDDist n s k ≤ n * s`. -/
theorem maxNRTLCDDist_le (n s k : ℕ) : maxNRTLCDDist n s k ≤ n * s := by
  apply csSup_le'
  rintro d ⟨C, _, _, rfl⟩
  by_cases hC : C = ⊥
  · simp [hC]
  · obtain ⟨v, _, _, hvd⟩ := exists_mem_ne_zero_nrtWeight_eq_nrtMinDist hC
    exact hvd ▸ nrtWeight_le v

/-- Lower bound on `maxNRTLCDDist n s k` from an explicit binary `[n × s, k]` NRT-LCD code. -/
theorem le_maxNRTLCDDist_of_exists {n s k d : ℕ}
    (h : ∃ C : Submodule (ZMod 2) (Matrix (Fin n) (Fin s) (ZMod 2)),
      Module.finrank (ZMod 2) C = k ∧ IsNRTLCD C ∧ d ≤ nrtMinDist C) :
    d ≤ maxNRTLCDDist n s k := by
  obtain ⟨C, hk, hlcd, hd⟩ := h
  refine le_trans hd (le_csSup ⟨n * s, ?_⟩ ⟨C, hk, hlcd, rfl⟩)
  rintro m ⟨D, _, _, rfl⟩
  by_cases hD : D = ⊥
  · simp [hD]
  · obtain ⟨v, _, _, hvd⟩ := exists_mem_ne_zero_nrtWeight_eq_nrtMinDist hD
    exact hvd ▸ nrtWeight_le v

/-- Singleton upper bound `maxNRTLCDDist n s k ≤ n * s - k + 1` for `1 ≤ k`. -/
theorem maxNRTLCDDist_le_singleton {n s k : ℕ} (hk : 1 ≤ k) :
    maxNRTLCDDist n s k ≤ n * s - k + 1 := by
  apply csSup_le'
  rintro d ⟨C, hdim, _, rfl⟩
  have hC : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have hsb := nrtSingletonBound hC
  omega

/-- If there exists a binary `[n × s, k]` NRT-LCD code, then `maxNRTLCDDist n s k` is attained
by some binary `[n × s, k]` NRT-LCD code. -/
theorem exists_code_attaining_maxNRTLCDDist {n s k : ℕ}
    (hex : ∃ C : Submodule (ZMod 2) (Matrix (Fin n) (Fin s) (ZMod 2)),
      Module.finrank (ZMod 2) C = k ∧ IsNRTLCD C) :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin n) (Fin s) (ZMod 2)),
      Module.finrank (ZMod 2) C = k ∧ IsNRTLCD C ∧ nrtMinDist C = maxNRTLCDDist n s k := by
  obtain ⟨C₀, hk₀, hlcd₀⟩ := hex
  have hne : { d : ℕ | ∃ C : Submodule (ZMod 2) (Matrix (Fin n) (Fin s) (ZMod 2)),
      Module.finrank (ZMod 2) C = k ∧ IsNRTLCD C ∧ nrtMinDist C = d }.Nonempty :=
    ⟨nrtMinDist C₀, C₀, hk₀, hlcd₀, rfl⟩
  have hbdd : BddAbove { d : ℕ | ∃ C : Submodule (ZMod 2) (Matrix (Fin n) (Fin s) (ZMod 2)),
      Module.finrank (ZMod 2) C = k ∧ IsNRTLCD C ∧ nrtMinDist C = d } := by
    refine ⟨n * s, ?_⟩
    rintro d ⟨D, _, _, rfl⟩
    by_cases hD : D = ⊥
    · simp [hD]
    · obtain ⟨v, _, _, hvd⟩ := exists_mem_ne_zero_nrtWeight_eq_nrtMinDist hD
      exact hvd ▸ nrtWeight_le v
  exact Nat.sSup_mem hne hbdd

/-- If no binary `[n × s, k]` NRT-LCD code exists, then `maxNRTLCDDist n s k = 0`. -/
theorem maxNRTLCDDist_eq_zero_of_not_exists {n s k : ℕ}
    (h : ¬ ∃ C : Submodule (ZMod 2) (Matrix (Fin n) (Fin s) (ZMod 2)),
      Module.finrank (ZMod 2) C = k ∧ IsNRTLCD C) :
    maxNRTLCDDist n s k = 0 := by
  have hemp : { d : ℕ | ∃ C : Submodule (ZMod 2) (Matrix (Fin n) (Fin s) (ZMod 2)),
      Module.finrank (ZMod 2) C = k ∧ IsNRTLCD C ∧ nrtMinDist C = d } = ∅ := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro C hk hlcd _
    exact h ⟨C, hk, hlcd⟩
  simp [maxNRTLCDDist, hemp]

end MaxNRTLCDDist

end Papers.arxiv_2302_02037
