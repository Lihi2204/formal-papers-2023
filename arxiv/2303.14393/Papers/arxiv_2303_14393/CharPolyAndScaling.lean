module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Lucas Callo, George Chen, Yasiru
   Jayasooriya, Leo Li, Jingni Liao, William Liu, Michael Sun, Haibing Wang, "Eigenvalue-less
   matrices from SL$_3(\mathbb{F}_7)$ to PSL$_3(\mathbb{F}_7)$", arXiv:2303.14393 (v1),
   https://arxiv.org/abs/2303.14393. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2303_14393.Defs

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Characteristic Polynomial Inequalities, Scaling, and Class Bijections

This module formalizes the characteristic-polynomial non-vanishing conditions, trace
decompositions, zero-entry bound, central scalar multiplication properties, scaling and
inversion bijections on `[i, j]`, and the 18-pair exhaustion of eigenvalue-less matrices in
`SL(3, ZMod 7)` from arXiv:2303.14393v1.

## Main declarations

- `Papers.«arxiv-2303.14393».hasNoEigenvalue_iff_six_ineq`: six linear non-vanishing
  inequalities in trace and `secondCharCoeff` characterizing `HasNoEigenvalue`.
- `Papers.«arxiv-2303.14393».traceNoEigenSet_zero_eq`, `traceNoEigenSet_one_eq`,
  `traceNoEigenSet_neg_one_eq`, and the remaining trace decompositions.
- `Papers.«arxiv-2303.14393».card_zero_entries_le_six` and
  `Papers.«arxiv-2303.14393».not_hasNoEigenvalue_of_six_le_zero_entries`: no eigenvalue-less
  matrix in `SL(3, ZMod 7)` has 6 or more zero entries.
- `Papers.«arxiv-2303.14393».det_two_smul_and_four_smul`,
  `Papers.«arxiv-2303.14393».orderOf_scalarTwo_mul_and_scalarFour_mul_eq_57`, and
  `Papers.«arxiv-2303.14393».hasNoEigenvalue_scalarTwo_mul_and_scalarFour_mul`:
  determinant, order, and eigenvalue-free behavior under scaling by `2` and `4`.
- `Papers.«arxiv-2303.14393».scaleTwoEquivClassSet`, `Papers.«arxiv-2303.14393».m2m_bijection`,
  `Papers.«arxiv-2303.14393».scaleTwoEquivTraceNoEigen`, and
  `Papers.«arxiv-2303.14393».invEquivClassSet`: scaling and inversion bijections on `[i, j]`
  and `[i, -]`.
- `Papers.«arxiv-2303.14393».noEigenSet_eq_biUnion_validPairs` and
  `Papers.«arxiv-2303.14393».hasNoEigenvalue_iff_exists_mem_validPairs`: the 18 sets
  `classSet i j` for `(i, j) ∈ validPairs` exhaust all eigenvalue-less matrices.

## Source correspondence

- `main.tex` (arXiv:2303.14393v1), Section 1 (lines 203–360)
  and Sections 7.2–7.4 (lines 998–1105).
-/

public section

namespace Papers.arxiv_2303_14393

open Matrix Polynomial
open scoped MatrixGroups

/-! ### Characteristic polynomial non-vanishing inequalities and trace cases -/

private lemma charPolyPair_no_root_iff_six_ineq (t s : ZMod 7) :
    (∀ μ : ZMod 7, μ ^ 3 - t * μ ^ 2 + s * μ - 1 ≠ 0) ↔
      -t + s ≠ 0 ∧
      3 * t + 2 * s ≠ 0 ∧
      -2 * t + 3 * s - 2 ≠ 0 ∧
      -2 * t - 3 * s ≠ 0 ∧
      3 * t - 2 * s - 2 ≠ 0 ∧
      -t - s - 2 ≠ 0 := by
  have h7 : (7 : ZMod 7) = 0 := by decide
  have h0 : (0 : ZMod 7) ^ 3 - t * 0 ^ 2 + s * 0 - 1 ≠ 0 := by
    simp
  have h1 : (1 : ZMod 7) ^ 3 - t * 1 ^ 2 + s * 1 - 1 = -t + s := by ring
  have h2 : (2 : ZMod 7) ^ 3 - t * 2 ^ 2 + s * 2 - 1 = 3 * t + 2 * s := by
    linear_combination (1 - t) * h7
  have h3 : (3 : ZMod 7) ^ 3 - t * 3 ^ 2 + s * 3 - 1 = -2 * t + 3 * s - 2 := by
    linear_combination (4 - t) * h7
  have h4 : (4 : ZMod 7) ^ 3 - t * 4 ^ 2 + s * 4 - 1 = -2 * t - 3 * s := by
    linear_combination (9 - 2 * t + s) * h7
  have h5 : (5 : ZMod 7) ^ 3 - t * 5 ^ 2 + s * 5 - 1 = 3 * t - 2 * s - 2 := by
    linear_combination (18 - 4 * t + s) * h7
  have h6 : (6 : ZMod 7) ^ 3 - t * 6 ^ 2 + s * 6 - 1 = -t - s - 2 := by
    linear_combination (31 - 5 * t + s) * h7
  constructor
  · intro h
    exact ⟨h1 ▸ h 1, h2 ▸ h 2, h3 ▸ h 3, h4 ▸ h 4, h5 ▸ h 5, h6 ▸ h 6⟩
  · rintro ⟨h1', h2', h3', h4', h5', h6'⟩ μ
    fin_cases μ
    · exact h0
    · exact h1.symm ▸ h1'
    · exact h2.symm ▸ h2'
    · exact h3.symm ▸ h3'
    · exact h4.symm ▸ h4'
    · exact h5.symm ▸ h5'
    · exact h6.symm ▸ h6'

/-- A matrix `M ∈ SL(3, ZMod 7)` has no eigenvalues in `ZMod 7` iff its trace and
`secondCharCoeff` satisfy the six linear non-vanishing conditions corresponding to
`λ = 1, 2, 3, 4, 5, 6`. -/
theorem hasNoEigenvalue_iff_six_ineq (M : SL(3, ZMod 7)) :
    HasNoEigenvalue M ↔
      -Matrix.trace M.1 + secondCharCoeff M.1 ≠ 0 ∧
      3 * Matrix.trace M.1 + 2 * secondCharCoeff M.1 ≠ 0 ∧
      -2 * Matrix.trace M.1 + 3 * secondCharCoeff M.1 - 2 ≠ 0 ∧
      -2 * Matrix.trace M.1 - 3 * secondCharCoeff M.1 ≠ 0 ∧
      3 * Matrix.trace M.1 - 2 * secondCharCoeff M.1 - 2 ≠ 0 ∧
      -Matrix.trace M.1 - secondCharCoeff M.1 - 2 ≠ 0 := by
  rw [hasNoEigenvalue_iff_charpoly_eval_ne_zero, charpoly_eq_charPolyPair]
  simp only [eval_charPolyPair]
  exact charPolyPair_no_root_iff_six_ineq (Matrix.trace M.1) (secondCharCoeff M.1)

/-- The trace-`0` eigenvalue-less matrices in `SL(3, ZMod 7)` partition into `[0, 1]`, `[0, 2]`,
and `[0, 4]`. -/
theorem traceNoEigenSet_zero_eq :
    traceNoEigenSet 0 = classSet 0 1 ∪ classSet 0 2 ∪ classSet 0 4 := by
  ext M
  simp only [mem_traceNoEigenSet_iff, Set.mem_union, mem_classSet_iff_trace_secondCharCoeff,
    hasNoEigenvalue_iff_six_ineq]
  constructor
  · rintro ⟨ht, h⟩
    rw [ht] at h
    have hs : secondCharCoeff M.1 = 1 ∨ secondCharCoeff M.1 = 2 ∨ secondCharCoeff M.1 = 4 := by
      revert h
      generalize secondCharCoeff M.1 = s
      revert s
      decide
    rcases hs with hs | hs | hs
    · left; left; exact ⟨ht, hs⟩
    · left; right; exact ⟨ht, hs⟩
    · right; exact ⟨ht, hs⟩
  · rintro ((⟨ht, hs⟩ | ⟨ht, hs⟩) | ⟨ht, hs⟩) <;> exact ⟨ht, by rw [ht, hs]; decide⟩

/-- The trace-`1` eigenvalue-less matrices in `SL(3, ZMod 7)` partition into `[1, 0]`, `[1, 3]`,
and `[1, 5]`. -/
theorem traceNoEigenSet_one_eq :
    traceNoEigenSet 1 = classSet 1 0 ∪ classSet 1 3 ∪ classSet 1 5 := by
  ext M
  simp only [mem_traceNoEigenSet_iff, Set.mem_union, mem_classSet_iff_trace_secondCharCoeff,
    hasNoEigenvalue_iff_six_ineq]
  constructor
  · rintro ⟨ht, h⟩
    rw [ht] at h
    have hs : secondCharCoeff M.1 = 0 ∨ secondCharCoeff M.1 = 3 ∨ secondCharCoeff M.1 = 5 := by
      revert h
      generalize secondCharCoeff M.1 = s
      revert s
      decide
    rcases hs with hs | hs | hs
    · left; left; exact ⟨ht, hs⟩
    · left; right; exact ⟨ht, hs⟩
    · right; exact ⟨ht, hs⟩
  · rintro ((⟨ht, hs⟩ | ⟨ht, hs⟩) | ⟨ht, hs⟩) <;> exact ⟨ht, by rw [ht, hs]; decide⟩

/-- The trace-`-1` eigenvalue-less matrices in `SL(3, ZMod 7)` partition into `[-1, 4]` and
`[-1, 2]`. -/
theorem traceNoEigenSet_neg_one_eq :
    traceNoEigenSet (-1) = classSet (-1) 4 ∪ classSet (-1) 2 := by
  ext M
  simp only [mem_traceNoEigenSet_iff, Set.mem_union, mem_classSet_iff_trace_secondCharCoeff,
    hasNoEigenvalue_iff_six_ineq]
  constructor
  · rintro ⟨ht, h⟩
    rw [ht] at h
    have hs : secondCharCoeff M.1 = 4 ∨ secondCharCoeff M.1 = 2 := by
      revert h
      generalize secondCharCoeff M.1 = s
      revert s
      decide
    rcases hs with hs | hs
    · left; exact ⟨ht, hs⟩
    · right; exact ⟨ht, hs⟩
  · rintro (⟨ht, hs⟩ | ⟨ht, hs⟩) <;> exact ⟨ht, by rw [ht, hs]; decide⟩

/-! ### Zero-entry upper bound for eigenvalue-less matrices -/

/-- Every matrix in `SL(3, ZMod 7)` has at most `6` zero entries (otherwise some row vanishes and
the determinant would be `0`). -/
theorem card_zero_entries_le_six (M : SL(3, ZMod 7)) :
    (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ M.1 p.1 p.2 = 0).card ≤ 6 := by
  classical
  have hrow : ∀ r : Fin 3, ∃ c : Fin 3, M.1 r c ≠ 0 := by
    intro r
    by_contra h
    push Not at h
    have hdet : M.1.det = 0 := Matrix.det_eq_zero_of_row_eq_zero r h
    have h1 : (1 : ZMod 7) = 0 := M.2.symm.trans hdet
    exact absurd h1 (by decide)
  choose σ hσ using hrow
  set Z := Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ M.1 p.1 p.2 = 0
  set NZ := Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ M.1 p.1 p.2 ≠ 0
  have hcompl : Z.card + NZ.card = 9 := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 3 × Fin 3))) (p := fun p ↦ M.1 p.1 p.2 = 0)
    simpa [Z, NZ] using hsum
  have hsub : Finset.univ.image (fun r : Fin 3 ↦ (r, σ r)) ⊆ NZ := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨r, -, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ r⟩
  have hinj : Function.Injective (fun r : Fin 3 ↦ (r, σ r)) :=
    fun r₁ r₂ h ↦ congrArg Prod.fst h
  have hle : 3 ≤ NZ.card := by
    calc
      3 = (Finset.univ : Finset (Fin 3)).card := by decide
      _ = (Finset.univ.image (fun r : Fin 3 ↦ (r, σ r))).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ NZ.card := Finset.card_le_card hsub
  omega

/-- No eigenvalue-less matrix in `SL(3, ZMod 7)` has `6` or more zero entries. -/
theorem not_hasNoEigenvalue_of_six_le_zero_entries (M : SL(3, ZMod 7))
    (h : 6 ≤ (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ M.1 p.1 p.2 = 0).card) :
    ¬ HasNoEigenvalue M := by
  classical
  have hrow : ∀ r : Fin 3, ∃ c : Fin 3, M.1 r c ≠ 0 := by
    intro r
    by_contra hr
    push Not at hr
    have h1 : (1 : ZMod 7) = 0 := M.2.symm.trans (Matrix.det_eq_zero_of_row_eq_zero r hr)
    exact absurd h1 (by decide)
  have hcol : ∀ c : Fin 3, ∃ r : Fin 3, M.1 r c ≠ 0 := by
    intro c
    by_contra hc
    push Not at hc
    have h1 : (1 : ZMod 7) = 0 := M.2.symm.trans (Matrix.det_eq_zero_of_column_eq_zero c hc)
    exact absurd h1 (by decide)
  choose σ hσ using hrow
  set Z := Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ M.1 p.1 p.2 = 0
  set NZ := Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ M.1 p.1 p.2 ≠ 0
  have hcompl : Z.card + NZ.card = 9 := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 3 × Fin 3))) (p := fun p ↦ M.1 p.1 p.2 = 0)
    simpa [Z, NZ] using hsum
  have hsub : Finset.univ.image (fun r : Fin 3 ↦ (r, σ r)) ⊆ NZ := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨r, -, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ r⟩
  have hinj_pair : Function.Injective (fun r : Fin 3 ↦ (r, σ r)) :=
    fun r₁ r₂ hp ↦ congrArg Prod.fst hp
  have himg_card : (Finset.univ.image (fun r : Fin 3 ↦ (r, σ r))).card = 3 := by
    rw [Finset.card_image_of_injective _ hinj_pair]
    decide
  have hNZ_card : NZ.card = 3 := by
    have hle := Finset.card_le_card hsub
    omega
  have hNZ_eq : Finset.univ.image (fun r : Fin 3 ↦ (r, σ r)) = NZ :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hzero : ∀ r c : Fin 3, c ≠ σ r → M.1 r c = 0 := by
    intro r c hne
    by_contra hnz
    have hmem : (r, c) ∈ NZ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
    rw [← hNZ_eq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨r', -, hr'⟩
    have hr_eq : r' = r := congrArg Prod.fst hr'
    have hc_eq : σ r' = c := congrArg Prod.snd hr'
    exact hne (by rw [← hc_eq, hr_eq])
  have hσ_surj : Function.Surjective σ := by
    intro c
    rcases hcol c with ⟨r, hrc⟩
    refine ⟨r, ?_⟩
    by_contra hne
    exact hrc (hzero r c (Ne.symm hne))
  have hσ_inj : Function.Injective σ := Finite.injective_iff_surjective.mpr hσ_surj
  by_cases hfix : ∃ r : Fin 3, σ r = r
  · rcases hfix with ⟨r, hr⟩
    rw [hasNoEigenvalue_iff_no_eigenvector]
    push Not
    refine ⟨M.1 r r, Pi.single r (1 : ZMod 7), ?_, ?_⟩
    · intro hv
      have := congrFun hv r
      simp at this
    · ext i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single r]
      · by_cases hi : i = r
        · subst hi; simp
        · have hne : r ≠ σ i := fun h ↦ hi (hσ_inj (h.symm.trans hr.symm))
          simp [hi, hzero i r hne]
      · intro j _ hj
        simp [hj]
      · intro hr'
        exact absurd (Finset.mem_univ r) hr'
  · push Not at hfix
    have hdiag : ∀ r : Fin 3, M.1 r r = 0 := fun r ↦ hzero r r (Ne.symm (hfix r))
    have hprod : ∀ i j : Fin 3, i ≠ j → M.1 i j * M.1 j i = 0 := by
      intro i j hij
      by_cases h1 : j = σ i
      · have h2 : i ≠ σ j := by
          intro hji
          have hThird : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
            fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
          rcases hThird with ⟨k, hki, hkj⟩
          have hσk1 : σ k ≠ j := fun h ↦ hki (hσ_inj (h.trans h1))
          have hσk2 : σ k ≠ i := fun h ↦ hkj (hσ_inj (h.trans hji))
          have hσk_eq : σ k = k := by
            revert hij hki hkj hσk1 hσk2
            generalize σ k = m
            fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> decide
          exact hfix k hσk_eq
        rw [hzero j i h2, mul_zero]
      · rw [hzero i j h1, zero_mul]
    have htr : Matrix.trace M.1 = 0 := by
      simp [Matrix.trace, hdiag]
    have hsec : secondCharCoeff M.1 = 0 := by
      rw [secondCharCoeff_def, hdiag 0, hdiag 1, hdiag 2,
        hprod 0 2 (by decide), hprod 0 1 (by decide), hprod 1 2 (by decide)]
      ring
    intro hno
    have hev := (hasNoEigenvalue_iff_charpoly_eval_ne_zero M).mp hno 1
    rw [charpoly_eq_charPolyPair, htr, hsec, eval_charPolyPair] at hev
    exact hev (by ring)

/-! ### Simple properties of central scaling by `2` and `4` -/

/-- Scaling any matrix in `SL(3, ZMod 7)` by `2` or `4` preserves determinant `1`. -/
theorem det_two_smul_and_four_smul (M : SL(3, ZMod 7)) :
    ((2 : ZMod 7) • M.1).det = 1 ∧ ((4 : ZMod 7) • M.1).det = 1 := by
  constructor
  · rw [Matrix.det_smul, Fintype.card_fin, M.2]
    decide
  · rw [Matrix.det_smul, Fintype.card_fin, M.2]
    decide

/-- Multiplying by `scalarTwo` in `SL(3, ZMod 7)` agrees with entrywise scaling by `2`. -/
lemma scalarTwo_mul_eq_mk_two_smul (M : SL(3, ZMod 7)) :
    scalarTwo * M = ⟨(2 : ZMod 7) • M.1, (det_two_smul_and_four_smul M).1⟩ :=
  Subtype.ext (coe_scalarTwo_mul M)

/-- Multiplying by `scalarFour` in `SL(3, ZMod 7)` agrees with entrywise scaling by `4`. -/
lemma scalarFour_mul_eq_mk_four_smul (M : SL(3, ZMod 7)) :
    scalarFour * M = ⟨(4 : ZMod 7) • M.1, (det_two_smul_and_four_smul M).2⟩ :=
  Subtype.ext (coe_scalarFour_mul M)

/-- Powers of `scalarTwo * M` distribute since `scalarTwo` is central. -/
lemma scalarTwo_mul_pow (M : SL(3, ZMod 7)) (n : ℕ) :
    (scalarTwo * M) ^ n = scalarTwo ^ n * M ^ n :=
  (commute_scalarTwo M).mul_pow n

/-- Powers of `scalarFour * M` distribute since `scalarFour` is central. -/
lemma scalarFour_mul_pow (M : SL(3, ZMod 7)) (n : ℕ) :
    (scalarFour * M) ^ n = scalarFour ^ n * M ^ n :=
  (commute_scalarFour M).mul_pow n

lemma scalarTwo_pow_nineteen : scalarTwo ^ 19 = scalarTwo := by
  calc
    scalarTwo ^ 19 = (scalarTwo ^ 3) ^ 6 * scalarTwo := by rw [← pow_mul, ← pow_succ]
    _ = scalarTwo := by rw [scalarTwo_pow_three, one_pow, one_mul]

lemma scalarFour_pow_nineteen : scalarFour ^ 19 = scalarFour := by
  calc
    scalarFour ^ 19 = (scalarFour ^ 3) ^ 6 * scalarFour := by rw [← pow_mul, ← pow_succ]
    _ = scalarFour := by rw [scalarFour_pow_three, one_pow, one_mul]

/-- If `M` has order `19`, then `(2M)^19 = 2I`. -/
lemma scalarTwo_mul_pow_19_of_orderOf_19 {M : SL(3, ZMod 7)} (hM : orderOf M = 19) :
    (scalarTwo * M) ^ 19 = scalarTwo := by
  rw [scalarTwo_mul_pow, scalarTwo_pow_nineteen, ← hM, pow_orderOf_eq_one, mul_one]

/-- If `M` has order `19`, then `(4M)^19 = 4I`. -/
lemma scalarFour_mul_pow_19_of_orderOf_19 {M : SL(3, ZMod 7)} (hM : orderOf M = 19) :
    (scalarFour * M) ^ 19 = scalarFour := by
  rw [scalarFour_mul_pow, scalarFour_pow_nineteen, ← hM, pow_orderOf_eq_one, mul_one]

private lemma divisors_57 (d : ℕ) (hd : d ∣ 57) : d = 1 ∨ d = 3 ∨ d = 19 ∨ d = 57 := by
  have hle : d ≤ 57 := Nat.le_of_dvd (by decide) hd
  have haux : ∀ k : Fin 58, (k : ℕ) ∣ 57 → (k : ℕ) = 1 ∨ (k : ℕ) = 3 ∨ (k : ℕ) = 19 ∨
      (k : ℕ) = 57 := by
    decide
  exact haux ⟨d, by omega⟩ hd

/-- If `M ∈ SL(3, ZMod 7)` has order `19`, then `2M` has order `57`. -/
theorem orderOf_scalarTwo_mul_eq_57 {M : SL(3, ZMod 7)} (hM : orderOf M = 19) :
    orderOf (scalarTwo * M) = 57 := by
  have h57 : (scalarTwo * M) ^ 57 = 1 := by
    calc
      (scalarTwo * M) ^ 57 = (scalarTwo ^ 3) ^ 19 * (M ^ 19) ^ 3 := by
        rw [scalarTwo_mul_pow, ← pow_mul, ← pow_mul]
      _ = 1 := by rw [scalarTwo_pow_three, ← hM, pow_orderOf_eq_one, one_pow, one_pow, one_mul]
  have h19 : (scalarTwo * M) ^ 19 ≠ 1 := by
    rw [scalarTwo_mul_pow_19_of_orderOf_19 hM]
    exact scalarTwo_ne_one
  have h3 : (scalarTwo * M) ^ 3 ≠ 1 := by
    rw [scalarTwo_mul_pow, scalarTwo_pow_three, one_mul]
    intro h
    have hdvd : orderOf M ∣ 3 := orderOf_dvd_of_pow_eq_one h
    rw [hM] at hdvd
    exact absurd hdvd (by decide)
  have hdvd : orderOf (scalarTwo * M) ∣ 57 := orderOf_dvd_of_pow_eq_one h57
  rcases divisors_57 _ hdvd with h1 | h3' | h19' | h57'
  · have : (scalarTwo * M) ^ 3 = 1 := by
      have hm1 : scalarTwo * M = 1 := orderOf_eq_one_iff.mp h1
      rw [hm1, one_pow]
    exact absurd this h3
  · have hp3 : (scalarTwo * M) ^ 3 = 1 :=
      (congrArg (fun n : ℕ ↦ (scalarTwo * M) ^ n) h3'.symm).trans (pow_orderOf_eq_one _)
    exact absurd hp3 h3
  · have hp19 : (scalarTwo * M) ^ 19 = 1 :=
      (congrArg (fun n : ℕ ↦ (scalarTwo * M) ^ n) h19'.symm).trans (pow_orderOf_eq_one _)
    exact absurd hp19 h19
  · exact h57'

/-- If `M ∈ SL(3, ZMod 7)` has order `19`, then `4M` has order `57`. -/
theorem orderOf_scalarFour_mul_eq_57 {M : SL(3, ZMod 7)} (hM : orderOf M = 19) :
    orderOf (scalarFour * M) = 57 := by
  have h57 : (scalarFour * M) ^ 57 = 1 := by
    calc
      (scalarFour * M) ^ 57 = (scalarFour ^ 3) ^ 19 * (M ^ 19) ^ 3 := by
        rw [scalarFour_mul_pow, ← pow_mul, ← pow_mul]
      _ = 1 := by rw [scalarFour_pow_three, ← hM, pow_orderOf_eq_one, one_pow, one_pow, one_mul]
  have h19 : (scalarFour * M) ^ 19 ≠ 1 := by
    rw [scalarFour_mul_pow_19_of_orderOf_19 hM]
    exact scalarFour_ne_one
  have h3 : (scalarFour * M) ^ 3 ≠ 1 := by
    rw [scalarFour_mul_pow, scalarFour_pow_three, one_mul]
    intro h
    have hdvd : orderOf M ∣ 3 := orderOf_dvd_of_pow_eq_one h
    rw [hM] at hdvd
    exact absurd hdvd (by decide)
  have hdvd : orderOf (scalarFour * M) ∣ 57 := orderOf_dvd_of_pow_eq_one h57
  rcases divisors_57 _ hdvd with h1 | h3' | h19' | h57'
  · have : (scalarFour * M) ^ 3 = 1 := by
      have hm1 : scalarFour * M = 1 := orderOf_eq_one_iff.mp h1
      rw [hm1, one_pow]
    exact absurd this h3
  · have hp3 : (scalarFour * M) ^ 3 = 1 :=
      (congrArg (fun n : ℕ ↦ (scalarFour * M) ^ n) h3'.symm).trans (pow_orderOf_eq_one _)
    exact absurd hp3 h3
  · have hp19 : (scalarFour * M) ^ 19 = 1 :=
      (congrArg (fun n : ℕ ↦ (scalarFour * M) ^ n) h19'.symm).trans (pow_orderOf_eq_one _)
    exact absurd hp19 h19
  · exact h57'

/-- If `M ∈ SL(3, ZMod 7)` has order `19`, then both `2M` and `4M` have order `57`. -/
theorem orderOf_scalarTwo_mul_and_scalarFour_mul_eq_57 {M : SL(3, ZMod 7)} (hM : orderOf M = 19) :
    orderOf (scalarTwo * M) = 57 ∧ orderOf (scalarFour * M) = 57 :=
  ⟨orderOf_scalarTwo_mul_eq_57 hM, orderOf_scalarFour_mul_eq_57 hM⟩

lemma matM1_eq_scalarFour_mul_matM2 : matM1 = scalarFour * matM2 := by
  rw [matM2_def, ← mul_assoc, scalarFour_mul_scalarTwo, one_mul]

lemma matM3_eq_scalarTwo_mul_matM2 : matM3 = scalarTwo * matM2 := by
  rw [matM3_def, matM2_def, ← mul_assoc, scalarTwo_mul_scalarTwo]

/-- Once `orderOf matM2 = 19` is known, `matM1` has order `57`. -/
theorem orderOf_matM1_eq_57_of_orderOf_matM2_eq_19 (h : orderOf matM2 = 19) :
    orderOf matM1 = 57 := by
  rw [matM1_eq_scalarFour_mul_matM2]
  exact orderOf_scalarFour_mul_eq_57 h

/-- Once `orderOf matM2 = 19` is known, `matM3` has order `57`. -/
theorem orderOf_matM3_eq_57_of_orderOf_matM2_eq_19 (h : orderOf matM2 = 19) :
    orderOf matM3 = 57 := by
  rw [matM3_eq_scalarTwo_mul_matM2]
  exact orderOf_scalarTwo_mul_eq_57 h

private lemma mat3_mul (a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃
    b₁₁ b₁₂ b₁₃ b₂₁ b₂₂ b₂₃ b₃₁ b₃₂ b₃₃ : ZMod 7) :
    mat3 a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ *
      mat3 b₁₁ b₁₂ b₁₃ b₂₁ b₂₂ b₂₃ b₃₁ b₃₂ b₃₃ =
    mat3
      (a₁₁ * b₁₁ + a₁₂ * b₂₁ + a₁₃ * b₃₁)
      (a₁₁ * b₁₂ + a₁₂ * b₂₂ + a₁₃ * b₃₂)
      (a₁₁ * b₁₃ + a₁₂ * b₂₃ + a₁₃ * b₃₃)
      (a₂₁ * b₁₁ + a₂₂ * b₂₁ + a₂₃ * b₃₁)
      (a₂₁ * b₁₂ + a₂₂ * b₂₂ + a₂₃ * b₃₂)
      (a₂₁ * b₁₃ + a₂₂ * b₂₃ + a₂₃ * b₃₃)
      (a₃₁ * b₁₁ + a₃₂ * b₂₁ + a₃₃ * b₃₁)
      (a₃₁ * b₁₂ + a₃₂ * b₂₂ + a₃₃ * b₃₂)
      (a₃₁ * b₁₃ + a₃₂ * b₂₃ + a₃₃ * b₃₃) := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma matM1_pow_19_aux : matM1 ^ 19 = scalarFour := by
  apply Subtype.ext
  have hcoe :
      ((matM1 ^ 19 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) = matM1.1 ^ 19 := by
    simp
  rw [hcoe, coe_matM1, coe_scalarFour]
  set A : Matrix (Fin 3) (Fin 3) (ZMod 7) := mat3 0 1 3 0 0 1 1 0 0
  have h2 : A ^ 2 = mat3 3 0 1 1 0 0 0 1 3 := by
    rw [pow_two, mat3_mul]
    congr 1
  have h4 : A ^ 4 = mat3 2 1 6 3 0 1 1 3 2 := by
    calc
      A ^ 4 = A ^ 2 * A ^ 2 := by rw [← pow_add]
      _ = mat3 2 1 6 3 0 1 1 3 2 := by rw [h2, mat3_mul]; congr 1
  have h8 : A ^ 8 = mat3 6 6 4 0 6 6 6 0 6 := by
    calc
      A ^ 8 = A ^ 4 * A ^ 4 := by rw [← pow_add]
      _ = mat3 6 6 4 0 6 6 6 0 6 := by rw [h4, mat3_mul]; congr 1
  have h16 : A ^ 16 = mat3 4 2 0 1 1 2 2 1 4 := by
    calc
      A ^ 16 = A ^ 8 * A ^ 8 := by rw [← pow_add]
      _ = mat3 4 2 0 1 1 2 2 1 4 := by rw [h8, mat3_mul]; congr 1
  have h18 : A ^ 18 = mat3 0 0 4 4 2 0 0 4 0 := by
    calc
      A ^ 18 = A ^ 16 * A ^ 2 := by rw [← pow_add]
      _ = mat3 0 0 4 4 2 0 0 4 0 := by rw [h16, h2, mat3_mul]; congr 1
  have h19 : A ^ 19 = mat3 4 0 0 0 4 0 0 0 4 := by
    calc
      A ^ 19 = A ^ 18 * A := by rw [pow_succ]
      _ = mat3 4 0 0 0 4 0 0 0 4 := by rw [h18, mat3_mul]; congr 1
  rw [h19]
  ext r c
  fin_cases r <;> fin_cases c <;> simp [Matrix.scalar_apply]

/-- The representative `matM1` has order `57` iff `matM2` has order `19`. -/
theorem orderOf_matM1_eq_57_iff_orderOf_matM2_eq_19 :
    orderOf matM1 = 57 ↔ orderOf matM2 = 19 := by
  constructor
  · intro h57
    have hpow : matM2 ^ 19 = 1 := by
      rw [matM2_def, scalarTwo_mul_pow, scalarTwo_pow_nineteen, matM1_pow_19_aux,
        scalarTwo_mul_scalarFour]
    have hne : matM2 ≠ 1 := by
      intro h1
      have hm1 : matM1 = scalarFour := by
        rw [matM1_eq_scalarFour_mul_matM2, h1, mul_one]
      rw [hm1, orderOf_scalarFour] at h57
      exact absurd h57 (by decide)
    exact orderOf_eq_prime hpow hne
  · exact orderOf_matM1_eq_57_of_orderOf_matM2_eq_19

private lemma hasEigenvalue_smul_iff (M : Matrix (Fin 3) (Fin 3) (ZMod 7)) {t : ZMod 7}
    (ht : t ≠ 0) (μ : ZMod 7) :
    Module.End.HasEigenvalue (Matrix.toLin' (t • M)) μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' M) (t⁻¹ * μ) := by
  rw [hasEigenvalue_iff_exists_mulVec, hasEigenvalue_iff_exists_mulVec]
  constructor <;> rintro ⟨v, hv0, hv⟩ <;> refine ⟨v, hv0, ?_⟩
  · rw [Matrix.smul_mulVec] at hv
    calc
      M *ᵥ v = (t⁻¹ * t) • (M *ᵥ v) := by rw [inv_mul_cancel₀ ht, one_smul]
      _ = t⁻¹ • (t • (M *ᵥ v)) := by rw [mul_smul]
      _ = t⁻¹ • (μ • v) := by rw [hv]
      _ = (t⁻¹ * μ) • v := by rw [smul_smul]
  · rw [Matrix.smul_mulVec, hv, smul_smul, mul_inv_cancel_left₀ ht]

/-- Multiplying by `scalarTwo` preserves the property of having no eigenvalues in `ZMod 7`. -/
theorem hasNoEigenvalue_scalarTwo_mul_iff (M : SL(3, ZMod 7)) :
    HasNoEigenvalue (scalarTwo * M) ↔ HasNoEigenvalue M := by
  simp only [hasNoEigenvalue_def, coe_scalarTwo_mul]
  constructor
  · intro h μ
    have hne := h (2 * μ)
    rw [hasEigenvalue_smul_iff M.1 (by decide)] at hne
    have hinv : (2 : ZMod 7)⁻¹ * (2 * μ) = μ := by
      rw [← mul_assoc, inv_mul_cancel₀ (by decide), one_mul]
    rwa [hinv] at hne
  · intro h μ
    rw [hasEigenvalue_smul_iff M.1 (by decide)]
    exact h _

/-- Multiplying by `scalarFour` preserves the property of having no eigenvalues in `ZMod 7`. -/
theorem hasNoEigenvalue_scalarFour_mul_iff (M : SL(3, ZMod 7)) :
    HasNoEigenvalue (scalarFour * M) ↔ HasNoEigenvalue M := by
  simp only [hasNoEigenvalue_def, coe_scalarFour_mul]
  constructor
  · intro h μ
    have hne := h (4 * μ)
    rw [hasEigenvalue_smul_iff M.1 (by decide)] at hne
    have hinv : (4 : ZMod 7)⁻¹ * (4 * μ) = μ := by
      rw [← mul_assoc, inv_mul_cancel₀ (by decide), one_mul]
    rwa [hinv] at hne
  · intro h μ
    rw [hasEigenvalue_smul_iff M.1 (by decide)]
    exact h _

/-- If `M ∈ SL(3, ZMod 7)` has no eigenvalues in `ZMod 7`, then neither `2M` nor `4M` does. -/
theorem hasNoEigenvalue_scalarTwo_mul_and_scalarFour_mul {M : SL(3, ZMod 7)}
    (hM : HasNoEigenvalue M) :
    HasNoEigenvalue (scalarTwo * M) ∧ HasNoEigenvalue (scalarFour * M) :=
  ⟨(hasNoEigenvalue_scalarTwo_mul_iff M).mpr hM,
   (hasNoEigenvalue_scalarFour_mul_iff M).mpr hM⟩

/-! ### Bijections on `[i, j]` and `[i, -]` via scaling and inversion -/

/-- Replacing `μ` by `2μ` relates `charPolyPair (2i) (4j)` to `charPolyPair i j`. -/
lemma eval_charPolyPair_two_mul (i j μ : ZMod 7) :
    (charPolyPair (2 * i) (4 * j)).eval (2 * μ) = (charPolyPair i j).eval μ := by
  have h7 : (7 : ZMod 7) = 0 := by decide
  simp only [eval_charPolyPair]
  linear_combination (μ ^ 3 - i * μ ^ 2 + j * μ) * h7

/-- Replacing `μ` by `4μ` relates `charPolyPair (4i) (2j)` to `charPolyPair i j`. -/
lemma eval_charPolyPair_four_mul (i j μ : ZMod 7) :
    (charPolyPair (4 * i) (2 * j)).eval (4 * μ) = (charPolyPair i j).eval μ := by
  have h7 : (7 : ZMod 7) = 0 := by decide
  simp only [eval_charPolyPair]
  linear_combination (9 * μ ^ 3 - 9 * i * μ ^ 2 + j * μ) * h7

/-- `2M ∈ [2i, 4j]` iff `M ∈ [i, j]`. -/
theorem scalarTwo_mul_mem_classSet_iff {i j : ZMod 7} {M : SL(3, ZMod 7)} :
    scalarTwo * M ∈ classSet (2 * i) (4 * j) ↔ M ∈ classSet i j := by
  rw [mem_classSet_iff_trace_secondCharCoeff, mem_classSet_iff_trace_secondCharCoeff,
    coe_scalarTwo_mul, Matrix.trace_smul, secondCharCoeff_smul, smul_eq_mul]
  have hsq : (2 : ZMod 7) ^ 2 = 4 := by decide
  rw [hsq, mul_right_inj' (by decide : (2 : ZMod 7) ≠ 0),
    mul_right_inj' (by decide : (4 : ZMod 7) ≠ 0)]

/-- `4M ∈ [4i, 2j]` iff `M ∈ [i, j]`. -/
theorem scalarFour_mul_mem_classSet_iff {i j : ZMod 7} {M : SL(3, ZMod 7)} :
    scalarFour * M ∈ classSet (4 * i) (2 * j) ↔ M ∈ classSet i j := by
  rw [mem_classSet_iff_trace_secondCharCoeff, mem_classSet_iff_trace_secondCharCoeff,
    coe_scalarFour_mul, Matrix.trace_smul, secondCharCoeff_smul, smul_eq_mul]
  have hsq : (4 : ZMod 7) ^ 2 = 2 := by decide
  rw [hsq, mul_right_inj' (by decide : (4 : ZMod 7) ≠ 0),
    mul_right_inj' (by decide : (2 : ZMod 7) ≠ 0)]

/-- Bijection `[i, j] ≃ [2i, 4j]` given by `M ↦ 2M` with inverse `M ↦ 4M`. -/
def scaleTwoEquivClassSet (i j : ZMod 7) : classSet i j ≃ classSet (2 * i) (4 * j) where
  toFun M := ⟨scalarTwo * M.1, scalarTwo_mul_mem_classSet_iff.mpr M.2⟩
  invFun M := ⟨scalarFour * M.1, by
    have h := scalarFour_mul_mem_classSet_iff.mpr M.2
    have hi : (4 : ZMod 7) * (2 * i) = i := by
      have h7 : (7 : ZMod 7) = 0 := by decide
      linear_combination i * h7
    have hj : (2 : ZMod 7) * (4 * j) = j := by
      have h7 : (7 : ZMod 7) = 0 := by decide
      linear_combination j * h7
    rwa [hi, hj] at h⟩
  left_inv M := Subtype.ext (by simp [← mul_assoc])
  right_inv M := Subtype.ext (by simp [← mul_assoc])

@[simp]
lemma scaleTwoEquivClassSet_apply (i j : ZMod 7) (M : classSet i j) :
    (scaleTwoEquivClassSet i j M : SL(3, ZMod 7)) = scalarTwo * M.1 := by rfl

@[simp]
lemma scaleTwoEquivClassSet_symm_apply (i j : ZMod 7) (M : classSet (2 * i) (4 * j)) :
    ((scaleTwoEquivClassSet i j).symm M : SL(3, ZMod 7)) = scalarFour * M.1 := by rfl

/-- Scaling by `2` preserves the cardinality of every class `[i, j]`. -/
lemma ncard_classSet_scaleTwo (i j : ZMod 7) :
    (classSet (2 * i) (4 * j)).ncard = (classSet i j).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (scaleTwoEquivClassSet i j)).symm

/-- If every matrix in `[i, j]` is eigenvalue-less, then `[2i, 4j]` has the same cardinality,
consists solely of eigenvalue-less matrices, and `M ↦ 2M` restricts to a bijection
`[i, j] → [2i, 4j]`. -/
theorem m2m_bijection {i j : ZMod 7} (hA : ∀ M ∈ classSet i j, HasNoEigenvalue M) :
    (classSet (2 * i) (4 * j)).ncard = (classSet i j).ncard ∧
    (∀ M ∈ classSet (2 * i) (4 * j), HasNoEigenvalue M) ∧
    Set.BijOn (fun M ↦ scalarTwo * M) (classSet i j) (classSet (2 * i) (4 * j)) := by
  have hbij : Set.BijOn (fun M ↦ scalarTwo * M) (classSet i j) (classSet (2 * i) (4 * j)) := by
    refine ⟨fun M hM ↦ scalarTwo_mul_mem_classSet_iff.mpr hM,
      fun M₁ _ M₂ _ h ↦ mul_left_cancel h, fun M hM ↦ ?_⟩
    refine ⟨scalarFour * M, ?_, by simp [← mul_assoc]⟩
    exact ((scaleTwoEquivClassSet i j).symm ⟨M, hM⟩).2
  refine ⟨ncard_classSet_scaleTwo i j, fun M hM ↦ ?_, hbij⟩
  have hN : scalarFour * M ∈ classSet i j := ((scaleTwoEquivClassSet i j).symm ⟨M, hM⟩).2
  have hno := (hasNoEigenvalue_scalarTwo_mul_and_scalarFour_mul (hA _ hN)).1
  simpa [← mul_assoc] using hno

/-- Bijection `[i, -] ≃ [2i, -]` given by `M ↦ 2M` with inverse `M ↦ 4M`. -/
def scaleTwoEquivTraceNoEigen (i : ZMod 7) : traceNoEigenSet i ≃ traceNoEigenSet (2 * i) where
  toFun M := ⟨scalarTwo * M.1, mem_traceNoEigenSet_iff.mpr
    ⟨by rw [coe_scalarTwo_mul, Matrix.trace_smul, smul_eq_mul,
        (mem_traceNoEigenSet_iff.mp M.2).1],
     (hasNoEigenvalue_scalarTwo_mul_iff M.1).mpr (mem_traceNoEigenSet_iff.mp M.2).2⟩⟩
  invFun M := ⟨scalarFour * M.1, mem_traceNoEigenSet_iff.mpr
    ⟨by rw [coe_scalarFour_mul, Matrix.trace_smul, smul_eq_mul,
          (mem_traceNoEigenSet_iff.mp M.2).1]
        have h7 : (7 : ZMod 7) = 0 := by decide
        linear_combination i * h7,
     (hasNoEigenvalue_scalarFour_mul_iff M.1).mpr (mem_traceNoEigenSet_iff.mp M.2).2⟩⟩
  left_inv M := Subtype.ext (by simp [← mul_assoc])
  right_inv M := Subtype.ext (by simp [← mul_assoc])

@[simp]
lemma scaleTwoEquivTraceNoEigen_apply (i : ZMod 7) (M : traceNoEigenSet i) :
    (scaleTwoEquivTraceNoEigen i M : SL(3, ZMod 7)) = scalarTwo * M.1 := by rfl

@[simp]
lemma scaleTwoEquivTraceNoEigen_symm_apply (i : ZMod 7) (M : traceNoEigenSet (2 * i)) :
    ((scaleTwoEquivTraceNoEigen i).symm M : SL(3, ZMod 7)) = scalarFour * M.1 := by rfl

/-- The trace of the inverse of a matrix `M ∈ SL(3, ZMod 7)` equals `secondCharCoeff M`. -/
lemma trace_inv_eq_secondCharCoeff (M : SL(3, ZMod 7)) :
    Matrix.trace (M⁻¹).1 = secondCharCoeff M.1 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.trace, Fin.sum_univ_three, secondCharCoeff_def]
  simp only [Matrix.diag_apply, Matrix.adjugate_apply, Matrix.det_fin_three,
    Matrix.updateRow_self, Matrix.updateRow_ne (by decide : (0 : Fin 3) ≠ 1),
    Matrix.updateRow_ne (by decide : (0 : Fin 3) ≠ 2),
    Matrix.updateRow_ne (by decide : (1 : Fin 3) ≠ 0),
    Matrix.updateRow_ne (by decide : (1 : Fin 3) ≠ 2),
    Matrix.updateRow_ne (by decide : (2 : Fin 3) ≠ 0),
    Matrix.updateRow_ne (by decide : (2 : Fin 3) ≠ 1),
    Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  ring

/-- `secondCharCoeff (M⁻¹)` equals the trace of `M` for `M ∈ SL(3, ZMod 7)`. -/
lemma secondCharCoeff_inv_eq_trace (M : SL(3, ZMod 7)) :
    secondCharCoeff (M⁻¹).1 = Matrix.trace M.1 := by
  rw [← trace_inv_eq_secondCharCoeff M⁻¹, inv_inv]

/-- Inversion maps `[i, j]` to `[j, i]`: `M⁻¹ ∈ [j, i]` iff `M ∈ [i, j]`. -/
theorem inv_mem_classSet_iff {i j : ZMod 7} {M : SL(3, ZMod 7)} :
    M⁻¹ ∈ classSet j i ↔ M ∈ classSet i j := by
  rw [mem_classSet_iff_trace_secondCharCoeff, mem_classSet_iff_trace_secondCharCoeff,
    trace_inv_eq_secondCharCoeff, secondCharCoeff_inv_eq_trace, and_comm]

/-- Inversion bijection `[i, j] ≃ [j, i]` given by `M ↦ M⁻¹`. -/
def invEquivClassSet (i j : ZMod 7) : classSet i j ≃ classSet j i where
  toFun M := ⟨M.1⁻¹, inv_mem_classSet_iff.mpr M.2⟩
  invFun M := ⟨M.1⁻¹, inv_mem_classSet_iff.mpr M.2⟩
  left_inv M := Subtype.ext (inv_inv M.1)
  right_inv M := Subtype.ext (inv_inv M.1)

@[simp]
lemma invEquivClassSet_apply (i j : ZMod 7) (M : classSet i j) :
    (invEquivClassSet i j M : SL(3, ZMod 7)) = M.1⁻¹ := by rfl

@[simp]
lemma invEquivClassSet_symm_apply (i j : ZMod 7) (M : classSet j i) :
    ((invEquivClassSet i j).symm M : SL(3, ZMod 7)) = M.1⁻¹ := by rfl

/-- Evaluating `charPolyPair j i` at `μ⁻¹` relates to `charPolyPair i j` at `μ` for `μ ≠ 0`. -/
lemma eval_charPolyPair_inv (i j : ZMod 7) {μ : ZMod 7} (hμ : μ ≠ 0) :
    (charPolyPair j i).eval μ⁻¹ = -(μ⁻¹ ^ 3) * (charPolyPair i j).eval μ := by
  simp only [eval_charPolyPair]
  field_simp [hμ]
  ring

/-- `M⁻¹` has no eigenvalues in `ZMod 7` iff `M` has no eigenvalues in `ZMod 7`. -/
theorem hasNoEigenvalue_inv_iff (M : SL(3, ZMod 7)) :
    HasNoEigenvalue M⁻¹ ↔ HasNoEigenvalue M := by
  simp only [hasNoEigenvalue_iff_charpoly_eval_ne_zero, charpoly_eq_charPolyPair,
    trace_inv_eq_secondCharCoeff, secondCharCoeff_inv_eq_trace]
  constructor
  · intro h μ
    by_cases hμ : μ = 0
    · subst hμ; simp
    · intro h0
      have hi := h μ⁻¹
      rw [eval_charPolyPair_inv _ _ hμ, h0, mul_zero] at hi
      exact hi rfl
  · intro h μ
    by_cases hμ : μ = 0
    · subst hμ; simp
    · rw [← inv_inv μ, eval_charPolyPair_inv (Matrix.trace M.1) (secondCharCoeff M.1)
        (inv_ne_zero hμ)]
      intro h0
      have hi := h μ⁻¹
      rw [mul_eq_zero] at h0
      rcases h0 with h1 | h2
      · simp [hμ] at h1
      · exact hi h2

/-! ### Remaining trace decompositions and the 18-pair exhaustion -/

private lemma traceNoEigenSet_scaleTwo_mem {i : ZMod 7} {M : SL(3, ZMod 7)} :
    M ∈ traceNoEigenSet (2 * i) ↔ scalarFour * M ∈ traceNoEigenSet i := by
  constructor
  · intro hM
    exact ((scaleTwoEquivTraceNoEigen i).symm ⟨M, hM⟩).2
  · intro hM
    have h := (scaleTwoEquivTraceNoEigen i ⟨scalarFour * M, hM⟩).2
    simpa [← mul_assoc] using h

private lemma classSet_scaleTwo_mem {i j : ZMod 7} {M : SL(3, ZMod 7)} :
    M ∈ classSet (2 * i) (4 * j) ↔ scalarFour * M ∈ classSet i j := by
  constructor
  · intro hM
    exact ((scaleTwoEquivClassSet i j).symm ⟨M, hM⟩).2
  · intro hM
    have h := (scaleTwoEquivClassSet i j ⟨scalarFour * M, hM⟩).2
    simpa [← mul_assoc] using h

private lemma mem_classSet_scaleTwo_iff_aux (a b i j : ZMod 7) (ha : a = 2 * i) (hb : b = 4 * j)
    (M : SL(3, ZMod 7)) : M ∈ classSet a b ↔ scalarFour * M ∈ classSet i j := by
  subst ha hb
  exact classSet_scaleTwo_mem

private lemma mem_traceNoEigenSet_scaleTwo_iff_aux (a i : ZMod 7) (ha : a = 2 * i)
    (M : SL(3, ZMod 7)) : M ∈ traceNoEigenSet a ↔ scalarFour * M ∈ traceNoEigenSet i := by
  subst ha
  exact traceNoEigenSet_scaleTwo_mem

/-- The trace-`2` eigenvalue-less matrices partition into `[2, 0]`, `[2, 5]`, and `[2, 6]`. -/
theorem traceNoEigenSet_two_eq :
    traceNoEigenSet 2 = classSet 2 0 ∪ classSet 2 5 ∪ classSet 2 6 := by
  ext M
  rw [mem_traceNoEigenSet_scaleTwo_iff_aux 2 1 (by decide) M, traceNoEigenSet_one_eq]
  simp only [Set.mem_union]
  rw [mem_classSet_scaleTwo_iff_aux 2 0 1 0 (by decide) (by decide) M,
    mem_classSet_scaleTwo_iff_aux 2 5 1 3 (by decide) (by decide) M,
    mem_classSet_scaleTwo_iff_aux 2 6 1 5 (by decide) (by decide) M]

/-- The trace-`4` eigenvalue-less matrices partition into `[4, 0]`, `[4, 3]`, and `[4, 6]`. -/
theorem traceNoEigenSet_four_eq :
    traceNoEigenSet 4 = classSet 4 0 ∪ classSet 4 3 ∪ classSet 4 6 := by
  ext M
  rw [mem_traceNoEigenSet_scaleTwo_iff_aux 4 2 (by decide) M, traceNoEigenSet_two_eq]
  simp only [Set.mem_union]
  rw [mem_classSet_scaleTwo_iff_aux 4 0 2 0 (by decide) (by decide) M,
    mem_classSet_scaleTwo_iff_aux 4 3 2 6 (by decide) (by decide) M,
    mem_classSet_scaleTwo_iff_aux 4 6 2 5 (by decide) (by decide) M]
  tauto

/-- The trace-`5` eigenvalue-less matrices partition into `[5, 1]` and `[5, 2]`. -/
theorem traceNoEigenSet_five_eq :
    traceNoEigenSet 5 = classSet 5 1 ∪ classSet 5 2 := by
  ext M
  rw [mem_traceNoEigenSet_scaleTwo_iff_aux 5 (-1) (by decide) M, traceNoEigenSet_neg_one_eq]
  simp only [Set.mem_union]
  rw [mem_classSet_scaleTwo_iff_aux 5 1 (-1) 2 (by decide) (by decide) M,
    mem_classSet_scaleTwo_iff_aux 5 2 (-1) 4 (by decide) (by decide) M]
  tauto

/-- The trace-`3` eigenvalue-less matrices partition into `[3, 1]` and `[3, 4]`. -/
theorem traceNoEigenSet_three_eq :
    traceNoEigenSet 3 = classSet 3 1 ∪ classSet 3 4 := by
  ext M
  rw [mem_traceNoEigenSet_scaleTwo_iff_aux 3 5 (by decide) M, traceNoEigenSet_five_eq]
  simp only [Set.mem_union]
  rw [mem_classSet_scaleTwo_iff_aux 3 1 5 2 (by decide) (by decide) M,
    mem_classSet_scaleTwo_iff_aux 3 4 5 1 (by decide) (by decide) M]
  tauto

/-- The trace-`6` eigenvalue-less matrices partition into `[6, 2]` and `[6, 4]`. -/
theorem traceNoEigenSet_six_eq :
    traceNoEigenSet 6 = classSet 6 2 ∪ classSet 6 4 := by
  have h6 : (6 : ZMod 7) = -1 := by decide
  rw [h6, traceNoEigenSet_neg_one_eq, Set.union_comm]

/-- A matrix `M ∈ SL(3, ZMod 7)` has no eigenvalues in `ZMod 7` iff it belongs to `classSet p.1 p.2`
for one of the `18` pairs `p ∈ validPairs`. -/
theorem hasNoEigenvalue_iff_exists_mem_validPairs (M : SL(3, ZMod 7)) :
    HasNoEigenvalue M ↔ ∃ p ∈ validPairs, M ∈ classSet p.1 p.2 := by
  constructor
  · intro hM
    have htr : M ∈ traceNoEigenSet (Matrix.trace M.1) :=
      mem_traceNoEigenSet_iff.mpr ⟨rfl, hM⟩
    have ht : Matrix.trace M.1 = 0 ∨ Matrix.trace M.1 = 1 ∨ Matrix.trace M.1 = 2 ∨
        Matrix.trace M.1 = 3 ∨ Matrix.trace M.1 = 4 ∨ Matrix.trace M.1 = 5 ∨
        Matrix.trace M.1 = 6 := by
      generalize Matrix.trace M.1 = t
      revert t
      decide
    rcases ht with ht | ht | ht | ht | ht | ht | ht <;> rw [ht] at htr
    · rw [traceNoEigenSet_zero_eq] at htr
      rcases htr with (h | h) | h
      · exact ⟨(0, 1), by rw [validPairs_def]; decide, h⟩
      · exact ⟨(0, 2), by rw [validPairs_def]; decide, h⟩
      · exact ⟨(0, 4), by rw [validPairs_def]; decide, h⟩
    · rw [traceNoEigenSet_one_eq] at htr
      rcases htr with (h | h) | h
      · exact ⟨(1, 0), by rw [validPairs_def]; decide, h⟩
      · exact ⟨(1, 3), by rw [validPairs_def]; decide, h⟩
      · exact ⟨(1, 5), by rw [validPairs_def]; decide, h⟩
    · rw [traceNoEigenSet_two_eq] at htr
      rcases htr with (h | h) | h
      · exact ⟨(2, 0), by rw [validPairs_def]; decide, h⟩
      · exact ⟨(2, 5), by rw [validPairs_def]; decide, h⟩
      · exact ⟨(2, 6), by rw [validPairs_def]; decide, h⟩
    · rw [traceNoEigenSet_three_eq] at htr
      rcases htr with h | h
      · exact ⟨(3, 1), by rw [validPairs_def]; decide, h⟩
      · exact ⟨(3, 4), by rw [validPairs_def]; decide, h⟩
    · rw [traceNoEigenSet_four_eq] at htr
      rcases htr with (h | h) | h
      · exact ⟨(4, 0), by rw [validPairs_def]; decide, h⟩
      · exact ⟨(4, 3), by rw [validPairs_def]; decide, h⟩
      · exact ⟨(4, 6), by rw [validPairs_def]; decide, h⟩
    · rw [traceNoEigenSet_five_eq] at htr
      rcases htr with h | h
      · exact ⟨(5, 1), by rw [validPairs_def]; decide, h⟩
      · exact ⟨(5, 2), by rw [validPairs_def]; decide, h⟩
    · rw [traceNoEigenSet_six_eq] at htr
      rcases htr with h | h
      · exact ⟨(6, 2), by rw [validPairs_def]; decide, h⟩
      · exact ⟨(6, 4), by rw [validPairs_def]; decide, h⟩
  · rintro ⟨p, hp, hM⟩
    exact hasNoEigenvalue_of_mem_classSet hp hM

/-- The `18` sets `[i, j]` for `(i, j) ∈ validPairs` represent all eigenvalue-less matrices in
`SL(3, ZMod 7)`. -/
theorem noEigenSet_eq_biUnion_validPairs :
    noEigenSet = ⋃ p ∈ validPairs, classSet p.1 p.2 := by
  ext M
  simp only [mem_noEigenSet_iff, Set.mem_iUnion, exists_prop]
  exact hasNoEigenvalue_iff_exists_mem_validPairs M

end Papers.arxiv_2303_14393
