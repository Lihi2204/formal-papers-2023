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

public import Papers.arxiv_2302_02037.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Elementary Bounds on Binary One-Row NRT-LCD Codes

This module formalizes Section 3 of Welington Santos,
*Bounds on Binary Niederreiter-Rosenbloom-Tsfasman LCD codes* (`arXiv:2302.02037v1`), establishing
standard-form generator matrices for one-row NRT codes (`IsStandardFormGen`,
`exists_standardFormGen`), the length-extension bound `LCD[1 × (s + 2), k] ≥ LCD[1 × s, k] + 1`,
exact values and non-existence theorems for `LCD[1 × s, k]` at `k ∈ {1, 2, 3, s - 3, s - 2, s - 1}`,
and full NRT-MDS NRT-LCD existence theorems when `k` is even or when both `s` and `k` are odd.

## Main declarations

* `IsStandardFormGen`, `exists_standardFormGen`: Ozen–Siap standard form for generator matrices of
  `[1 × s, k]` NRT codes, together with row-weight, dimension, and minimum NRT distance formulas.
* `le_maxNRTLCDDist_add_two`: Lemma 2 (`LCD[1 × (s + 2), k] ≥ LCD[1 × s, k] + 1`).
* `maxNRTLCDDist_one_odd_one`, `maxNRTLCDDist_one_odd_sub_one`, `erratum1_counterexample_s3`:
  Proposition 1 for odd `s` (`LCD[1 × s, 1] = s` and `LCD[1 × s, s - 1] = 2`), including the
  `s = 3` counterexample to the printed value `1` in Proposition 1(ii).
* `not_exists_nrtLCD_one_even_one`, `maxNRTLCDDist_one_even_one`,
  `not_exists_nrtLCD_one_even_sub_one`, `maxNRTLCDDist_one_even_sub_one`: Theorem 2 and Corollary 1
  (no binary `[1 × s, 1]` or `[1 × s, s - 1]` NRT-LCD codes exist when `s` is even).
* `exists_nrtMDS_nrtLCD_one_two`, `maxNRTLCDDist_one_two`, `maxNRTLCDDist_one_sub_two`: Theorem 3
  and Corollary 2 (`LCD[1 × s, 2] = s - 1` and `LCD[1 × s, s - 2] = 3`).
* `not_exists_nrtMDS_nrtLCD_one_even_three`: Theorem 4 (no binary `[1 × s, 3]` NRT-MDS NRT-LCD
  code exists when `s` is even).
* `exists_nrtMDS_nrtLCD_one_odd_three`, `maxNRTLCDDist_one_odd_three`,
  `maxNRTLCDDist_one_odd_sub_three`: Theorem 5 and Corollary 3 (`LCD[1 × s, 3] = s - 2` and
  `LCD[1 × s, s - 3] = 4` for odd `s`).
* `exists_nrtMDS_nrtLCD_one_even_k`, `maxNRTLCDDist_one_even_k`: Theorem 6 (`LCD[1 × s, k] =
  s - k + 1` for even `k`).
* `exists_nrtMDS_nrtLCD_one_odd_s_odd_k`, `maxNRTLCDDist_one_odd_s_odd_k`: Theorem 7
  (`LCD[1 × s, k] = s - k + 1` for odd `s` and odd `k`).

## Source correspondence

* `main.tex`:
  * Definition 7: `IsStandardFormGen`, `exists_standardFormGen`.
  * Lemma 2: `le_maxNRTLCDDist_add_two`.
  * Proposition 1: `maxNRTLCDDist_one_odd_one`, `maxNRTLCDDist_one_odd_sub_one`,
    `erratum1_counterexample_s3`.
  * Theorem 2 & Corollary 1: `not_exists_nrtLCD_one_even_one`, `maxNRTLCDDist_one_even_one`,
    `not_exists_nrtLCD_one_even_sub_one`, `maxNRTLCDDist_one_even_sub_one`.
  * Theorem 3 & Corollary 2: `exists_nrtMDS_nrtLCD_one_two`, `maxNRTLCDDist_one_two`,
    `maxNRTLCDDist_one_sub_two`.
  * Theorem 4: `not_exists_nrtMDS_nrtLCD_one_even_three`.
  * Theorem 5 & Corollary 3: `exists_nrtMDS_nrtLCD_one_odd_three`, `maxNRTLCDDist_one_odd_three`,
    `maxNRTLCDDist_one_odd_sub_three`.
  * Theorem 6: `exists_nrtMDS_nrtLCD_one_even_k`,
    `maxNRTLCDDist_one_even_k`.
  * Theorem 7: `exists_nrtMDS_nrtLCD_one_odd_s_odd_k`,
    `maxNRTLCDDist_one_odd_s_odd_k`.

## Formalization Notes

* Erratum 1: Proposition 1(ii) in `arXiv:2302.02037v1` prints `LCD[1 × s, s - 1] = 1` whereas the
  proof immediately constructs an `[1 × s, s - 1, 2]` NRT-LCD code; `erratum1_counterexample_s3`
  certifies `maxNRTLCDDist 1 3 2 = 2 ≠ 1`.
-/

@[expose] public section

open scoped Matrix
open TauCeti

namespace Papers.arxiv_2302_02037

section Helpers

private theorem sum_fin_eq_of_unique {α : Type*} [AddCommMonoid α] {n : ℕ}
    (f : Fin n → α) (c₀ : Fin n) (h : ∀ c : Fin n, c ≠ c₀ → f c = 0) :
    ∑ c : Fin n, f c = f c₀ :=
  Finset.sum_eq_single c₀ (fun c _ hc ↦ h c hc) (fun hm ↦ absurd (Finset.mem_univ c₀) hm)

private theorem sum_fin_eq_of_pair {α : Type*} [AddCommMonoid α] {n : ℕ}
    (f : Fin n → α) (c₁ c₂ : Fin n) (hne : c₁ ≠ c₂)
    (h : ∀ c : Fin n, c ≠ c₁ → c ≠ c₂ → f c = 0) :
    ∑ c : Fin n, f c = f c₁ + f c₂ := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin n ↦ c = c₁ ∨ c = c₂)]
  have hpair : Finset.univ.filter (fun c : Fin n ↦ c = c₁ ∨ c = c₂) = {c₁, c₂} := by
    ext c; simp
  have hrest : ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ ¬(c = c₁ ∨ c = c₂)), f c = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hc
    exact h c hc.1 hc.2
  rw [hpair, Finset.sum_pair hne, hrest, add_zero]

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [← two_mul, h2, zero_mul]

private theorem zmod2_odd_natCast (k : ℕ) : ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  simp [h2]

private theorem isUnit_of_mulVec_eq_zero {R : Type*} [Field R] {n : ℕ} [DecidableEq (Fin n)]
    (M : Matrix (Fin n) (Fin n) R) (h : ∀ x : Fin n → R, M *ᵥ x = 0 → x = 0) : IsUnit M :=
  Matrix.mulVec_injective_iff_isUnit.mp ((injective_iff_map_eq_zero M.mulVecLin).mpr h)

private theorem isUnit_of_sq_eq_one {R : Type*} [Ring R] (M : R) (h : M * M = 1) : IsUnit M :=
  ⟨⟨M, M, h, h⟩, rfl⟩

end Helpers

/-! ### 1. Standard form generator matrices (Definition 7) -/

section StandardForm

/-- Ozen–Siap standard form (Definition 7) for a `k × s` generator matrix `G` with pivot columns
`d : Fin k → Fin s`: `d` is strictly increasing, `G i (d i) = 1`, `G j (d i) = 0` for `i ≠ j`, and
`G i c = 0` for all `c > d i`. -/
def IsStandardFormGen {F : Type*} [Zero F] [One F] {k s : ℕ}
    (G : Matrix (Fin k) (Fin s) F) (d : Fin k → Fin s) : Prop :=
  StrictMono d ∧
    (∀ i, G i (d i) = 1) ∧
    (∀ i j, i ≠ j → G j (d i) = 0) ∧
    (∀ i (c : Fin s), (d i).val < c.val → G i c = 0)

/-- Each row `G i` of a standard-form generator matrix over a field has NRT weight `(d i).val + 1`.
-/
theorem IsStandardFormGen.rowNrtWeight_row {F : Type*} [Field F] {k s : ℕ}
    {G : Matrix (Fin k) (Fin s) F} {d : Fin k → Fin s} (hG : IsStandardFormGen G d) (i : Fin k) :
    rowNrtWeight (G i) = (d i).val + 1 := by
  rw [rowNrtWeight_eq_iff (G i) (by omega) (d i).isLt]
  refine ⟨?_, fun j hj ↦ hG.2.2.2 i j (by omega)⟩
  have hidx : (⟨(d i).val + 1 - 1, by omega⟩ : Fin s) = d i := Fin.ext (by simp)
  rw [hidx, hG.2.1 i]
  exact one_ne_zero

/-- The rows of a standard-form generator matrix over a field are linearly independent. -/
theorem IsStandardFormGen.linearIndependent_row {F : Type*} [Field F] {k s : ℕ}
    {G : Matrix (Fin k) (Fin s) F} {d : Fin k → Fin s} (hG : IsStandardFormGen G d) :
    LinearIndependent F G.row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have hj := congrFun ha (d j)
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Pi.zero_apply] at hj
  rw [sum_fin_eq_of_unique _ j (fun i hij ↦ by rw [hG.2.2.1 j i hij.symm, mul_zero])] at hj
  simpa [hG.2.1 j] using hj

/-- The rows of `oneRowBlockMatrix G` are linearly independent when `G` is in standard form. -/
theorem IsStandardFormGen.linearIndependent_oneRow {F : Type*} [Field F] {k s : ℕ}
    {G : Matrix (Fin k) (Fin s) F} {d : Fin k → Fin s} (hG : IsStandardFormGen G d) :
    LinearIndependent F (oneRowBlockMatrix G).row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  refine Fintype.linearIndependent_iff.mp hG.linearIndependent_row a ?_ j
  ext c
  simpa [oneRowBlockMatrix_apply] using congrFun ha (0, c)

/-- A standard-form `k × s` generator matrix generates a one-row code of dimension `k`. -/
theorem IsStandardFormGen.finrank_blockCode {F : Type*} [Field F] {k s : ℕ}
    {G : Matrix (Fin k) (Fin s) F} {d : Fin k → Fin s} (hG : IsStandardFormGen G d) :
    Module.finrank F (blockCode (oneRowBlockMatrix G)) = k := by
  simpa using Papers.arxiv_2302_02037.finrank_blockCode hG.linearIndependent_oneRow

/-- Membership in `blockCode (oneRowBlockMatrix G)` yields a row combination `a ᵥ* G`. -/
theorem mem_blockCode_oneRow_iff {F : Type*} [Field F] {k s : ℕ}
    (G : Matrix (Fin k) (Fin s) F) (v : Matrix (Fin 1) (Fin s) F) :
    v ∈ blockCode (oneRowBlockMatrix G) ↔ ∃ a : Fin k → F, ∀ c : Fin s, (a ᵥ* G) c = v 0 c := by
  change (matrixFlattenEquiv F 1 s) v ∈ (oneRowBlockMatrix G).generatedBy ↔ _
  rw [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun c ↦ ?_⟩
    simpa [oneRowBlockMatrix_apply, Matrix.vecMul, dotProduct] using congrFun ha (0, c)
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    ext ⟨i, c⟩
    fin_cases i
    simpa [oneRowBlockMatrix_apply, Matrix.vecMul, dotProduct] using ha c

/-- Any nonzero linear combination of standard-form rows has NRT weight determined by its last
nonzero coefficient. -/
theorem IsStandardFormGen.rowNrtWeight_vecMul {F : Type*} [Field F] {k s : ℕ}
    {G : Matrix (Fin k) (Fin s) F} {d : Fin k → Fin s} (hG : IsStandardFormGen G d)
    {a : Fin k → F} (ha : a ≠ 0) :
    ∃ i₀ : Fin k, a i₀ ≠ 0 ∧ rowNrtWeight (a ᵥ* G) = (d i₀).val + 1 := by
  classical
  have hex : ∃ i : Fin k, a i ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  set S := Finset.univ.filter fun i : Fin k ↦ a i ≠ 0
  have hne : S.Nonempty := ⟨hex.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec⟩⟩
  set i₀ := S.max' hne
  have hai₀ : a i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  refine ⟨i₀, hai₀, ?_⟩
  rw [rowNrtWeight_eq_iff (a ᵥ* G) (by omega) (d i₀).isLt]
  refine ⟨?_, ?_⟩
  · have hidx : (⟨(d i₀).val + 1 - 1, by omega⟩ : Fin s) = d i₀ := Fin.ext (by simp)
    rw [hidx]
    simp only [Matrix.vecMul, dotProduct]
    rw [sum_fin_eq_of_unique _ i₀ (fun i hne_i ↦ by rw [hG.2.2.1 i₀ i hne_i.symm, mul_zero]),
      hG.2.1 i₀, mul_one]
    exact hai₀
  · intro c hc
    simp only [Matrix.vecMul, dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hai : a i = 0
    · simp [hai]
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩
      have hdle : (d i).val ≤ (d i₀).val := hG.1.monotone (Finset.le_max' S i hiS)
      rw [hG.2.2.2 i c (by omega), mul_zero]

/-- Minimum NRT distance of the one-row code generated by a nonempty standard-form matrix `G`. -/
theorem IsStandardFormGen.nrtMinDist_blockCode {F : Type*} [Field F] {k s : ℕ} (hk : 0 < k)
    {G : Matrix (Fin k) (Fin s) F} {d : Fin k → Fin s} (hG : IsStandardFormGen G d) :
    nrtMinDist (blockCode (oneRowBlockMatrix G)) = (d ⟨0, hk⟩).val + 1 := by
  set C := blockCode (oneRowBlockMatrix G)
  have hdim := hG.finrank_blockCode
  change Module.finrank F C = k at hdim
  have hC : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  apply le_antisymm
  · set v₀ : Matrix (Fin 1) (Fin s) F := Matrix.of fun _ c ↦ G ⟨0, hk⟩ c
    have hv₀C : v₀ ∈ C := by
      rw [mem_blockCode_oneRow_iff]
      refine ⟨Pi.single ⟨0, hk⟩ 1, fun c ↦ ?_⟩
      simp only [v₀, Matrix.vecMul, dotProduct, Matrix.of_apply]
      rw [sum_fin_eq_of_unique _ ⟨0, hk⟩ (fun i hi ↦ by simp [Pi.single_eq_of_ne hi])]
      simp
    have hv₀ne : v₀ ≠ 0 := by
      intro hzero
      have := congrFun (congrFun hzero 0) (d ⟨0, hk⟩)
      simp [v₀, hG.2.1 ⟨0, hk⟩] at this
    calc nrtMinDist C ≤ nrtWeight v₀ := nrtMinDist_le_of_mem_ne_zero hv₀C hv₀ne
      _ = rowNrtWeight (G ⟨0, hk⟩) := by simp [nrtWeight_def]; rfl
      _ = (d ⟨0, hk⟩).val + 1 := hG.rowNrtWeight_row ⟨0, hk⟩
  · rw [le_nrtMinDist_iff hC]
    intro v hv hv0
    obtain ⟨a, ha⟩ := (mem_blockCode_oneRow_iff G v).mp hv
    have ha0 : a ≠ 0 := by
      intro hzero
      apply hv0
      ext i c
      fin_cases i
      simpa [hzero] using (ha c).symm
    obtain ⟨i₀, _, hw⟩ := hG.rowNrtWeight_vecMul ha0
    have hrow : v 0 = a ᵥ* G := funext fun c ↦ (ha c).symm
    have hvw : nrtWeight v = rowNrtWeight (a ᵥ* G) := by simp [nrtWeight_def, hrow]
    have h0le : (⟨0, hk⟩ : Fin k) ≤ i₀ := Nat.zero_le i₀.val
    have hdle : (d ⟨0, hk⟩).val ≤ (d i₀).val := hG.1.monotone h0le
    omega

/-- A standard-form `k × s` generator matrix with trailing pivots `d i = s - k + i` generates an
NRT-MDS one-row code. -/
theorem IsStandardFormGen.isNRTMDS_blockCode {F : Type*} [Field F] {k s : ℕ} (hk : 0 < k)
    (hks : k ≤ s) {G : Matrix (Fin k) (Fin s) F} {d : Fin k → Fin s}
    (hG : IsStandardFormGen G d) (hd : ∀ i : Fin k, (d i).val = s - k + i.val) :
    IsNRTMDS (blockCode (oneRowBlockMatrix G)) := by
  have hdim := hG.finrank_blockCode
  have hC : blockCode (oneRowBlockMatrix G) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  refine ⟨hC, ?_⟩
  rw [hdim, hG.nrtMinDist_blockCode hk, hd ⟨0, hk⟩]
  simp only [add_zero]
  omega

/-- Every `k`-dimensional linear code `C ≤ Matrix (Fin 1) (Fin s) F` admits a generator matrix in
standard form (Definition 7). -/
theorem exists_standardFormGen {F : Type*} [Field F] {s k : ℕ}
    (C : Submodule F (Matrix (Fin 1) (Fin s) F)) (hdim : Module.finrank F C = k) :
    ∃ (G : Matrix (Fin k) (Fin s) F) (d : Fin k → Fin s),
      IsStandardFormGen G d ∧ blockCode (oneRowBlockMatrix G) = C := by
  induction k generalizing C with
  | zero =>
    refine ⟨Matrix.of fun i ↦ Fin.elim0 i, Fin.elim0, ?_, ?_⟩
    · exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · have hbot : C = ⊥ := Submodule.finrank_eq_zero.mp hdim
      subst hbot
      ext v
      simp only [mem_blockCode_oneRow_iff, Submodule.mem_bot]
      constructor
      · rintro ⟨a, ha⟩
        ext i c
        fin_cases i
        simpa using (ha c).symm
      · rintro rfl
        exact ⟨Fin.elim0, fun c ↦ by simp [Matrix.vecMul, dotProduct]⟩
  | succ k ih =>
    classical
    have hCne : C ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim
      omega
    obtain ⟨v₀, hv₀C, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hCne
    let W : Set ℕ := { m : ℕ | ∃ v ∈ C, rowNrtWeight (v 0) = m }
    have hWne : W.Nonempty := ⟨rowNrtWeight (v₀ 0), v₀, hv₀C, rfl⟩
    have hWbdd : BddAbove W := ⟨s, by rintro m ⟨v, _, rfl⟩; exact rowNrtWeight_le (v 0)⟩
    set m := sSup W
    obtain ⟨w, hwC, hwm⟩ := Nat.sSup_mem hWne hWbdd
    have hm1 : 1 ≤ m := by
      have hv₀0 : v₀ 0 ≠ 0 := by
        intro hzero
        apply hv₀ne
        ext i c
        fin_cases i
        exact congrFun hzero c
      have hw0 : 1 ≤ rowNrtWeight (v₀ 0) := by
        by_contra hlt
        have : rowNrtWeight (v₀ 0) = 0 := by omega
        exact hv₀0 ((rowNrtWeight_eq_zero_iff (v₀ 0)).mp this)
      exact le_trans hw0 (le_csSup hWbdd ⟨v₀, hv₀C, rfl⟩)
    have hms : m ≤ s := by
      have hle := rowNrtWeight_le (w 0)
      dsimp only [m]
      omega
    set clast : Fin s := ⟨m - 1, by omega⟩
    have hwc_ne : w 0 clast ≠ 0 := ((rowNrtWeight_eq_iff (w 0) hm1 hms).mp hwm).1
    have hall_le : ∀ v ∈ C, ∀ c : Fin s, clast.val < c.val → v 0 c = 0 := by
      intro v hv c hc
      have hvw : rowNrtWeight (v 0) ≤ m := le_csSup hWbdd ⟨v, hv, rfl⟩
      dsimp only [clast] at hc
      exact (rowNrtWeight_le_iff (v 0) m).mp hvw c (by omega)
    set w' : Matrix (Fin 1) (Fin s) F := (w 0 clast)⁻¹ • w
    have hw'C : w' ∈ C := C.smul_mem _ hwC
    have hw'last : w' 0 clast = 1 := by simp [w', inv_mul_cancel₀ hwc_ne]
    let φ : Matrix (Fin 1) (Fin s) F →ₗ[F] F :=
      { toFun := fun v ↦ v 0 clast
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    set C' : Submodule F (Matrix (Fin 1) (Fin s) F) := C ⊓ LinearMap.ker φ
    have hC'dim : Module.finrank F C' = k := by
      have hsurj : LinearMap.range (φ.domRestrict C) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        refine ⟨⟨x • w', C.smul_mem x hw'C⟩, ?_⟩
        change x * w' 0 clast = x
        rw [hw'last, mul_one]
      have hker : LinearMap.ker (φ.domRestrict C) = C'.comap C.subtype := by
        ext ⟨v, hv⟩
        simp [C']
      have hrk := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict C)
      rw [hsurj, finrank_top, Module.finrank_self, hker] at hrk
      have hcomap : Module.finrank F ↥(C'.comap C.subtype) = Module.finrank F ↥C' := by
        have hmap : (C'.comap C.subtype).map C.subtype = C' :=
          Submodule.map_comap_eq_of_le (by simp [C'])
        calc Module.finrank F ↥(C'.comap C.subtype)
            = Module.finrank F ↥((C'.comap C.subtype).map C.subtype) :=
              LinearEquiv.finrank_eq (Submodule.equivMapOfInjective C.subtype
                (Submodule.injective_subtype C) (C'.comap C.subtype))
          _ = Module.finrank F ↥C' := by rw [hmap]
      rw [hcomap, hdim] at hrk
      omega
    obtain ⟨G', d', hG', hG'C⟩ := ih C' hC'dim
    have hG'mem : ∀ i : Fin k, (Matrix.of fun _ c ↦ G' i c) ∈ C' := by
      intro i
      rw [← hG'C, mem_blockCode_oneRow_iff]
      refine ⟨Pi.single i 1, fun c ↦ ?_⟩
      simp only [Matrix.vecMul, dotProduct]
      rw [sum_fin_eq_of_unique _ i (fun l hl ↦ by simp [Pi.single_eq_of_ne hl])]
      simp
    have hG'last : ∀ i : Fin k, G' i clast = 0 := fun i ↦ (hG'mem i).2
    have hd'lt : ∀ i : Fin k, (d' i).val < clast.val := by
      intro i
      have hiC : (Matrix.of fun _ c ↦ G' i c) ∈ C := (hG'mem i).1
      have hle : rowNrtWeight (G' i) ≤ m := le_csSup hWbdd ⟨_, hiC, rfl⟩
      rw [hG'.rowNrtWeight_row i] at hle
      have hne : d' i ≠ clast := by
        intro heq
        have h1 := hG'.2.1 i
        rw [heq, hG'last i] at h1
        exact zero_ne_one h1
      have hval_ne : (d' i).val ≠ clast.val := fun h ↦ hne (Fin.ext h)
      simp only [clast] at hval_ne ⊢
      omega
    let glast : Fin s → F := w' 0 - ∑ i : Fin k, w' 0 (d' i) • G' i
    have hglast_mem : (Matrix.of fun _ ↦ glast) ∈ C := by
      have heq : (Matrix.of fun _ : Fin 1 ↦ glast) =
          w' - ∑ i : Fin k, w' 0 (d' i) • (Matrix.of fun _ : Fin 1 ↦ G' i) := by
        ext r c
        fin_cases r
        simp [glast, Matrix.sum_apply]
      rw [heq]
      exact C.sub_mem hw'C (Submodule.sum_mem C fun i _ ↦ C.smul_mem _ (hG'mem i).1)
    let G : Matrix (Fin (k + 1)) (Fin s) F := Matrix.of (Fin.snoc (fun i ↦ G' i) glast)
    let d : Fin (k + 1) → Fin s := Fin.snoc d' clast
    have hG : IsStandardFormGen G d := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · intro hij
          exact absurd hij (not_lt_of_ge (Fin.le_last j))
        · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · intro _
            simp [d, Fin.lt_def, hd'lt i']
          · intro hij
            simp only [d, Fin.snoc_castSucc]
            exact hG'.1 (Fin.castSucc_lt_castSucc_iff.mp hij)
      · intro i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simp only [G, d, Matrix.of_apply, Fin.snoc_last, glast, Pi.sub_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hG'last, mul_zero,
            Finset.sum_const_zero, sub_zero]
          exact hw'last
        · simp [G, d, hG'.2.1 i']
      · intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · intro hij
            exact absurd rfl hij
          · intro _
            simp [G, d, hG'last j']
        · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · intro _
            simp only [G, d, Matrix.of_apply, Fin.snoc_last, Fin.snoc_castSucc, glast,
              Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [sum_fin_eq_of_unique _ i' (fun l hli ↦ by rw [hG'.2.2.1 i' l hli.symm, mul_zero])]
            simp [hG'.2.1 i']
          · intro hij
            have hne : i' ≠ j' := fun h ↦ hij (congrArg Fin.castSucc h)
            simp [G, d, hG'.2.2.1 i' j' hne]
      · intro i c
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · intro hc
          simp only [G, d, Matrix.of_apply, Fin.snoc_last, glast, Pi.sub_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hc ⊢
          rw [hall_le w' hw'C c hc, zero_sub, neg_eq_zero]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          rw [hG'.2.2.2 l c (lt_trans (hd'lt l) hc), mul_zero]
        · intro hc
          simp only [G, d, Matrix.of_apply, Fin.snoc_castSucc] at hc ⊢
          exact hG'.2.2.2 i' c hc
    refine ⟨G, d, hG, ?_⟩
    refine Submodule.eq_of_le_of_finrank_eq ?_ (hG.finrank_blockCode.trans hdim.symm)
    intro v hv
    obtain ⟨a, ha⟩ := (mem_blockCode_oneRow_iff G v).mp hv
    have hv_eq : v = ∑ i : Fin (k + 1), a i • (Matrix.of fun _ : Fin 1 ↦ G i) := by
      ext r c
      fin_cases r
      simpa [Matrix.vecMul, dotProduct, Matrix.sum_apply] using (ha c).symm
    rw [hv_eq]
    refine Submodule.sum_mem C fun i _ ↦ C.smul_mem (a i) ?_
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · have hrow_last : (Matrix.of fun _ : Fin 1 ↦ G (Fin.last k)) =
          Matrix.of fun _ : Fin 1 ↦ glast := by
        ext _ c; simp [G]
      rw [hrow_last]
      exact hglast_mem
    · have hrow_cast : (Matrix.of fun _ : Fin 1 ↦ G i'.castSucc) =
          Matrix.of fun _ : Fin 1 ↦ G' i' := by
        ext _ c; simp [G]
      rw [hrow_cast]
      exact (hG'mem i').1

/-- Dimension of the full space `⊤ : Submodule F (Matrix (Fin 1) (Fin s) F)`. -/
private theorem finrank_top_oneRow {F : Type*} [Field F] (s : ℕ) :
    Module.finrank F (⊤ : Submodule F (Matrix (Fin 1) (Fin s) F)) = s := by
  rw [finrank_top, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, one_mul,
    Module.finrank_self, mul_one]

/-- The full code `⊤` is always NRT-LCD. -/
theorem isNRTLCD_top {F : Type*} [Field F] (n s : ℕ) :
    IsNRTLCD (⊤ : Submodule F (Matrix (Fin n) (Fin s) F)) := by
  rw [isNRTLCD_iff_inf_eq_bot, top_inf_eq, eq_bot_iff]
  intro u hu
  rw [Submodule.mem_bot]
  ext i j
  have h1 := mem_nrtDual.mp hu (Matrix.of fun r c ↦ if r = i ∧ c = Fin.rev j then 1 else 0)
    Submodule.mem_top
  simp only [nrtInner_def, Matrix.of_apply, mul_ite, mul_one, mul_zero] at h1
  rw [sum_fin_eq_of_unique _ i (fun r hr ↦ Finset.sum_eq_zero fun c _ ↦ by simp [hr]),
    sum_fin_eq_of_unique _ j (fun c hc ↦ by simp [Fin.rev_inj, hc])] at h1
  simpa using h1

/-- For `1 ≤ s`, the full one-row code `⊤ ≤ Matrix (Fin 1) (Fin s) F` is NRT-MDS with minimum
NRT distance `1`. -/
theorem isNRTMDS_top_oneRow {F : Type*} [Field F] {s : ℕ} (hs : 1 ≤ s) :
    IsNRTMDS (⊤ : Submodule F (Matrix (Fin 1) (Fin s) F)) := by
  have hne : (⊤ : Submodule F (Matrix (Fin 1) (Fin s) F)) ≠ ⊥ := by
    intro hbot
    have hdim := finrank_top_oneRow (F := F) s
    rw [hbot, finrank_bot] at hdim
    omega
  refine ⟨hne, ?_⟩
  have hmin : nrtMinDist (⊤ : Submodule F (Matrix (Fin 1) (Fin s) F)) = 1 := by
    apply le_antisymm
    · set e₀ : Matrix (Fin 1) (Fin s) F := Matrix.of fun _ c ↦ if c.val = 0 then 1 else 0
      have he₀ne : e₀ ≠ 0 := by
        intro hzero
        have := congrFun (congrFun hzero 0) ⟨0, hs⟩
        simp [e₀] at this
      have he₀w : nrtWeight e₀ = 1 := by
        have hrow : rowNrtWeight (e₀ 0) = 1 := by
          rw [rowNrtWeight_eq_iff (e₀ 0) le_rfl hs]
          refine ⟨by simp [e₀], fun j hj ↦ by simp [e₀]; omega⟩
        simp [nrtWeight_def, hrow]
      calc nrtMinDist (⊤ : Submodule F (Matrix (Fin 1) (Fin s) F)) ≤ nrtWeight e₀ :=
            nrtMinDist_le_of_mem_ne_zero Submodule.mem_top he₀ne
        _ = 1 := he₀w
    · exact one_le_nrtMinDist hne
  rw [finrank_top_oneRow, hmin, one_mul]

end StandardForm

/-! ### 2. Length-extension lower bound (Lemma 2) -/

section Lemma2

/-- **Lemma 2**: extending a binary `[1 × s, k]` NRT-LCD code via `[0 | G | e_k]` increases the
maximum minimum NRT distance by at least `1`: `LCD[1 × (s + 2), k] ≥ LCD[1 × s, k] + 1`. -/
theorem le_maxNRTLCDDist_add_two {s k : ℕ} (hk : 1 ≤ k)
    (hex : ∃ C : Submodule (ZMod 2) (Matrix (Fin 1) (Fin s) (ZMod 2)),
      Module.finrank (ZMod 2) C = k ∧ IsNRTLCD C) :
    maxNRTLCDDist 1 s k + 1 ≤ maxNRTLCDDist 1 (s + 2) k := by
  obtain ⟨C, hdim, hlcd, hdC⟩ := exists_code_attaining_maxNRTLCDDist hex
  obtain ⟨G, d, hG, hGC⟩ := exists_standardFormGen C hdim
  let G' : Matrix (Fin k) (Fin (s + 2)) (ZMod 2) :=
    Matrix.of fun i c ↦
      if h0 : c.val = 0 then 0
      else if hs1 : c.val = s + 1 then (if i.val = k - 1 then 1 else 0)
      else G i ⟨c.val - 1, by have := c.isLt; omega⟩
  let d' : Fin k → Fin (s + 2) := fun i ↦
    if i.val = k - 1 then ⟨s + 1, by omega⟩ else ⟨(d i).val + 1, by omega⟩
  have hG' : IsStandardFormGen G' d' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      have hval : i.val < j.val := hij
      dsimp only [d']
      split_ifs with hi hj hj
      · omega
      · omega
      · have hdi : (d i).val < s := (d i).isLt
        exact Fin.mk_lt_mk.mpr (by omega)
      · exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_right (hG.1 hij) 1)
    · intro i
      dsimp only [G', d', Matrix.of_apply]
      by_cases hi : i.val = k - 1
      · simp [hi]
      · have hne : (d i).val ≠ s := by have := (d i).isLt; omega
        have hne1 : ¬((d i).val + 1 = s + 1) := by omega
        simp only [hi, hne1, ↓reduceDIte, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        have hidx : (⟨(d i).val + 1 - 1, by omega⟩ : Fin s) = d i := Fin.ext (by simp)
        rw [hidx, hG.2.1 i]
    · intro i j hij
      have hval_ne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      dsimp only [G', d', Matrix.of_apply]
      by_cases hi : i.val = k - 1
      · have hj : j.val ≠ k - 1 := by omega
        simp [hi, hj]
      · have hne : (d i).val ≠ s := by have := (d i).isLt; omega
        have hne1 : ¬((d i).val + 1 = s + 1) := by omega
        simp only [hi, hne1, ↓reduceDIte, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        have hidx : (⟨(d i).val + 1 - 1, by omega⟩ : Fin s) = d i := Fin.ext (by simp)
        rw [hidx, hG.2.2.1 i j hij]
    · intro i c hc
      dsimp only [G', d', Matrix.of_apply] at hc ⊢
      by_cases hi : i.val = k - 1
      · simp [hi] at hc
        have := c.isLt
        omega
      · simp only [hi, ↓reduceIte] at hc ⊢
        split_ifs with hc0 hcs
        · rfl
        · rfl
        · exact hG.2.2.2 i ⟨c.val - 1, by have := c.isLt; omega⟩ (by dsimp only; omega)
  have hmul : G' * circMatrix G' = G * circMatrix G := by
    ext i j
    simp only [Matrix.mul_apply, circMatrix_apply, G', Matrix.of_apply]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, ↓reduceDIte, zero_mul, zero_add, Fin.val_rev]
    have hlast0 : (if h0 : s + 2 - ((Fin.last s).succ.val + 1) = 0 then (0 : ZMod 2)
        else if hs1 : s + 2 - ((Fin.last s).succ.val + 1) = s + 1 then
          (if j.val = k - 1 then 1 else 0)
        else G j ⟨s + 2 - ((Fin.last s).succ.val + 1) - 1, by simp [Fin.last] at h0⟩) = 0 := by
      simp [Fin.last]
    rw [hlast0, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1 : ¬(m.val + 1 = 0) := by omega
    have h2 : ¬(m.val + 1 = s + 1) := by have := m.isLt; omega
    have h3 : ¬(s + 2 - (m.val + 1 + 1) = 0) := by have := m.isLt; omega
    have h4 : ¬(s + 2 - (m.val + 1 + 1) = s + 1) := by omega
    simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, h3, h4, ↓reduceDIte]
    have hidx1 : (⟨m.val + 1 - 1, by omega⟩ : Fin s) = m := Fin.ext (by simp)
    have hidx2 : (⟨s + 2 - (m.val + 1 + 1) - 1, by omega⟩ : Fin s) = Fin.rev m := by
      ext; simp [Fin.val_rev]; omega
    rw [hidx1, hidx2]
  have hu : IsUnit (oneRowBlockMatrix G * daggerMatrix (oneRowBlockMatrix G)) :=
    (isUnit_mul_daggerMatrix_iff (oneRowBlockMatrix G)).mpr
      ⟨hG.linearIndependent_oneRow, hGC.symm ▸ hlcd⟩
  rw [oneRowBlockMatrix_mul_daggerMatrix, ← hmul, ← oneRowBlockMatrix_mul_daggerMatrix,
    isUnit_mul_daggerMatrix_iff] at hu
  refine le_maxNRTLCDDist_of_exists
    ⟨blockCode (oneRowBlockMatrix G'), hG'.finrank_blockCode, hu.2, ?_⟩
  have hmin1 : nrtMinDist (blockCode (oneRowBlockMatrix G')) = (d' ⟨0, hk⟩).val + 1 :=
    hG'.nrtMinDist_blockCode hk
  have hmin2 : nrtMinDist C = (d ⟨0, hk⟩).val + 1 := hGC ▸ hG.nrtMinDist_blockCode hk
  rw [hmin1, ← hdC, hmin2]
  dsimp only [d']
  split_ifs with hk1
  · dsimp only
    have hd0 : (d ⟨0, hk⟩).val < s := (d ⟨0, hk⟩).isLt
    omega
  · dsimp only
    omega

end Lemma2

/-! ### 3. Odd-length extremes `k = 1` and `k = s - 1` (Proposition 1 and Erratum 1) -/

section Proposition1

/-- **Proposition 1(i)**: for odd `s`, `LCD[1 × s, 1] = s`, attained by the all-ones generator
matrix `G₁ = [1 ⋯ 1]`. -/
theorem maxNRTLCDDist_one_odd_one {s : ℕ} (hs : Odd s) : maxNRTLCDDist 1 s 1 = s := by
  obtain ⟨m, rfl⟩ := hs
  apply le_antisymm
  · simpa using maxNRTLCDDist_le_singleton (n := 1) (s := 2 * m + 1) (k := 1) le_rfl
  · let G₁ : Matrix (Fin 1) (Fin (2 * m + 1)) (ZMod 2) := Matrix.of fun _ _ ↦ 1
    let d₁ : Fin 1 → Fin (2 * m + 1) := fun _ ↦ ⟨2 * m, by omega⟩
    have hG₁ : IsStandardFormGen G₁ d₁ := by
      refine ⟨fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _),
        fun _ ↦ rfl, fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij,
        fun i c hc ↦ by simp [d₁] at hc; omega⟩
    have hmul : G₁ * circMatrix G₁ = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp only [Matrix.mul_apply, circMatrix_apply, G₁, Matrix.of_apply, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Matrix.one_apply_eq]
      exact zmod2_odd_natCast m
    have hu : IsUnit (oneRowBlockMatrix G₁ * daggerMatrix (oneRowBlockMatrix G₁)) := by
      rw [oneRowBlockMatrix_mul_daggerMatrix, hmul]
      exact isUnit_one
    have hlcd := ((isUnit_mul_daggerMatrix_iff (oneRowBlockMatrix G₁)).mp hu).2
    refine le_maxNRTLCDDist_of_exists
      ⟨blockCode (oneRowBlockMatrix G₁), hG₁.finrank_blockCode, hlcd, ?_⟩
    rw [hG₁.nrtMinDist_blockCode Nat.zero_lt_one]

/-- **Proposition 1(ii)**: for odd `s ≥ 3`, `LCD[1 × s, s - 1] = 2`. -/
theorem maxNRTLCDDist_one_odd_sub_one {s : ℕ} (hs : Odd s) (hs3 : 3 ≤ s) :
    maxNRTLCDDist 1 s (s - 1) = 2 := by
  apply le_antisymm
  · have h := maxNRTLCDDist_le_singleton (n := 1) (s := s) (k := s - 1) (by omega)
    omega
  · let G₂ : Matrix (Fin (s - 1)) (Fin s) (ZMod 2) :=
      Matrix.of fun i c ↦ if c.val = 0 ∨ c.val = i.val + 1 then 1 else 0
    let d₂ : Fin (s - 1) → Fin s := fun i ↦ ⟨i.val + 1, by omega⟩
    have hG₂ : IsStandardFormGen G₂ d₂ := by
      refine ⟨fun i j hij ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hij 1),
        fun i ↦ by simp [G₂, d₂],
        fun i j hij ↦ by
          have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
          simp [G₂, d₂]; omega,
        fun i c hc ↦ by simp [G₂, d₂] at hc ⊢; omega⟩
    set M := G₂ * circMatrix G₂
    have hM_entry : ∀ i j : Fin (s - 1),
        M i j = (if j.val = s - 2 then 1 else 0) +
          (if i.val = s - 2 ∨ i.val + j.val = s - 3 then 1 else 0) := by
      intro i j
      simp only [M, Matrix.mul_apply, circMatrix_apply, G₂, Matrix.of_apply]
      have hne : (⟨0, by omega⟩ : Fin s) ≠ ⟨i.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [sum_fin_eq_of_pair _ ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ hne
        (fun c hc1 hc2 ↦ by
          have h1 : c.val ≠ 0 := fun h ↦ hc1 (Fin.ext h)
          have h2 : c.val ≠ i.val + 1 := fun h ↦ hc2 (Fin.ext h)
          simp [h1, h2])]
      simp only [Fin.val_rev, true_or, or_true, ↓reduceIte, one_mul]
      congr 1 <;> congr 1 <;> ext <;> omega
    have hinj : ∀ x : Fin (s - 1) → ZMod 2, M *ᵥ x = 0 → x = 0 := by
      intro x hx
      have hx_row : ∀ i : Fin (s - 1), (M *ᵥ x) i = 0 := fun i ↦ congrFun hx i
      set xlast := x ⟨s - 2, by omega⟩
      have hx_eq : ∀ r : Fin (s - 1), r.val < s - 2 → x r = xlast := by
        intro r hr
        set i : Fin (s - 1) := ⟨s - 3 - r.val, by omega⟩
        have hi := hx_row i
        simp only [Matrix.mulVec, dotProduct, hM_entry] at hi
        have hne : r ≠ ⟨s - 2, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        rw [sum_fin_eq_of_pair _ r ⟨s - 2, by omega⟩ hne (fun j hj1 hj2 ↦ by
          have hj1' : j.val ≠ r.val := fun h ↦ hj1 (Fin.ext h)
          have hj2' : j.val ≠ s - 2 := fun h ↦ hj2 (Fin.ext h)
          have hb : ¬(i.val = s - 2 ∨ i.val + j.val = s - 3) := by dsimp only [i]; omega
          simp [hj2', hb])] at hi
        have ht1 : ((if r.val = s - 2 then (1 : ZMod 2) else 0) +
            (if i.val = s - 2 ∨ i.val + r.val = s - 3 then 1 else 0)) * x r = x r := by
          have ha : ¬(r.val = s - 2) := by omega
          have hb : i.val = s - 2 ∨ i.val + r.val = s - 3 := Or.inr (by dsimp only [i]; omega)
          simp [ha, hb]
        have ht2 : ((if (⟨s - 2, by omega⟩ : Fin (s - 1)).val = s - 2 then (1 : ZMod 2) else 0) +
            (if i.val = s - 2 ∨ i.val + (⟨s - 2, by omega⟩ : Fin (s - 1)).val = s - 3
              then 1 else 0)) * xlast = xlast := by
          have hb : ¬(i.val = s - 2 ∨ i.val + (s - 2) = s - 3) := by dsimp only [i]; omega
          simp [hb]
        rw [ht1, ht2] at hi
        calc x r = x r + (xlast + xlast) := by rw [zmod2_add_self, add_zero]
          _ = (x r + xlast) + xlast := (add_assoc _ _ _).symm
          _ = xlast := by rw [hi, zero_add]
      have hxlast0 : xlast = 0 := by
        have hlast := hx_row ⟨s - 2, by omega⟩
        simp only [Matrix.mulVec, dotProduct, hM_entry] at hlast
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun r : Fin (s - 1) ↦ r.val = s - 2)] at hlast
        have hsing : Finset.univ.filter (fun r : Fin (s - 1) ↦ r.val = s - 2) =
            {⟨s - 2, by omega⟩} := by ext r; simp [Fin.ext_iff]
        rw [hsing, Finset.sum_singleton] at hlast
        simp only [↓reduceIte, true_or, zmod2_add_self, zero_mul, zero_add] at hlast
        have hrest_eq : ∑ r ∈ Finset.univ.filter (fun r : Fin (s - 1) ↦ ¬r.val = s - 2),
            ((if r.val = s - 2 then (1 : ZMod 2) else 0) + 1) * x r =
            ∑ _r ∈ Finset.univ.filter (fun r : Fin (s - 1) ↦ ¬r.val = s - 2), xlast := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          simp [hr, hx_eq r (by omega)]
        rw [hrest_eq, Finset.sum_const, nsmul_eq_mul] at hlast
        have hcard : (Finset.univ.filter (fun r : Fin (s - 1) ↦ ¬r.val = s - 2)).card =
            s - 2 := by
          have hbi : Finset.univ.filter (fun r : Fin (s - 1) ↦ ¬r.val = s - 2) =
              Finset.univ.image (fun j : Fin (s - 2) ↦ (⟨j.val, by omega⟩ : Fin (s - 1))) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun hr ↦ ⟨⟨r.val, by omega⟩, Fin.ext rfl⟩,
              by rintro ⟨j, rfl⟩; dsimp only; have := j.isLt; omega⟩
          rw [hbi, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (Fin.mk.inj h)),
            Finset.card_univ, Fintype.card_fin]
        obtain ⟨m, rfl⟩ := hs
        have hsub_odd : 2 * m + 1 - 2 = 2 * (m - 1) + 1 := by omega
        rw [hcard, hsub_odd, zmod2_odd_natCast, one_mul] at hlast
        exact hlast
      ext r
      by_cases hr : r.val = s - 2
      · exact (congrArg x (Fin.ext hr)).trans hxlast0
      · exact (hx_eq r (by omega)).trans hxlast0
    have hu : IsUnit (oneRowBlockMatrix G₂ * daggerMatrix (oneRowBlockMatrix G₂)) := by
      rw [oneRowBlockMatrix_mul_daggerMatrix]
      exact isUnit_of_mulVec_eq_zero M hinj
    have hlcd := ((isUnit_mul_daggerMatrix_iff (oneRowBlockMatrix G₂)).mp hu).2
    refine le_maxNRTLCDDist_of_exists
      ⟨blockCode (oneRowBlockMatrix G₂), hG₂.finrank_blockCode, hlcd, ?_⟩
    rw [hG₂.nrtMinDist_blockCode (by omega)]

/-- **Erratum 1** counterexample at `s = 3`: `LCD[1 × 3, 2] = 2 ≠ 1`, refuting the printed value
`1` in Proposition 1(ii) of `arXiv:2302.02037v1`. -/
theorem erratum1_counterexample_s3 :
    maxNRTLCDDist 1 3 2 = 2 ∧ maxNRTLCDDist 1 3 2 ≠ 1 := by
  have h := maxNRTLCDDist_one_odd_sub_one (by decide : Odd 3) (by omega : 3 ≤ 3)
  exact ⟨h, by rw [h]; decide⟩

end Proposition1

/-! ### 4. Non-existence for even `s` at `k = 1` and `k = s - 1` (Theorem 2 and Corollary 1) -/

section Theorem2

/-- Self-NRT-inner product vanishes for any binary `1 × s` matrix when `s` is even. -/
theorem nrtInner_self_eq_zero_of_even {s : ℕ} (hs : Even s)
    (v : Matrix (Fin 1) (Fin s) (ZMod 2)) : nrtInner v v = 0 := by
  obtain ⟨m, rfl⟩ := hs
  simp only [nrtInner_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (m + m) ↦ j.val < m)]
  have hbi : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + m) ↦ ¬j.val < m),
      v 0 j * v 0 (Fin.rev j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (m + m) ↦ j.val < m),
      v 0 j * v 0 (Fin.rev j) := by
    refine Finset.sum_nbij Fin.rev (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.rev_injective h)
      (fun j hj ↦ ?_) (fun j _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hj ⊢
      have := j.isLt; omega
    · refine ⟨Fin.rev j, ?_, Fin.rev_rev j⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hj ⊢
      have := j.isLt; omega
    · rw [Fin.rev_rev, mul_comm]
  rw [hbi]; exact zmod2_add_self _

/-- **Theorem 2**: when `s` is even, no binary `[1 × s, 1]` NRT-LCD code exists. -/
theorem not_exists_nrtLCD_one_even_one {s : ℕ} (hs : Even s) :
    ¬ ∃ C : Submodule (ZMod 2) (Matrix (Fin 1) (Fin s) (ZMod 2)),
      Module.finrank (ZMod 2) C = 1 ∧ IsNRTLCD C := by
  rintro ⟨C, hdim, hlcd⟩
  have hCne : C ≠ ⊥ := by intro hbot; rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨v, hvC, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hCne
  have hspan : Submodule.span (ZMod 2) {v} = C :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem v C).mpr hvC)
      (by rw [finrank_span_singleton hvne, hdim])
  have hvdual : v ∈ nrtDual C := by
    rw [mem_nrtDual]; intro w hw
    rw [← hspan, Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    have hsmul : nrtInner v (c • v) = c * nrtInner v v := by
      rw [nrtInner_comm]
      simp only [nrtInner_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsmul, nrtInner_self_eq_zero_of_even hs v, mul_zero]
  have hvbot : v ∈ (⊥ : Submodule (ZMod 2) (Matrix (Fin 1) (Fin s) (ZMod 2))) :=
    (isNRTLCD_iff_inf_eq_bot C).mp hlcd ▸ ⟨hvC, hvdual⟩
  exact hvne ((Submodule.mem_bot (ZMod 2)).mp hvbot)

/-- When `s` is even, `LCD[1 × s, 1] = 0`. -/
theorem maxNRTLCDDist_one_even_one {s : ℕ} (hs : Even s) :
    maxNRTLCDDist 1 s 1 = 0 :=
  maxNRTLCDDist_eq_zero_of_not_exists (not_exists_nrtLCD_one_even_one hs)

/-- **Corollary 1**: when `s ≥ 2` is even, no binary `[1 × s, s - 1]` NRT-LCD code exists. -/
theorem not_exists_nrtLCD_one_even_sub_one {s : ℕ} (hs : Even s) (hs2 : 2 ≤ s) :
    ¬ ∃ C : Submodule (ZMod 2) (Matrix (Fin 1) (Fin s) (ZMod 2)),
      Module.finrank (ZMod 2) C = s - 1 ∧ IsNRTLCD C := by
  rintro ⟨C, hdim, hlcd⟩
  have hdual_dim := finrank_add_finrank_nrtDual C; simp only [one_mul] at hdual_dim
  exact not_exists_nrtLCD_one_even_one hs
    ⟨nrtDual C, by omega, (isNRTLCD_nrtDual_iff C).mpr hlcd⟩

/-- When `s ≥ 2` is even, `LCD[1 × s, s - 1] = 0`. -/
theorem maxNRTLCDDist_one_even_sub_one {s : ℕ} (hs : Even s) (hs2 : 2 ≤ s) :
    maxNRTLCDDist 1 s (s - 1) = 0 :=
  maxNRTLCDDist_eq_zero_of_not_exists (not_exists_nrtLCD_one_even_sub_one hs hs2)

end Theorem2

/-! ### 5. Dimension `2` and `s - 2` NRT-MDS NRT-LCD codes (Theorem 3 and Corollary 2) -/

section Theorem3

/-- **Theorem 3**: for every `s ≥ 2`, there exists a binary NRT-MDS `[1 × s, 2]` NRT-LCD code. -/
theorem exists_nrtMDS_nrtLCD_one_two {s : ℕ} (hs : 2 ≤ s) :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin 1) (Fin s) (ZMod 2)),
      Module.finrank (ZMod 2) C = 2 ∧ IsNRTLCD C ∧ IsNRTMDS C := by
  rcases Nat.even_or_odd s with heven | hodd
  · obtain ⟨r, rfl⟩ := heven
    let G : Matrix (Fin 2) (Fin (r + r)) (ZMod 2) :=
      Matrix.of fun i c ↦
        if i.val = 0 then (if c.val = 0 ∨ c.val = r + r - 2 then 1 else 0)
        else (if c.val = r + r - 1 then 1 else 0)
    let d : Fin 2 → Fin (r + r) :=
      fun i ↦ if i.val = 0 then ⟨r + r - 2, by omega⟩ else ⟨r + r - 1, by omega⟩
    have hG : IsStandardFormGen G d := by
      refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢; omega,
        fun i ↦ by fin_cases i <;> simp [G, d],
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [G, d] at hij ⊢ <;> omega,
        fun i c hc ↦ by fin_cases i <;> simp [G, d] at hc ⊢ <;> omega⟩
    have hmul : G * circMatrix G = !![(0 : ZMod 2), 1; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, circMatrix_apply, G, Matrix.of_apply]
      · refine Finset.sum_eq_zero fun c _ ↦ ?_
        have := c.isLt; simp only [Fin.val_rev]; split_ifs <;> simp <;> omega
      · rw [sum_fin_eq_of_unique _ ⟨0, by omega⟩ (fun c hc ↦ by
          have : c.val ≠ 0 := fun h ↦ hc (Fin.ext h)
          have := c.isLt; simp only [Fin.val_rev]; split_ifs <;> simp <;> omega)]
        simp only [Fin.val_rev, Nat.zero_add, true_or, ↓reduceIte, one_mul]; rfl
      · rw [sum_fin_eq_of_unique _ ⟨r + r - 1, by omega⟩ (fun c hc ↦ by
          have : c.val ≠ r + r - 1 := fun h ↦ hc (Fin.ext h)
          have := c.isLt; simp only [Fin.val_rev]; split_ifs <;> simp <;> omega)]
        have h0 : r + r - (r + r - 1 + 1) = 0 := by omega
        simp only [Fin.val_rev, h0, true_or, ↓reduceIte]; rfl
      · refine Finset.sum_eq_zero fun c _ ↦ ?_
        have := c.isLt; simp only [Fin.val_rev]; split_ifs <;> simp <;> omega
    have hu : IsUnit (oneRowBlockMatrix G * daggerMatrix (oneRowBlockMatrix G)) := by
      rw [oneRowBlockMatrix_mul_daggerMatrix, hmul, Matrix.isUnit_iff_isUnit_det]
      have hdet : (!![(0 : ZMod 2), 1; 1, 0]).det = 1 := by decide
      rw [hdet]
      exact isUnit_one
    have hlcd := ((isUnit_mul_daggerMatrix_iff (oneRowBlockMatrix G)).mp hu).2
    refine ⟨blockCode (oneRowBlockMatrix G), hG.finrank_blockCode, hlcd,
      hG.isNRTMDS_blockCode (by omega) hs fun i ↦ by fin_cases i <;> simp [d]; omega⟩
  · by_cases hs3 : s = 3
    · subst hs3
      let G : Matrix (Fin 2) (Fin 3) (ZMod 2) := !![1, 1, 0; 1, 0, 1]
      let d : Fin 2 → Fin 3 := ![⟨1, by omega⟩, ⟨2, by omega⟩]
      have hG : IsStandardFormGen G d := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢
        · intro i; fin_cases i <;> decide
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> decide
        · intro i c hc; fin_cases i <;> fin_cases c <;> simp [d] at hc; decide
      have hu : IsUnit (oneRowBlockMatrix G * daggerMatrix (oneRowBlockMatrix G)) := by
        rw [oneRowBlockMatrix_mul_daggerMatrix, Matrix.isUnit_iff_isUnit_det]
        have hdet : (G * circMatrix G).det = 1 := by decide
        rw [hdet]
        exact isUnit_one
      have hlcd := ((isUnit_mul_daggerMatrix_iff (oneRowBlockMatrix G)).mp hu).2
      refine ⟨blockCode (oneRowBlockMatrix G), hG.finrank_blockCode, hlcd,
        hG.isNRTMDS_blockCode (by omega) (by omega) fun i ↦ by fin_cases i <;> decide⟩
    · obtain ⟨m, rfl⟩ := hodd
      have hm2 : 2 ≤ m := by omega
      have hrev0 : 2 * m + 1 - (0 + 1) = 2 * m := by omega
      have hrevm : 2 * m + 1 - (m + 1) = m := by omega
      have hrev2m : 2 * m + 1 - (2 * m + 1) = 0 := by omega
      let G : Matrix (Fin 2) (Fin (2 * m + 1)) (ZMod 2) :=
        Matrix.of fun i c ↦
          if i.val = 0 then (if c.val = 0 ∨ c.val = m ∨ c.val = 2 * m - 1 then 1 else 0)
          else (if c.val = m ∨ c.val = 2 * m then 1 else 0)
      let d : Fin 2 → Fin (2 * m + 1) :=
        fun i ↦ if i.val = 0 then ⟨2 * m - 1, by omega⟩ else ⟨2 * m, by omega⟩
      have hG : IsStandardFormGen G d := by
        refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢; omega,
          fun i ↦ by fin_cases i <;> simp [G, d],
          fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [G, d] at hij ⊢ <;> omega,
          fun i c hc ↦ by
            have := c.isLt; dsimp only [d] at hc
            fin_cases i
            · simp only [G, Matrix.of_apply, ↓reduceIte, ite_eq_right_iff, one_ne_zero,
                imp_false] at hc ⊢
              omega
            · simp only [G, Matrix.of_apply, ↓reduceIte, ite_eq_right_iff, one_ne_zero,
                imp_false] at hc ⊢
              omega⟩
      have hmul : G * circMatrix G = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.mul_apply, circMatrix_apply, G, Matrix.of_apply, Matrix.one_apply]
        · rw [sum_fin_eq_of_unique _ ⟨m, by omega⟩ (fun c hc ↦ by
            have : c.val ≠ m := fun h ↦ hc (Fin.ext h)
            have := c.isLt; simp only [Fin.val_rev]; split_ifs <;> simp <;> omega)]
          simp only [Fin.val_rev, hrevm, true_or, or_true, ↓reduceIte, one_mul]
        · have hne : (⟨0, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨m, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          rw [sum_fin_eq_of_pair _ ⟨0, by omega⟩ ⟨m, by omega⟩ hne (fun c hc1 hc2 ↦ by
            have h1 : c.val ≠ 0 := fun h ↦ hc1 (Fin.ext h)
            have h2 : c.val ≠ m := fun h ↦ hc2 (Fin.ext h)
            have := c.isLt; simp only [Fin.val_rev]; split_ifs <;> simp <;> omega)]
          simp only [Fin.val_rev, hrev0, hrevm, one_ne_zero, true_or, or_true, ↓reduceIte, one_mul]
          rw [zmod2_add_self]; rfl
        · have hne : (⟨m, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * m, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          rw [sum_fin_eq_of_pair _ ⟨m, by omega⟩ ⟨2 * m, by omega⟩ hne (fun c hc1 hc2 ↦ by
            have h1 : c.val ≠ m := fun h ↦ hc1 (Fin.ext h)
            have h2 : c.val ≠ 2 * m := fun h ↦ hc2 (Fin.ext h)
            have := c.isLt; simp only [Fin.val_rev]; split_ifs <;> simp <;> omega)]
          simp only [Fin.val_rev, hrevm, hrev2m, one_ne_zero, true_or, or_true, ↓reduceIte, one_mul]
          rw [zmod2_add_self]; rfl
        · rw [sum_fin_eq_of_unique _ ⟨m, by omega⟩ (fun c hc ↦ by
            have : c.val ≠ m := fun h ↦ hc (Fin.ext h)
            have := c.isLt; simp only [Fin.val_rev]; split_ifs <;> simp <;> omega)]
          simp only [Fin.val_rev, hrevm, one_ne_zero, true_or, ↓reduceIte, one_mul]
      have hu : IsUnit (oneRowBlockMatrix G * daggerMatrix (oneRowBlockMatrix G)) := by
        rw [oneRowBlockMatrix_mul_daggerMatrix, hmul]
        exact isUnit_one
      have hlcd := ((isUnit_mul_daggerMatrix_iff (oneRowBlockMatrix G)).mp hu).2
      refine ⟨blockCode (oneRowBlockMatrix G), hG.finrank_blockCode, hlcd,
        hG.isNRTMDS_blockCode (by omega) (by omega) fun i ↦ by fin_cases i <;> simp [d]; omega⟩

/-- **Corollary 2(i)**: for every `s ≥ 2`, `LCD[1 × s, 2] = s - 1`. -/
theorem maxNRTLCDDist_one_two {s : ℕ} (hs : 2 ≤ s) : maxNRTLCDDist 1 s 2 = s - 1 := by
  apply le_antisymm
  · have h := maxNRTLCDDist_le_singleton (n := 1) (s := s) (k := 2) (by omega); omega
  · obtain ⟨C, hdim, hlcd, _, hmds⟩ := exists_nrtMDS_nrtLCD_one_two hs
    refine le_maxNRTLCDDist_of_exists ⟨C, hdim, hlcd, ?_⟩; omega

/-- **Corollary 2(ii)**: for every `s ≥ 3`, `LCD[1 × s, s - 2] = 3`. -/
theorem maxNRTLCDDist_one_sub_two {s : ℕ} (hs : 3 ≤ s) : maxNRTLCDDist 1 s (s - 2) = 3 := by
  apply le_antisymm
  · have h := maxNRTLCDDist_le_singleton (n := 1) (s := s) (k := s - 2) (by omega); omega
  · obtain ⟨C, hdim, hlcd, hmds⟩ := exists_nrtMDS_nrtLCD_one_two (by omega : 2 ≤ s)
    have hdual_dim := finrank_add_finrank_nrtDual C
    simp only [one_mul] at hdual_dim
    have hdual_mds : IsNRTMDS (nrtDual C) :=
      (isNRTMDS_one_row_nrtDual_iff (by omega) (by omega)).mpr hmds
    refine le_maxNRTLCDDist_of_exists
      ⟨nrtDual C, by omega, (isNRTLCD_nrtDual_iff C).mpr hlcd, ?_⟩
    have := hdual_mds.2; omega

end Theorem3

/-! ### 6. Non-existence of `[1 × s, 3]` NRT-MDS NRT-LCD codes for even `s` (Theorem 4) -/

section Theorem4

/-- **Theorem 4**: when `s` is even, there is no binary NRT-MDS `[1 × s, 3]` NRT-LCD code. -/
theorem not_exists_nrtMDS_nrtLCD_one_even_three {s : ℕ} (hs : Even s) :
    ¬ ∃ C : Submodule (ZMod 2) (Matrix (Fin 1) (Fin s) (ZMod 2)),
      Module.finrank (ZMod 2) C = 3 ∧ IsNRTLCD C ∧ IsNRTMDS C := by
  rintro ⟨C, hdim, hlcd, _⟩
  obtain ⟨G, d, hG, hGC⟩ := exists_standardFormGen C hdim
  set M := G * circMatrix G
  have hsymm : ∀ i j : Fin 3, M j i = M i j := by
    intro i j
    simp only [M, Matrix.mul_apply, circMatrix_apply]
    refine Finset.sum_nbij Fin.rev (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.rev_injective h)
      (fun c _ ↦ ⟨Fin.rev c, Finset.mem_univ _, Fin.rev_rev c⟩)
      (fun c _ ↦ by rw [Fin.rev_rev, mul_comm])
  have hdiag : ∀ i : Fin 3, M i i = 0 := fun i ↦ by
    simpa [M, Matrix.mul_apply, circMatrix_apply, nrtInner_def] using
      nrtInner_self_eq_zero_of_even hs (Matrix.of fun _ c ↦ G i c)
  have hdet : M.det = 0 := by
    rw [Matrix.det_fin_three M, hdiag 0, hdiag 1, hdiag 2, hsymm 0 1, hsymm 0 2, hsymm 1 2]
    have h2 : (2 : ZMod 2) = 0 := rfl
    have hring : (0 : ZMod 2) * 0 * 0 - 0 * M 1 2 * M 1 2 - M 0 1 * M 0 1 * 0 +
        M 0 1 * M 1 2 * M 0 2 + M 0 2 * M 0 1 * M 1 2 - M 0 2 * 0 * M 0 2 =
        2 * (M 0 1 * M 1 2 * M 0 2) := by ring
    rw [hring, h2, zero_mul]
  have hu : (oneRowBlockMatrix G * daggerMatrix (oneRowBlockMatrix G)).det ≠ 0 :=
    (det_mul_daggerMatrix_ne_zero_iff (oneRowBlockMatrix G)).mpr
      ⟨hG.linearIndependent_oneRow, hGC.symm ▸ hlcd⟩
  rw [oneRowBlockMatrix_mul_daggerMatrix] at hu
  exact hu hdet

end Theorem4

/-! ### 7. Dimension `3` and `s - 3` NRT-MDS NRT-LCD codes for odd `s`
(Theorem 5 and Corollary 3) -/

section Theorem5
/-- **Theorem 5**: for every odd `s ≥ 3`, there exists a binary NRT-MDS `[1 × s, 3]` NRT-LCD
code. -/
theorem exists_nrtMDS_nrtLCD_one_odd_three {s : ℕ} (hs : Odd s) (hs3 : 3 ≤ s) :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin 1) (Fin s) (ZMod 2)),
      Module.finrank (ZMod 2) C = 3 ∧ IsNRTLCD C ∧ IsNRTMDS C := by
  by_cases hs3_eq : s = 3
  · subst hs3_eq
    exact ⟨⊤, finrank_top_oneRow 3, isNRTLCD_top 1 3, isNRTMDS_top_oneRow (by omega)⟩
  · by_cases hs5 : s = 5
    · subst hs5
      obtain ⟨C, hdim, hlcd, hmds⟩ := exists_nrtMDS_nrtLCD_one_two (by omega : 2 ≤ 5)
      have hdual_dim := finrank_add_finrank_nrtDual C
      simp only [one_mul] at hdual_dim
      exact ⟨nrtDual C, by omega, (isNRTLCD_nrtDual_iff C).mpr hlcd,
        (isNRTMDS_one_row_nrtDual_iff (by omega) (by omega)).mpr hmds⟩
    · obtain ⟨m, rfl⟩ := hs
      have hm3 : 3 ≤ m := by omega
      let G : Matrix (Fin 3) (Fin (2 * m + 1)) (ZMod 2) :=
        Matrix.of fun i c ↦
          if i.val = 0 then (if c.val = m ∨ c.val = 2 * m - 2 then 1 else 0)
          else if i.val = 1 then (if c.val = 0 ∨ c.val = 2 * m - 1 then 1 else 0)
          else (if c.val = 2 * m then 1 else 0)
      let d : Fin 3 → Fin (2 * m + 1) :=
        fun i ↦
          if i.val = 0 then ⟨2 * m - 2, by omega⟩
          else if i.val = 1 then ⟨2 * m - 1, by omega⟩
          else ⟨2 * m, by omega⟩
      have hG : IsStandardFormGen G d := by
        refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢ <;> omega,
          fun i ↦ by fin_cases i <;> simp [G, d],
          fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [G, d] at hij ⊢ <;> omega,
          fun i c hc ↦ by
            have := c.isLt; dsimp only [d] at hc
            fin_cases i
            · simp only [G, Matrix.of_apply, ↓reduceIte, ite_eq_right_iff, one_ne_zero,
                imp_false] at hc ⊢
              omega
            · simp only [G, Matrix.of_apply, ↓reduceIte, ite_eq_right_iff, one_ne_zero,
                imp_false] at hc ⊢
              omega
            · simp only [G, Matrix.of_apply, Nat.reduceEqDiff, ↓reduceIte, ite_eq_right_iff,
                one_ne_zero, imp_false] at hc ⊢
              omega⟩
      have hmul : G * circMatrix G = !![(1 : ZMod 2), 0, 0; 0, 0, 1; 0, 1, 0] := by
        have hrhs : ∀ i j : Fin 3,
            (!![(1 : ZMod 2), 0, 0; 0, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j =
              if i = 0 ∧ j = 0 ∨ i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1 then 1 else 0 := by
          intro i j; fin_cases i <;> fin_cases j <;> decide
        ext i j; rw [hrhs]
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.mul_apply, circMatrix_apply, G, Matrix.of_apply]
        · rw [sum_fin_eq_of_unique _ ⟨m, by omega⟩ (fun c hc ↦ by
            have : c.val ≠ m := fun h ↦ hc (Fin.ext h)
            have := c.isLt; simp only [Fin.val_rev]; split_ifs <;> simp <;> omega)]
          have hrev_m_eq : Fin.rev (⟨m, by omega⟩ : Fin (2 * m + 1)) = ⟨m, by omega⟩ :=
            Fin.ext (by simp [Fin.val_rev]; omega)
          rw [hrev_m_eq]; simp
        · refine Finset.sum_eq_zero fun c _ ↦ ?_
          have := c.isLt; simp only [Fin.val_rev]; split_ifs <;> simp <;> omega
        · refine Finset.sum_eq_zero fun c _ ↦ ?_
          have := c.isLt; simp only [Fin.val_rev]; split_ifs <;> simp <;> omega
        · refine Finset.sum_eq_zero fun c _ ↦ ?_
          have := c.isLt; simp only [Fin.val_rev]; split_ifs <;> simp <;> omega
        · refine Finset.sum_eq_zero fun c _ ↦ ?_
          have := c.isLt; simp only [Fin.val_rev]; split_ifs <;> simp <;> omega
        · rw [sum_fin_eq_of_unique _ ⟨0, by omega⟩ (fun c hc ↦ by
            have : c.val ≠ 0 := fun h ↦ hc (Fin.ext h)
            have := c.isLt; simp only [Fin.val_rev]; split_ifs <;> simp <;> omega)]
          have hrev_0_eq : Fin.rev (⟨0, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * m, by omega⟩ :=
            Fin.ext (by simp)
          rw [hrev_0_eq]; simp
        · refine Finset.sum_eq_zero fun c _ ↦ ?_
          have := c.isLt; simp only [Fin.val_rev]; split_ifs <;> simp <;> omega
        · rw [sum_fin_eq_of_unique _ ⟨2 * m, by omega⟩ (fun c hc ↦ by
            have : c.val ≠ 2 * m := fun h ↦ hc (Fin.ext h)
            have := c.isLt; simp only [Fin.val_rev]; split_ifs <;> simp <;> omega)]
          have hrev_2m_eq : Fin.rev (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) = ⟨0, by omega⟩ :=
            Fin.ext (by simp)
          rw [hrev_2m_eq]; simp
        · refine Finset.sum_eq_zero fun c _ ↦ ?_
          have := c.isLt; simp only [Fin.val_rev]; split_ifs <;> simp <;> omega
      have hu : IsUnit (oneRowBlockMatrix G * daggerMatrix (oneRowBlockMatrix G)) := by
        rw [oneRowBlockMatrix_mul_daggerMatrix, hmul, Matrix.isUnit_iff_isUnit_det]
        have hdet : (!![(1 : ZMod 2), 0, 0; 0, 0, 1; 0, 1, 0]).det = 1 := by decide
        rw [hdet]; exact isUnit_one
      have hlcd := ((isUnit_mul_daggerMatrix_iff (oneRowBlockMatrix G)).mp hu).2
      refine ⟨blockCode (oneRowBlockMatrix G), hG.finrank_blockCode, hlcd,
        hG.isNRTMDS_blockCode (by omega) (by omega) fun i ↦ by fin_cases i <;> simp [d] <;> omega⟩

/-- **Corollary 3(i)**: for every odd `s ≥ 3`, `LCD[1 × s, 3] = s - 2`. -/
theorem maxNRTLCDDist_one_odd_three {s : ℕ} (hs : Odd s) (hs3 : 3 ≤ s) :
    maxNRTLCDDist 1 s 3 = s - 2 := by
  apply le_antisymm
  · have h := maxNRTLCDDist_le_singleton (n := 1) (s := s) (k := 3) (by omega); omega
  · obtain ⟨C, hdim, hlcd, _, hmds⟩ := exists_nrtMDS_nrtLCD_one_odd_three hs hs3
    refine le_maxNRTLCDDist_of_exists ⟨C, hdim, hlcd, ?_⟩; omega

/-- **Corollary 3(ii)**: for every odd `s ≥ 5`, `LCD[1 × s, s - 3] = 4`. -/
theorem maxNRTLCDDist_one_odd_sub_three {s : ℕ} (hs : Odd s) (hs5 : 5 ≤ s) :
    maxNRTLCDDist 1 s (s - 3) = 4 := by
  apply le_antisymm
  · have h := maxNRTLCDDist_le_singleton (n := 1) (s := s) (k := s - 3) (by omega); omega
  · obtain ⟨C, hdim, hlcd, hmds⟩ := exists_nrtMDS_nrtLCD_one_odd_three hs (by omega : 3 ≤ s)
    have hdual_dim := finrank_add_finrank_nrtDual C
    simp only [one_mul] at hdual_dim
    have hdual_mds : IsNRTMDS (nrtDual C) :=
      (isNRTMDS_one_row_nrtDual_iff (by omega) (by omega)).mpr hmds
    refine le_maxNRTLCDDist_of_exists
      ⟨nrtDual C, by omega, (isNRTLCD_nrtDual_iff C).mpr hlcd, ?_⟩
    have := hdual_mds.2; omega

end Theorem5

/-! ### 8. NRT-MDS NRT-LCD codes for even dimension `k` (Theorem 6) -/

section Theorem6

/-- **Theorem 6**: for every even `k ≥ 2` and `s ≥ k`, there
exists a binary NRT-MDS `[1 × s, k]` NRT-LCD code. -/
theorem exists_nrtMDS_nrtLCD_one_even_k {s k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) (hks : k ≤ s) :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin 1) (Fin s) (ZMod 2)),
      Module.finrank (ZMod 2) C = k ∧ IsNRTLCD C ∧ IsNRTMDS C := by
  by_cases hsk : s = k
  · subst hsk
    exact ⟨⊤, finrank_top_oneRow s, isNRTLCD_top 1 s, isNRTMDS_top_oneRow (by omega)⟩
  · obtain ⟨m, rfl⟩ := hk
    have hm1 : 1 ≤ m := by omega
    let q := s - (m + m)
    have hq : 1 ≤ q := by omega
    let G : Matrix (Fin (m + m)) (Fin s) (ZMod 2) :=
      Matrix.of fun r c ↦
        if r.val < m then (if c.val = r.val ∨ c.val = q + r.val then 1 else 0)
        else (if c.val = q + r.val then 1 else 0)
    let G_std : Matrix (Fin (m + m)) (Fin s) (ZMod 2) :=
      Matrix.of fun r c ↦
        if r.val < m then (if c.val = r.val % q ∨ c.val = q + r.val then 1 else 0)
        else (if c.val = q + r.val then 1 else 0)
    let d : Fin (m + m) → Fin s := fun r ↦ ⟨q + r.val, by omega⟩
    have hG_std : IsStandardFormGen G_std d := by
      refine ⟨fun i j hij ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij _),
        fun i ↦ by simp [G_std, d],
        fun i j hij ↦ by
          have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
          have := i.isLt; have := j.isLt; have hmod : j.val % q < q := Nat.mod_lt j.val hq
          dsimp only [G_std, d, Matrix.of_apply]; split_ifs <;> simp <;> omega,
        fun i c hc ↦ by
          have hlt : (d i).val < c.val := hc
          have := i.isLt; have := c.isLt; have hmod : i.val % q < q := Nat.mod_lt i.val hq
          dsimp only [G_std, d, Matrix.of_apply] at hlt ⊢; split_ifs <;> simp <;> omega⟩
    have hrow_rel : ∀ (r : Fin (m + m)) (c : Fin s),
        G r c = G_std r c +
          if hqr : r.val < m ∧ q ≤ r.val then G_std ⟨r.val - q, by omega⟩ c else 0 := by
      intro r c
      dsimp only [G, G_std, Matrix.of_apply]
      by_cases hrm : r.val < m
      · by_cases hqr : q ≤ r.val
        · have hsubm : r.val - q < m := by omega
          have hmod : (r.val - q) % q = r.val % q := (Nat.mod_eq_sub_mod hqr).symm
          have hmodlt : r.val % q < q := Nat.mod_lt r.val hq
          simp only [hrm, hqr, and_self, ↓reduceIte, ↓reduceDIte, hsubm, hmod]
          split_ifs <;> first | rfl | (exfalso; omega)
        · simp [hrm, hqr, Nat.mod_eq_of_lt (by omega : r.val < q)]
      · simp [hrm]
    have hcode_eq : blockCode (oneRowBlockMatrix G_std) = blockCode (oneRowBlockMatrix G) := by
      apply le_antisymm
      · intro v hv
        obtain ⟨a, ha⟩ := (mem_blockCode_oneRow_iff G_std v).mp hv
        have hrow_in : ∀ (n : ℕ) (hn : n < m + m),
            (Matrix.of fun _ c ↦ G_std ⟨n, hn⟩ c) ∈ blockCode (oneRowBlockMatrix G) := by
          intro n
          induction n using Nat.strong_induction_on with
          | ind n ih =>
            intro hn
            by_cases hqr : n < m ∧ q ≤ n
            · obtain ⟨b, hb⟩ :=
                (mem_blockCode_oneRow_iff G _).mp (ih (n - q) (by omega) (by omega))
              have hbc := hb
              rw [mem_blockCode_oneRow_iff]
              refine ⟨b + Pi.single ⟨n, hn⟩ 1, fun c ↦ ?_⟩
              have hbc' := hbc c
              simp only [Matrix.vecMul, dotProduct, Pi.add_apply, Matrix.of_apply, add_mul,
                Finset.sum_add_distrib] at hbc' ⊢
              rw [hbc', sum_fin_eq_of_unique _ ⟨n, hn⟩ (fun i hi ↦ by simp [Pi.single_eq_of_ne hi]),
                Pi.single_eq_same, one_mul, hrow_rel ⟨n, hn⟩ c]
              simp only [hqr, and_self, ↓reduceDIte]
              rw [add_left_comm, zmod2_add_self, add_zero]
            · rw [mem_blockCode_oneRow_iff]
              refine ⟨Pi.single ⟨n, hn⟩ 1, fun c ↦ ?_⟩
              simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
              rw [sum_fin_eq_of_unique _ ⟨n, hn⟩ (fun i hi ↦ by simp [Pi.single_eq_of_ne hi]),
                Pi.single_eq_same, one_mul, hrow_rel ⟨n, hn⟩ c,
                dite_eq_right_iff.mpr fun h ↦ absurd h hqr, add_zero]
        have hv' : v = ∑ r : Fin (m + m), a r • (Matrix.of fun _ c ↦ G_std r c) := by
          ext i c; fin_cases i
          simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
          exact (ha c).symm
        rw [hv']
        exact Submodule.sum_mem _ fun (r : Fin (m + m)) _ ↦
          Submodule.smul_mem _ _ (hrow_in r.val r.isLt)
      · intro v hv
        obtain ⟨a, ha⟩ := (mem_blockCode_oneRow_iff G v).mp hv
        rw [mem_blockCode_oneRow_iff]
        refine ⟨fun i ↦ a i + (if hi : i.val + q < m then a ⟨i.val + q, by omega⟩ else 0),
          fun c ↦ ?_⟩
        rw [← ha c]
        simp only [Matrix.vecMul, dotProduct, hrow_rel, add_mul, mul_add, Finset.sum_add_distrib]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun i : Fin (m + m) ↦ i.val + q < m),
          ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun r : Fin (m + m) ↦ r.val < m ∧ q ≤ r.val)]
        have hzero1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + m) ↦ ¬i.val + q < m),
            (if hi : i.val + q < m then a ⟨i.val + q, by omega⟩ else 0) * G_std i c = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
        have hzero2 : ∑ r ∈ Finset.univ.filter (fun r : Fin (m + m) ↦ ¬(r.val < m ∧ q ≤ r.val)),
            a r * (if hqr : r.val < m ∧ q ≤ r.val then G_std ⟨r.val - q, by omega⟩ c else 0) = 0 :=
          Finset.sum_eq_zero fun r hr ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; simp [hr]
        rw [hzero1, hzero2, add_zero, add_zero]
        refine Finset.sum_nbij
          (fun i : Fin (m + m) ↦ (⟨(i.val + q) % (m + m), Nat.mod_lt _ (by omega)⟩ : Fin (m + m)))
          (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun r hr ↦ ?_) (fun i hi ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          have hv := congrArg Fin.val h; dsimp at hv
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
          exact Fin.ext (by omega)
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          refine ⟨⟨r.val - q, by omega⟩, ?_, Fin.ext (by
            dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hqr : i.val + q < m ∧ q ≤ i.val + q := ⟨hi, by omega⟩
          have hmod : (i.val + q) % (m + m) = i.val + q := Nat.mod_eq_of_lt (by omega)
          simp [hi, hqr, hmod]
    set M := G * circMatrix G
    have hM_anti : ∀ r j : Fin (m + m),
        (r.val + j.val = (m + m) - 1 → M r j = 1) ∧
        ((m + m) - 1 < r.val + j.val → M r j = 0) := by
      intro r j
      have hrlt : r.val < m + m := r.isLt; have hjlt : j.val < m + m := j.isLt
      constructor
      · intro heq
        simp only [M, Matrix.mul_apply, circMatrix_apply, G, Matrix.of_apply]
        by_cases hrm : r.val < m
        · rw [sum_fin_eq_of_unique _ ⟨r.val, by omega⟩ (fun c hc ↦ by
            have : c.val ≠ r.val := fun h ↦ hc (Fin.ext h); have := c.isLt
            simp only [Fin.val_rev]; dsimp only [q]; split_ifs <;> simp <;> omega)]
          have hrev_eq : Fin.rev (⟨r.val, by omega⟩ : Fin s) = ⟨q + j.val, by omega⟩ :=
            Fin.ext (by
              simp only [Fin.val_rev]; change s - (r.val + 1) = (s - (m + m)) + j.val; omega)
          rw [hrev_eq]; dsimp only [q]; split_ifs <;> simp <;> omega
        · rw [sum_fin_eq_of_unique _ ⟨q + r.val, by omega⟩ (fun c hc ↦ by
            have : c.val ≠ q + r.val := fun h ↦ hc (Fin.ext h); have := c.isLt
            simp only [Fin.val_rev]; dsimp only [q]; split_ifs <;> simp)]
          have hrev_eq : Fin.rev (⟨q + r.val, by omega⟩ : Fin s) = ⟨j.val, by omega⟩ :=
            Fin.ext (by
              simp only [Fin.val_rev]
              change s - ((s - (m + m)) + r.val + 1) = j.val
              omega)
          have hj : j.val < m := by omega
          rw [hrev_eq]; simp [hrm, hj]
      · intro hgt
        simp only [M, Matrix.mul_apply, circMatrix_apply, G, Matrix.of_apply]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have := c.isLt; simp only [Fin.val_rev]; dsimp only [q]; split_ifs <;> simp <;> omega
    have hinj : ∀ x : Fin (m + m) → ZMod 2, M *ᵥ x = 0 → x = 0 := by
      intro x hx; ext j
      induction hj : j.val using Nat.strong_induction_on generalizing j with
      | ind n ih =>
        set r : Fin (m + m) := ⟨(m + m) - 1 - j.val, by omega⟩
        have hr := congrFun hx r; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr
        rw [sum_fin_eq_of_unique _ j (fun c hcj ↦ by
          by_cases hlt : c.val < j.val
          · simp [ih c.val (hj ▸ hlt) c rfl]
          · have hcne : c.val ≠ j.val := fun h ↦ hcj (Fin.ext h)
            rw [(hM_anti r c).2 (by dsimp only [r]; omega), zero_mul])] at hr
        rw [(hM_anti r j).1 (by dsimp only [r]; omega), one_mul] at hr; exact hr
    have hu : IsUnit (oneRowBlockMatrix G * daggerMatrix (oneRowBlockMatrix G)) := by
      rw [oneRowBlockMatrix_mul_daggerMatrix]
      exact isUnit_of_mulVec_eq_zero M hinj
    have hlcd := ((isUnit_mul_daggerMatrix_iff (oneRowBlockMatrix G)).mp hu).2
    rw [← hcode_eq] at hlcd
    refine ⟨blockCode (oneRowBlockMatrix G_std), hG_std.finrank_blockCode, hlcd,
      hG_std.isNRTMDS_blockCode (by omega) hks fun _ ↦ rfl⟩

/-- **Theorem 6** (distance formula): for every even `k ≥ 2` and `s ≥ k`,
`LCD[1 × s, k] = s - k + 1`. -/
theorem maxNRTLCDDist_one_even_k {s k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) (hks : k ≤ s) :
    maxNRTLCDDist 1 s k = s - k + 1 := by
  apply le_antisymm
  · simpa using maxNRTLCDDist_le_singleton (n := 1) (s := s) (k := k) (by omega)
  · obtain ⟨C, hdim, hlcd, _, hmds⟩ := exists_nrtMDS_nrtLCD_one_even_k hk hk2 hks
    refine le_maxNRTLCDDist_of_exists ⟨C, hdim, hlcd, ?_⟩
    omega

end Theorem6

/-! ### 9. NRT-MDS NRT-LCD codes for odd `s` and odd `k` (Theorem 7) -/

section Theorem7

/-- **Theorem 7**: for odd `s` and odd `k` with `k ≤ s`, there
exists a binary NRT-MDS `[1 × s, k]` NRT-LCD code. -/
theorem exists_nrtMDS_nrtLCD_one_odd_s_odd_k {s k : ℕ}
    (hs : Odd s) (hk : Odd k) (hks : k ≤ s) :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin 1) (Fin s) (ZMod 2)),
      Module.finrank (ZMod 2) C = k ∧ IsNRTLCD C ∧ IsNRTMDS C := by
  have hk1 : 1 ≤ k := hk.pos
  by_cases hk_eq_1 : k = 1
  · subst hk_eq_1
    have h1 := maxNRTLCDDist_one_odd_one hs
    have hex : ∃ C : Submodule (ZMod 2) (Matrix (Fin 1) (Fin s) (ZMod 2)),
        Module.finrank (ZMod 2) C = 1 ∧ IsNRTLCD C := by
      by_contra hno
      have h0 := maxNRTLCDDist_eq_zero_of_not_exists hno
      obtain ⟨m, rfl⟩ := hs
      omega
    obtain ⟨C, hdim, hlcd, hd⟩ := exists_code_attaining_maxNRTLCDDist hex
    have hC : C ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim
      omega
    exact ⟨C, hdim, hlcd, hC, by omega⟩
  · by_cases hsk : s = k
    · subst hsk
      exact ⟨⊤, finrank_top_oneRow s, isNRTLCD_top 1 s, isNRTMDS_top_oneRow hk1⟩
    · by_cases hlarge : 2 * k + 1 ≤ s
      · obtain ⟨m, rfl⟩ := hs
        obtain ⟨t, rfl⟩ := hk
        have ht1 : 1 ≤ t := by omega
        have htm : 2 * t + 1 ≤ m := by omega
        let G : Matrix (Fin (2 * t + 1)) (Fin (2 * m + 1)) (ZMod 2) :=
          Matrix.of fun r c ↦
            if r.val = 0 then (if c.val = m ∨ c.val = 2 * m - 2 * t then 1 else 0)
            else if r.val ≤ t then
              (if c.val = r.val - 1 ∨ c.val = 2 * m - 2 * t + r.val then 1 else 0)
            else (if c.val = 2 * m - 2 * t + r.val then 1 else 0)
        let d : Fin (2 * t + 1) → Fin (2 * m + 1) :=
          fun r ↦ ⟨2 * m - 2 * t + r.val, by omega⟩
        have hG_val : ∀ (u : Fin (2 * t + 1)) (c : Fin (2 * m + 1)),
            G u c = if (u.val = 0 ∧ (c.val = m ∨ c.val = 2 * m - 2 * t)) ∨
              (1 ≤ u.val ∧ u.val ≤ t ∧ (c.val = u.val - 1 ∨ c.val = 2 * m - 2 * t + u.val)) ∨
              (t + 1 ≤ u.val ∧ c.val = 2 * m - 2 * t + u.val) then 1 else 0 := by
          intro u c
          simp only [G, Matrix.of_apply]
          by_cases hu0 : u.val = 0
          · simp [hu0]
          · by_cases hut : u.val ≤ t
            · have hu1 : 1 ≤ u.val := by omega
              have hu_not : ¬(t + 1 ≤ u.val) := by omega
              simp [hu0, hut, hu1, hu_not]
            · have hu_gt : t + 1 ≤ u.val := by omega
              simp [hu0, hut, hu_gt]
        have hG : IsStandardFormGen G d := by
          refine ⟨fun i j hij ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij _),
            fun i ↦ by
              have := i.isLt
              rw [hG_val]; dsimp only [d]
              by_cases hi0 : i.val = 0 <;> by_cases hit : i.val ≤ t <;> simp_all,
            fun i j hij ↦ by
              have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
              have := i.isLt
              have := j.isLt
              rw [hG_val]; dsimp only [d]
              by_cases hj0 : j.val = 0 <;> by_cases hjt : j.val ≤ t <;> simp_all <;> omega,
            fun i c hc ↦ by
              have := i.isLt
              have := c.isLt
              rw [hG_val]; dsimp only [d] at hc
              by_cases hi0 : i.val = 0 <;> by_cases hit : i.val ≤ t <;> simp_all <;> omega⟩
        set M := G * circMatrix G
        have hM_entry : ∀ r j : Fin (2 * t + 1),
            M r j = if r.val = 0 then (if j.val = 0 then 1 else 0)
              else (if r.val + j.val = 2 * t + 1 then 1 else 0) := by
          intro r j
          have hrlt : r.val < 2 * t + 1 := r.isLt
          have hjlt : j.val < 2 * t + 1 := j.isLt
          simp only [M, Matrix.mul_apply, circMatrix_apply]
          by_cases hr0 : r.val = 0
          · have hGr : ∀ c : Fin (2 * m + 1),
                G r c = if c.val = m ∨ c.val = 2 * m - 2 * t then 1 else 0 := by
              intro c; simp only [G, Matrix.of_apply, hr0, ↓reduceIte]
            rw [sum_fin_eq_of_unique _ ⟨m, by omega⟩ (fun c hc ↦ by
              have hcm : c.val ≠ m := fun h ↦ hc (Fin.ext h)
              have := c.isLt
              rw [hGr]
              by_cases hc2 : c.val = 2 * m - 2 * t
              · have hGj0 : G j (Fin.rev c) = 0 := by
                  rw [hG_val]; simp only [Fin.val_rev]
                  split_ifs <;> simp; omega
                rw [hGj0, mul_zero]
              · simp only [hcm, hc2, or_self, ↓reduceIte, zero_mul])]
            have hGm : G r ⟨m, by omega⟩ = 1 := by rw [hGr]; simp
            rw [hGm, one_mul, hG_val]
            simp only [hr0, ↓reduceIte, Fin.val_rev]
            split_ifs <;> simp <;> omega
          · by_cases hrt : r.val ≤ t
            · have hGr : ∀ c : Fin (2 * m + 1),
                  G r c = if c.val = r.val - 1 ∨ c.val = 2 * m - 2 * t + r.val then 1 else 0 := by
                intro c; simp only [G, Matrix.of_apply, hr0, hrt, ↓reduceIte]
              have hne : (⟨r.val - 1, by omega⟩ : Fin (2 * m + 1)) ≠
                  ⟨2 * m - 2 * t + r.val, by omega⟩ := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              rw [sum_fin_eq_of_pair _ ⟨r.val - 1, by omega⟩
                ⟨2 * m - 2 * t + r.val, by omega⟩ hne (fun c hc1 hc2 ↦ by
                  have h1 : c.val ≠ r.val - 1 := fun h ↦ hc1 (Fin.ext h)
                  have h2 : c.val ≠ 2 * m - 2 * t + r.val := fun h ↦ hc2 (Fin.ext h)
                  rw [hGr]; simp only [h1, h2, or_self, ↓reduceIte, zero_mul])]
              have hG1 : G r ⟨r.val - 1, by omega⟩ = 1 := by rw [hGr]; simp
              have hG2 : G r ⟨2 * m - 2 * t + r.val, by omega⟩ = 1 := by rw [hGr]; simp
              rw [hG1, hG2, one_mul, one_mul, hG_val, hG_val]
              simp only [hr0, ↓reduceIte, Fin.val_rev]
              split_ifs <;> (try simp) <;> omega
            · have hGr : ∀ c : Fin (2 * m + 1),
                  G r c = if c.val = 2 * m - 2 * t + r.val then 1 else 0 := by
                intro c; simp only [G, Matrix.of_apply, hr0, hrt, ↓reduceIte]
              rw [sum_fin_eq_of_unique _ ⟨2 * m - 2 * t + r.val, by omega⟩ (fun c hc ↦ by
                have h1 : c.val ≠ 2 * m - 2 * t + r.val := fun h ↦ hc (Fin.ext h)
                rw [hGr]; simp only [h1, ↓reduceIte, zero_mul])]
              have hG1 : G r ⟨2 * m - 2 * t + r.val, by omega⟩ = 1 := by rw [hGr]; simp
              rw [hG1, one_mul, hG_val]
              simp only [hr0, ↓reduceIte, Fin.val_rev]
              split_ifs <;> simp <;> omega
        have hMM : M * M = 1 := by
          ext r j
          have hrlt : r.val < 2 * t + 1 := r.isLt; have hjlt : j.val < 2 * t + 1 := j.isLt
          simp only [Matrix.mul_apply, hM_entry]
          by_cases hr0 : r.val = 0
          · rw [sum_fin_eq_of_unique _ ⟨0, by omega⟩ (fun l hl ↦ by
              have : l.val ≠ 0 := fun h ↦ hl (Fin.ext h); simp [hr0, this])]
            by_cases hj0 : j.val = 0
            · have heq : r = j := Fin.ext (hr0.trans hj0.symm); subst heq; simp [hr0]
            · have hne : r ≠ j := fun h ↦ hj0 (congrArg Fin.val h ▸ hr0)
              simp [hr0, hj0, Matrix.one_apply_ne hne]
          · set l₀ : Fin (2 * t + 1) := ⟨2 * t + 1 - r.val, by omega⟩
            rw [sum_fin_eq_of_unique _ l₀ (fun l hl ↦ by
              have : r.val + l.val ≠ 2 * t + 1 := fun heq ↦ hl (Fin.ext (by dsimp only [l₀]; omega))
              simp [hr0, this])]
            have hl₀0 : l₀.val ≠ 0 := by dsimp only [l₀]; omega
            by_cases hrj : r = j
            · subst hrj; simp [hr0, hl₀0, l₀]
            · have hval_ne : r.val ≠ j.val := fun h ↦ hrj (Fin.ext h)
              simp only [hr0, hl₀0, Matrix.one_apply_ne hrj]; dsimp only [l₀]
              split_ifs <;> simp <;> omega
        have hu : IsUnit (oneRowBlockMatrix G * daggerMatrix (oneRowBlockMatrix G)) := by
          rw [oneRowBlockMatrix_mul_daggerMatrix]; exact isUnit_of_sq_eq_one M hMM
        have hlcd := ((isUnit_mul_daggerMatrix_iff (oneRowBlockMatrix G)).mp hu).2
        refine ⟨blockCode (oneRowBlockMatrix G), hG.finrank_blockCode, hlcd,
          hG.isNRTMDS_blockCode (by omega) hks fun _ ↦ by dsimp only [d]; omega⟩
      · have heven_sub : Even (s - k) := by
          obtain ⟨a, rfl⟩ := hs; obtain ⟨b, rfl⟩ := hk; exact ⟨a - b, by omega⟩
        have hsub2 : 2 ≤ s - k := by obtain ⟨c, hc⟩ := heven_sub; omega
        obtain ⟨D, hdimD, hlcdD, hmdsD⟩ :=
          exists_nrtMDS_nrtLCD_one_even_k heven_sub hsub2 (by omega : s - k ≤ s)
        have hdual_dim := finrank_add_finrank_nrtDual D
        simp only [one_mul] at hdual_dim
        exact ⟨nrtDual D, by omega, (isNRTLCD_nrtDual_iff D).mpr hlcdD,
          (isNRTMDS_one_row_nrtDual_iff (by omega) (by omega)).mpr hmdsD⟩

/-- **Theorem 7** (distance formula): for odd `s` and odd `k` with `k ≤ s`,
`LCD[1 × s, k] = s - k + 1`. -/
theorem maxNRTLCDDist_one_odd_s_odd_k {s k : ℕ}
    (hs : Odd s) (hk : Odd k) (hks : k ≤ s) :
    maxNRTLCDDist 1 s k = s - k + 1 := by
  apply le_antisymm
  · simpa using maxNRTLCDDist_le_singleton (n := 1) (s := s) (k := k) hk.pos
  · obtain ⟨C, hdim, hlcd, _, hmds⟩ := exists_nrtMDS_nrtLCD_one_odd_s_odd_k hs hk hks
    exact le_maxNRTLCDDist_of_exists ⟨C, hdim, hlcd, by omega⟩
end Theorem7
end Papers.arxiv_2302_02037
