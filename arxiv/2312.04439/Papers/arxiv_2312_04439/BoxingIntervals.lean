module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali, Weihao Yan, "On power
   monoids and their automorphisms", arXiv:2312.04439, https://arxiv.org/abs/2312.04439, DOI:
   https://doi.org/10.1016/j.jcta.2024.105961. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.BoxingDimension
public import Papers.arxiv_2312_04439.ThreeSets

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boxing Dimension and Interval Decomposition Lemmas on `𝒫_{fin,0}(ℕ)` (`arXiv:2312.04439`)

This module bridges `PaperLib.Combinatorics.Additive.BoxingDimension` to the canonical carrier
`ReducedFinAddPowerMonoid ℕ` (`sect_2.tex:311–325`, `Remark \ref{rem:boxing-dim}`) and establishes
the ordered interval decomposition and interval-merging bounds used in the inductive proof of
Theorem `thm:main` (`sect_2.tex:337–467`):

1. **Boxing dimension on `𝒫_{fin,0}(ℕ)` (`boxingDimNat`)**: bridge to `Set.boxingDim` and
   `Finset.boxingDim`, positivity (`1 ≤ boxingDimNat X`), characterization of `boxingDimNat X = 1`
   (`X = natIcc (natMax X)`), invariance under `reversion`, and unique ordered natural-interval
   decompositions (`exists_ordered_nat_intervals`).
2. **Interval-merging and tail-absorption bounds**:
   - `add_natIcc_boxingDimNat_le` and `add_natIcc_merge_boxingDimNat_le`: shifting by `⟦0, d⟧`
     never increases boxing dimension, and shifting by the exact gap width merges two adjacent
     intervals (`Case 1`, `sect_2.tex:357–384`).
   - `add_natTwoInterval_mem_iff`, `union_natTwoInterval_tail_boxingDimNat_le`, `caseB2_elim`, and
     `reversion_first_hi_eq`: adding `{0} ∪ ⟦c, b⟧` collapses a tail of intervals into a single
     block (`Case 2`, `sect_2.tex:387–467`), handling all first-difference endpoint orderings.

## Main declarations

* `Papers.«arxiv-2312.04439».boxingDimNat`, `Papers.«arxiv-2312.04439».boxingDimNat_def`,
  `Papers.«arxiv-2312.04439».coe_boxingDimNat`, `Papers.«arxiv-2312.04439».boxingDimNat_pos`,
  `Papers.«arxiv-2312.04439».boxingDimNat_zero`, `Papers.«arxiv-2312.04439».boxingDimNat_natIcc`,
  `Papers.«arxiv-2312.04439».boxingDimNat_eq_one_iff`,
  `Papers.«arxiv-2312.04439».boxingDimNat_reversion`
* `Papers.«arxiv-2312.04439».boxingDimNat_le_of_cover`,
  `Papers.«arxiv-2312.04439».exists_ordered_nat_intervals`,
  `Papers.«arxiv-2312.04439».sep_intervals_mono_all`
* `Papers.«arxiv-2312.04439».add_natIcc_boxingDimNat_le`,
  `Papers.«arxiv-2312.04439».add_natIcc_merge_boxingDimNat_le`,
  `Papers.«arxiv-2312.04439».add_natTwoInterval_mem_iff`,
  `Papers.«arxiv-2312.04439».union_natTwoInterval_tail_boxingDimNat_le`,
  `Papers.«arxiv-2312.04439».caseB2_elim`,
  `Papers.«arxiv-2312.04439».reversion_first_hi_eq`

## Source correspondence (`arXiv:2312.04439`)

* `sect_2.tex:311–325` (`\label{rem:boxing-dim}`): `boxingDimNat`, `boxingDimNat_eq_one_iff`,
  `boxingDimNat_reversion`.
* `sect_2.tex:337–467` (decomposition and sumset steps in `\label{thm:main}`):
  `exists_ordered_nat_intervals`, `add_natIcc_merge_boxingDimNat_le`,
  `union_natTwoInterval_tail_boxingDimNat_le`, `caseB2_elim`, `reversion_first_hi_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2312_04439

open ReducedFinAddPowerMonoid
open scoped Pointwise

/-! ### 1. Boxing dimension and ordered interval covers on `𝒫_{fin,0}(ℕ)` -/

section BoxingDimNat

/-- The boxing dimension of `X : ReducedFinAddPowerMonoid ℕ`, embedded into `ℤ`. -/
noncomputable def boxingDimNat (X : ReducedFinAddPowerMonoid ℕ) : ℕ :=
  ((toFinset X).image (Nat.cast : ℕ → ℤ)).boxingDim

/-- Definitional unfolding of `boxingDimNat`. -/
lemma boxingDimNat_def (X : ReducedFinAddPowerMonoid ℕ) :
    boxingDimNat X = ((toFinset X).image (Nat.cast : ℕ → ℤ)).boxingDim := rfl

private lemma coe_image_cast_eq (X : ReducedFinAddPowerMonoid ℕ) :
    (((toFinset X).image (Nat.cast : ℕ → ℤ) : Finset ℤ) : Set ℤ) =
      (Nat.cast : ℕ → ℤ) '' (X : Set ℕ) := by
  ext z
  simp

lemma coe_boxingDimNat (X : ReducedFinAddPowerMonoid ℕ) :
    (boxingDimNat X : ℕ∞) = Set.boxingDim ((Nat.cast : ℕ → ℤ) '' (X : Set ℕ)) := by
  rw [boxingDimNat_def, Finset.coe_boxingDim, coe_image_cast_eq]

lemma boxingDimNat_pos (X : ReducedFinAddPowerMonoid ℕ) : 1 ≤ boxingDimNat X := by
  by_contra hlt
  have h0 : boxingDimNat X = 0 := by omega
  have hemp : (toFinset X).image (Nat.cast : ℕ → ℤ) = ∅ := Finset.boxingDim_eq_zero_iff.mp h0
  have hmem : (0 : ℤ) ∈ (toFinset X).image (Nat.cast : ℕ → ℤ) :=
    Finset.mem_image.mpr ⟨0, zero_mem_toFinset X, rfl⟩
  rw [hemp] at hmem
  exact Finset.notMem_empty 0 hmem

@[simp, grind =]
lemma boxingDimNat_zero : boxingDimNat (0 : ReducedFinAddPowerMonoid ℕ) = 1 := by
  rw [boxingDimNat_def, Finset.boxingDim_eq_one_iff]
  refine ⟨0, 0, le_rfl, ?_⟩
  ext z
  simp

@[simp, grind =]
lemma boxingDimNat_natIcc (b : ℕ) : boxingDimNat (natIcc b) = 1 := by
  rw [boxingDimNat_def, Finset.boxingDim_eq_one_iff]
  refine ⟨0, b, Int.natCast_nonneg b, ?_⟩
  ext z
  simp only [Finset.mem_image, mem_toFinset, mem_natIcc, Finset.mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Int.natCast_nonneg x, Int.ofNat_le.mpr hx⟩
  · rintro ⟨h0, hzb⟩
    refine ⟨z.toNat, ?_, Int.toNat_of_nonneg h0⟩
    omega

lemma boxingDimNat_eq_one_iff (X : ReducedFinAddPowerMonoid ℕ) :
    boxingDimNat X = 1 ↔ X = natIcc (natMax X) := by
  constructor
  · intro h
    rw [boxingDimNat_def, Finset.boxingDim_eq_one_iff] at h
    obtain ⟨a, b, hab, heq⟩ := h
    have ha0 : a ≤ 0 := by
      have h0 : (0 : ℤ) ∈ Finset.Icc a b :=
        heq ▸ Finset.mem_image.mpr ⟨0, zero_mem_toFinset X, rfl⟩
      exact (Finset.mem_Icc.mp h0).1
    have h0a : 0 ≤ a := by
      have ha_mem : a ∈ (toFinset X).image (Nat.cast : ℕ → ℤ) :=
        heq.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha_mem
      exact Int.natCast_nonneg x
    have ha_eq : a = 0 := le_antisymm ha0 h0a
    subst ha_eq
    have hb_eq : b = (natMax X : ℤ) := by
      apply le_antisymm
      · have hb_mem : b ∈ (toFinset X).image (Nat.cast : ℕ → ℤ) :=
          heq.symm ▸ Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb_mem
        exact Int.ofNat_le.mpr (le_natMax (mem_toFinset.mp hx))
      · have hm : (natMax X : ℤ) ∈ Finset.Icc (0 : ℤ) b :=
          heq ▸ Finset.mem_image.mpr ⟨natMax X, mem_toFinset.mpr (natMax_mem X), rfl⟩
        exact (Finset.mem_Icc.mp hm).2
    subst hb_eq
    ext x
    rw [mem_natIcc]
    have hmem : (x : ℤ) ∈ (toFinset X).image (Nat.cast : ℕ → ℤ) ↔
        (x : ℤ) ∈ Finset.Icc (0 : ℤ) (natMax X : ℤ) := by rw [heq]
    simp only [Finset.mem_image, mem_toFinset, Nat.cast_inj, exists_eq_right, Finset.mem_Icc,
      Int.natCast_nonneg, Int.ofNat_le, true_and] at hmem
    exact hmem
  · intro h
    rw [h]
    exact boxingDimNat_natIcc (natMax X)

@[simp, grind =]
lemma boxingDimNat_reversion (X : ReducedFinAddPowerMonoid ℕ) :
    boxingDimNat (reversion X) = boxingDimNat X := by
  rw [← Nat.cast_inj (R := ℕ∞), coe_boxingDimNat, coe_boxingDimNat]
  have himg : ((Nat.cast : ℕ → ℤ) '' ((reversion X : ReducedFinAddPowerMonoid ℕ) : Set ℕ)) =
      (fun x : ℤ ↦ (natMax X : ℤ) + x) '' (-((Nat.cast : ℕ → ℤ) '' (X : Set ℕ))) := by
    ext z
    simp only [Set.mem_image, SetLike.mem_coe, mem_reversion, Set.mem_neg]
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      have hx_le := le_natMax hx
      refine ⟨-(x : ℤ), ⟨x, hx, by simp⟩, ?_⟩
      omega
    · rintro ⟨w, ⟨x, hx, hxw⟩, rfl⟩
      have hx_le := le_natMax hx
      refine ⟨natMax X - x, ⟨x, hx, rfl⟩, ?_⟩
      omega
  rw [himg, Set.boxingDim_image_add_left, Set.boxingDim_neg]

lemma boxingDimNat_le_of_cover {S : ReducedFinAddPowerMonoid ℕ} {k : ℕ}
    (lo hi : Fin k → ℕ)
    (hcov : ∀ x : ℕ, x ∈ S ↔ ∃ i : Fin k, lo i ≤ x ∧ x ≤ hi i) :
    boxingDimNat S ≤ k := by
  rw [← Nat.cast_le (α := ℕ∞), coe_boxingDimNat, Set.boxingDim_le_iff]
  refine ⟨fun i ↦ Set.Icc (lo i : ℤ) (hi i : ℤ), fun _ ↦ Set.ordConnected_Icc, ?_⟩
  ext z
  simp only [Set.mem_image, SetLike.mem_coe, Set.mem_iUnion, Set.mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hlo, hhi⟩ := (hcov x).mp hx
    exact ⟨i, Int.ofNat_le.mpr hlo, Int.ofNat_le.mpr hhi⟩
  · rintro ⟨i, hlo, hhi⟩
    have hz0 : (0 : ℤ) ≤ z := (Int.natCast_nonneg (lo i)).trans hlo
    refine ⟨z.toNat, (hcov z.toNat).mpr ⟨i, ?_, ?_⟩, Int.toNat_of_nonneg hz0⟩ <;> omega

lemma sep_intervals_mono_all {m : ℕ} {lo hi : Fin (m + 1) → ℕ}
    (hle : ∀ i, lo i ≤ hi i) (hsep : ∀ i : Fin m, hi i.castSucc + 2 ≤ lo i.succ)
    {a b : Fin (m + 1)} (hab : a < b) : hi a + 2 ≤ lo b := by
  have hstep : ∀ d : ℕ, ∀ x y : Fin (m + 1), y.1 = x.1 + 1 + d → hi x + 2 ≤ lo y := by
    intro d
    induction d with
    | zero =>
      intro x y hxy
      have hx_lt : x.1 < m := by have := y.isLt; omega
      have h1 := hsep ⟨x.1, hx_lt⟩
      have hx_eq : (⟨x.1, hx_lt⟩ : Fin m).castSucc = x := Fin.ext rfl
      have hy_eq : (⟨x.1, hx_lt⟩ : Fin m).succ = y := Fin.ext (by simpa using hxy.symm)
      rwa [hx_eq, hy_eq] at h1
    | succ d ih =>
      intro x y hxy
      have hy_lt : y.1 < m + 1 := y.isLt
      have hz_lt : x.1 + 1 + d < m := by omega
      let z : Fin (m + 1) := ⟨x.1 + 1 + d, by omega⟩
      have h1 := ih x z rfl
      have h2 := hsep ⟨x.1 + 1 + d, hz_lt⟩
      have hz_eq : (⟨x.1 + 1 + d, hz_lt⟩ : Fin m).castSucc = z := Fin.ext rfl
      have hy_eq : (⟨x.1 + 1 + d, hz_lt⟩ : Fin m).succ = y := Fin.ext (by dsimp; omega)
      rw [hz_eq, hy_eq] at h2
      have hlez := hle z
      omega
  exact hstep (b.1 - a.1 - 1) a b (by omega)

lemma exists_ordered_nat_intervals {X : ReducedFinAddPowerMonoid ℕ} {r : ℕ}
    (hr : boxingDimNat X = r + 1) :
    ∃ (lo hi : Fin (r + 1) → ℕ),
      (∀ i, lo i ≤ hi i) ∧
      (∀ i : Fin r, hi i.castSucc + 2 ≤ lo i.succ) ∧
      lo 0 = 0 ∧
      hi (Fin.last r) = natMax X ∧
      (∀ x : ℕ, x ∈ X ↔ ∃ i, lo i ≤ x ∧ x ≤ hi i) := by
  obtain ⟨⟨loZ, hiZ⟩, ⟨hleZ, hsepZ, hcovZ⟩, -⟩ :=
    Finset.existsUnique_ordered_intervals_of_boxingDim_eq hr
  dsimp only at hleZ hsepZ hcovZ
  have hloZ_nn : ∀ i : Fin (r + 1), 0 ≤ loZ i := by
    intro i
    have hmem : loZ i ∈ (toFinset X).image (Nat.cast : ℕ → ℤ) := by
      rw [hcovZ, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, Finset.mem_Icc.mpr ⟨le_rfl, hleZ i⟩⟩
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hmem
    omega
  let lo : Fin (r + 1) → ℕ := fun i ↦ (loZ i).toNat
  let hi : Fin (r + 1) → ℕ := fun i ↦ (hiZ i).toNat
  have hlo_cast : ∀ i, (lo i : ℤ) = loZ i := fun i ↦ Int.toNat_of_nonneg (hloZ_nn i)
  have hhi_cast : ∀ i, (hi i : ℤ) = hiZ i :=
    fun i ↦ Int.toNat_of_nonneg ((hloZ_nn i).trans (hleZ i))
  have hle : ∀ i, lo i ≤ hi i := fun i ↦ by
    have := hleZ i
    rw [← hlo_cast i, ← hhi_cast i] at this
    exact Int.ofNat_le.mp this
  have hsep : ∀ i : Fin r, hi i.castSucc + 2 ≤ lo i.succ := fun i ↦ by
    have := hsepZ i
    rw [← hhi_cast i.castSucc, ← hlo_cast i.succ] at this
    omega
  have hcov : ∀ x : ℕ, x ∈ X ↔ ∃ i, lo i ≤ x ∧ x ≤ hi i := by
    intro x
    have hm : (x : ℤ) ∈ (toFinset X).image (Nat.cast : ℕ → ℤ) ↔
        ∃ i, loZ i ≤ (x : ℤ) ∧ (x : ℤ) ≤ hiZ i := by
      rw [hcovZ, Finset.mem_biUnion]
      simp only [Finset.mem_univ, true_and, Finset.mem_Icc]
    simp only [Finset.mem_image, mem_toFinset, Nat.cast_inj, exists_eq_right] at hm
    rw [hm]
    refine exists_congr fun i ↦ ?_
    rw [← hlo_cast i, ← hhi_cast i]
    omega
  have hlo0 : lo 0 = 0 := by
    obtain ⟨i, hli, _⟩ := (hcov 0).mp X.zero_mem
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have : i = 0 := Fin.ext hi0
      rw [← this]; omega
    · have h0lt : (0 : Fin (r + 1)) < i := Fin.mk_lt_mk.mpr hipos
      have := sep_intervals_mono_all hle hsep h0lt
      have hle0 := hle 0
      omega
  have hhi_last : hi (Fin.last r) = natMax X := by
    have hmem_last : hi (Fin.last r) ∈ X := (hcov _).mpr ⟨Fin.last r, hle _, le_rfl⟩
    apply le_antisymm (le_natMax hmem_last)
    obtain ⟨i, _, hhi_i⟩ := (hcov (natMax X)).mp (natMax_mem X)
    rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hilt
    · exact hhi_i
    · have := sep_intervals_mono_all hle hsep hilt
      have hlel := hle (Fin.last r)
      omega
  exact ⟨lo, hi, hle, hsep, hlo0, hhi_last, hcov⟩

end BoxingDimNat

/-! ### 2. Interval-merging and tail-absorption lemmas for `thm:main` -/

section IntervalMergingHelpers

lemma add_natIcc_boxingDimNat_le {A : ReducedFinAddPowerMonoid ℕ} {m : ℕ}
    (lo hi : Fin (m + 1) → ℕ) (hle : ∀ i, lo i ≤ hi i)
    (hcov : ∀ x, x ∈ A ↔ ∃ i, lo i ≤ x ∧ x ≤ hi i) (d : ℕ) :
    boxingDimNat (A + natIcc d) ≤ m + 1 := by
  refine boxingDimNat_le_of_cover lo (fun i ↦ hi i + d) fun z ↦ ?_
  constructor
  · intro hz
    obtain ⟨x, hx, t, ht, rfl⟩ := mem_add.mp hz
    rw [mem_natIcc] at ht
    obtain ⟨i, h1, h2⟩ := (hcov x).mp hx
    exact ⟨i, by omega, by omega⟩
  · rintro ⟨i, h1, h2⟩
    by_cases hzx : z ≤ hi i
    · exact mem_add.mpr ⟨z, (hcov z).mpr ⟨i, h1, hzx⟩, 0, (natIcc d).zero_mem, add_zero z⟩
    · exact mem_add.mpr ⟨hi i, (hcov _).mpr ⟨i, hle i, le_rfl⟩, z - hi i,
        mem_natIcc.mpr (by omega), by omega⟩

lemma add_natIcc_merge_boxingDimNat_le {A : ReducedFinAddPowerMonoid ℕ} {m : ℕ}
    (_hm : 1 ≤ m) (lo hi : Fin (m + 1) → ℕ) (hle : ∀ i, lo i ≤ hi i)
    (hcov : ∀ x, x ∈ A ↔ ∃ i, lo i ≤ x ∧ x ≤ hi i)
    (u : Fin (m + 1)) (hu : 1 ≤ u.1) (hgap : hi ⟨u.1 - 1, by omega⟩ + 2 ≤ lo u) :
    boxingDimNat (A + natIcc (lo u - hi ⟨u.1 - 1, by omega⟩ - 1)) ≤ m := by
  set uPrev : Fin (m + 1) := ⟨u.1 - 1, by omega⟩
  set d := lo u - hi uPrev - 1
  have hd_eq : hi uPrev + d = lo u - 1 := by omega
  let lo' : Fin m → ℕ := fun i ↦
    if i.1 < u.1 - 1 then lo ⟨i.1, by omega⟩
    else if i.1 = u.1 - 1 then lo uPrev
    else lo ⟨i.1 + 1, by omega⟩
  let hi' : Fin m → ℕ := fun i ↦
    if i.1 < u.1 - 1 then hi ⟨i.1, by omega⟩ + d
    else if i.1 = u.1 - 1 then hi u + d
    else hi ⟨i.1 + 1, by omega⟩ + d
  refine boxingDimNat_le_of_cover lo' hi' fun z ↦ ?_
  constructor
  · intro hz
    obtain ⟨x, hx, t, ht, rfl⟩ := mem_add.mp hz
    rw [mem_natIcc] at ht
    obtain ⟨j, hj1, hj2⟩ := (hcov x).mp hx
    by_cases hj_lt : j.1 < u.1 - 1
    · have hj_eq : (⟨j.1, by omega⟩ : Fin (m + 1)) = j := Fin.ext rfl
      refine ⟨⟨j.1, by omega⟩, ?_, ?_⟩
      · simp only [lo', hj_lt, ↓reduceIte, hj_eq]; omega
      · simp only [hi', hj_lt, ↓reduceIte, hj_eq]; omega
    · by_cases hj_prev : j.1 = u.1 - 1
      · have hj_eq : j = uPrev := Fin.ext hj_prev
        rw [hj_eq] at hj1 hj2
        have hnot : ¬ (u.1 - 1 < u.1 - 1) := by omega
        refine ⟨⟨u.1 - 1, by omega⟩, ?_, ?_⟩
        · simp only [lo', hnot, ↓reduceIte]; omega
        · simp only [hi', hnot, ↓reduceIte]; have := hle u; omega
      · by_cases hj_u : j = u
        · rw [hj_u] at hj1 hj2
          have hnot : ¬ (u.1 - 1 < u.1 - 1) := by omega
          refine ⟨⟨u.1 - 1, by omega⟩, ?_, ?_⟩
          · simp only [lo', hnot, ↓reduceIte]; have := hle uPrev; omega
          · simp only [hi', hnot, ↓reduceIte]; omega
        · have hj_gt : u.1 < j.1 := by
            have : j.1 ≠ u.1 := fun h ↦ hj_u (Fin.ext h)
            omega
          have hnot1 : ¬ (j.1 - 1 < u.1 - 1) := by omega
          have hnot2 : j.1 - 1 ≠ u.1 - 1 := by omega
          have heq : (⟨j.1 - 1 + 1, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp; omega)
          refine ⟨⟨j.1 - 1, by omega⟩, ?_, ?_⟩
          · simp only [lo', hnot1, hnot2, ↓reduceIte, heq]; omega
          · simp only [hi', hnot1, hnot2, ↓reduceIte, heq]; omega
  · rintro ⟨i, hi1, hi2⟩
    dsimp [lo', hi'] at hi1 hi2
    split_ifs at hi1 hi2 with hlt heq
    · by_cases hzx : z ≤ hi ⟨i.1, by omega⟩
      · exact mem_add.mpr ⟨z, (hcov z).mpr ⟨_, hi1, hzx⟩, 0, (natIcc d).zero_mem, add_zero z⟩
      · exact mem_add.mpr ⟨hi ⟨i.1, by omega⟩, (hcov _).mpr ⟨_, hle _, le_rfl⟩,
          z - hi ⟨i.1, by omega⟩, mem_natIcc.mpr (by omega), by omega⟩
    · by_cases hz1 : z ≤ hi uPrev
      · exact mem_add.mpr ⟨z, (hcov z).mpr ⟨uPrev, hi1, hz1⟩, 0, (natIcc d).zero_mem, add_zero z⟩
      · by_cases hz2 : z < lo u
        · exact mem_add.mpr ⟨hi uPrev, (hcov _).mpr ⟨uPrev, hle uPrev, le_rfl⟩,
            z - hi uPrev, mem_natIcc.mpr (by omega), by omega⟩
        · by_cases hz3 : z ≤ hi u
          · exact mem_add.mpr ⟨z, (hcov z).mpr ⟨u, by omega, hz3⟩, 0, (natIcc d).zero_mem,
              add_zero z⟩
          · exact mem_add.mpr ⟨hi u, (hcov _).mpr ⟨u, hle u, le_rfl⟩,
              z - hi u, mem_natIcc.mpr (by omega), by omega⟩
    · by_cases hzx : z ≤ hi ⟨i.1 + 1, by omega⟩
      · exact mem_add.mpr ⟨z, (hcov z).mpr ⟨_, hi1, hzx⟩, 0, (natIcc d).zero_mem, add_zero z⟩
      · exact mem_add.mpr ⟨hi ⟨i.1 + 1, by omega⟩, (hcov _).mpr ⟨_, hle _, le_rfl⟩,
          z - hi ⟨i.1 + 1, by omega⟩, mem_natIcc.mpr (by omega), by omega⟩

lemma add_natTwoInterval_mem_iff {A : ReducedFinAddPowerMonoid ℕ} {p c b : ℕ}
    (hc : 1 ≤ c) (hcb : c ≤ b) (hp_le : p ≤ natMax A)
    (hp_mem : ∀ x, p ≤ x → x ≤ natMax A → x ∈ A) (hpc : p + c ≤ b + 1) (z : ℕ) :
    z ∈ A + natTwoInterval c b ↔ z ∈ A ∨ z ∈ natTwoInterval c (natMax A + b) := by
  simp only [mem_add, mem_natTwoInterval]
  constructor
  · rintro ⟨x, hx, t, rfl | ⟨htc, htb⟩, rfl⟩
    · exact Or.inl (by simpa using hx)
    · have hxmax := le_natMax hx
      exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rintro (hzA | rfl | ⟨hcz, hzb⟩)
    · exact ⟨z, hzA, 0, Or.inl rfl, add_zero z⟩
    · exact ⟨0, A.zero_mem, 0, Or.inl rfl, rfl⟩
    · by_cases hzb1 : z ≤ b
      · exact ⟨0, A.zero_mem, z, Or.inr ⟨hcz, hzb1⟩, zero_add z⟩
      · by_cases hzb2 : z ≤ p + b
        · exact ⟨p, hp_mem p le_rfl hp_le, z - p, Or.inr ⟨by omega, by omega⟩, by omega⟩
        · exact ⟨z - b, hp_mem (z - b) (by omega) (by omega), b, Or.inr ⟨hcb, le_rfl⟩, by omega⟩

lemma union_natTwoInterval_tail_boxingDimNat_le {A : ReducedFinAddPowerMonoid ℕ} {m : ℕ}
    (lo hi : Fin (m + 1) → ℕ)
    (hcov : ∀ x, x ∈ A ↔ ∃ i, lo i ≤ x ∧ x ≤ hi i)
    (u : Fin (m + 1)) {c b : ℕ} (hlou : lo u ≤ c) (hc : c ≤ hi u + 1)
    (hlo_mono : ∀ i : Fin (m + 1), u ≤ i → lo u ≤ lo i)
    (hhi_le : ∀ i : Fin (m + 1), hi i ≤ natMax A)
    (hEq : ∀ z, z ∈ A + natTwoInterval c b ↔ z ∈ A ∨ z = 0 ∨ c ≤ z ∧ z ≤ natMax A + b) :
    boxingDimNat (A + natTwoInterval c b) ≤ u.1 + 1 := by
  let lo' : Fin (u.1 + 1) → ℕ := fun i ↦ if i.1 < u.1 then lo ⟨i.1, by omega⟩ else lo u
  let hi' : Fin (u.1 + 1) → ℕ := fun i ↦ if i.1 < u.1 then hi ⟨i.1, by omega⟩ else natMax A + b
  refine boxingDimNat_le_of_cover lo' hi' fun z ↦ ?_
  rw [hEq z]
  constructor
  · rintro (hzA | rfl | ⟨hcz, hzb⟩)
    · obtain ⟨j, hj1, hj2⟩ := (hcov z).mp hzA
      by_cases hju : j.1 < u.1
      · have hj_eq : (⟨j.1, by omega⟩ : Fin (m + 1)) = j := Fin.ext rfl
        refine ⟨⟨j.1, by omega⟩, ?_, ?_⟩
        · simp only [lo', hju, ↓reduceIte, hj_eq]; exact hj1
        · simp only [hi', hju, ↓reduceIte, hj_eq]; exact hj2
      · have huj : u ≤ j := Fin.mk_le_mk.mpr (by omega)
        have hlo_uj := hlo_mono j huj
        have hhi_j := hhi_le j
        refine ⟨⟨u.1, by omega⟩, ?_, ?_⟩
        · simp only [lo', lt_self_iff_false, ↓reduceIte]; omega
        · simp only [hi', lt_self_iff_false, ↓reduceIte]; omega
    · obtain ⟨j, hj1, hj2⟩ := (hcov 0).mp A.zero_mem
      by_cases hju : j.1 < u.1
      · have hj_eq : (⟨j.1, by omega⟩ : Fin (m + 1)) = j := Fin.ext rfl
        refine ⟨⟨j.1, by omega⟩, ?_, ?_⟩
        · simp only [lo', hju, ↓reduceIte, hj_eq]; omega
        · simp only [hi', hju, ↓reduceIte, hj_eq]; omega
      · have huj : u ≤ j := Fin.mk_le_mk.mpr (by omega)
        have hlo_uj := hlo_mono j huj
        refine ⟨⟨u.1, by omega⟩, ?_, ?_⟩
        · simp only [lo', lt_self_iff_false, ↓reduceIte]; omega
        · simp only [hi', lt_self_iff_false, ↓reduceIte]; omega
    · refine ⟨⟨u.1, by omega⟩, ?_, ?_⟩
      · simp only [lo', lt_self_iff_false, ↓reduceIte]; omega
      · simp only [hi', lt_self_iff_false, ↓reduceIte]; exact hzb
  · rintro ⟨i, hi1, hi2⟩
    dsimp [lo', hi'] at hi1 hi2
    split_ifs at hi1 hi2 with hiu
    · exact Or.inl ((hcov z).mpr ⟨⟨i.1, by omega⟩, hi1, hi2⟩)
    · by_cases hz_hi : z ≤ hi u
      · exact Or.inl ((hcov z).mpr ⟨u, hi1, hz_hi⟩)
      · exact Or.inr (Or.inr ⟨by omega, hi2⟩)

lemma caseB2_elim {r : ℕ}
    (hIH : ∀ g : AddAut (ReducedFinAddPowerMonoid ℕ), g zeroTwoThree = zeroTwoThree →
      ∀ S : ReducedFinAddPowerMonoid ℕ, boxingDimNat S ≤ r → g S = S)
    {g : AddAut (ReducedFinAddPowerMonoid ℕ)} (hg : g zeroTwoThree = zeroTwoThree)
    {X : ReducedFinAddPowerMonoid ℕ} {s : ℕ}
    (loX hiX : Fin (r + 1) → ℕ)
    (hleX : ∀ i, loX i ≤ hiX i) (hsepX : ∀ i : Fin r, hiX i.castSucc + 2 ≤ loX i.succ)
    (hhiX_last : hiX (Fin.last r) = natMax X)
    (hcovX : ∀ x, x ∈ X ↔ ∃ i, loX i ≤ x ∧ x ≤ hiX i)
    (loY hiY : Fin (s + 1) → ℕ)
    (hleY : ∀ i, loY i ≤ hiY i) (hsepY : ∀ i : Fin s, hiY i.castSucc + 2 ≤ loY i.succ)
    (hhiY_last : hiY (Fin.last s) = natMax (g X))
    (hcovY : ∀ y, y ∈ g X ↔ ∃ i, loY i ≤ y ∧ y ≤ hiY i)
    {u : ℕ} (hur : u < r) (hus : u < s)
    (hlo_eq : loX ⟨u, by omega⟩ = loY ⟨u, by omega⟩)
    (hhi_lt : hiY ⟨u, by omega⟩ < hiX ⟨u, by omega⟩) : False := by
  set uX : Fin (r + 1) := ⟨u, by omega⟩
  set uY : Fin (s + 1) := ⟨u, by omega⟩
  set c := hiX uX + 1
  set Mlast := max (loX (Fin.last r)) (loY (Fin.last s))
  set n := c + Mlast + 2
  set b := n * c + n * (n + 1) / 2
  have han : c + 1 ≤ n := by omega
  have hc1 : 1 ≤ c := by omega
  have hb_ge : c + Mlast ≤ b := by
    have hmul : n * 1 ≤ n * c := Nat.mul_le_mul_left n hc1
    omega
  have hcb : c ≤ b := by omega
  have hmaxY : natMax (g X) = natMax X := natMax_aut g X
  have hXZ_eq : ∀ z, z ∈ X + natTwoInterval c b ↔
      z ∈ X ∨ z = 0 ∨ c ≤ z ∧ z ≤ natMax X + b := by
    intro z
    have h1 := add_natTwoInterval_mem_iff (A := X) (p := loX (Fin.last r)) (c := c) (b := b)
      hc1 hcb (hhiX_last ▸ hleX (Fin.last r))
      (fun x hx1 hx2 ↦ (hcovX x).mpr ⟨Fin.last r, hx1, hhiX_last.symm ▸ hx2⟩)
      (by omega) z
    simpa [mem_natTwoInterval] using h1
  have hYZ_eq : ∀ z, z ∈ g X + natTwoInterval c b ↔
      z ∈ g X ∨ z = 0 ∨ c ≤ z ∧ z ≤ natMax X + b := by
    intro z
    have h1 := add_natTwoInterval_mem_iff (A := g X) (p := loY (Fin.last s)) (c := c) (b := b)
      hc1 hcb (hhiY_last ▸ hleY (Fin.last s))
      (fun y hy1 hy2 ↦ (hcovY y).mpr ⟨Fin.last s, hy1, hhiY_last.symm ▸ hy2⟩)
      (by omega) z
    simpa [mem_natTwoInterval, hmaxY] using h1
  have hloX_mono : ∀ i : Fin (r + 1), uX ≤ i → loX uX ≤ loX i := fun i hui ↦ by
    rcases eq_or_lt_of_le hui with rfl | hlt
    · exact le_rfl
    · have := sep_intervals_mono_all hleX hsepX hlt
      have := hleX uX
      omega
  have hhiX_le : ∀ i : Fin (r + 1), hiX i ≤ natMax X := fun i ↦
    le_natMax ((hcovX _).mpr ⟨i, hleX i, le_rfl⟩)
  have hXZ_dim : boxingDimNat (X + natTwoInterval c b) ≤ u + 1 :=
    union_natTwoInterval_tail_boxingDimNat_le loX hiX hcovX uX
      (by have := hleX uX; omega) le_rfl hloX_mono hhiX_le hXZ_eq
  have hXZ_fixed : g (X + natTwoInterval c b) = X + natTwoInterval c b :=
    hIH g hg (X + natTwoInterval c b) (by omega)
  have hZ_fixed : g (natTwoInterval c b) = natTwoInterval c b :=
    aut_natTwoInterval_sum_bound hg han
  have hsum_eq : g X + natTwoInterval c b = X + natTwoInterval c b := by
    calc g X + natTwoInterval c b = g X + g (natTwoInterval c b) := by rw [hZ_fixed]
      _ = g (X + natTwoInterval c b) := (map_add g _ _).symm
      _ = X + natTwoInterval c b := hXZ_fixed
  set w := hiY uY + 1
  have hw_in_XZ : w ∈ X + natTwoInterval c b := by
    rw [hXZ_eq]
    refine Or.inl ((hcovX w).mpr ⟨uX, ?_, ?_⟩)
    · have := hleY uY; omega
    · omega
  have hw_in_YZ : w ∈ g X + natTwoInterval c b := hsum_eq.symm ▸ hw_in_XZ
  rw [hYZ_eq] at hw_in_YZ
  rcases hw_in_YZ with hwY | hw0 | ⟨hwc, _⟩
  · obtain ⟨j, hj1, hj2⟩ := (hcovY w).mp hwY
    rcases le_or_gt j.1 u with hju | hju
    · have hj_le : hiY j ≤ hiY uY := by
        rcases eq_or_lt_of_le (show j ≤ uY from hju) with hjeq | hjlt
        · rw [hjeq]
        · have := sep_intervals_mono_all hleY hsepY hjlt
          have := hleY uY
          omega
      omega
    · have hu_lt : uY < j := Fin.mk_lt_mk.mpr hju
      have := sep_intervals_mono_all hleY hsepY hu_lt
      omega
  · omega
  · omega

lemma reversion_first_hi_eq {A : ReducedFinAddPowerMonoid ℕ} {m : ℕ} (hm : 1 ≤ m)
    (lo hi : Fin (m + 1) → ℕ)
    (hle : ∀ i, lo i ≤ hi i) (hsep : ∀ i : Fin m, hi i.castSucc + 2 ≤ lo i.succ)
    (hhi_last : hi (Fin.last m) = natMax A)
    (hcov : ∀ x, x ∈ A ↔ ∃ i, lo i ≤ x ∧ x ≤ hi i)
    (loR hiR : Fin (m + 1) → ℕ)
    (hleR : ∀ i, loR i ≤ hiR i) (hsepR : ∀ i : Fin m, hiR i.castSucc + 2 ≤ loR i.succ)
    (hloR0 : loR 0 = 0)
    (hcovR : ∀ x, x ∈ reversion A ↔ ∃ i, loR i ≤ x ∧ x ≤ hiR i) :
    hiR 0 = natMax A - lo (Fin.last m) := by
  set μ := natMax A
  have hlo_last_le : lo (Fin.last m) ≤ μ := hhi_last ▸ hle (Fin.last m)
  have h_sub_mem : ∀ z : ℕ, z ≤ μ - lo (Fin.last m) → z ∈ reversion A := by
    intro z hz
    rw [mem_reversion]
    refine ⟨μ - z, (hcov _).mpr ⟨Fin.last m, by omega, by omega⟩, by omega⟩
  have hhiR0_not_mem : hiR 0 + 1 ∉ reversion A := by
    intro hmem
    obtain ⟨i, hi1, hi2⟩ := (hcovR _).mp hmem
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have : i = 0 := Fin.ext hi0
      rw [this] at hi2; omega
    · have h0i : (0 : Fin (m + 1)) < i := Fin.mk_lt_mk.mpr hipos
      have := sep_intervals_mono_all hleR hsepR h0i
      omega
  apply le_antisymm
  · by_contra hgt
    have hmem : μ - lo (Fin.last m) + 1 ∈ reversion A :=
      (hcovR _).mpr ⟨0, by rw [hloR0]; exact Nat.zero_le _, by omega⟩
    obtain ⟨x, hxA, hxEq⟩ := mem_reversion.mp hmem
    have hx_le := le_natMax hxA
    have hx_val : x = lo (Fin.last m) - 1 := by omega
    have hprev_lt : m - 1 < m := Nat.sub_lt hm one_pos
    let p : Fin m := ⟨m - 1, hprev_lt⟩
    have hgap := hsep p
    have hp_succ : p.succ = Fin.last m := Fin.ext (by dsimp [p]; omega)
    rw [hp_succ] at hgap
    obtain ⟨i, hi1, hi2⟩ := (hcov x).mp hxA
    rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hilt
    · omega
    · have hle_prev : i ≤ p.castSucc := Fin.mk_le_mk.mpr (by
        have : i.1 < m := hilt
        dsimp [p]; omega)
      have hhi_i : hi i ≤ hi p.castSucc := by
        rcases eq_or_lt_of_le hle_prev with rfl | hlt
        · exact le_rfl
        · have := sep_intervals_mono_all hle hsep hlt
          have := hle p.castSucc
          omega
      omega
  · obtain ⟨i, hi1, hi2⟩ := (hcovR _).mp (h_sub_mem (μ - lo (Fin.last m)) le_rfl)
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have : i = 0 := Fin.ext hi0
      rwa [← this]
    · have h0i : (0 : Fin (m + 1)) < i := Fin.mk_lt_mk.mpr hipos
      have hsep0 := sep_intervals_mono_all hleR hsepR h0i
      have hbad : hiR 0 + 1 ≤ μ - lo (Fin.last m) := by omega
      exact False.elim (hhiR0_not_mem (h_sub_mem _ hbad))

end IntervalMergingHelpers

end Papers.arxiv_2312_04439
