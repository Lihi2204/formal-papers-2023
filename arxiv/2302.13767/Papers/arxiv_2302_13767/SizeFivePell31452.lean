module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Du, Philip B. Zhang, "Enumerations of
   some pattern-avoiding Fishburn permutations", arXiv:2302.13767,
   https://arxiv.org/abs/2302.13767v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13767.InsertionHelpers
public import Papers.arxiv_2302_13767.PellAppendix

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-!
# Pell Enumeration of `F_n(321, 31452)`

Formalization of Subsection 4.3 from Yujie Du and Philip B. Zhang, *Enumerations of some
pattern-avoiding Fishburn permutations* (`arXiv:2302.13767v1`, staged in
`Fishburn.tex`), proving under standard Lean axioms that
`|F_n(321, 31452)| = (Nat.pell n + Nat.pell (n - 1) + 1) / 2` for all `1 ≤ n`, together with
reusable Section 4 `F_n^{(2)}` prefix-reduction helpers.

## Main declarations

- `Papers.arxiv_2302_13767.card_fishburnAvoidingPos1_perm31452`:
  `|F_n^{(1)}(321, 31452)| = pellQ (n - 1)` for `1 ≤ n`.
- `Papers.arxiv_2302_13767.card_fishburnAvoidingPos2_perm31452`:
  `|F_n^{(2)}(321, 31452)| = Nat.pell (n - 1)` for `1 ≤ n`.
- `Papers.arxiv_2302_13767.card_fishburnAvoiding_perm321_perm31452_eq_pellQ`:
  `|F_n(321, 31452)| = pellQ n` for all `n : ℕ`.
- `Papers.arxiv_2302_13767.thm_321_31452`:
  `|F_n(321, 31452)| = (Nat.pell n + Nat.pell (n - 1) + 1) / 2` for `1 ≤ n`.
- `Papers.arxiv_2302_13767.thm_321_31452_rat`:
  rational-division form of `|F_n(321, 31452)|` for `1 ≤ n`.
- `Papers.arxiv_2302_13767.pell_31452_witnesses`:
  concrete evaluation and sharpness witnesses on `Fin 4` and `Fin 5`.

## Source correspondence

- `Fishburn.tex` (`arXiv:2302.13767v1`, Subsection 4.3,
  lines 1072–1135):
  - Equation `\eqref{31452}` (line 1090):
    `Papers.arxiv_2302_13767.card_fishburnAvoidingPos1_perm31452`.
  - Equation `\eqref{31452-2}` and `\eqref{q+kp}` (lines 1093 & 1125):
    `Papers.arxiv_2302_13767.card_fishburnAvoidingPos2_perm31452`.
  - Theorem  (lines 1074–1078 & 1130–1134):
    `Papers.arxiv_2302_13767.card_fishburnAvoiding_perm321_perm31452_eq_pellQ`,
    `Papers.arxiv_2302_13767.thm_321_31452`,
    `Papers.arxiv_2302_13767.thm_321_31452_rat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13767

open Equiv
open Equiv.Perm hiding Disjoint

section SharedPellPos2Helpers

/-- `castPerm` preserves and reflects the Fishburn property on `Fin`. -/
theorem pell_isFishburn_castPerm_iff {m n : ℕ} (h : m = n) (σ : Perm (Fin m)) :
    (castPerm h σ).IsFishburn ↔ σ.IsFishburn := by
  subst h; rw [castPerm_refl]

/-- Cardinality of a half-open value interval `[a, b)` inside `Fin n` when `b ≤ n`. -/
theorem card_fin_Ico_filter {n : ℕ} (a b : ℕ) (hb : b ≤ n) :
    (Finset.univ.filter fun u : Fin n ↦ a ≤ u.val ∧ u.val < b).card = b - a := by
  conv_rhs => rw [← Finset.card_range (b - a)]
  refine Finset.card_bij (fun u _ ↦ u.val - a)
    (fun u hu ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hu).2; omega))
    (fun u₁ hu₁ u₂ hu₂ heq ↦ Fin.ext
      (by have := (Finset.mem_filter.mp hu₁).2; have := (Finset.mem_filter.mp hu₂).2; omega))
    fun j hj ↦ ⟨⟨j + a, by have := Finset.mem_range.mp hj; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hj; dsimp; omega⟩,
      by dsimp; omega⟩

/-- Punctured half-open interval cardinality inside `Fin n`. -/
theorem card_fin_Ico_ne_filter {n : ℕ} (a b s : ℕ) (hb : b ≤ n) (has : a ≤ s) (hsb : s < b) :
    (Finset.univ.filter fun u : Fin n ↦ a ≤ u.val ∧ u.val < b ∧ u.val ≠ s).card = b - a - 1 := by
  have heq : (Finset.univ.filter fun u : Fin n ↦ a ≤ u.val ∧ u.val < b ∧ u.val ≠ s) =
      (Finset.univ.filter fun u : Fin n ↦ a ≤ u.val ∧ u.val < b).erase ⟨s, by omega⟩ := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun h ↦ h3 (congrArg Fin.val h), h1, h2⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, fun h ↦ h1 (Fin.ext h)⟩⟩
  rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, has, hsb⟩),
    card_fin_Ico_filter a b hb]

/-- Rank preservation under a permutation `ω` that restricts to a strictly monotone bijection
`S → T`. -/
theorem card_filter_lt_eq_of_strictMono_image {n : ℕ} {S T : Finset (Fin n)} (ω : Perm (Fin n))
    (himg : S.image ω = T) (hsm : ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ < u₂ → ω u₁ < ω u₂)
    {x : Fin n} (hx : x ∈ S) :
    (S.filter (· < x)).card = (T.filter (· < ω x)).card :=
  Finset.card_bij (fun u _ ↦ ω u)
    (fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨huS, hux⟩
      exact Finset.mem_filter.mpr ⟨himg ▸ Finset.mem_image_of_mem ω huS, hsm u huS x hx hux⟩)
    (fun _ _ _ _ heq ↦ ω.injective heq)
    fun v hv ↦ by
      rcases Finset.mem_filter.mp hv with ⟨hvT, hvx⟩
      rw [← himg] at hvT
      rcases Finset.mem_image.mp hvT with ⟨u, huS, rfl⟩
      refine ⟨u, Finset.mem_filter.mpr ⟨huS, ?_⟩, rfl⟩
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
      · exact lt_irrefl _ hvx
      · exact lt_asymm hvx (hsm x hx u huS hgt)

/-- Every permutation `ω` with `ω 1 = 0` has `1 ≤ (ω 0).val`. -/
theorem pell_pos_val_head_of_pos2 {n : ℕ} (hn : 1 < n) {ω : Perm (Fin n)}
    (h1 : ω ⟨1, hn⟩ = ⟨0, Nat.zero_lt_of_lt hn⟩) :
    1 ≤ (ω ⟨0, Nat.zero_lt_of_lt hn⟩).val := by
  by_contra hlt
  have hz : ω ⟨0, Nat.zero_lt_of_lt hn⟩ = ⟨0, Nat.zero_lt_of_lt hn⟩ :=
    Fin.ext (show (ω ⟨0, Nat.zero_lt_of_lt hn⟩).val = 0 by omega)
  have heq := congrArg Fin.val (ω.injective (hz.trans h1.symm))
  change 0 = 1 at heq; omega

/-- In a permutation `ω` with `ω 1 = 0`, any value `v ∉ {0, (ω 0).val}` occurs at index `≥ 2`. -/
theorem pell_symm_ge_two_of_pos2 {n : ℕ} (hn : 1 < n) {ω : Perm (Fin n)}
    (h1 : ω ⟨1, hn⟩ = ⟨0, Nat.zero_lt_of_lt hn⟩) {v : ℕ} (hv : v < n)
    (hv0 : v ≠ 0) (hv_head : v ≠ (ω ⟨0, Nat.zero_lt_of_lt hn⟩).val) :
    2 ≤ (ω.symm ⟨v, hv⟩).val := by
  let p : Fin n := ω.symm ⟨v, hv⟩
  have hp_v : (ω p).val = v := congrArg Fin.val (ω.apply_symm_apply _)
  have h1_v : (ω ⟨1, hn⟩).val = 0 := congrArg Fin.val h1
  have h0' : p.val ≠ 0 := fun h ↦ hv_head (by
    have hp_eq : p = ⟨0, Nat.zero_lt_of_lt hn⟩ := Fin.ext h
    rw [hp_eq] at hp_v; exact hp_v.symm)
  have h1' : p.val ≠ 1 := fun h ↦ hv0 (by
    have hp_eq : p = ⟨1, hn⟩ := Fin.ext h
    rw [hp_eq] at hp_v; omega)
  omega

/-- Values `1 ≤ u < v < (ω 0).val` appear in strictly increasing order in any `321`-avoiding
permutation with `ω 1 = 0`. -/
theorem pell_symm_lt_of_lt_head {n : ℕ} (hn : 1 < n) {ω : Perm (Fin n)}
    (h321 : ω.AvoidsPattern PatternPerm.perm321)
    (h1 : ω ⟨1, hn⟩ = ⟨0, Nat.zero_lt_of_lt hn⟩) {u v : ℕ}
    (hu0 : 1 ≤ u) (huv : u < v) (hv : v < (ω ⟨0, Nat.zero_lt_of_lt hn⟩).val) :
    ω.symm ⟨u, by have := (ω ⟨0, Nat.zero_lt_of_lt hn⟩).isLt; omega⟩ <
      ω.symm ⟨v, by have := (ω ⟨0, Nat.zero_lt_of_lt hn⟩).isLt; omega⟩ := by
  have hk_lt := (ω ⟨0, Nat.zero_lt_of_lt hn⟩).isLt
  let pu : Fin n := ω.symm ⟨u, by omega⟩
  let pv : Fin n := ω.symm ⟨v, by omega⟩
  have hpu_v : (ω pu).val = u := congrArg Fin.val (ω.apply_symm_apply _)
  have hpv_v : (ω pv).val = v := congrArg Fin.val (ω.apply_symm_apply _)
  have hpv2 : 2 ≤ pv.val := pell_symm_ge_two_of_pos2 hn h1 (by omega) (by omega) (by omega)
  rcases lt_or_gt_of_ne (fun h : pu = pv ↦ by have := congrArg (fun x ↦ (ω x).val) h; omega) with
    hlt | hgt
  · exact hlt
  · exfalso
    exact (avoidsPattern_perm321_iff ω).mp h321 ⟨0, Nat.zero_lt_of_lt hn⟩ pv pu
      (Fin.lt_def.mpr (by dsimp; omega)) hgt
      ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

/-- Every value `v ≤ k₀` appears at or to the left of value `k₀ - 1` when `(ω 0).val = k₀ ≥ 2`
and `ω 1 = 0` in a `321`-avoiding permutation. -/
theorem pell_symm_le_pred_pos {n : ℕ} (hn : 1 < n) {ω : Perm (Fin n)}
    (h321 : ω.AvoidsPattern PatternPerm.perm321)
    (h1 : ω ⟨1, hn⟩ = ⟨0, Nat.zero_lt_of_lt hn⟩) {k₀ : ℕ}
    (hk₀ : (ω ⟨0, Nat.zero_lt_of_lt hn⟩).val = k₀) (hk2 : 2 ≤ k₀) {v : ℕ} (hv : v ≤ k₀) :
    have _hk_lt : k₀ < n := hk₀ ▸ (ω ⟨0, Nat.zero_lt_of_lt hn⟩).isLt
    (ω.symm ⟨v, by omega⟩).val ≤ (ω.symm ⟨k₀ - 1, by omega⟩).val := by
  intro _hk_lt
  have hz2 : 2 ≤ (ω.symm ⟨k₀ - 1, by omega⟩).val :=
    pell_symm_ge_two_of_pos2 hn h1 (by omega) (by omega) (by omega)
  by_cases hv0 : v = 0
  · subst hv0; rw [(Equiv.symm_apply_eq ω).mpr h1.symm]; dsimp; omega
  · by_cases hvk : v = k₀
    · subst hvk; rw [(Equiv.symm_apply_eq ω).mpr (Fin.ext hk₀).symm]; dsimp; omega
    · by_cases hvk1 : v = k₀ - 1
      · subst hvk1; exact le_rfl
      · exact le_of_lt (pell_symm_lt_of_lt_head hn h321 h1 (by omega) (by omega) (by omega))

/-- Lower bound `k₀ ≤ (ω.symm (k₀ - 1)).val` when `(ω 0).val = k₀ ≥ 2` and `ω 1 = 0` in a
`321`-avoiding permutation. -/
theorem pell_le_symm_pred_of_pos2 {n : ℕ} (hn : 1 < n) {ω : Perm (Fin n)}
    (h321 : ω.AvoidsPattern PatternPerm.perm321)
    (h1 : ω ⟨1, hn⟩ = ⟨0, Nat.zero_lt_of_lt hn⟩) {k₀ : ℕ}
    (hk₀ : (ω ⟨0, Nat.zero_lt_of_lt hn⟩).val = k₀) (hk2 : 2 ≤ k₀) :
    have _hk_lt : k₀ < n := hk₀ ▸ (ω ⟨0, Nat.zero_lt_of_lt hn⟩).isLt
    k₀ ≤ (ω.symm ⟨k₀ - 1, by omega⟩).val := by
  intro _hk_lt
  let z : Fin n := ω.symm ⟨k₀ - 1, by omega⟩
  let S : Finset (Fin n) := Finset.univ.filter fun u ↦ 0 ≤ u.val ∧ u.val < k₀ + 1
  have hsub : S.image ω.symm ⊆ Finset.Iic z := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
    exact Finset.mem_Iic.mpr (Fin.le_def.mpr
      (pell_symm_le_pred_pos hn h321 h1 hk₀ hk2 (by have := (Finset.mem_filter.mp hu).2; omega)))
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective S ω.symm.injective,
    card_fin_Ico_filter 0 (k₀ + 1) (by omega), Fin.card_Iic] at hle
  omega

/-- Bijection characterization of prefix-invariant permutations on `Fin n`. -/
theorem pell_perm_lt_iff_of_maps_prefix {n r : ℕ} (ω : Perm (Fin n))
    (hmap : ∀ x : Fin n, x.val < r → (ω x).val < r) (x : Fin n) :
    (ω x).val < r ↔ x.val < r := by
  let S : Finset (Fin n) := Finset.univ.filter fun u ↦ u.val < r
  have hsub : S.image ω ⊆ S := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap u (Finset.mem_filter.mp hu).2⟩
  have heq : S.image ω = S :=
    Finset.eq_of_subset_of_card_le hsub
      (le_of_eq (Finset.card_image_of_injective S ω.injective).symm)
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ hmap x hlt⟩
  have hmem : ω x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
  rw [← heq] at hmem
  rcases Finset.mem_image.mp hmem with ⟨u, hu, hu_eq⟩
  rw [ω.injective hu_eq.symm]; exact (Finset.mem_filter.mp hu).2

/-- Restriction of a prefix-invariant permutation `ω : Perm (Fin n)` to `Fin r`. -/
def pellPrefixPerm {n r : ℕ} (hr : r ≤ n) (ω : Perm (Fin n))
    (hmap : ∀ x : Fin n, x.val < r → (ω x).val < r) : Perm (Fin r) :=
  have hinv : ∀ v : Fin r, (ω.symm ⟨v.val, by omega⟩).val < r := fun v ↦ by
    have hiff := pell_perm_lt_iff_of_maps_prefix ω hmap (ω.symm ⟨v.val, by omega⟩)
    rw [ω.apply_symm_apply] at hiff; exact hiff.mp v.isLt
  { toFun := fun i ↦ ⟨(ω ⟨i.val, by omega⟩).val, hmap ⟨i.val, by omega⟩ i.isLt⟩
    invFun := fun v ↦ ⟨(ω.symm ⟨v.val, by omega⟩).val, hinv v⟩
    left_inv := fun i ↦ Fin.ext <| by
      have hidx : (⟨(ω ⟨i.val, by omega⟩).val, by omega⟩ : Fin n) = ω ⟨i.val, by omega⟩ :=
        Fin.ext rfl
      dsimp only; rw [hidx, ω.symm_apply_apply]
    right_inv := fun v ↦ Fin.ext <| by
      have hidx : (⟨(ω.symm ⟨v.val, by omega⟩).val, by omega⟩ : Fin n) =
          ω.symm ⟨v.val, by omega⟩ := Fin.ext rfl
      dsimp only; rw [hidx, ω.apply_symm_apply] }

/-- Tail restriction of a prefix-invariant permutation `ω : Perm (Fin n)` to `Fin (n - r)`. -/
def pellTailPerm {n r : ℕ} (ω : Perm (Fin n))
    (hmap : ∀ x : Fin n, x.val < r → (ω x).val < r) : Perm (Fin (n - r)) :=
  have hiff := pell_perm_lt_iff_of_maps_prefix ω hmap
  have hto_ge : ∀ j : Fin (n - r), r ≤ (ω ⟨r + j.val, by omega⟩).val := fun j ↦ by
    by_contra hlt; have h1 := (hiff ⟨r + j.val, by omega⟩).mp (not_le.mp hlt); dsimp at h1; omega
  have hinv_ge : ∀ v : Fin (n - r), r ≤ (ω.symm ⟨r + v.val, by omega⟩).val := fun v ↦ by
    by_contra hlt
    have h1 := (hiff (ω.symm ⟨r + v.val, by omega⟩)).mpr (not_le.mp hlt)
    rw [ω.apply_symm_apply] at h1; dsimp at h1; omega
  { toFun := fun j ↦ ⟨(ω ⟨r + j.val, by omega⟩).val - r, by
      have := j.isLt; have := (ω ⟨r + j.val, by omega⟩).isLt; omega⟩
    invFun := fun v ↦ ⟨(ω.symm ⟨r + v.val, by omega⟩).val - r, by
      have := v.isLt; have := (ω.symm ⟨r + v.val, by omega⟩).isLt; omega⟩
    left_inv := fun j ↦ Fin.ext <| by
      have := hto_ge j
      have hidx : (⟨r + ((ω ⟨r + j.val, by omega⟩).val - r), by
          have := (ω ⟨r + j.val, by omega⟩).isLt; omega⟩ : Fin n) =
          ω ⟨r + j.val, by omega⟩ := Fin.ext (by dsimp; omega)
      dsimp only; rw [hidx, Equiv.symm_apply_apply]; dsimp; omega
    right_inv := fun v ↦ Fin.ext <| by
      have := hinv_ge v
      have hidx : (⟨r + ((ω.symm ⟨r + v.val, by omega⟩).val - r), by
          have := (ω.symm ⟨r + v.val, by omega⟩).isLt; omega⟩ : Fin n) =
          ω.symm ⟨r + v.val, by omega⟩ := Fin.ext (by dsimp; omega)
      dsimp only; rw [hidx, ω.apply_symm_apply]; dsimp; omega }

/-- Direct-sum decomposition of any prefix-invariant permutation `ω : Perm (Fin n)` into
`pellPrefixPerm` and `pellTailPerm`. -/
theorem eq_castPerm_directSum_pellPrefix_tail {n r : ℕ} (hr : r ≤ n) (ω : Perm (Fin n))
    (hmap : ∀ x : Fin n, x.val < r → (ω x).val < r) :
    ω = castPerm (by omega : r + (n - r) = n)
      (directSum (pellPrefixPerm hr ω hmap) (pellTailPerm ω hmap)) := by
  have hiff := pell_perm_lt_iff_of_maps_prefix ω hmap
  ext x
  rw [castPerm_apply, Fin.val_cast, val_directSum]; dsimp only [Fin.val_cast]
  split_ifs with hx
  · rfl
  · have hge : r ≤ (ω x).val := by by_contra hlt; exact hx ((hiff x).mp (not_le.mp hlt))
    change (ω x).val = r + ((ω ⟨r + (x.val - r), by omega⟩).val - r)
    have hxe : (⟨r + (x.val - r), by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
    rw [hxe]; omega

/-- `2 1`-prefix reduction for `F_{m+2}^{(2)}(321, π)` when `3 ≤ π.size` and `π` starts neither
with `1` nor with `2 1`. -/
theorem card_pos2_head_eq_one_of_perm_head (m : ℕ) {π : PatternPerm} (hsz : 3 ≤ π.size)
    (h0 : (π.perm ⟨0, π.size_pos⟩).val ≠ 0)
    (h01 : ¬ ((π.perm ⟨0, π.size_pos⟩).val = 1 ∧ (π.perm ⟨1, by omega⟩).val = 0)) :
    ((fishburnAvoidingPos2 (m + 2) [π]).filter fun ω ↦ (ω ⟨0, by omega⟩).val = 1).card =
      (fishburnAvoiding m [PatternPerm.perm321, π]).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ω ↦ ⟨prependTwoOneEquiv m ⟨ω.1, Fin.ext (Finset.mem_filter.mp ω.2).2,
          ((mem_fishburnAvoidingPos2_of_lt (by omega) [π] ω.1).mp
            (Finset.mem_filter.mp ω.2).1).2⟩, by
        have hmem := (mem_fishburnAvoidingPos2_of_lt (by omega) [π] ω.1).mp
          (Finset.mem_filter.mp ω.2).1
        have hf := mem_fishburnAvoiding_pair.mp hmem.1
        let τ := prependTwoOneEquiv m ⟨ω.1, Fin.ext (Finset.mem_filter.mp ω.2).2, hmem.2⟩
        have hpr : prependTwoOne τ = ω.1 := prependTwoOne_prependTwoOneEquiv m _
        rw [mem_fishburnAvoiding_pair]
        exact ⟨(isFishburn_prependTwoOne_iff τ).mp (hpr.symm ▸ hf.1),
          (avoidsPattern_prependTwoOne_perm321_iff τ).mp (hpr.symm ▸ hf.2.1),
          (avoidsPattern_prependTwoOne_iff_of_perm_head τ hsz h0 h01).mp (hpr.symm ▸ hf.2.2)⟩⟩
      invFun := fun τ ↦ ⟨prependTwoOne τ.1, Finset.mem_filter.mpr ⟨by
        have hf := mem_fishburnAvoiding_pair.mp τ.2
        rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoiding_pair]
        exact ⟨⟨(isFishburn_prependTwoOne_iff τ.1).mpr hf.1,
          (avoidsPattern_prependTwoOne_perm321_iff τ.1).mpr hf.2.1,
          (avoidsPattern_prependTwoOne_iff_of_perm_head τ.1 hsz h0 h01).mpr hf.2.2⟩,
          prependTwoOne_one τ.1⟩,
        by simp [prependTwoOne_zero]⟩⟩
      left_inv := fun ω ↦ Subtype.ext (prependTwoOne_prependTwoOneEquiv m _)
      right_inv := fun τ ↦ Subtype.ext <| by
        have h : (⟨prependTwoOne τ.1,
            ⟨prependTwoOne_zero τ.1, prependTwoOne_one τ.1⟩⟩ :
            {ω : Perm (Fin (m + 2)) // ω 0 = 1 ∧ ω 1 = 0}) =
            (prependTwoOneEquiv m).symm τ.1 :=
          Subtype.ext (coe_prependTwoOneEquiv_symm m τ.1).symm
        dsimp only
        rw [h, (prependTwoOneEquiv m).apply_symm_apply] }

/-- Direct-sum prefix reduction when `(ω 0).val = k₀ ≥ 2` and `(ω.symm (k₀ - 1)).val = k₀` for
any sum-indecomposable pattern `π` containing `231`. -/
theorem card_pos2_headLastPerm_directSum {n k₀ : ℕ} (hn : 3 ≤ n) (hk2 : 2 ≤ k₀) (hkn : k₀ < n)
    {π : PatternPerm} (hisi : IsSumIndecomposable π) (h231 : PatternPerm.perm231 ≤ π) :
    ((fishburnAvoidingPos2 n [π]).filter fun ω ↦
      (ω ⟨0, by omega⟩).val = k₀ ∧ (ω.symm ⟨k₀ - 1, by omega⟩).val = k₀).card =
      (fishburnAvoiding (n - 1 - k₀) [PatternPerm.perm321, π]).card := by
  have h1 : 1 < n := by omega
  have hsum : (k₀ + 1) + (n - 1 - k₀) = n := by omega
  have hagree_lem : ∀ ω : Perm (Fin n), ω.AvoidsPattern PatternPerm.perm321 →
      ω ⟨1, h1⟩ = ⟨0, by omega⟩ → (ω ⟨0, by omega⟩).val = k₀ →
      (ω.symm ⟨k₀ - 1, by omega⟩).val = k₀ →
      ∀ x : Fin n, (hx : x.val < k₀ + 1) → (ω x).val = (headLastPerm k₀ ⟨x.val, hx⟩).val := by
    intro ω h321 hω1 hk₀ hz x hx
    by_cases hx0 : x.val = 0
    · have h1x : x = ⟨0, Nat.zero_lt_of_lt h1⟩ := Fin.ext hx0
      have h2x : (⟨x.val, hx⟩ : Fin (k₀ + 1)) = 0 := Fin.ext hx0
      rw [h2x, h1x, hk₀]; simp
    · by_cases hx1 : x.val = 1
      · have h1x : x = ⟨1, h1⟩ := Fin.ext hx1
        have h2x : (⟨x.val, hx⟩ : Fin (k₀ + 1)) = ⟨1, by omega⟩ := Fin.ext hx1
        rw [h2x, h1x, congrArg Fin.val hω1, val_headLastPerm_of_pos (by dsimp; omega)]; simp
      · rw [val_headLastPerm_of_pos (by dsimp; omega)]; dsimp only
        let S : Finset (Fin n) := Finset.univ.filter fun u ↦ 2 ≤ u.val ∧ u.val < k₀ + 1
        let T : Finset (Fin n) := Finset.univ.filter fun v ↦ 1 ≤ v.val ∧ v.val < k₀
        have himgT : T.image ω.symm = S := by
          refine Finset.eq_of_subset_of_card_le (fun p hp ↦ ?_) ?_
          · rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
            have hv' := (Finset.mem_filter.mp hv).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              pell_symm_ge_two_of_pos2 h1 hω1 v.isLt (by omega) (by omega),
              Nat.lt_succ_of_le
                ((pell_symm_le_pred_pos h1 h321 hω1 hk₀ hk2 (by omega)).trans_eq hz)⟩
          · rw [Finset.card_image_of_injective T ω.symm.injective,
              card_fin_Ico_filter 2 (k₀ + 1) (by omega), card_fin_Ico_filter 1 k₀ (by omega)]
            omega
        have himg : S.image ω = T := by rw [← himgT, Finset.image_image]; ext v; simp
        have hωT : ∀ u ∈ S, ω u ∈ T := fun u hu ↦ himg ▸ Finset.mem_image_of_mem ω hu
        have hsm : ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ < u₂ → ω u₁ < ω u₂ := fun u₁ hu₁ u₂ hu₂ hu12 ↦ by
          have hv1 := (Finset.mem_filter.mp (hωT u₁ hu₁)).2
          have hv2 := (Finset.mem_filter.mp (hωT u₂ hu₂)).2
          rcases lt_or_gt_of_ne (fun h ↦ hu12.ne (ω.injective (Fin.ext h))) with hlt | hgt
          · exact hlt
          · have hlt_p := pell_symm_lt_of_lt_head h1 h321 hω1 hv2.1 hgt (by omega)
            simp only [Fin.eta, ω.symm_apply_apply] at hlt_p
            exact absurd hlt_p (not_lt_of_gt hu12)
        have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hx⟩
        have := (Finset.mem_filter.mp (hωT x hxS)).2
        have hcard := card_filter_lt_eq_of_strictMono_image ω himg hsm hxS
        have hSl : S.filter (· < x) =
            Finset.univ.filter fun u : Fin n ↦ 2 ≤ u.val ∧ u.val < x.val := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Fin.lt_def]; omega
        have hTl : T.filter (· < ω x) =
            Finset.univ.filter fun v : Fin n ↦ 1 ≤ v.val ∧ v.val < (ω x).val := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, Fin.lt_def]; omega
        rw [hSl, hTl, card_fin_Ico_filter 2 x.val (by omega),
          card_fin_Ico_filter 1 (ω x).val (by omega)] at hcard
        omega
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ω ↦ by
        rcases Finset.mem_filter.mp ω.2 with ⟨hω_pos2, hk₀_eq, hz_eq⟩
        have hpos2 := (mem_fishburnAvoidingPos2_of_lt h1 [π] ω.1).mp hω_pos2
        have hf := mem_fishburnAvoiding_pair.mp hpos2.1
        have hagree := hagree_lem ω.1 hf.2.1 hpos2.2 hk₀_eq hz_eq
        have hmap : ∀ x : Fin n, x.val < k₀ + 1 → (ω.1 x).val < k₀ + 1 :=
          fun x hx ↦ (hagree x hx) ▸ (headLastPerm k₀ ⟨x.val, hx⟩).isLt
        let τ := castPerm (by omega : n - (k₀ + 1) = n - 1 - k₀) (pellTailPerm ω.1 hmap)
        have hds : ω.1 = castPerm hsum (directSum (headLastPerm k₀) τ) := by
          have heq := eq_castPerm_directSum_pellPrefix_tail (by omega : k₀ + 1 ≤ n) ω.1 hmap
          have hp_eq : pellPrefixPerm (by omega : k₀ + 1 ≤ n) ω.1 hmap = headLastPerm k₀ := by
            ext i; exact hagree ⟨i.val, by omega⟩ i.isLt
          ext x; rw [heq, hp_eq, castPerm_apply, castPerm_apply, Fin.val_cast, Fin.val_cast,
            val_directSum, val_directSum]; dsimp only [Fin.val_cast]
          split_ifs with hx
          · rfl
          · rw [castPerm_apply, Fin.val_cast]; rfl
        exact ⟨τ, mem_fishburnAvoiding_pair.mpr
          ⟨((isFishburn_directSum_iff _ _).mp
              ((pell_isFishburn_castPerm_iff hsum _).mp (hds ▸ hf.1))).2,
           ((avoidsPattern_directSum_perm321_iff _ _).mp
              ((avoidsPattern_castPerm_iff hsum _ _).mp (hds ▸ hf.2.1))).2,
           ((avoidsPattern_directSum_of_isSumIndecomposable _ _ hisi).mp
              ((avoidsPattern_castPerm_iff hsum _ _).mp (hds ▸ hf.2.2))).2⟩⟩
      invFun := fun τ ↦ ⟨castPerm hsum (directSum (headLastPerm k₀) τ.1),
        Finset.mem_filter.mpr ⟨by
          have hf := mem_fishburnAvoiding_pair.mp τ.2
          rw [mem_fishburnAvoidingPos2_of_lt h1, mem_fishburnAvoiding_pair]
          refine ⟨⟨(pell_isFishburn_castPerm_iff hsum _).mpr
              ((isFishburn_directSum_iff _ _).mpr ⟨headLastPerm_isFishburn k₀, hf.1⟩),
            (avoidsPattern_castPerm_iff hsum _ _).mpr
              ((avoidsPattern_directSum_perm321_iff _ _).mpr
                ⟨headLastPerm_avoidsPattern_perm321 k₀, hf.2.1⟩),
            (avoidsPattern_castPerm_iff hsum _ _).mpr
              ((avoidsPattern_directSum_of_isSumIndecomposable _ _ hisi).mpr
                ⟨headLastPerm_avoidsPattern_of_perm231_le k₀ h231, hf.2.2⟩)⟩, Fin.ext ?_⟩
          rw [castPerm_apply, Fin.val_cast, val_directSum]; dsimp only [Fin.val_cast]
          rw [dite_eq_left_of_eq_true (eq_true (show (1 : ℕ) < k₀ + 1 by omega)),
            val_headLastPerm_of_pos (by dsimp; omega)]; rfl,
          ⟨head_castPerm_directSum_headLastPerm (by omega) hsum τ.1, by
            have happ : (castPerm hsum (directSum (headLastPerm k₀) τ.1) ⟨k₀, hkn⟩).val =
                k₀ - 1 := by
              rw [castPerm_apply, Fin.val_cast, val_directSum]; dsimp only [Fin.val_cast]
              rw [dite_eq_left_of_eq_true (eq_true (show k₀ < k₀ + 1 by omega)),
                val_headLastPerm_of_pos (by dsimp; omega)]
            rw [(Equiv.symm_apply_eq _).mpr (Fin.ext happ).symm]⟩⟩⟩
      left_inv := fun ω ↦ Subtype.ext <| by
        rcases Finset.mem_filter.mp ω.2 with ⟨hω_pos2, hk₀_eq, hz_eq⟩
        have hpos2 := (mem_fishburnAvoidingPos2_of_lt h1 [π] ω.1).mp hω_pos2
        have hf := mem_fishburnAvoiding_pair.mp hpos2.1
        have hagree := hagree_lem ω.1 hf.2.1 hpos2.2 hk₀_eq hz_eq
        have hmap : ∀ x : Fin n, x.val < k₀ + 1 → (ω.1 x).val < k₀ + 1 :=
          fun x hx ↦ (hagree x hx) ▸ (headLastPerm k₀ ⟨x.val, hx⟩).isLt
        have heq := eq_castPerm_directSum_pellPrefix_tail (by omega : k₀ + 1 ≤ n) ω.1 hmap
        have hp_eq : pellPrefixPerm (by omega : k₀ + 1 ≤ n) ω.1 hmap = headLastPerm k₀ := by
          ext i; exact hagree ⟨i.val, by omega⟩ i.isLt
        ext x; conv_rhs => rw [heq, hp_eq]
        rw [castPerm_apply, castPerm_apply, Fin.val_cast, Fin.val_cast, val_directSum,
          val_directSum]; dsimp only [Fin.val_cast]
        split_ifs with hx
        · rfl
        · rw [castPerm_apply, Fin.val_cast]; rfl
      right_inv := fun τ ↦ Subtype.ext <| by
        ext j
        rw [castPerm_apply, Fin.val_cast]
        change (castPerm hsum (directSum (headLastPerm k₀) τ.1) ⟨k₀ + 1 + j.val, _⟩).val -
          (k₀ + 1) = (τ.1 j).val
        rw [castPerm_apply, Fin.val_cast, val_directSum]; dsimp only [Fin.val_cast]
        rw [dite_eq_right_of_eq_false (eq_false (show ¬ k₀ + 1 + j.val < k₀ + 1 by omega))]
        have hidx : (⟨k₀ + 1 + j.val - (k₀ + 1), by omega⟩ : Fin (n - 1 - k₀)) = j :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; omega }

end SharedPellPos2Helpers

section Case3bSlotBijection

private lemma symm_pred_le_add_one_of_perm31452 {n : ℕ} (hn : 3 ≤ n) {ω : Perm (Fin n)}
    (hω : ω ∈ fishburnAvoidingPos2 n [perm31452]) {k₀ : ℕ}
    (hk₀ : (ω ⟨0, by omega⟩).val = k₀) (hk2 : 2 ≤ k₀) :
    have _hk_lt : k₀ < n := hk₀ ▸ (ω ⟨0, by omega⟩).isLt
    (ω.symm ⟨k₀ - 1, by omega⟩).val ≤ k₀ + 1 := by
  intro _hk_lt
  have h1 : 1 < n := by omega
  have hpos2 := (mem_fishburnAvoidingPos2_of_lt h1 [perm31452] ω).mp hω
  have hf := mem_fishburnAvoiding_pair.mp hpos2.1
  let z : Fin n := ω.symm ⟨k₀ - 1, by omega⟩
  have hzk : (ω z).val = k₀ - 1 := congrArg Fin.val (ω.apply_symm_apply _)
  by_contra hgt
  let L : Finset (Fin n) := (Finset.Iio z).filter fun p ↦ k₀ < (ω p).val
  have hL_card : 2 ≤ L.card := by
    let S : Finset (Fin n) := (Finset.Iio z).filter fun p ↦ (ω p).val ≤ k₀
    have hpart : (Finset.Iio z).card = S.card + L.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter, S, L]
        exact ⟨fun hp ↦ (le_or_gt (ω p).val k₀).imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩),
          fun h ↦ h.elim And.left And.left⟩
      · rw [Finset.disjoint_left]; intro p hp1 hp2
        have := (Finset.mem_filter.mp hp1).2; have := (Finset.mem_filter.mp hp2).2; omega
    let V : Finset (Fin n) := Finset.univ.filter fun v ↦
      0 ≤ v.val ∧ v.val < k₀ + 1 ∧ v.val ≠ k₀ - 1
    have hsub : S.image ω ⊆ V := fun v hv ↦ by
      rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpz, hpk⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, by omega, fun heq ↦ ?_⟩
      exact (Finset.mem_Iio.mp hpz).ne (ω.injective (Fin.ext (heq.trans hzk.symm)))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective S ω.injective,
      card_fin_Ico_ne_filter 0 (k₀ + 1) (k₀ - 1) (by omega) (by omega) (by omega)] at hle
    rw [Fin.card_Iio] at hpart; omega
  obtain ⟨p, hp, q, hq, hpq_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
  wlog hpq : p < q generalizing p q
  · exact this q hq p hp hpq_ne.symm (lt_of_le_of_ne (not_lt.mp hpq) hpq_ne.symm)
  rcases Finset.mem_filter.mp hp with ⟨_, hpk⟩
  rcases Finset.mem_filter.mp hq with ⟨hqz, hqk⟩
  have hqz' : q < z := Finset.mem_Iio.mp hqz
  have hp2 : 2 ≤ p.val := by
    have h1v : (ω ⟨1, h1⟩).val = 0 := congrArg Fin.val hpos2.2
    have hne0 : p.val ≠ 0 := fun h ↦ by
      have hp0 : p = ⟨0, Nat.zero_lt_of_lt h1⟩ := Fin.ext h
      rw [hp0, hk₀] at hpk; omega
    have hne1 : p.val ≠ 1 := fun h ↦ by
      have hp1 : p = ⟨1, h1⟩ := Fin.ext h
      rw [hp1, h1v] at hpk; omega
    omega
  rcases lt_or_gt_of_ne (fun h : ω p = ω q ↦ hpq.ne (ω.injective h)) with hlt | hgt_v
  · exact (avoidsPattern_perm31452_iff ω).mp hf.2.2 ⟨0, by omega⟩ ⟨1, h1⟩ p q z
      (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) hpq hqz'
      ⟨Fin.lt_def.mpr (by rw [hpos2.2]; dsimp; omega), Fin.lt_def.mpr (by omega),
        Fin.lt_def.mpr (by omega), hlt⟩
  · exact (avoidsPattern_perm321_iff ω).mp hf.2.1 p q z hpq hqz'
      ⟨Fin.lt_def.mpr (by omega), hgt_v⟩

private def slotEmb {k₀ m : ℕ} (hk2 : 2 ≤ k₀) (i₀ : Fin (k₀ - 1)) (j : Fin (m + 2)) :
    Fin (k₀ + m + 2) :=
  if j.val = 0 then ⟨i₀.val + 2, by have := i₀.isLt; omega⟩
  else if j.val = 1 then ⟨k₀ + 1, by omega⟩
  else ⟨k₀ + j.val, by have := j.isLt; omega⟩

private lemma slotEmb_strictMono {k₀ m : ℕ} (hk2 : 2 ≤ k₀) (i₀ : Fin (k₀ - 1)) :
    StrictMono (slotEmb (m := m) hk2 i₀) := fun a b hab ↦ Fin.lt_def.mpr <| by
  have := i₀.isLt; have := a.isLt; have := b.isLt; have : a.val < b.val := hab
  dsimp only [slotEmb]; split_ifs <;> dsimp <;> omega

private def expand31452Val (k₀ i₀ m : ℕ) (π' : Perm (Fin (m + 2))) (t : Fin (k₀ + m + 2)) :
    Fin (k₀ + m + 2) :=
  if t.val = 0 then ⟨k₀, by omega⟩
  else if t.val < i₀ + 2 then ⟨t.val - 1, by omega⟩
  else if t.val = i₀ + 2 then ⟨k₀ + (π' 0).val, by have := (π' 0).isLt; omega⟩
  else if t.val ≤ k₀ + 1 then ⟨t.val - 2, by omega⟩
  else ⟨k₀ + (π' ⟨t.val - k₀, by omega⟩).val, by
    have := (π' ⟨t.val - k₀, by omega⟩).isLt; omega⟩

private lemma expand31452Val_injective {k₀ m : ℕ} (hk2 : 2 ≤ k₀) (i₀ : Fin (k₀ - 1))
    {π' : Perm (Fin (m + 2))} (hπ1 : π' 1 = 0) :
    Function.Injective (expand31452Val k₀ i₀.val m π') := by
  have hi_lt : i₀.val < k₀ - 1 := i₀.isLt
  have hπ_pos : ∀ j : Fin (m + 2), j ≠ 1 → 1 ≤ (π' j).val := fun j hj ↦ by
    by_contra h0
    exact hj (π'.injective ((Fin.ext (show (π' j).val = 0 by omega)).trans hπ1.symm))
  have h0_pos : 1 ≤ (π' 0).val := hπ_pos 0 (Fin.ne_of_val_ne (by simp))
  intro a b hab
  have hv := congrArg Fin.val hab
  dsimp only [expand31452Val] at hv
  split_ifs at hv with ha0 hai1 hai2 hak hb0 hbi1 hbi2 hbk <;> dsimp only at hv
  all_goals
    try { exact Fin.ext (by omega) }
    try {
      have hpos : ∀ hlt : b.val - k₀ < m + 2,
          k₀ = k₀ + (π' ⟨b.val - k₀, hlt⟩).val → False := fun hlt hkv ↦ by
        have := hπ_pos ⟨b.val - k₀, hlt⟩ (Fin.ne_of_val_ne (by rw [Fin.val_one]; dsimp; omega))
        omega
      exact False.elim (hpos _ hv) }
    try {
      have hpos : ∀ hlt : a.val - k₀ < m + 2,
          k₀ + (π' ⟨a.val - k₀, hlt⟩).val = k₀ → False := fun hlt hkv ↦ by
        have := hπ_pos ⟨a.val - k₀, hlt⟩ (Fin.ne_of_val_ne (by rw [Fin.val_one]; dsimp; omega))
        omega
      exact False.elim (hpos _ hv) }
    try {
      have hpi : ∀ hlt : b.val - k₀ < m + 2,
          k₀ + (π' 0).val = k₀ + (π' ⟨b.val - k₀, hlt⟩).val → False := fun hlt hkv ↦ by
        have := congrArg Fin.val (π'.injective
          (Fin.ext (by omega) : π' 0 = π' ⟨b.val - k₀, hlt⟩))
        simp only [Fin.val_zero] at this; omega
      exact False.elim (hpi _ hv) }
    try {
      have hpi : ∀ hlt : a.val - k₀ < m + 2,
          k₀ + (π' ⟨a.val - k₀, hlt⟩).val = k₀ + (π' 0).val → False := fun hlt hkv ↦ by
        have := congrArg Fin.val (π'.injective
          (Fin.ext (by omega) : π' ⟨a.val - k₀, hlt⟩ = π' 0))
        simp only [Fin.val_zero] at this; omega
      exact False.elim (hpi _ hv) }
  have hpi : ∀ (ha : a.val - k₀ < m + 2) (hb : b.val - k₀ < m + 2),
      k₀ + (π' ⟨a.val - k₀, ha⟩).val = k₀ + (π' ⟨b.val - k₀, hb⟩).val → a = b :=
    fun ha hb hkv ↦ by
      have := congrArg Fin.val (π'.injective
        (Fin.ext (by omega) : π' ⟨a.val - k₀, ha⟩ = π' ⟨b.val - k₀, hb⟩))
      dsimp at this; exact Fin.ext (by omega)
  exact hpi _ _ hv

private noncomputable def expand31452 {k₀ m : ℕ} (hk2 : 2 ≤ k₀) (i₀ : Fin (k₀ - 1))
    (π' : Perm (Fin (m + 2))) (hπ1 : π' 1 = 0) : Perm (Fin (k₀ + m + 2)) :=
  Equiv.ofBijective (expand31452Val k₀ i₀.val m π')
    (Finite.injective_iff_bijective.mp (expand31452Val_injective hk2 i₀ hπ1))

private lemma expand31452_mem_iff {k₀ m : ℕ} (hk2 : 2 ≤ k₀) (i₀ : Fin (k₀ - 1))
    (π' : Perm (Fin (m + 2))) (hπ1 : π' 1 = 0) :
    expand31452 hk2 i₀ π' hπ1 ∈ fishburnAvoidingPos2 (k₀ + m + 2) [perm31452] ↔
      π' ∈ fishburnAvoidingPos2 (m + 2) [perm31452] := by
  let ω := expand31452 hk2 i₀ π' hπ1
  have hi_lt : i₀.val < k₀ - 1 := i₀.isLt
  have hπ_pos : ∀ j : Fin (m + 2), j ≠ 1 → 1 ≤ (π' j).val := fun j hj ↦ by
    by_contra h0
    exact hj (π'.injective ((Fin.ext (show (π' j).val = 0 by omega)).trans hπ1.symm))
  have h0_pos : 1 ≤ (π' 0).val := hπ_pos 0 (Fin.ne_of_val_ne (by simp))
  have hω1 : ω ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext <| by
    change (expand31452Val k₀ i₀.val m π' ⟨1, _⟩).val = 0
    dsimp only [expand31452Val]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
  have hemb_val : ∀ j : Fin (m + 2),
      (ω (slotEmb hk2 i₀ j)).val = if j.val = 1 then k₀ - 1 else k₀ + (π' j).val := fun j ↦ by
    change (expand31452Val k₀ i₀.val m π' (slotEmb hk2 i₀ j)).val = _
    have := j.isLt
    by_cases hj0 : j.val = 0
    · have hje : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hje]
      dsimp only [slotEmb]
      rw [ite_eq_left_iff.mpr (by omega)]
      dsimp only [expand31452Val]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; simp
    · by_cases hj1 : j.val = 1
      · have hje : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [hje]
        dsimp only [slotEmb]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
        dsimp only [expand31452Val]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
          ite_eq_left_iff.mpr (by omega)]
        dsimp; omega
      · have hje : (⟨k₀ + j.val - k₀, by omega⟩ : Fin (m + 2)) = j := Fin.ext (by dsimp; omega)
        dsimp only [slotEmb, expand31452Val]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj1)]
        dsimp
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
        dsimp; rw [hje, ite_eq_right_iff.mpr (fun h ↦ absurd h hj1)]
  have hemb_iso : IsOrderIsomorphic (fun j ↦ ω (slotEmb hk2 i₀ j)) π' := by
    rw [isOrderIsomorphic_def]; intro a b
    rw [Fin.lt_def, Fin.lt_def, hemb_val, hemb_val]
    have h1v : (π' 1).val = 0 := congrArg Fin.val hπ1
    by_cases ha1 : a.val = 1 <;> by_cases hb1 : b.val = 1
    · have hae : a = 1 := Fin.ext ha1; have hbe : b = 1 := Fin.ext hb1; subst hae hbe; simp
    · have hae : a = 1 := Fin.ext ha1; subst hae
      have := hπ_pos b (fun h ↦ hb1 (congrArg Fin.val h)); split_ifs; omega
    · have hbe : b = 1 := Fin.ext hb1; subst hbe
      have := hπ_pos a (fun h ↦ ha1 (congrArg Fin.val h)); split_ifs; omega
    · split_ifs; omega
  have havoid_imp : ∀ π : PatternPerm, ω.AvoidsPattern π → π'.AvoidsPattern π := fun π hωπ ↦ by
    rw [avoidsPattern_iff] at hωπ ⊢; intro hc
    rcases (containsPattern_iff_exists_orderEmbedding π' π).mp hc with ⟨e, hiso⟩
    exact hωπ ((containsPattern_iff_exists_orderEmbedding ω π).mpr
      ⟨e.trans (OrderEmbedding.ofStrictMono _ (slotEmb_strictMono hk2 i₀)),
        (isOrderIsomorphic_def _ _).mpr fun x y ↦
          ((isOrderIsomorphic_def _ _).mp hemb_iso (e x) (e y)).trans
            ((isOrderIsomorphic_def _ _).mp hiso x y)⟩)
  rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoidingPos2_of_lt (by omega),
    mem_fishburnAvoiding_pair, mem_fishburnAvoiding_pair]
  constructor
  · rintro ⟨⟨hf, h321, h31452⟩, _⟩
    refine ⟨⟨?_, havoid_imp _ h321, havoid_imp _ h31452⟩, hπ1⟩
    rw [isFishburn_iff_forall] at hf ⊢
    intro a k c hak hkc hca hakv hsucc
    have h1v : (π' 1).val = 0 := congrArg Fin.val hπ1
    have ha2 : 2 ≤ a.val := by
      by_contra hlt
      rcases (by omega : a.val = 0 ∨ a.val = 1) with ha0 | ha1
      · have hke : k = 1 := Fin.ext (by simp; omega); subst hke
        have : (π' a).val < 0 := h1v ▸ hakv; omega
      · have hae : a = 1 := Fin.ext ha1; subst hae
        have : (π' c).val < 0 := h1v ▸ hca; omega
    have hval_ge2 : ∀ u : Fin (m + 2), 2 ≤ u.val →
        (ω ⟨k₀ + u.val, by have := u.isLt; omega⟩).val = k₀ + (π' u).val := fun u hu ↦ by
      have h := hemb_val u; dsimp only [slotEmb] at h
      rwa [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega)] at h
    have hva := hval_ge2 a ha2; have hvk := hval_ge2 k (by omega)
    have hvc := hval_ge2 c (by have : k.val < c.val := hkc; omega)
    dsimp only [ω] at hva hvk hvc
    exact hf ⟨k₀ + a.val, by omega⟩ ⟨k₀ + k.val, by omega⟩ ⟨k₀ + c.val, by have := c.isLt; omega⟩
      (by dsimp; omega) (Fin.lt_def.mpr (by have : k.val < c.val := hkc; dsimp; omega))
      (Fin.lt_def.mpr (by have : (π' c).val < (π' a).val := hca; omega))
      (Fin.lt_def.mpr (by have : (π' a).val < (π' k).val := hakv; omega)) (by omega)
  · rintro ⟨⟨hf', h321', h31452'⟩, _⟩
    have hlo_val : ∀ u : Fin (k₀ + m + 2),
        (ω u).val < k₀ ↔ (1 ≤ u.val ∧ u.val ≤ k₀ + 1 ∧ u.val ≠ i₀.val + 2) := fun u ↦ by
      change (expand31452Val k₀ i₀.val m π' u).val < k₀ ↔ _
      dsimp only [expand31452Val]; split_ifs
      all_goals (dsimp; omega)
    have hlo_sm : ∀ u v : Fin (k₀ + m + 2), u < v → (ω u).val < k₀ → (ω v).val < k₀ →
        ω u < ω v := fun u v huv hu hv ↦ by
      have := (hlo_val u).mp hu; have := (hlo_val v).mp hv; have : u.val < v.val := huv
      rw [Fin.lt_def]
      change (expand31452Val k₀ i₀.val m π' u).val < (expand31452Val k₀ i₀.val m π' v).val
      dsimp only [expand31452Val]; split_ifs <;> dsimp <;> omega
    have hhi_iff : ∀ u : Fin (k₀ + m + 2),
        k₀ < (ω u).val ↔ (u.val = i₀.val + 2 ∨ k₀ + 2 ≤ u.val) := fun u ↦ by
      change k₀ < (expand31452Val k₀ i₀.val m π' u).val ↔ _
      dsimp only [expand31452Val]; split_ifs
      all_goals try (dsimp; omega)
      · have := hπ_pos ⟨u.val - k₀, by omega⟩
          (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
        dsimp; omega
    let proj : Fin (k₀ + m + 2) → Fin (m + 2) := fun u ↦
      if u.val = i₀.val + 2 then 0 else if hu : k₀ + 2 ≤ u.val then ⟨u.val - k₀, by omega⟩ else 1
    have hproj_val : ∀ u : Fin (k₀ + m + 2), k₀ < (ω u).val →
        (ω u).val = k₀ + (π' (proj u)).val := fun u hu ↦ by
      rcases (hhi_iff u).mp hu with hui | huk
      · dsimp only [proj]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hui h]
        change (expand31452Val k₀ i₀.val m π' u).val = k₀ + (π' 0).val
        dsimp only [expand31452Val]; split_ifs <;> try omega
        rfl
      · dsimp only [proj]
        rw [ite_eq_right_iff.mpr (by omega), dite_eq_left_of_eq_true (eq_true huk)]
        change (expand31452Val k₀ i₀.val m π' u).val = k₀ + (π' ⟨u.val - k₀, _⟩).val
        dsimp only [expand31452Val]; split_ifs <;> try omega
        rfl
    have hproj_lt : ∀ u v : Fin (k₀ + m + 2), u < v → k₀ < (ω u).val → k₀ < (ω v).val →
        proj u < proj v := fun u v huv hu hv ↦ by
      have : u.val < v.val := huv
      rcases (hhi_iff u).mp hu with hui | huk <;> rcases (hhi_iff v).mp hv with hvi | hvk
      · omega
      · dsimp only [proj]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hui h,
          ite_eq_right_iff.mpr (by omega), dite_eq_left_of_eq_true (eq_true hvk)]
        exact Fin.lt_def.mpr (by dsimp; omega)
      · omega
      · dsimp only [proj]
        rw [ite_eq_right_iff.mpr (by omega), dite_eq_left_of_eq_true (eq_true huk),
          ite_eq_right_iff.mpr (by omega), dite_eq_left_of_eq_true (eq_true hvk)]
        exact Fin.lt_def.mpr (by dsimp; omega)
    refine ⟨⟨?_, ?_, ?_⟩, hω1⟩
    · rw [isFishburn_iff_forall]
      intro a k c hak hkc hca hakv hsucc
      have hak_lt : (ω a).val < (ω k).val := hakv
      have hca_lt : (ω c).val < (ω a).val := hca
      have hkc_lt : k.val < c.val := hkc
      by_cases ha_hi : k₀ + 2 ≤ a.val
      · have hk_hi : k₀ + 2 ≤ k.val := by omega
        have hc_hi : k₀ + 2 ≤ c.val := by omega
        have hva := hproj_val a ((hhi_iff a).mpr (Or.inr ha_hi))
        have hvk := hproj_val k ((hhi_iff k).mpr (Or.inr hk_hi))
        have hvc := hproj_val c ((hhi_iff c).mpr (Or.inr hc_hi))
        dsimp only [proj] at hva hvk hvc
        rw [ite_eq_right_iff.mpr (by omega), dite_eq_left_of_eq_true (eq_true ha_hi)] at hva
        rw [ite_eq_right_iff.mpr (by omega), dite_eq_left_of_eq_true (eq_true hk_hi)] at hvk
        rw [ite_eq_right_iff.mpr (by omega), dite_eq_left_of_eq_true (eq_true hc_hi)] at hvc
        dsimp only [ω] at hva hvk hvc
        exact (isFishburn_iff_forall π').mp hf' ⟨a.val - k₀, by omega⟩ ⟨k.val - k₀, by omega⟩
          ⟨c.val - k₀, by omega⟩ (by dsimp; omega) (Fin.lt_def.mpr (by dsimp; omega))
          (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) (by omega)
      · change (expand31452Val k₀ i₀.val m π' a).val <
          (expand31452Val k₀ i₀.val m π' k).val at hak_lt
        by_cases ha0 : a.val = 0
        · dsimp only [expand31452Val] at hak_lt; split_ifs at hak_lt <;> dsimp at hak_lt <;> omega
        · by_cases ha1 : a.val = 1
          · have : (expand31452Val k₀ i₀.val m π' a).val = 0 := by
              dsimp only [expand31452Val]; split_ifs <;> dsimp <;> omega
            change (ω c).val < (expand31452Val k₀ i₀.val m π' a).val at hca_lt; omega
          · by_cases hai2 : a.val = i₀.val + 2
            · dsimp only [expand31452Val] at hak_lt
              split_ifs at hak_lt <;> dsimp at hak_lt <;> omega
            · have ha_lo : (ω a).val < k₀ := (hlo_val a).mpr ⟨by omega, by omega, hai2⟩
              have hva_pos : 1 ≤ (ω a).val := by
                change 1 ≤ (expand31452Val k₀ i₀.val m π' a).val
                dsimp only [expand31452Val]; split_ifs <;> dsimp <;> omega
              have hav : (ω a).val = if a.val < i₀.val + 2 then a.val - 1 else a.val - 2 := by
                change (expand31452Val k₀ i₀.val m π' a).val = _
                dsimp only [expand31452Val]; split_ifs <;> dsimp; omega
              let p : Fin (k₀ + m + 2) :=
                if (ω a).val = 1 then ⟨1, by omega⟩
                else if (ω a).val - 1 ≤ i₀.val then ⟨(ω a).val, by omega⟩
                else ⟨(ω a).val + 1, by omega⟩
              have hp_val : (ω p).val = (ω a).val - 1 := by
                change (expand31452Val k₀ i₀.val m π' p).val = (ω a).val - 1
                by_cases h1w : (ω a).val = 1
                · have hp_eq : p = ⟨1, by omega⟩ := by
                    dsimp only [p]; exact ite_eq_left_iff.mpr fun h ↦ absurd h1w h
                  rw [hp_eq]; dsimp only [expand31452Val]; dsimp; omega
                · by_cases hle : (ω a).val - 1 ≤ i₀.val
                  · have hp_eq : p = ⟨(ω a).val, by omega⟩ := by
                      dsimp only [p]
                      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1w),
                        ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
                    rw [hp_eq]; dsimp only [expand31452Val]
                    rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
                  · have hp_eq : p = ⟨(ω a).val + 1, by omega⟩ := by
                      dsimp only [p]
                      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1w),
                        ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
                    rw [hp_eq]; dsimp only [expand31452Val]
                    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
                      ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
                    dsimp; omega
              have hva_le : (ω a).val ≤ a.val - 1 := by split_ifs at hav <;> omega
              have hp_lt_c : p < c := Fin.lt_def.mpr <| by
                have h1mod : 1 % (k₀ + m + 2) = 1 := Nat.mod_eq_of_lt (by omega)
                dsimp only [p]; split_ifs <;> dsimp <;> (try rw [h1mod])
                all_goals omega
              exact hp_lt_c.ne (ω.injective (Fin.ext (by dsimp only [ω] at *; omega)))
    · rw [avoidsPattern_perm321_iff]
      intro p q r hpq hqr ⟨hrq, hqp⟩
      by_cases hq_le : (ω q).val ≤ k₀
      · have hq0 : 0 < q.val := lt_of_le_of_lt (Nat.zero_le p.val) hpq
        have hq_ne_k : (ω q).val ≠ k₀ := fun heq ↦ by
          have h0k : (ω ⟨0, by omega⟩).val = k₀ := by
            change (expand31452Val k₀ i₀.val m π' ⟨0, by omega⟩).val = k₀
            dsimp [expand31452Val]
          exact (ne_of_gt hq0) (congrArg Fin.val (ω.injective (Fin.ext (heq.trans h0k.symm))))
        have hq_lt : (ω q).val < k₀ := by omega
        exact lt_asymm hrq (hlo_sm q r hqr hq_lt (lt_trans (Fin.lt_def.mp hrq) hq_lt))
      · have hq_gt : k₀ < (ω q).val := not_le.mp hq_le
        have hp_gt : k₀ < (ω p).val := lt_trans hq_gt (Fin.lt_def.mp hqp)
        have hq_pos : k₀ + 2 ≤ q.val := by
          rcases (hhi_iff p).mp hp_gt with _ | _ <;> rcases (hhi_iff q).mp hq_gt with _ | hqk
          all_goals (have : p.val < q.val := hpq; omega)
        have hr_gt : k₀ < (ω r).val :=
          (hhi_iff r).mpr (Or.inr (by have : q.val < r.val := hqr; omega))
        have hvp := hproj_val p hp_gt; have hvq := hproj_val q hq_gt; have hvr := hproj_val r hr_gt
        exact (avoidsPattern_perm321_iff π').mp h321' (proj p) (proj q) (proj r)
          (hproj_lt p q hpq hp_gt hq_gt) (hproj_lt q r hqr hq_gt hr_gt)
          ⟨Fin.lt_def.mpr (by have : (ω r).val < (ω q).val := hrq; omega),
           Fin.lt_def.mpr (by have : (ω q).val < (ω p).val := hqp; omega)⟩
    · rw [avoidsPattern_perm31452_iff]
      intro a b c d e hab hbc hcd hde ⟨hbe, hea, hac, hcdv⟩
      have ha_gt : k₀ < (ω a).val := by
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with ha_eq | ha_lt
        · have hc_gt : k₀ < (ω c).val := by have : (ω a).val < (ω c).val := hac; omega
          have hd_gt : k₀ < (ω d).val := lt_trans hc_gt (Fin.lt_def.mp hcdv)
          have he_lt : (ω e).val < k₀ := by have : (ω e).val < (ω a).val := hea; omega
          have he_le : e.val ≤ k₀ + 1 := ((hlo_val e).mp he_lt).2.1
          have : c.val < d.val := hcd; have : d.val < e.val := hde
          rcases (hhi_iff c).mp hc_gt with _ | _ <;> rcases (hhi_iff d).mp hd_gt with _ | _ <;>
            omega
        · exact lt_asymm (hbe.trans hea) (hlo_sm a b hab ha_lt
            (lt_trans (Fin.lt_def.mp (hbe.trans hea)) ha_lt))
      have hc_gt : k₀ < (ω c).val := lt_trans ha_gt (Fin.lt_def.mp hac)
      have hd_gt : k₀ < (ω d).val := lt_trans hc_gt (Fin.lt_def.mp hcdv)
      have hc_pos : k₀ + 2 ≤ c.val := by
        rcases (hhi_iff a).mp ha_gt with _ | _ <;> rcases (hhi_iff c).mp hc_gt with _ | hck
        all_goals (have : a.val < b.val := hab; have : b.val < c.val := hbc; omega)
      have he_gt : k₀ < (ω e).val := (hhi_iff e).mpr (Or.inr
        (by have : c.val < d.val := hcd; have : d.val < e.val := hde; omega))
      have hva := hproj_val a ha_gt; have hvc := hproj_val c hc_gt
      have hvd := hproj_val d hd_gt; have hve := hproj_val e he_gt
      by_cases hb_gt : k₀ < (ω b).val
      · have hvb := hproj_val b hb_gt
        exact (avoidsPattern_perm31452_iff π').mp h31452' (proj a) (proj b) (proj c)
          (proj d) (proj e) (hproj_lt a b hab ha_gt hb_gt) (hproj_lt b c hbc hb_gt hc_gt)
          (hproj_lt c d hcd hc_gt hd_gt) (hproj_lt d e hde hd_gt he_gt)
          ⟨Fin.lt_def.mpr (by have : (ω b).val < (ω e).val := hbe; omega),
           Fin.lt_def.mpr (by have : (ω e).val < (ω a).val := hea; omega),
           Fin.lt_def.mpr (by have : (ω a).val < (ω c).val := hac; omega),
           Fin.lt_def.mpr (by have : (ω c).val < (ω d).val := hcdv; omega)⟩
      · have hb_ne_k : (ω b).val ≠ k₀ := fun heq ↦ by
          have h0k : (ω ⟨0, by omega⟩).val = k₀ := by
            change (expand31452Val k₀ i₀.val m π' ⟨0, by omega⟩).val = k₀
            dsimp [expand31452Val]
          have : 0 < b.val := lt_of_le_of_lt (Nat.zero_le a.val) hab
          exact (ne_of_gt this) (congrArg Fin.val (ω.injective (Fin.ext (heq.trans h0k.symm))))
        have hb_le : b.val ≤ k₀ + 1 := ((hlo_val b).mp (by omega)).2.1
        have hai : a.val = i₀.val + 2 := by
          rcases (hhi_iff a).mp ha_gt with hai | _
          · exact hai
          · have : a.val < b.val := hab; omega
        have hpa : proj a = 0 := by
          dsimp only [proj]; exact ite_eq_left_iff.mpr fun h ↦ absurd hai h
        have hpc : 2 ≤ (proj c).val := by
          dsimp only [proj]
          rw [ite_eq_right_iff.mpr (by omega), dite_eq_left_of_eq_true (eq_true hc_pos)]
          dsimp; omega
        have h1v : (π' 1).val = 0 := congrArg Fin.val hπ1
        exact (avoidsPattern_perm31452_iff π').mp h31452' 0 1 (proj c) (proj d) (proj e)
          (Fin.lt_def.mpr (by simp)) (Fin.lt_def.mpr (by change 1 < (proj c).val; omega))
          (hproj_lt c d hcd hc_gt hd_gt) (hproj_lt d e hde hd_gt he_gt)
          ⟨Fin.lt_def.mpr (by omega),
           Fin.lt_def.mpr (by rw [← hpa]; have : (ω e).val < (ω a).val := hea; omega),
           Fin.lt_def.mpr (by rw [← hpa]; have : (ω a).val < (ω c).val := hac; omega),
           Fin.lt_def.mpr (by have : (ω c).val < (ω d).val := hcdv; omega)⟩

private lemma card_pos2_case3b_perm31452 {n k₀ : ℕ} (hn : 3 ≤ n) (hk2 : 2 ≤ k₀) (hkn : k₀ < n) :
    ((fishburnAvoidingPos2 n [perm31452]).filter fun ω ↦
      (ω ⟨0, by omega⟩).val = k₀ ∧ (ω.symm ⟨k₀ - 1, by omega⟩).val = k₀ + 1).card =
      (k₀ - 1) * (fishburnAvoidingPos2 (n - k₀) [perm31452]).card := by
  classical
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkn) with rfl | hk_lt2
  · have hemp1 : ((fishburnAvoidingPos2 (k₀ + 1) [perm31452]).filter fun ω ↦
        (ω ⟨0, by omega⟩).val = k₀ ∧ (ω.symm ⟨k₀ - 1, by omega⟩).val = k₀ + 1) = ∅ := by
      ext ω; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, _, hz⟩; have := (ω.symm ⟨k₀ - 1, by omega⟩).isLt; omega
    have hemp2 : fishburnAvoidingPos2 (k₀ + 1 - k₀) [perm31452] = ∅ := by
      ext ω; simp only [mem_fishburnAvoidingPos2, Finset.notMem_empty, iff_false]
      rintro ⟨_, _, _, hlt, _⟩; omega
    rw [hemp1, hemp2, Finset.card_empty, Finset.card_empty, mul_zero]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk_lt2
    have hn_eq : n = k₀ + m + 2 := by omega
    subst hn_eq
    have heq_sub : k₀ + m + 2 - k₀ = m + 2 := by omega
    rw [heq_sub]
    have h1 : 1 < k₀ + m + 2 := by omega
    let Cod := {ω : Perm (Fin (k₀ + m + 2)) //
      ω ∈ (fishburnAvoidingPos2 (k₀ + m + 2) [perm31452]).filter fun ω ↦
        (ω ⟨0, by omega⟩).val = k₀ ∧ (ω.symm ⟨k₀ - 1, by omega⟩).val = k₀ + 1}
    let Src := Fin (k₀ - 1) ×
      {π' : Perm (Fin (m + 2)) // π' ∈ fishburnAvoidingPos2 (m + 2) [perm31452]}
    suffices hequiv : Src ≃ Cod by
      rw [← Fintype.card_coe, ← Fintype.card_congr hequiv, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_coe]
    refine Equiv.ofBijective
      (fun p ↦ ⟨expand31452 hk2 p.1 p.2.1
          ((mem_fishburnAvoidingPos2_of_lt (by omega) [perm31452] p.2.1).mp p.2.2).2,
        Finset.mem_filter.mpr ⟨(expand31452_mem_iff hk2 p.1 p.2.1 _).mpr p.2.2,
          by
            change (expand31452Val k₀ p.1.val m p.2.1 ⟨0, by omega⟩).val = k₀
            dsimp only [expand31452Val]; dsimp,
          by
            let eω := expand31452 hk2 p.1 p.2.1
              ((mem_fishburnAvoidingPos2_of_lt (by omega) [perm31452] p.2.1).mp p.2.2).2
            have hval : eω ⟨k₀ + 1, by omega⟩ = ⟨k₀ - 1, by omega⟩ := Fin.ext <| by
              change (expand31452Val k₀ p.1.val m p.2.1 ⟨k₀ + 1, by omega⟩).val = k₀ - 1
              have := p.1.isLt; dsimp only [expand31452Val]; dsimp; split_ifs <;> dsimp <;> omega
            exact congrArg Fin.val ((Equiv.symm_apply_eq eω).mpr hval.symm)⟩⟩)
      ⟨?_, ?_⟩
    · rintro ⟨i₁, π₁, hπ₁⟩ ⟨i₂, π₂, hπ₂⟩ heq
      have hπ1_1 := ((mem_fishburnAvoidingPos2_of_lt (by omega) [perm31452] π₁).mp hπ₁).2
      have hπ2_1 := ((mem_fishburnAvoidingPos2_of_lt (by omega) [perm31452] π₂).mp hπ₂).2
      have h0_1 : 1 ≤ (π₁ 0).val := pell_pos_val_head_of_pos2 (by omega) hπ1_1
      have h0_2 : 1 ≤ (π₂ 0).val := pell_pos_val_head_of_pos2 (by omega) hπ2_1
      have hωeq : ∀ t : Fin (k₀ + m + 2),
          (expand31452Val k₀ i₁.val m π₁ t).val = (expand31452Val k₀ i₂.val m π₂ t).val :=
        fun t ↦ congrArg (fun x : Cod ↦ (x.1 t).val) heq
      have hi_eq : i₁ = i₂ := by
        by_contra hne
        have hv := hωeq ⟨i₁.val + 2, by have := i₁.isLt; omega⟩
        have : i₁.val ≠ i₂.val := fun h ↦ hne (Fin.ext h)
        have := i₁.isLt; have := i₂.isLt
        dsimp only [expand31452Val] at hv; dsimp at hv; split_ifs at hv <;> dsimp at hv <;> omega
      subst hi_eq
      refine Prod.ext rfl (Subtype.ext ?_)
      dsimp only
      ext j
      by_cases hj0 : j.val = 0
      · have hje : j = 0 := Fin.ext hj0; subst hje
        have hv := hωeq ⟨i₁.val + 2, by have := i₁.isLt; omega⟩
        have := i₁.isLt; dsimp only [expand31452Val] at hv
        dsimp at hv; split_ifs at hv <;> dsimp at hv <;> omega
      · by_cases hj1 : j.val = 1
        · have hje : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [hje]
          exact (congrArg Fin.val hπ1_1).trans (congrArg Fin.val hπ2_1).symm
        · have hv := hωeq ⟨k₀ + j.val, by have := j.isLt; omega⟩
          have := i₁.isLt
          have hje : (⟨k₀ + j.val - k₀, by have := j.isLt; omega⟩ : Fin (m + 2)) = j :=
            Fin.ext (by dsimp; omega)
          dsimp only [expand31452Val] at hv
          split_ifs at hv <;> dsimp at hv <;> (try omega)
          rw [hje] at hv; omega
    · intro ω
      rcases Finset.mem_filter.mp ω.2 with ⟨hω_pos2, hk₀_eq, hz_eq⟩
      have hpos2 := (mem_fishburnAvoidingPos2_of_lt h1 [perm31452] ω.1).mp hω_pos2
      have hf := mem_fishburnAvoiding_pair.mp hpos2.1
      let z : Fin (k₀ + m + 2) := ω.1.symm ⟨k₀ - 1, by omega⟩
      have hzk : (ω.1 z).val = k₀ - 1 := congrArg Fin.val (ω.1.apply_symm_apply _)
      let L : Finset (Fin (k₀ + m + 2)) :=
        Finset.univ.filter fun s ↦ 2 ≤ s.val ∧ s.val < k₀ + 1 ∧ k₀ < (ω.1 s).val
      let S₀ : Finset (Fin (k₀ + m + 2)) :=
        Finset.univ.filter fun s ↦ 2 ≤ s.val ∧ s.val < k₀ + 1 ∧ (ω.1 s).val ≤ k₀
      let V₀ : Finset (Fin (k₀ + m + 2)) :=
        Finset.univ.filter fun v ↦ 1 ≤ v.val ∧ v.val < k₀ - 1
      have himg₀ : S₀.image ω.1 = V₀ := by
        refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_
        · rcases Finset.mem_image.mp hv with ⟨s, hs, rfl⟩
          rcases (Finset.mem_filter.mp hs).2 with ⟨hs2, hsk, hsv⟩
          have h1v : (ω.1 ⟨1, h1⟩).val = 0 := congrArg Fin.val hpos2.2
          have hne0 : (ω.1 s).val ≠ 0 := fun h ↦ by
            have := congrArg Fin.val (ω.1.injective (Fin.ext (h.trans h1v.symm)))
            change s.val = 1 at this; omega
          have hnek : (ω.1 s).val ≠ k₀ := fun h ↦ by
            have := congrArg Fin.val (ω.1.injective (Fin.ext (h.trans hk₀_eq.symm)))
            change s.val = 0 at this; omega
          have hnek1 : (ω.1 s).val ≠ k₀ - 1 := fun h ↦ by
            have hse : s = z := ω.1.injective (Fin.ext (h.trans hzk.symm)); rw [hse] at hsk; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
        · have hsubV : V₀.image ω.1.symm ⊆ S₀ := fun p hp ↦ by
            rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
            rcases (Finset.mem_filter.mp hv).2 with ⟨hv1, hv2⟩
            have hplt := pell_symm_lt_of_lt_head h1 hf.2.1 hpos2.2 hv1 hv2 (by omega)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              pell_symm_ge_two_of_pos2 h1 hpos2.2 v.isLt (by omega) (by omega),
              by have : (ω.1.symm v).val < z.val := hplt; omega,
              by rw [ω.1.apply_symm_apply]; omega⟩
          have hle := Finset.card_le_card hsubV
          rw [Finset.card_image_of_injective V₀ ω.1.symm.injective] at hle
          rwa [Finset.card_image_of_injective S₀ ω.1.injective]
      have hL_card : L.card = 1 := by
        have hpart : S₀.card + L.card = k₀ - 1 := by
          have hunion : S₀ ∪ L = Finset.univ.filter fun s : Fin (k₀ + m + 2) ↦
              2 ≤ s.val ∧ s.val < k₀ + 1 := by
            ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S₀, L]
            exact ⟨fun h ↦ h.elim (fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩) (fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩),
              fun ⟨h1, h2⟩ ↦ (le_or_gt (ω.1 s).val k₀).imp
                (fun h ↦ ⟨h1, h2, h⟩) (fun h ↦ ⟨h1, h2, h⟩)⟩
          have hdisj : Disjoint S₀ L := by
            rw [Finset.disjoint_left]; intro s hs1 hs2
            have := (Finset.mem_filter.mp hs1).2; have := (Finset.mem_filter.mp hs2).2; omega
          rw [← Finset.card_union_of_disjoint hdisj, hunion,
            card_fin_Ico_filter 2 (k₀ + 1) (by omega)]; omega
        have hSc : S₀.card = k₀ - 2 := by
          rw [← Finset.card_image_of_injective S₀ ω.1.injective, himg₀,
            card_fin_Ico_filter 1 (k₀ - 1) (by omega)]; omega
        omega
      obtain ⟨s, hs_eqL⟩ := Finset.card_eq_one.mp hL_card
      have hs_mem := (Finset.mem_filter.mp (hs_eqL ▸ Finset.mem_singleton_self s)).2
      let i₀ : Fin (k₀ - 1) := ⟨s.val - 2, by omega⟩
      have hi_lt : i₀.val < k₀ - 1 := i₀.isLt
      have hs_val : s.val = i₀.val + 2 := by dsimp [i₀]; omega
      have hs_fin : s = ⟨i₀.val + 2, by omega⟩ := Fin.ext hs_val
      have hgt0 : k₀ < (ω.1 ⟨i₀.val + 2, by omega⟩).val := hs_fin ▸ hs_mem.2.2
      have hS₀_eq : S₀ = Finset.univ.filter fun u : Fin (k₀ + m + 2) ↦
          2 ≤ u.val ∧ u.val < k₀ + 1 ∧ u.val ≠ i₀.val + 2 := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₀]
        refine ⟨fun ⟨hu2, huk, huv⟩ ↦ ⟨hu2, huk, fun hui ↦ ?_⟩,
          fun ⟨hu2, huk, hui⟩ ↦ ⟨hu2, huk, ?_⟩⟩
        · have hue : u = s := Fin.ext (hui.trans hs_val.symm); rw [hue] at huv; omega
        · by_contra hgt
          have huL : u ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2, huk, not_le.mp hgt⟩
          rw [hs_eqL, Finset.mem_singleton] at huL; exact hui (huL ▸ hs_val)
      have hsm_S₀ : ∀ u₁ ∈ S₀, ∀ u₂ ∈ S₀, u₁ < u₂ → ω.1 u₁ < ω.1 u₂ :=
        fun u₁ hu₁ u₂ hu₂ hu12 ↦ by
          have hv1 := (Finset.mem_filter.mp (himg₀ ▸ Finset.mem_image_of_mem ω.1 hu₁)).2
          have hv2 := (Finset.mem_filter.mp (himg₀ ▸ Finset.mem_image_of_mem ω.1 hu₂)).2
          rcases lt_or_gt_of_ne (fun h ↦ hu12.ne (ω.1.injective (Fin.ext h))) with hlt | hgt
          · exact hlt
          · have hlt_p := pell_symm_lt_of_lt_head h1 hf.2.1 hpos2.2 hv2.1 hgt (by omega)
            simp only [Fin.eta, ω.1.symm_apply_apply] at hlt_p
            exact absurd hlt_p (not_lt_of_gt hu12)
      have hgt_tail : ∀ j : Fin (m + 2), 2 ≤ j.val →
          k₀ < (ω.1 ⟨k₀ + j.val, by have := j.isLt; omega⟩).val := fun j hj2 ↦ by
        by_contra hle
        have hpos_le := pell_symm_le_pred_pos h1 hf.2.1 hpos2.2 hk₀_eq hk2 (not_lt.mp hle)
        rw [Fin.eta, ω.1.symm_apply_apply, hz_eq] at hpos_le
        change k₀ + j.val ≤ k₀ + 1 at hpos_le; omega
      have hemb_gt : ∀ j : Fin (m + 2), j.val ≠ 1 → k₀ < (ω.1 (slotEmb hk2 i₀ j)).val :=
        fun j hj1 ↦ by
          by_cases hj0 : j.val = 0
          · have hje : j = 0 := Fin.ext hj0; subst hje; exact hgt0
          · have h := hgt_tail j (by omega)
            dsimp only [slotEmb]
            rwa [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hj0),
              ite_eq_right_iff.mpr (fun hp ↦ absurd hp hj1)]
      let shFun : Fin (m + 2) → Fin (m + 2) := fun j ↦
        if j.val = 1 then 0
        else ⟨(ω.1 (slotEmb hk2 i₀ j)).val - k₀, by have := (ω.1 (slotEmb hk2 i₀ j)).isLt; omega⟩
      have hsh_inj : Function.Injective shFun := fun a b hab ↦ by
        have hv := congrArg Fin.val hab; dsimp only [shFun] at hv
        by_cases ha1 : a.val = 1 <;> by_cases hb1 : b.val = 1
        · exact Fin.ext (ha1.trans hb1.symm)
        · have := hemb_gt b hb1; split_ifs at hv; dsimp at hv; omega
        · have := hemb_gt a ha1; split_ifs at hv; dsimp at hv; omega
        · have := hemb_gt a ha1; have := hemb_gt b hb1
          rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp ha1),
            ite_eq_right_iff.mpr (fun hp ↦ absurd hp hb1)] at hv
          dsimp at hv
          exact (slotEmb_strictMono hk2 i₀).injective (ω.1.injective (Fin.ext (by omega)))
      let π' : Perm (Fin (m + 2)) :=
        Equiv.ofBijective shFun (Finite.injective_iff_bijective.mp hsh_inj)
      have hπ1 : π' 1 = 0 := by change shFun 1 = 0; dsimp [shFun]
      have hexp_eq : expand31452 hk2 i₀ π' hπ1 = ω.1 := by
        ext t
        change (expand31452Val k₀ i₀.val m π' t).val = (ω.1 t).val
        dsimp only [expand31452Val]
        split_ifs with ht0 hti1 hti2 htk
        · have hte : t = ⟨0, by omega⟩ := Fin.ext ht0; rw [hte]; exact hk₀_eq.symm
        · by_cases ht1 : t.val = 1
          · have hte : t = ⟨1, h1⟩ := Fin.ext ht1; rw [hte]
            exact (congrArg Fin.val hpos2.2).symm
          · have htS : t ∈ S₀ := by
              rw [hS₀_eq]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, by omega⟩
            have hvt := (Finset.mem_filter.mp (himg₀ ▸ Finset.mem_image_of_mem ω.1 htS)).2
            have hcard := card_filter_lt_eq_of_strictMono_image ω.1 himg₀ hsm_S₀ htS
            have hSl : S₀.filter (· < t) =
                Finset.univ.filter fun u : Fin (k₀ + m + 2) ↦ 2 ≤ u.val ∧ u.val < t.val := by
              rw [hS₀_eq]; ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
            have hVl : V₀.filter (· < ω.1 t) =
                Finset.univ.filter fun v : Fin (k₀ + m + 2) ↦ 1 ≤ v.val ∧ v.val < (ω.1 t).val := by
              ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, V₀, Fin.lt_def]; omega
            rw [hSl, hVl, card_fin_Ico_filter 2 t.val (by omega),
              card_fin_Ico_filter 1 (ω.1 t).val (by omega)] at hcard
            dsimp; omega
        · have hte : t = ⟨i₀.val + 2, by omega⟩ := Fin.ext hti2; rw [hte]
          change k₀ + (shFun 0).val = _; dsimp only [shFun, slotEmb]
          simp only [Fin.val_zero]; dsimp; omega
        · by_cases htk1 : t.val = k₀ + 1
          · have hte : t = z := Fin.ext (htk1.trans hz_eq.symm)
            rw [hte, hzk]; dsimp; omega
          · have htS : t ∈ S₀ := by
              rw [hS₀_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, hti2⟩
            have hvt := (Finset.mem_filter.mp (himg₀ ▸ Finset.mem_image_of_mem ω.1 htS)).2
            have hcard := card_filter_lt_eq_of_strictMono_image ω.1 himg₀ hsm_S₀ htS
            have hSl : S₀.filter (· < t) = Finset.univ.filter fun u : Fin (k₀ + m + 2) ↦
                2 ≤ u.val ∧ u.val < t.val ∧ u.val ≠ i₀.val + 2 := by
              rw [hS₀_eq]; ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
            have hVl : V₀.filter (· < ω.1 t) =
                Finset.univ.filter fun v : Fin (k₀ + m + 2) ↦ 1 ≤ v.val ∧ v.val < (ω.1 t).val := by
              ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, V₀, Fin.lt_def]; omega
            rw [hSl, hVl, card_fin_Ico_ne_filter 2 t.val (i₀.val + 2) (by omega) (by omega)
              (by omega), card_fin_Ico_filter 1 (ω.1 t).val (by omega)] at hcard
            dsimp; omega
        · change k₀ + (shFun ⟨t.val - k₀, by omega⟩).val = _
          have hj0 : t.val - k₀ ≠ 0 := by omega
          have hj1 : t.val - k₀ ≠ 1 := by omega
          have hslot : slotEmb hk2 i₀ ⟨t.val - k₀, by omega⟩ = t := Fin.ext <| by
            dsimp only [slotEmb]; split_ifs <;> dsimp <;> omega
          have hval : (ω.1 (slotEmb hk2 i₀ ⟨t.val - k₀, by omega⟩)).val = (ω.1 t).val :=
            congrArg (fun x ↦ (ω.1 x).val) hslot
          have hgt := hgt_tail ⟨t.val - k₀, by omega⟩ (by dsimp; omega)
          have hte : (⟨k₀ + (t.val - k₀), by omega⟩ : Fin (k₀ + m + 2)) = t :=
            Fin.ext (by dsimp; omega)
          rw [hte] at hgt
          dsimp only [shFun]
          rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hj1)]
          dsimp; omega
      have hπ_mem : π' ∈ fishburnAvoidingPos2 (m + 2) [perm31452] :=
        (expand31452_mem_iff hk2 i₀ π' hπ1).mp (hexp_eq.symm ▸ hω_pos2)
      exact ⟨⟨i₀, ⟨π', hπ_mem⟩⟩, Subtype.ext hexp_eq⟩

end Case3bSlotBijection

section MainEnumeration

private lemma main_31452_simultaneous :
    ∀ n : ℕ,
      (fishburnAvoiding n [PatternPerm.perm321, perm31452]).card = pellQ n ∧
      (1 ≤ n → (fishburnAvoidingPos1 n [perm31452]).card = pellQ (n - 1)) ∧
      (1 ≤ n → (fishburnAvoidingPos2 n [perm31452]).card = Nat.pell (n - 1)) := by
  intro n
  refine Nat.strongRecOn n fun n ih ↦ ?_
  match n with
  | 0 => exact ⟨by rw [pellQ_zero]; decide, fun h ↦ absurd h (by decide),
      fun h ↦ absurd h (by decide)⟩
  | 1 => exact ⟨by rw [pellQ_one]; decide, fun _ ↦ by rw [pellQ_zero]; decide,
      fun _ ↦ by rw [Nat.pell_zero]; decide⟩
  | 2 => exact ⟨by rw [pellQ_two]; decide, fun _ ↦ by rw [pellQ_one]; decide,
      fun _ ↦ by rw [Nat.pell_one]; decide⟩
  | m + 3 =>
    have hn3 : 3 ≤ m + 3 := by omega
    have h1lt : 1 < m + 3 := by omega
    have hpos1 : (fishburnAvoidingPos1 (m + 3) [perm31452]).card = pellQ (m + 2) := by
      rw [card_fishburnAvoidingPos1_succ_of_perm_zero_ne_zero (m + 2) [perm31452]
        (fun σ hσ ↦ by rw [List.mem_singleton.mp hσ]; decide)]
      exact (ih (m + 2) (by omega)).1
    have hpos2 : (fishburnAvoidingPos2 (m + 3) [perm31452]).card = Nat.pell (m + 2) := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := fishburnAvoidingPos2 (m + 3) [perm31452])
        (f := fun ω : Perm (Fin (m + 3)) ↦ (ω ⟨0, by omega⟩).val)
        (t := Finset.Icc 1 (m + 2))
        (fun ω hω ↦ Finset.mem_coe.mpr <| Finset.mem_Icc.mpr <| by
          dsimp only
          exact ⟨pell_pos_val_head_of_pos2 h1lt
            ((mem_fishburnAvoidingPos2_of_lt h1lt [perm31452] ω).mp hω).2,
            by have := (ω ⟨0, by omega⟩).isLt; omega⟩)
      have hsplit : Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) := by
        ext k₀; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hfib, hsplit, Finset.sum_insert (by simp)]
      have hk1 : ((fishburnAvoidingPos2 (m + 3) [perm31452]).filter fun ω ↦
          (ω ⟨0, by omega⟩).val = 1).card = pellQ (m + 1) := by
        simpa using (card_pos2_head_eq_one_of_perm_head (m + 1) (π := perm31452)
          (by decide) (by decide) (by decide)).trans (ih (m + 1) (by omega)).1
      have hksum :
          ∑ k₀ ∈ Finset.Icc 2 (m + 2),
            ((fishburnAvoidingPos2 (m + 3) [perm31452]).filter fun ω ↦
              (ω ⟨0, by omega⟩).val = k₀).card =
          ∑ k ∈ Finset.Icc 3 (m + 3),
            ((k - 2) * Nat.pell (m + 3 - k) + pellQ (m + 3 - k)) := by
        refine Finset.sum_bij (fun k₀ _ ↦ k₀ + 1)
          (fun k₀ hk₀ ↦ by simp only [Finset.mem_Icc] at hk₀ ⊢; omega)
          (fun _ _ _ _ heq ↦ by omega)
          (fun k hk ↦ ⟨k - 1, by simp only [Finset.mem_Icc] at hk ⊢; omega, by
            simp only [Finset.mem_Icc] at hk; omega⟩)
          fun k₀ hk₀ ↦ ?_
        rcases Finset.mem_Icc.mp hk₀ with ⟨hk2, hkm⟩
        have hdich :
            ((fishburnAvoidingPos2 (m + 3) [perm31452]).filter fun ω ↦
              (ω ⟨0, by omega⟩).val = k₀).card =
            ((fishburnAvoidingPos2 (m + 3) [perm31452]).filter fun ω ↦
              (ω ⟨0, by omega⟩).val = k₀ ∧ (ω.symm ⟨k₀ - 1, by omega⟩).val = k₀).card +
            ((fishburnAvoidingPos2 (m + 3) [perm31452]).filter fun ω ↦
              (ω ⟨0, by omega⟩).val = k₀ ∧ (ω.symm ⟨k₀ - 1, by omega⟩).val = k₀ + 1).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext ω; simp only [Finset.mem_union, Finset.mem_filter]
            refine ⟨fun ⟨hω, hk₀_eq⟩ ↦ ?_, fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.1⟩)
              (fun h2 ↦ ⟨h2.1, h2.2.1⟩)⟩
            have hpos2_ω := (mem_fishburnAvoidingPos2_of_lt h1lt [perm31452] ω).mp hω
            have hf_ω := mem_fishburnAvoiding_pair.mp hpos2_ω.1
            have hle1 := pell_le_symm_pred_of_pos2 h1lt hf_ω.2.1 hpos2_ω.2 hk₀_eq hk2
            have hle2 := symm_pred_le_add_one_of_perm31452 hn3 hω hk₀_eq hk2
            rcases (by omega : (ω.symm ⟨k₀ - 1, by omega⟩).val = k₀ ∨
                (ω.symm ⟨k₀ - 1, by omega⟩).val = k₀ + 1) with hz0 | hz1
            · exact Or.inl ⟨hω, hk₀_eq, hz0⟩
            · exact Or.inr ⟨hω, hk₀_eq, hz1⟩
          · rw [Finset.disjoint_left]; intro ω h1' h2'
            have := (Finset.mem_filter.mp h1').2; have := (Finset.mem_filter.mp h2').2; omega
        have h3a : ((fishburnAvoidingPos2 (m + 3) [perm31452]).filter fun ω ↦
            (ω ⟨0, by omega⟩).val = k₀ ∧ (ω.symm ⟨k₀ - 1, by omega⟩).val = k₀).card =
            pellQ (m + 3 - (k₀ + 1)) := by
          rw [card_pos2_headLastPerm_directSum hn3 hk2 (by omega)
            isSumIndecomposable_paper_patterns.2.2.2.2.1 perm231_le_perm31452,
            (ih _ (by omega)).1]
          congr 1; omega
        have h3b : ((fishburnAvoidingPos2 (m + 3) [perm31452]).filter fun ω ↦
            (ω ⟨0, by omega⟩).val = k₀ ∧ (ω.symm ⟨k₀ - 1, by omega⟩).val = k₀ + 1).card =
            (k₀ + 1 - 2) * Nat.pell (m + 3 - (k₀ + 1)) := by
          rw [card_pos2_case3b_perm31452 hn3 hk2 (by omega),
            (ih (m + 3 - k₀) (by omega)).2.2 (by omega),
            show k₀ - 1 = k₀ + 1 - 2 by omega,
            show m + 3 - k₀ - 1 = m + 3 - (k₀ + 1) by omega]
        rw [hdich, h3a, h3b, add_comm]
      rw [hk1, hksum]
      simpa [show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega] using
        eq_q_add_kp (n := m + 3) (by omega)
    have htot : (fishburnAvoiding (m + 3) [PatternPerm.perm321, perm31452]).card =
        pellQ (m + 3) := by
      rw [card_fishburnAvoiding_perm321_eq_add (by omega), hpos1, hpos2, ← pellQ_succ_eq_add]
    exact ⟨htot, fun _ ↦ hpos1, fun _ ↦ hpos2⟩

/-- For `1 ≤ n`, `|F_n^{(1)}(321, 31452)| = pellQ (n - 1)`. -/
theorem card_fishburnAvoidingPos1_perm31452 {n : ℕ} (hn : 1 ≤ n) :
    (fishburnAvoidingPos1 n [perm31452]).card = pellQ (n - 1) :=
  (main_31452_simultaneous n).2.1 hn

/-- For `1 ≤ n`, `|F_n^{(2)}(321, 31452)| = Nat.pell (n - 1)`. -/
theorem card_fishburnAvoidingPos2_perm31452 {n : ℕ} (hn : 1 ≤ n) :
    (fishburnAvoidingPos2 n [perm31452]).card = Nat.pell (n - 1) :=
  (main_31452_simultaneous n).2.2 hn

/-- For every `n : ℕ`, `|F_n(321, 31452)| = pellQ n`. -/
theorem card_fishburnAvoiding_perm321_perm31452_eq_pellQ (n : ℕ) :
    (fishburnAvoiding n [PatternPerm.perm321, perm31452]).card = pellQ n :=
  (main_31452_simultaneous n).1

/-- For `1 ≤ n`, the number of `(321, 31452)`-avoiding Fishburn permutations of length `n` is
`(Nat.pell n + Nat.pell (n - 1) + 1) / 2`. -/
theorem thm_321_31452 {n : ℕ} (hn : 1 ≤ n) :
    (fishburnAvoiding n [PatternPerm.perm321, perm31452]).card =
      (Nat.pell n + Nat.pell (n - 1) + 1) / 2 := by
  rw [card_fishburnAvoiding_perm321_perm31452_eq_pellQ, pellQ_eq_of_pos hn]

/-- Exact rational-division formulation of `|F_n(321, 31452)|` for `1 ≤ n`. -/
theorem thm_321_31452_rat {n : ℕ} (hn : 1 ≤ n) :
    ((fishburnAvoiding n [PatternPerm.perm321, perm31452]).card : ℚ) =
      ((Nat.pell n : ℚ) + Nat.pell (n - 1) + 1) / 2 := by
  rw [card_fishburnAvoiding_perm321_perm31452_eq_pellQ, pellQ_cast_rat_of_pos hn]

end MainEnumeration

section Witnesses

/-- Concrete evaluation and pattern-sharpness witnesses for `F_n(321, 31452)` on `Fin 4` and
`Fin 5`. -/
theorem pell_31452_witnesses :
    (fishburnAvoiding 4 [PatternPerm.perm321, perm31452]).card = 9 ∧
    (fishburnAvoidingPos1 4 [perm31452]).card = 4 ∧
    (fishburnAvoidingPos2 4 [perm31452]).card = 5 ∧
    (fishburnAvoiding 5 [PatternPerm.perm321, perm31452]).card = 21 ∧
    (fishburnAvoidingPos1 5 [perm31452]).card = 9 ∧
    (fishburnAvoidingPos2 5 [perm31452]).card = 12 ∧
    (perm31452.perm : Perm (Fin 5)).IsFishburn ∧
    (perm31452.perm : Perm (Fin 5)).AvoidsPattern PatternPerm.perm321 ∧
    (perm31452.perm : Perm (Fin 5)).ContainsPattern perm31452 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · simpa [pellQ_four] using card_fishburnAvoiding_perm321_perm31452_eq_pellQ 4
  · simpa [pellQ_three] using card_fishburnAvoidingPos1_perm31452 (n := 4) (by decide)
  · simpa [Nat.pell_three] using card_fishburnAvoidingPos2_perm31452 (n := 4) (by decide)
  · simpa [pellQ_five] using card_fishburnAvoiding_perm321_perm31452_eq_pellQ 5
  · simpa [pellQ_four] using card_fishburnAvoidingPos1_perm31452 (n := 5) (by decide)
  · simpa [Nat.pell_four] using card_fishburnAvoidingPos2_perm31452 (n := 5) (by decide)

end Witnesses

end Papers.arxiv_2302_13767
