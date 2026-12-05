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

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-!
# Pell Enumeration of `F_n(321, 31524)`

Formalization of Subsection 4.4 from Yujie Du and Philip B. Zhang, *Enumerations of some
pattern-avoiding Fishburn permutations* (`arXiv:2302.13767v1`, staged in
`Fishburn.tex`), proving under standard Lean axioms that
`|F_n(321, 31524)| = (Nat.pell n + Nat.pell (n - 1) + 1) / 2` for all `1 ≤ n`.

## Main declarations

- `Papers.arxiv_2302_13767.card_fishburnAvoiding_perm321_perm31524_eq_pellQ`:
  `|F_n(321, 31524)| = pellQ n` for all `n : ℕ`.
- `Papers.arxiv_2302_13767.thm_31524`:
  `|F_n(321, 31524)| = (Nat.pell n + Nat.pell (n - 1) + 1) / 2` for `1 ≤ n`.
- `Papers.arxiv_2302_13767.thm_31524_rat`:
  rational-division form of `|F_n(321, 31524)|` for `1 ≤ n`.
- `Papers.arxiv_2302_13767.pell_31524_witnesses`:
  concrete evaluation and sharpness witnesses on `Fin 4` and `Fin 5`.

## Source correspondence

- `Fishburn.tex` (`arXiv:2302.13767v1`, Subsection 4.4,
  lines 1137–1182):
  - Theorem  and double-sum identity `\eqref{eq:A}` (lines 1138–1182):
    `Papers.arxiv_2302_13767.card_fishburnAvoiding_perm321_perm31524_eq_pellQ`,
    `Papers.arxiv_2302_13767.thm_31524`,
    `Papers.arxiv_2302_13767.thm_31524_rat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13767

open Equiv
open Equiv.Perm hiding Disjoint

section PrefixAndInterleavingHelpers

private lemma isFishburn_castPerm_iff {m n : ℕ} (h : m = n) (σ : Perm (Fin m)) :
    (castPerm h σ).IsFishburn ↔ σ.IsFishburn := by
  subst h; rw [castPerm_refl]

private lemma card_fin_filter_Ico {n : ℕ} (a b : ℕ) (hb : b ≤ n) :
    (Finset.univ.filter fun u : Fin n ↦ a ≤ u.val ∧ u.val < b).card = b - a := by
  conv_rhs => rw [← Finset.card_range (b - a)]
  refine Finset.card_bij (fun u _ ↦ u.val - a)
    (fun u hu ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hu).2; omega))
    (fun u₁ hu₁ u₂ hu₂ heq ↦ Fin.ext
      (by have := (Finset.mem_filter.mp hu₁).2; have := (Finset.mem_filter.mp hu₂).2; omega))
    fun j hj ↦ ⟨⟨j + a, by have := Finset.mem_range.mp hj; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hj; dsimp; omega⟩,
      by dsimp; omega⟩

private lemma card_filter_lt_eq_of_strictMonoOn {n : ℕ} {S T : Finset (Fin n)} (ω : Perm (Fin n))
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

private lemma pos_val_head_of_pos2 {n : ℕ} (hn : 1 < n) {ω : Perm (Fin n)}
    (h1 : ω ⟨1, hn⟩ = ⟨0, Nat.zero_lt_of_lt hn⟩) :
    1 ≤ (ω ⟨0, Nat.zero_lt_of_lt hn⟩).val := by
  by_contra hlt
  have hz : ω ⟨0, Nat.zero_lt_of_lt hn⟩ = ⟨0, Nat.zero_lt_of_lt hn⟩ :=
    Fin.ext (show (ω ⟨0, Nat.zero_lt_of_lt hn⟩).val = 0 by omega)
  have heq := congrArg Fin.val (ω.injective (hz.trans h1.symm))
  change 0 = 1 at heq; omega

private lemma symm_ge_two_of_pos2 {n : ℕ} (hn : 1 < n) {ω : Perm (Fin n)}
    (h1 : ω ⟨1, hn⟩ = ⟨0, Nat.zero_lt_of_lt hn⟩) {v : ℕ} (hv : v < n)
    (hv0 : v ≠ 0) (hv_head : v ≠ (ω ⟨0, Nat.zero_lt_of_lt hn⟩).val) :
    2 ≤ (ω.symm ⟨v, hv⟩).val := by
  let p : Fin n := ω.symm ⟨v, hv⟩
  have hp_v : (ω p).val = v := congrArg Fin.val (ω.apply_symm_apply _)
  have h1_v : (ω ⟨1, hn⟩).val = 0 := congrArg Fin.val h1
  have h0' : p.val ≠ 0 := fun h ↦ by
    have hpe : p = ⟨0, Nat.zero_lt_of_lt hn⟩ := Fin.ext h
    rw [hpe] at hp_v; exact hv_head hp_v.symm
  have h1' : p.val ≠ 1 := fun h ↦ by
    have hpe : p = ⟨1, hn⟩ := Fin.ext h
    rw [hpe, h1_v] at hp_v; exact hv0 hp_v.symm
  omega

private lemma symm_lt_of_lt_head_of_avoids_perm321 {n : ℕ} (hn : 1 < n) {ω : Perm (Fin n)}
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
  have hpv2 : 2 ≤ pv.val := symm_ge_two_of_pos2 hn h1 (by omega) (by omega) (by omega)
  rcases lt_or_gt_of_ne (fun h : pu = pv ↦ by have := congrArg (fun x ↦ (ω x).val) h; omega) with
    hlt | hgt
  · exact hlt
  · exfalso
    exact (avoidsPattern_perm321_iff ω).mp h321 ⟨0, Nat.zero_lt_of_lt hn⟩ pv pu
      (Fin.lt_def.mpr (by dsimp; omega)) hgt
      ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

private lemma symm_le_pred_pos_of_le_head {n : ℕ} (hn : 1 < n) {ω : Perm (Fin n)}
    (h321 : ω.AvoidsPattern PatternPerm.perm321)
    (h1 : ω ⟨1, hn⟩ = ⟨0, Nat.zero_lt_of_lt hn⟩) {k₀ : ℕ}
    (hk₀ : (ω ⟨0, Nat.zero_lt_of_lt hn⟩).val = k₀) (hk2 : 2 ≤ k₀) {v : ℕ} (hv : v ≤ k₀) :
    have _hk_lt : k₀ < n := hk₀ ▸ (ω ⟨0, Nat.zero_lt_of_lt hn⟩).isLt
    (ω.symm ⟨v, by omega⟩).val ≤ (ω.symm ⟨k₀ - 1, by omega⟩).val := by
  intro _hk_lt
  let z : Fin n := ω.symm ⟨k₀ - 1, by omega⟩
  have hz2 : 2 ≤ z.val := symm_ge_two_of_pos2 hn h1 (by omega) (by omega) (by omega)
  by_cases hv0 : v = 0
  · subst hv0
    rw [(Equiv.symm_apply_eq ω).mpr h1.symm]; dsimp; omega
  · by_cases hvk : v = k₀
    · subst hvk
      rw [(Equiv.symm_apply_eq ω).mpr (Fin.ext hk₀).symm]; dsimp; omega
    · by_cases hvk1 : v = k₀ - 1
      · subst hvk1; exact le_rfl
      · exact le_of_lt (symm_lt_of_lt_head_of_avoids_perm321 hn h321 h1
          (by omega) (by omega) (by omega))

private lemma le_symm_pred_of_pos2 {n : ℕ} (hn : 1 < n) {ω : Perm (Fin n)}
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
      (symm_le_pred_pos_of_le_head hn h321 h1 hk₀ hk2
        (by have := (Finset.mem_filter.mp hu).2; omega)))
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective S ω.symm.injective,
    card_fin_filter_Ico 0 (k₀ + 1) (by omega), Fin.card_Iic] at hle
  omega

private lemma perm_lt_iff_of_maps_prefix {n r : ℕ} (ω : Perm (Fin n))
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

private def prefixPermOfMaps {n r : ℕ} (hr : r ≤ n) (ω : Perm (Fin n))
    (hmap : ∀ x : Fin n, x.val < r → (ω x).val < r) : Perm (Fin r) :=
  have hinv : ∀ v : Fin r, (ω.symm ⟨v.val, by omega⟩).val < r := fun v ↦ by
    have hiff := perm_lt_iff_of_maps_prefix ω hmap (ω.symm ⟨v.val, by omega⟩)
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

private def tailPermOfPrefix {n r : ℕ} (ω : Perm (Fin n))
    (hmap : ∀ x : Fin n, x.val < r → (ω x).val < r) : Perm (Fin (n - r)) :=
  have hiff := perm_lt_iff_of_maps_prefix ω hmap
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

private lemma eq_castPerm_directSum_prefix_tail {n r : ℕ} (hr : r ≤ n) (ω : Perm (Fin n))
    (hmap : ∀ x : Fin n, x.val < r → (ω x).val < r) :
    ω = castPerm (by omega : r + (n - r) = n)
      (directSum (prefixPermOfMaps hr ω hmap) (tailPermOfPrefix ω hmap)) := by
  have hiff := perm_lt_iff_of_maps_prefix ω hmap
  ext x
  rw [castPerm_apply, Fin.val_cast, val_directSum]; dsimp only [Fin.val_cast]
  split_ifs with hx
  · rfl
  · have hge : r ≤ (ω x).val := by by_contra hlt; exact hx ((hiff x).mp (not_le.mp hlt))
    change (ω x).val = r + ((ω ⟨r + (x.val - r), by omega⟩).val - r)
    have hxe : (⟨r + (x.val - r), by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
    rw [hxe]; omega

/-! ### Case 2 (`k₀ = 1`) and prefix-closure under `31524`-avoidance -/

private lemma card_pos2_head_eq_one_perm31524 {m : ℕ} :
    ((fishburnAvoidingPos2 (m + 2) [perm31524]).filter fun ω ↦
      (ω ⟨0, by omega⟩).val = 1).card =
      (fishburnAvoiding m [PatternPerm.perm321, perm31524]).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ω ↦ ⟨prependTwoOneEquiv m ⟨ω.1,
          Fin.ext (Finset.mem_filter.mp ω.2).2,
          ((mem_fishburnAvoidingPos2_of_lt (by omega) [perm31524] ω.1).mp
            (Finset.mem_filter.mp ω.2).1).2⟩, by
        have hmem := (mem_fishburnAvoidingPos2_of_lt (by omega) [perm31524] ω.1).mp
          (Finset.mem_filter.mp ω.2).1
        have hf := mem_fishburnAvoiding_pair.mp hmem.1
        let τ := prependTwoOneEquiv m ⟨ω.1, Fin.ext (Finset.mem_filter.mp ω.2).2, hmem.2⟩
        have hpr : prependTwoOne τ = ω.1 := prependTwoOne_prependTwoOneEquiv m _
        rw [mem_fishburnAvoiding_pair]
        exact ⟨(isFishburn_prependTwoOne_iff τ).mp (hpr.symm ▸ hf.1),
          (avoidsPattern_prependTwoOne_perm321_iff τ).mp (hpr.symm ▸ hf.2.1),
          (avoidsPattern_prependTwoOne_iff_of_perm_head τ (by decide) (by decide)
            (by decide)).mp (hpr.symm ▸ hf.2.2)⟩⟩
      invFun := fun τ ↦ ⟨prependTwoOne τ.1, Finset.mem_filter.mpr ⟨by
        have hf := mem_fishburnAvoiding_pair.mp τ.2
        rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoiding_pair]
        exact ⟨⟨(isFishburn_prependTwoOne_iff τ.1).mpr hf.1,
          (avoidsPattern_prependTwoOne_perm321_iff τ.1).mpr hf.2.1,
          (avoidsPattern_prependTwoOne_iff_of_perm_head τ.1 (by decide) (by decide)
            (by decide)).mpr hf.2.2⟩, prependTwoOne_one τ.1⟩,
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

private lemma maps_prefix_of_symm_pred_eq_of_perm31524 {n k₀ l₀ : ℕ} (hn : 3 ≤ n)
    {ω : Perm (Fin n)} (hω : ω ∈ fishburnAvoidingPos2 n [perm31524])
    (hk₀ : (ω ⟨0, by omega⟩).val = k₀) (hk2 : 2 ≤ k₀) (hkl : k₀ ≤ l₀) (_hln : l₀ < n)
    (hz : (ω.symm ⟨k₀ - 1, by omega⟩).val = l₀)
    (x : Fin n) (hx : x.val < l₀ + 1) : (ω x).val < l₀ + 1 := by
  have h1 : 1 < n := by omega
  have hpos2 := (mem_fishburnAvoidingPos2_of_lt h1 [perm31524] ω).mp hω
  have hf := mem_fishburnAvoiding_pair.mp hpos2.1
  let z : Fin n := ω.symm ⟨k₀ - 1, by omega⟩
  have hzv : z.val = l₀ := hz
  have hzk : (ω z).val = k₀ - 1 := congrArg Fin.val (ω.apply_symm_apply _)
  by_contra hge
  let U : Finset (Fin n) := (Finset.Iic z).image ω
  have hx_mem : ω x ∈ U :=
    Finset.mem_image_of_mem ω (Finset.mem_Iic.mpr (Fin.le_def.mpr (by omega)))
  let M : Fin n := U.max' ⟨ω x, hx_mem⟩
  have hM_mem : M ∈ U := U.max'_mem ⟨ω x, hx_mem⟩
  have hM_ge : l₀ + 1 ≤ M.val :=
    le_trans (not_lt.mp hge) (Fin.le_def.mp (U.le_max' (ω x) hx_mem))
  have hU_card : U.card = l₀ + 1 := by
    rw [Finset.card_image_of_injective _ ω.injective, Fin.card_Iic, hzv]
  have hnot_sub : ¬ Finset.Iio M ⊆ U := fun hsub ↦ by
    have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hM_mem, hsub⟩)
    rw [Finset.card_insert_of_notMem (by simp), Fin.card_Iio, hU_card] at hle; omega
  obtain ⟨v, hv_lt, hv_not⟩ := Finset.not_subset.mp hnot_sub
  have hvM : v < M := Finset.mem_Iio.mp hv_lt
  let r : Fin n := ω.symm v
  have hzr : z < r := by
    by_contra hle
    exact hv_not ((ω.apply_symm_apply v) ▸ Finset.mem_image_of_mem ω
      (Finset.mem_Iic.mpr (not_lt.mp hle)))
  have hvk : k₀ < v.val := by
    by_contra hle
    have hpos_le := symm_le_pred_pos_of_le_head h1 hf.2.1 hpos2.2 hk₀ hk2 (not_lt.mp hle)
    have hve : (⟨v.val, by omega⟩ : Fin n) = v := Fin.ext rfl
    rw [hve] at hpos_le; have : z.val < r.val := hzr; omega
  rcases Finset.mem_image.mp hM_mem with ⟨pM, hpM_le, hpM_eq⟩
  have hpM_lt_z : pM < z := lt_of_le_of_ne (Finset.mem_Iic.mp hpM_le) fun heq ↦ by
    rw [heq] at hpM_eq; have := congrArg Fin.val hpM_eq; omega
  have hpM_ge2 : 2 ≤ pM.val := by
    have h1v : (ω ⟨1, h1⟩).val = 0 := congrArg Fin.val hpos2.2
    have hne0 : pM.val ≠ 0 := fun h ↦ by
      have := congrArg Fin.val ((congrArg ω (Fin.ext h : pM = ⟨0, Nat.zero_lt_of_lt h1⟩)).symm.trans
        hpM_eq)
      rw [hk₀] at this; omega
    have hne1 : pM.val ≠ 1 := fun h ↦ by
      have := congrArg Fin.val ((congrArg ω (Fin.ext h : pM = ⟨1, h1⟩)).symm.trans hpM_eq)
      rw [h1v] at this; omega
    omega
  have hr_eq : ω r = v := ω.apply_symm_apply v
  exact (avoidsPattern_perm31524_iff ω).mp hf.2.2 ⟨0, by omega⟩ ⟨1, h1⟩ pM z r
    (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) hpM_lt_z hzr
    ⟨Fin.lt_def.mpr (by rw [hpos2.2]; dsimp; omega), Fin.lt_def.mpr (by omega),
     Fin.lt_def.mpr (by rw [hr_eq]; omega), Fin.lt_def.mpr (by rw [hr_eq, hpM_eq]; exact hvM)⟩

private def prefix31524Set (k₀ l₀ : ℕ) (hk2 : 2 ≤ k₀) (hkl : k₀ ≤ l₀) :
    Finset (Perm (Fin (l₀ + 1))) :=
  (fishburnAvoiding (l₀ + 1) [PatternPerm.perm321, perm31524]).filter fun σ ↦
    (σ 0).val = k₀ ∧ (σ ⟨1, by omega⟩).val = 0 ∧ (σ (Fin.last l₀)).val = k₀ - 1

private lemma card_fiber_k_l_perm31524 {n k₀ l₀ : ℕ} (hn : 3 ≤ n) (hk2 : 2 ≤ k₀)
    (hkl : k₀ ≤ l₀) (hln : l₀ < n) :
    ((fishburnAvoidingPos2 n [perm31524]).filter fun ω ↦
      (ω ⟨0, by omega⟩).val = k₀ ∧ (ω.symm ⟨k₀ - 1, by omega⟩).val = l₀).card =
      (prefix31524Set k₀ l₀ hk2 hkl).card *
        (fishburnAvoiding (n - 1 - l₀) [PatternPerm.perm321, perm31524]).card := by
  have h1 : 1 < n := by omega
  have hsum : (l₀ + 1) + (n - 1 - l₀) = n := by omega
  have hisi : IsSumIndecomposable perm31524 := isSumIndecomposable_paper_patterns.2.2.2.2.2.1
  rw [← Fintype.card_coe, ← Fintype.card_coe, ← Fintype.card_coe, ← Fintype.card_prod]
  refine Fintype.card_congr
    { toFun := fun ω ↦ by
        rcases Finset.mem_filter.mp ω.2 with ⟨hω_pos2, hk₀_eq, hz_eq⟩
        have hpos2 := (mem_fishburnAvoidingPos2_of_lt h1 [perm31524] ω.1).mp hω_pos2
        have hf := mem_fishburnAvoiding_pair.mp hpos2.1
        have hmap := maps_prefix_of_symm_pred_eq_of_perm31524 hn hω_pos2 hk₀_eq hk2 hkl hln hz_eq
        let σ := prefixPermOfMaps (by omega : l₀ + 1 ≤ n) ω.1 hmap
        let τ := castPerm (by omega : n - (l₀ + 1) = n - 1 - l₀) (tailPermOfPrefix ω.1 hmap)
        have hds : ω.1 = castPerm hsum (directSum σ τ) := by
          have heq := eq_castPerm_directSum_prefix_tail (by omega : l₀ + 1 ≤ n) ω.1 hmap
          ext x
          rw [heq, castPerm_apply, castPerm_apply, Fin.val_cast, Fin.val_cast, val_directSum,
            val_directSum]
          dsimp only [Fin.val_cast]
          split_ifs with hx
          · rfl
          · rw [castPerm_apply, Fin.val_cast]; rfl
        have hσ_mem : σ ∈ prefix31524Set k₀ l₀ hk2 hkl := by
          refine Finset.mem_filter.mpr ⟨mem_fishburnAvoiding_pair.mpr
            ⟨((isFishburn_directSum_iff _ _).mp
                ((isFishburn_castPerm_iff hsum _).mp (hds ▸ hf.1))).1,
             ((avoidsPattern_directSum_perm321_iff _ _).mp
                ((avoidsPattern_castPerm_iff hsum _ _).mp (hds ▸ hf.2.1))).1,
             ((avoidsPattern_directSum_of_isSumIndecomposable _ _ hisi).mp
                ((avoidsPattern_castPerm_iff hsum _ _).mp (hds ▸ hf.2.2))).1⟩,
            hk₀_eq, congrArg Fin.val hpos2.2, ?_⟩
          change (ω.1 ⟨l₀, hln⟩).val = k₀ - 1
          have hze : (⟨l₀, hln⟩ : Fin n) = ω.1.symm ⟨k₀ - 1, by omega⟩ := Fin.ext hz_eq.symm
          rw [hze, ω.1.apply_symm_apply]
        have hτ_mem : τ ∈ fishburnAvoiding (n - 1 - l₀) [PatternPerm.perm321, perm31524] :=
          mem_fishburnAvoiding_pair.mpr
            ⟨((isFishburn_directSum_iff _ _).mp
                ((isFishburn_castPerm_iff hsum _).mp (hds ▸ hf.1))).2,
             ((avoidsPattern_directSum_perm321_iff _ _).mp
                ((avoidsPattern_castPerm_iff hsum _ _).mp (hds ▸ hf.2.1))).2,
             ((avoidsPattern_directSum_of_isSumIndecomposable _ _ hisi).mp
                ((avoidsPattern_castPerm_iff hsum _ _).mp (hds ▸ hf.2.2))).2⟩
        exact (⟨σ, hσ_mem⟩, ⟨τ, hτ_mem⟩)
      invFun := fun p ↦ ⟨castPerm hsum (directSum p.1.1 p.2.1), Finset.mem_filter.mpr ⟨by
        rcases Finset.mem_filter.mp p.1.2 with ⟨hσ_av, _, hσ1, _⟩
        have hfσ := mem_fishburnAvoiding_pair.mp hσ_av
        have hfτ := mem_fishburnAvoiding_pair.mp p.2.2
        rw [mem_fishburnAvoidingPos2_of_lt h1, mem_fishburnAvoiding_pair]
        refine ⟨⟨(isFishburn_castPerm_iff hsum _).mpr
            ((isFishburn_directSum_iff _ _).mpr ⟨hfσ.1, hfτ.1⟩),
          (avoidsPattern_castPerm_iff hsum _ _).mpr
            ((avoidsPattern_directSum_perm321_iff _ _).mpr ⟨hfσ.2.1, hfτ.2.1⟩),
          (avoidsPattern_castPerm_iff hsum _ _).mpr
            ((avoidsPattern_directSum_of_isSumIndecomposable _ _ hisi).mpr ⟨hfσ.2.2, hfτ.2.2⟩)⟩,
          Fin.ext ?_⟩
        rw [castPerm_apply, Fin.val_cast, val_directSum]; dsimp only [Fin.val_cast]
        rw [dite_eq_left_of_eq_true (eq_true (show (1 : ℕ) < l₀ + 1 by omega))]
        exact hσ1,
        by
          rcases Finset.mem_filter.mp p.1.2 with ⟨_, hσ0, _, hσlast⟩
          refine ⟨?_, ?_⟩
          · rw [castPerm_apply, Fin.val_cast, val_directSum]; dsimp only [Fin.val_cast]
            rw [dite_eq_left_of_eq_true (eq_true (show (0 : ℕ) < l₀ + 1 by omega))]
            exact hσ0
          · have happ : (castPerm hsum (directSum p.1.1 p.2.1) ⟨l₀, hln⟩).val = k₀ - 1 := by
              rw [castPerm_apply, Fin.val_cast, val_directSum]; dsimp only [Fin.val_cast]
              rw [dite_eq_left_of_eq_true (eq_true (show l₀ < l₀ + 1 by omega))]
              exact hσlast
            rw [(Equiv.symm_apply_eq _).mpr (Fin.ext happ).symm]⟩⟩
      left_inv := fun ω ↦ Subtype.ext <| by
        rcases Finset.mem_filter.mp ω.2 with ⟨hω_pos2, hk₀_eq, hz_eq⟩
        have hmap := maps_prefix_of_symm_pred_eq_of_perm31524 hn hω_pos2 hk₀_eq hk2 hkl hln hz_eq
        have heq := eq_castPerm_directSum_prefix_tail (by omega : l₀ + 1 ≤ n) ω.1 hmap
        ext x
        conv_rhs => rw [heq]
        rw [castPerm_apply, castPerm_apply, Fin.val_cast, Fin.val_cast, val_directSum,
          val_directSum]
        dsimp only [Fin.val_cast]
        split_ifs with hx
        · rfl
        · rw [castPerm_apply, Fin.val_cast]; rfl
      right_inv := fun p ↦ Prod.ext
        (Subtype.ext <| by
          ext i
          change (castPerm hsum (directSum p.1.1 p.2.1) ⟨i.val, _⟩).val = (p.1.1 i).val
          rw [castPerm_apply, Fin.val_cast, val_directSum]
          dsimp only [Fin.val_cast]
          rw [dite_eq_left_of_eq_true (eq_true i.isLt)])
        (Subtype.ext <| by
          ext j
          rw [castPerm_apply, Fin.val_cast]
          change (castPerm hsum (directSum p.1.1 p.2.1) ⟨l₀ + 1 + j.val, _⟩).val - (l₀ + 1) =
            (p.2.1 j).val
          rw [castPerm_apply, Fin.val_cast, val_directSum]
          dsimp only [Fin.val_cast]
          rw [dite_eq_right_of_eq_false (eq_false (show ¬ l₀ + 1 + j.val < l₀ + 1 by omega))]
          have hje : (⟨l₀ + 1 + j.val - (l₀ + 1), by omega⟩ : Fin (n - 1 - l₀)) = j :=
            Fin.ext (by dsimp; omega)
          rw [hje]; omega) }

private lemma card_prefix31524Set_diag {k₀ : ℕ} (hk2 : 2 ≤ k₀) :
    (prefix31524Set k₀ k₀ hk2 le_rfl).card = 1 := by
  have heq : prefix31524Set k₀ k₀ hk2 le_rfl = {headLastPerm k₀} := by
    ext σ
    simp only [prefix31524Set, Finset.mem_filter, mem_fishburnAvoiding_pair, Finset.mem_singleton]
    refine ⟨fun ⟨⟨_, h321, _⟩, h0, h1, hlast⟩ ↦ ?_, fun h ↦ ?_⟩
    · ext x
      by_cases hx0 : x.val = 0
      · have hxe : x = 0 := Fin.ext hx0; subst hxe; simp [h0]
      · by_cases hx1 : x.val = 1
        · have hxe : x = ⟨1, by omega⟩ := Fin.ext hx1
          rw [hxe, h1, val_headLastPerm_of_pos (by dsimp; omega)]; rfl
        · by_cases hxl : x.val = k₀
          · have hxe : x = Fin.last k₀ := Fin.ext hxl; subst hxe
            rw [hlast, val_headLastPerm_of_pos (by dsimp; omega)]; rfl
          · rw [val_headLastPerm_of_pos (by omega)]
            let S : Finset (Fin (k₀ + 1)) := Finset.univ.filter fun u ↦ 2 ≤ u.val ∧ u.val < k₀
            let V : Finset (Fin (k₀ + 1)) := Finset.univ.filter fun v ↦ 1 ≤ v.val ∧ v.val < k₀ - 1
            have hSV : ∀ u ∈ S, σ u ∈ V := fun u hu ↦ by
              rcases (Finset.mem_filter.mp hu).2 with ⟨hu2, huk⟩
              have hne0 : (σ u).val ≠ 0 := fun h ↦ by
                have := congrArg Fin.val (σ.injective (Fin.ext (h.trans h1.symm)))
                change u.val = 1 at this; omega
              have hnek : (σ u).val ≠ k₀ := fun h ↦ by
                have := congrArg Fin.val (σ.injective (Fin.ext (h.trans h0.symm)))
                change u.val = 0 at this; omega
              have hnek1 : (σ u).val ≠ k₀ - 1 := fun h ↦ by
                have := congrArg Fin.val (σ.injective (Fin.ext (h.trans hlast.symm)))
                change u.val = k₀ at this; omega
              have := (σ u).isLt
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
            have himg : S.image σ = V := by
              refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_
              · rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩; exact hSV u hu
              · rw [Finset.card_image_of_injective S σ.injective,
                  card_fin_filter_Ico 2 k₀ (by omega), card_fin_filter_Ico 1 (k₀ - 1) (by omega)]
                omega
            have hsm : ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ < u₂ → σ u₁ < σ u₂ := fun u₁ hu₁ u₂ hu₂ hu12 ↦ by
              have hu1' := (Finset.mem_filter.mp hu₁).2
              have hv1 := (Finset.mem_filter.mp (hSV u₁ hu₁)).2
              have hv2 := (Finset.mem_filter.mp (hSV u₂ hu₂)).2
              rcases lt_or_gt_of_ne (fun h ↦ hu12.ne (σ.injective (Fin.ext h))) with hlt | hgt
              · exact hlt
              · exfalso
                exact (avoidsPattern_perm321_iff σ).mp h321 0 u₁ u₂
                  (Fin.lt_def.mpr (by simp only [Fin.val_zero]; omega)) hu12
                  ⟨Fin.lt_def.mpr hgt, Fin.lt_def.mpr (by omega)⟩
            have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
            have := (Finset.mem_filter.mp (hSV x hxS)).2
            have hcard := card_filter_lt_eq_of_strictMonoOn σ himg hsm hxS
            have hSl : S.filter (· < x) =
                Finset.univ.filter fun u : Fin (k₀ + 1) ↦ 2 ≤ u.val ∧ u.val < x.val := by
              ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Fin.lt_def]; omega
            have hVl : V.filter (· < σ x) =
                Finset.univ.filter fun v : Fin (k₀ + 1) ↦ 1 ≤ v.val ∧ v.val < (σ x).val := by
              ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, V, Fin.lt_def]; omega
            rw [hSl, hVl, card_fin_filter_Ico 2 x.val (by omega),
              card_fin_filter_Ico 1 (σ x).val (by omega)] at hcard
            omega
    · subst h
      exact ⟨⟨headLastPerm_isFishburn k₀, headLastPerm_avoidsPattern_perm321 k₀,
        headLastPerm_avoidsPattern_of_perm231_le k₀ perm231_le_perm31524⟩,
        by simp, by rw [val_headLastPerm_of_pos (by dsimp; omega)]; rfl,
        by rw [val_headLastPerm_of_pos (by dsimp; omega)]; rfl⟩
  rw [heq, Finset.card_singleton]

/-! ### Case 3b (`k₀ + 1 ≤ l₀`): interleaving bijection of size `(l₀ - 2).choose (l₀ - k₀)` -/

private lemma card_filter_lt_lt_card {N : ℕ} {T : Finset (Fin N)} {t : Fin N} (ht : t ∈ T) :
    (T.filter (· < t)).card < T.card :=
  Finset.card_lt_card
    ⟨fun _u hu ↦ (Finset.mem_filter.mp hu).1,
     fun hsub ↦ lt_irrefl t (Finset.mem_filter.mp (hsub ht)).2⟩

private lemma card_filter_lt_strictMono {N : ℕ} {T : Finset (Fin N)} {t₁ t₂ : Fin N}
    (ht₁ : t₁ ∈ T) (h12 : t₁ < t₂) :
    (T.filter (· < t₁)).card < (T.filter (· < t₂)).card :=
  Finset.card_lt_card
    ⟨fun _u hu ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
       (Finset.mem_filter.mp hu).2.trans h12⟩,
     fun hsub ↦ lt_irrefl t₁ (Finset.mem_filter.mp
       (hsub (Finset.mem_filter.mpr ⟨ht₁, h12⟩))).2⟩

private def interleaveVal {k₀ l₀ : ℕ} (hk2 : 2 ≤ k₀) (hkl : k₀ + 1 ≤ l₀)
    (S : Finset (Fin (l₀ - 2))) (hSc : S.card = l₀ - k₀) (x : Fin (l₀ + 1)) : Fin (l₀ + 1) :=
  if x.val = 0 then ⟨k₀, by omega⟩
  else if x.val = 1 then ⟨0, by omega⟩
  else if hx : x.val < l₀ then
    let t : Fin (l₀ - 2) := ⟨x.val - 2, by omega⟩
    if ht : t ∈ S then
      ⟨k₀ + 1 + (S.filter (· < t)).card, by have := card_filter_lt_lt_card ht; omega⟩
    else
      ⟨1 + (Sᶜ.filter (· < t)).card, by
        have hlt := card_filter_lt_lt_card (Finset.mem_compl.mpr ht)
        have hcc : Sᶜ.card = k₀ - 2 := by rw [Finset.card_compl, Fintype.card_fin, hSc]; omega
        omega⟩
  else ⟨k₀ - 1, by omega⟩

private lemma interleaveVal_bounds {k₀ l₀ : ℕ} (hk2 : 2 ≤ k₀) (hkl : k₀ + 1 ≤ l₀)
    (S : Finset (Fin (l₀ - 2))) (hSc : S.card = l₀ - k₀) (x : Fin (l₀ + 1)) :
    (x.val = 0 ∧ (interleaveVal hk2 hkl S hSc x).val = k₀) ∨
    (x.val = 1 ∧ (interleaveVal hk2 hkl S hSc x).val = 0) ∨
    (∃ t : Fin (l₀ - 2), 2 ≤ x.val ∧ x.val < l₀ ∧ t.val = x.val - 2 ∧
      ((t ∈ S ∧ (interleaveVal hk2 hkl S hSc x).val = k₀ + 1 + (S.filter (· < t)).card ∧
        k₀ + 1 ≤ (interleaveVal hk2 hkl S hSc x).val ∧
        (interleaveVal hk2 hkl S hSc x).val ≤ l₀) ∨
      (t ∉ S ∧ (interleaveVal hk2 hkl S hSc x).val = 1 + (Sᶜ.filter (· < t)).card ∧
        1 ≤ (interleaveVal hk2 hkl S hSc x).val ∧
        (interleaveVal hk2 hkl S hSc x).val ≤ k₀ - 2))) ∨
    (x.val = l₀ ∧ (interleaveVal hk2 hkl S hSc x).val = k₀ - 1) := by
  by_cases hx0 : x.val = 0
  · refine Or.inl ⟨hx0, ?_⟩
    dsimp only [interleaveVal]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx0 h)]
  · by_cases hx1 : x.val = 1
    · refine Or.inr (Or.inl ⟨hx1, ?_⟩)
      dsimp only [interleaveVal]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx0),
        ite_eq_left_iff.mpr (fun h ↦ absurd hx1 h)]
    · by_cases hxl : x.val < l₀
      · refine Or.inr (Or.inr (Or.inl ⟨⟨x.val - 2, by omega⟩, by omega, hxl, rfl, ?_⟩))
        let t : Fin (l₀ - 2) := ⟨x.val - 2, by omega⟩
        by_cases ht : t ∈ S
        · refine Or.inl ⟨ht, ?_⟩
          have hlt := card_filter_lt_lt_card ht
          have hval : (interleaveVal hk2 hkl S hSc x).val = k₀ + 1 + (S.filter (· < t)).card := by
            dsimp only [interleaveVal]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx0),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hx1),
              dite_eq_left_of_eq_true (eq_true hxl),
              dite_eq_left_of_eq_true (eq_true ht)]
          exact ⟨hval, by omega, by omega⟩
        · refine Or.inr ⟨ht, ?_⟩
          have hcc : Sᶜ.card = k₀ - 2 := by rw [Finset.card_compl, Fintype.card_fin, hSc]; omega
          have hlt := card_filter_lt_lt_card (Finset.mem_compl.mpr ht)
          have hval : (interleaveVal hk2 hkl S hSc x).val = 1 + (Sᶜ.filter (· < t)).card := by
            dsimp only [interleaveVal]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx0),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hx1),
              dite_eq_left_of_eq_true (eq_true hxl),
              dite_eq_right_of_eq_false (eq_false ht)]
          exact ⟨hval, by omega, by omega⟩
      · refine Or.inr (Or.inr (Or.inr ⟨by have := x.isLt; omega, ?_⟩))
        dsimp only [interleaveVal]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hx1),
          dite_eq_right_of_eq_false (eq_false hxl)]

private lemma interleaveVal_injective {k₀ l₀ : ℕ} (hk2 : 2 ≤ k₀) (hkl : k₀ + 1 ≤ l₀)
    (S : Finset (Fin (l₀ - 2))) (hSc : S.card = l₀ - k₀) :
    Function.Injective (interleaveVal hk2 hkl S hSc) := fun a b hab ↦ by
  have hv := congrArg Fin.val hab
  rcases interleaveVal_bounds hk2 hkl S hSc a with
      ⟨ha0, hva⟩ | ⟨ha1, hva⟩ |
      ⟨ta, ha2, hal, hta, ⟨hat, hva, hlo, hhi⟩ | ⟨hat, hva, hlo, hhi⟩⟩ |
      ⟨hal, hva⟩ <;>
    rcases interleaveVal_bounds hk2 hkl S hSc b with
      ⟨hb0, hvb⟩ | ⟨hb1, hvb⟩ |
      ⟨tb, hb2, hbl, htb, ⟨hbt, hvb, hlo', hhi'⟩ | ⟨hbt, hvb, hlo', hhi'⟩⟩ |
      ⟨hbl, hvb⟩
  all_goals try { exact Fin.ext (by omega) }
  · have hcard_eq : (S.filter (· < ta)).card = (S.filter (· < tb)).card := by omega
    have hta_eq : ta = tb := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (ne_of_lt (card_filter_lt_strictMono hat hlt)) hcard_eq
      · exact (ne_of_gt (card_filter_lt_strictMono hbt hgt)) hcard_eq
    have := congrArg Fin.val hta_eq; exact Fin.ext (by omega)
  · have hta_c : ta ∈ Sᶜ := Finset.mem_compl.mpr hat
    have htb_c : tb ∈ Sᶜ := Finset.mem_compl.mpr hbt
    have hcard_eq : (Sᶜ.filter (· < ta)).card = (Sᶜ.filter (· < tb)).card := by omega
    have hta_eq : ta = tb := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (ne_of_lt (card_filter_lt_strictMono hta_c hlt)) hcard_eq
      · exact (ne_of_gt (card_filter_lt_strictMono htb_c hgt)) hcard_eq
    have := congrArg Fin.val hta_eq; exact Fin.ext (by omega)

private noncomputable def interleavePerm {k₀ l₀ : ℕ} (hk2 : 2 ≤ k₀) (hkl : k₀ + 1 ≤ l₀)
    (S : Finset (Fin (l₀ - 2))) (hSc : S.card = l₀ - k₀) : Perm (Fin (l₀ + 1)) :=
  Equiv.ofBijective (interleaveVal hk2 hkl S hSc)
    (Finite.injective_iff_bijective.mp (interleaveVal_injective hk2 hkl S hSc))

private lemma interleavePerm_apply {k₀ l₀ : ℕ} (hk2 : 2 ≤ k₀) (hkl : k₀ + 1 ≤ l₀)
    (S : Finset (Fin (l₀ - 2))) (hSc : S.card = l₀ - k₀) (x : Fin (l₀ + 1)) :
    interleavePerm hk2 hkl S hSc x = interleaveVal hk2 hkl S hSc x := rfl

private lemma interleavePerm_mem {k₀ l₀ : ℕ} (hk2 : 2 ≤ k₀) (hkl : k₀ + 1 ≤ l₀)
    (S : Finset (Fin (l₀ - 2))) (hSc : S.card = l₀ - k₀) :
    interleavePerm hk2 hkl S hSc ∈ prefix31524Set k₀ l₀ hk2 (by omega) := by
  let σ := interleavePerm hk2 hkl S hSc
  have hlo_sm : ∀ a b : Fin (l₀ + 1), a < b → (σ a).val < k₀ → (σ b).val < k₀ → σ a < σ b := by
    intro a b hab ha hb
    change (interleaveVal hk2 hkl S hSc a).val < k₀ at ha
    change (interleaveVal hk2 hkl S hSc b).val < k₀ at hb
    rw [Fin.lt_def]
    change (interleaveVal hk2 hkl S hSc a).val < (interleaveVal hk2 hkl S hSc b).val
    have : a.val < b.val := hab
    rcases interleaveVal_bounds hk2 hkl S hSc a with
        ⟨ha0, hva⟩ | ⟨ha1, hva⟩ |
        ⟨ta, ha2, hal, hta, ⟨hat, hva, hlo, hhi⟩ | ⟨hat, hva, hlo, hhi⟩⟩ |
        ⟨hal, hva⟩ <;>
      rcases interleaveVal_bounds hk2 hkl S hSc b with
        ⟨hb0, hvb⟩ | ⟨hb1, hvb⟩ |
        ⟨tb, hb2, hbl, htb, ⟨hbt, hvb, hlo', hhi'⟩ | ⟨hbt, hvb, hlo', hhi'⟩⟩ |
        ⟨hbl, hvb⟩
    all_goals try { omega }
    have hlt_c := card_filter_lt_strictMono (Finset.mem_compl.mpr hat)
      (Fin.lt_def.mpr (by omega) : ta < tb)
    omega
  have hhi_sm : ∀ a b : Fin (l₀ + 1), a < b → k₀ ≤ (σ a).val → k₀ ≤ (σ b).val → σ a < σ b := by
    intro a b hab ha hb
    change k₀ ≤ (interleaveVal hk2 hkl S hSc a).val at ha
    change k₀ ≤ (interleaveVal hk2 hkl S hSc b).val at hb
    rw [Fin.lt_def]
    change (interleaveVal hk2 hkl S hSc a).val < (interleaveVal hk2 hkl S hSc b).val
    have : a.val < b.val := hab
    rcases interleaveVal_bounds hk2 hkl S hSc a with
        ⟨ha0, hva⟩ | ⟨ha1, hva⟩ |
        ⟨ta, ha2, hal, hta, ⟨hat, hva, hlo, hhi⟩ | ⟨hat, hva, hlo, hhi⟩⟩ |
        ⟨hal, hva⟩ <;>
      rcases interleaveVal_bounds hk2 hkl S hSc b with
        ⟨hb0, hvb⟩ | ⟨hb1, hvb⟩ |
        ⟨tb, hb2, hbl, htb, ⟨hbt, hvb, hlo', hhi'⟩ | ⟨hbt, hvb, hlo', hhi'⟩⟩ |
        ⟨hbl, hvb⟩
    all_goals try { omega }
    have hlt_c := card_filter_lt_strictMono hat (Fin.lt_def.mpr (by omega) : ta < tb)
    omega
  have hinv_split : ∀ {a b : Fin (l₀ + 1)}, a < b → σ b < σ a →
      (σ b).val < k₀ ∧ k₀ ≤ (σ a).val := fun {a b} hab hba ↦ by
    have ha : k₀ ≤ (σ a).val := by
      by_contra hlt
      exact lt_asymm hba (hlo_sm a b hab (not_le.mp hlt)
        (lt_trans (Fin.lt_def.mp hba) (not_le.mp hlt)))
    exact ⟨by by_contra hge; exact lt_asymm hba (hhi_sm a b hab ha (not_lt.mp hge)), ha⟩
  have hv0 : (σ 0).val = k₀ := by
    change (interleaveVal hk2 hkl S hSc 0).val = k₀; dsimp [interleaveVal]
  have hv1 : (σ ⟨1, by omega⟩).val = 0 := by
    change (interleaveVal hk2 hkl S hSc ⟨1, by omega⟩).val = 0; dsimp [interleaveVal]
  have hvl : (σ (Fin.last l₀)).val = k₀ - 1 := by
    change (interleaveVal hk2 hkl S hSc (Fin.last l₀)).val = k₀ - 1
    rcases interleaveVal_bounds hk2 hkl S hSc (Fin.last l₀) with
        ⟨h, hv⟩ | ⟨h, hv⟩ | ⟨_, _, hl, _⟩ | ⟨_, hv⟩
    · simp only [Fin.val_last] at h; omega
    · simp only [Fin.val_last] at h; omega
    · simp only [Fin.val_last] at hl; omega
    · exact hv
  refine Finset.mem_filter.mpr ⟨mem_fishburnAvoiding_pair.mpr ⟨?_, ?_, ?_⟩, hv0, hv1, hvl⟩
  · change σ.IsFishburn
    rw [isFishburn_iff_forall]
    intro i k j hik hkj hji hikv hsucc
    by_cases hi0 : i.val = 0
    · have hie : i = 0 := Fin.ext hi0
      have hke : k = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hie, hke] at hikv
      have : (σ 0).val < (σ ⟨1, by omega⟩).val := hikv; omega
    · have hij : i < j := (Fin.lt_def.mpr (by omega : i.val < k.val)).trans hkj
      rcases hinv_split hij hji with ⟨hj_lo, hi_hi⟩
      have hie := σ.injective (Fin.ext (by omega : (σ i).val = (σ 0).val))
      exact hi0 (congrArg Fin.val hie)
  · change σ.AvoidsPattern PatternPerm.perm321
    rw [avoidsPattern_perm321_iff]
    intro a b c hab hbc ⟨hcb, hba⟩
    have := hinv_split hab hba; have := hinv_split hbc hcb; omega
  · change σ.AvoidsPattern perm31524
    rw [avoidsPattern_perm31524_iff]
    intro a b c d e hab _ hcd hde ⟨hbd, hda, hae, hec⟩
    have := hinv_split hab (hbd.trans hda)
    have := hinv_split (hcd.trans hde) hec
    have : (σ a).val < (σ e).val := hae
    omega

private lemma card_prefix31524Set_gt {k₀ l₀ : ℕ} (hk2 : 2 ≤ k₀) (hkl : k₀ + 1 ≤ l₀) :
    (prefix31524Set k₀ l₀ hk2 (by omega)).card = (l₀ - 2).choose (l₀ - k₀) := by
  classical
  let Pow := Finset.powersetCard (l₀ - k₀) (Finset.univ : Finset (Fin (l₀ - 2)))
  suffices hequiv : {S : Finset (Fin (l₀ - 2)) // S ∈ Pow} ≃
      {σ : Perm (Fin (l₀ + 1)) // σ ∈ prefix31524Set k₀ l₀ hk2 (by omega)} by
    rw [← Fintype.card_coe, ← Fintype.card_congr hequiv, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  refine Equiv.ofBijective
    (fun S ↦ ⟨interleavePerm hk2 hkl S.1 (Finset.mem_powersetCard.mp S.2).2,
      interleavePerm_mem hk2 hkl S.1 (Finset.mem_powersetCard.mp S.2).2⟩)
    ⟨?_, ?_⟩
  · rintro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ heq
    have hσeq := congrArg Subtype.val heq
    have hc1 := (Finset.mem_powersetCard.mp hS₁).2
    have hc2 := (Finset.mem_powersetCard.mp hS₂).2
    refine Subtype.ext (Finset.ext fun t ↦ ?_)
    have hv := congrArg (fun f ↦ (f ⟨t.val + 2, by have := t.isLt; omega⟩).val) hσeq
    rw [interleavePerm_apply, interleavePerm_apply] at hv
    have hmem_iff : ∀ (S : Finset (Fin (l₀ - 2))) (hSc : S.card = l₀ - k₀),
        (k₀ < (interleaveVal hk2 hkl S hSc ⟨t.val + 2, by have := t.isLt; omega⟩).val ↔ t ∈ S) := by
      intro S hSc
      rcases interleaveVal_bounds hk2 hkl S hSc ⟨t.val + 2, by have := t.isLt; omega⟩ with
        ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨t', _, _, ht', ⟨htS, _, hlo, _⟩ | ⟨htS, _, _, hhi⟩⟩ | ⟨hl, _⟩
      · dsimp at h0; omega
      · dsimp at h1; omega
      · have hte : t' = t := Fin.ext (by dsimp at ht'; omega)
        subst hte
        exact ⟨fun _ ↦ htS, fun _ ↦ by omega⟩
      · have hte : t' = t := Fin.ext (by dsimp at ht'; omega)
        subst hte
        exact ⟨fun hlt ↦ absurd hlt (by omega), fun ht ↦ absurd ht htS⟩
      · have := t.isLt; dsimp at hl; omega
    rw [← hmem_iff S₁ hc1, hv, hmem_iff S₂ hc2]
  · intro σ
    rcases Finset.mem_filter.mp σ.2 with ⟨hσ_av, h0, h1, hlast⟩
    have hf := mem_fishburnAvoiding_pair.mp hσ_av
    let S : Finset (Fin (l₀ - 2)) :=
      Finset.univ.filter fun t ↦ k₀ < (σ.1 ⟨t.val + 2, by have := t.isLt; omega⟩).val
    let U : Finset (Fin (l₀ + 1)) :=
      Finset.univ.filter fun u ↦ 2 ≤ u.val ∧ u.val < l₀ ∧ k₀ < (σ.1 u).val
    let W : Finset (Fin (l₀ + 1)) :=
      Finset.univ.filter fun v ↦ k₀ + 1 ≤ v.val ∧ v.val < l₀ + 1
    have hUW : U.image σ.1 = W := by
      ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, U, W]
      constructor
      · rintro ⟨u, ⟨_, _, hk⟩, rfl⟩; exact ⟨by omega, (σ.1 u).isLt⟩
      · rintro ⟨hvk, hvl⟩
        refine ⟨σ.1.symm v, ⟨?_, ?_, by rw [σ.1.apply_symm_apply]; omega⟩,
          σ.1.apply_symm_apply v⟩
        · have hne0 : (σ.1.symm v).val ≠ 0 := fun h ↦ by
            have := congrArg (fun x ↦ (σ.1 x).val) (Fin.ext h : σ.1.symm v = 0)
            rw [σ.1.apply_symm_apply, h0] at this; omega
          have hne1 : (σ.1.symm v).val ≠ 1 := fun h ↦ by
            have := congrArg (fun x ↦ (σ.1 x).val) (Fin.ext h : σ.1.symm v = ⟨1, by omega⟩)
            rw [σ.1.apply_symm_apply, h1] at this; omega
          omega
        · have hnel : (σ.1.symm v).val ≠ l₀ := fun h ↦ by
            have := congrArg (fun x ↦ (σ.1 x).val) (Fin.ext h : σ.1.symm v = Fin.last l₀)
            rw [σ.1.apply_symm_apply, hlast] at this; omega
          have := (σ.1.symm v).isLt; omega
    have hSc : S.card = l₀ - k₀ := by
      have hSU : S.card = U.card :=
        Finset.card_bij (fun t _ ↦ (⟨t.val + 2, by have := t.isLt; omega⟩ : Fin (l₀ + 1)))
          (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega,
            by have := t.isLt; dsimp; omega, (Finset.mem_filter.mp ht).2⟩)
          (fun _ _ _ _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
          fun u hu ↦ by
            rcases (Finset.mem_filter.mp hu).2 with ⟨hu2, hul, huk⟩
            have hue : (⟨u.val - 2 + 2, by omega⟩ : Fin (l₀ + 1)) = u := Fin.ext (by dsimp; omega)
            exact ⟨⟨u.val - 2, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; rwa [hue]⟩, hue⟩
      rw [hSU, ← Finset.card_image_of_injective U σ.1.injective, hUW,
        card_fin_filter_Ico (k₀ + 1) (l₀ + 1) le_rfl]
      omega
    have hsm_U : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ < u₂ → σ.1 u₁ < σ.1 u₂ := fun u₁ hu₁ u₂ hu₂ hu12 ↦ by
      have hv1 := (Finset.mem_filter.mp hu₁).2
      have hv2 := (Finset.mem_filter.mp hu₂).2
      rcases lt_or_gt_of_ne (fun h ↦ hu12.ne (σ.1.injective h)) with hlt | hgt
      · exact hlt
      · exfalso
        exact (avoidsPattern_perm321_iff σ.1).mp hf.2.1 u₁ u₂ (Fin.last l₀) hu12
          (Fin.lt_def.mpr (by dsimp; omega))
          ⟨Fin.lt_def.mpr (by omega), hgt⟩
    let U' : Finset (Fin (l₀ + 1)) :=
      Finset.univ.filter fun u ↦ 2 ≤ u.val ∧ u.val < l₀ ∧ (σ.1 u).val ≤ k₀
    let W' : Finset (Fin (l₀ + 1)) :=
      Finset.univ.filter fun v ↦ 1 ≤ v.val ∧ v.val < k₀ - 1
    have hU'W' : U'.image σ.1 = W' := by
      ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, U', W']
      constructor
      · rintro ⟨u, ⟨hu2, hul, huk⟩, rfl⟩
        have hne0 : (σ.1 u).val ≠ 0 := fun h ↦ by
          have := congrArg Fin.val (σ.1.injective (Fin.ext (h.trans h1.symm)))
          change u.val = 1 at this; omega
        have hnek : (σ.1 u).val ≠ k₀ := fun h ↦ by
          have := congrArg Fin.val (σ.1.injective (Fin.ext (h.trans h0.symm)))
          change u.val = 0 at this; omega
        have hnek1 : (σ.1 u).val ≠ k₀ - 1 := fun h ↦ by
          have := congrArg Fin.val (σ.1.injective (Fin.ext (h.trans hlast.symm)))
          change u.val = l₀ at this; omega
        exact ⟨by omega, by omega⟩
      · rintro ⟨hv1, hvk⟩
        refine ⟨σ.1.symm v, ⟨?_, ?_, by rw [σ.1.apply_symm_apply]; omega⟩,
          σ.1.apply_symm_apply v⟩
        · have hne0 : (σ.1.symm v).val ≠ 0 := fun h ↦ by
            have := congrArg (fun x ↦ (σ.1 x).val) (Fin.ext h : σ.1.symm v = 0)
            rw [σ.1.apply_symm_apply, h0] at this; omega
          have hne1 : (σ.1.symm v).val ≠ 1 := fun h ↦ by
            have := congrArg (fun x ↦ (σ.1 x).val) (Fin.ext h : σ.1.symm v = ⟨1, by omega⟩)
            rw [σ.1.apply_symm_apply, h1] at this; omega
          omega
        · have hnel : (σ.1.symm v).val ≠ l₀ := fun h ↦ by
            have := congrArg (fun x ↦ (σ.1 x).val) (Fin.ext h : σ.1.symm v = Fin.last l₀)
            rw [σ.1.apply_symm_apply, hlast] at this; omega
          have := (σ.1.symm v).isLt; omega
    have hsm_U' : ∀ u₁ ∈ U', ∀ u₂ ∈ U', u₁ < u₂ → σ.1 u₁ < σ.1 u₂ := fun u₁ hu₁ u₂ hu₂ hu12 ↦ by
      have hv1 := (Finset.mem_filter.mp hu₁).2
      have hv2 := (Finset.mem_filter.mp hu₂).2
      have hw1 := (Finset.mem_filter.mp (hU'W' ▸ Finset.mem_image_of_mem σ.1 hu₁)).2
      rcases lt_or_gt_of_ne (fun h ↦ hu12.ne (σ.1.injective h)) with hlt | hgt
      · exact hlt
      · exfalso
        exact (avoidsPattern_perm321_iff σ.1).mp hf.2.1 0 u₁ u₂
          (Fin.lt_def.mpr (by dsimp; omega)) hu12
          ⟨hgt, Fin.lt_def.mpr (by omega)⟩
    refine ⟨⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩⟩, Subtype.ext ?_⟩
    ext x
    rw [interleavePerm_apply]
    dsimp only [interleaveVal]
    split_ifs with hx0 hx1 hxl hxt
    · have hxe : x = 0 := Fin.ext hx0; rw [hxe]; exact h0.symm
    · have hxe : x = ⟨1, by omega⟩ := Fin.ext hx1; rw [hxe]; exact h1.symm
    · dsimp only
      let t : Fin (l₀ - 2) := ⟨x.val - 2, by omega⟩
      have hxe : (⟨t.val + 2, by omega⟩ : Fin (l₀ + 1)) = x := Fin.ext (by dsimp [t]; omega)
      have hxU : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hxl, by
        have ht := (Finset.mem_filter.mp hxt).2; dsimp at ht; rwa [hxe] at ht⟩
      have hSU_lt : (S.filter (· < t)).card = (U.filter (· < x)).card :=
        Finset.card_bij (fun s _ ↦ (⟨s.val + 2, by have := s.isLt; omega⟩ : Fin (l₀ + 1)))
          (fun s hs ↦ by
            rcases Finset.mem_filter.mp hs with ⟨hsS, hst⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp; omega, by have := s.isLt; dsimp; omega, (Finset.mem_filter.mp hsS).2⟩,
              Fin.lt_def.mpr (by have : s.val < t.val := hst; dsimp [t] at this ⊢; omega)⟩)
          (fun _ _ _ _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
          fun u hu ↦ by
            rcases Finset.mem_filter.mp hu with ⟨huU, hux⟩
            rcases (Finset.mem_filter.mp huU).2 with ⟨hu2, hul, huk⟩
            have hue : (⟨u.val - 2 + 2, by omega⟩ : Fin (l₀ + 1)) = u := Fin.ext (by dsimp; omega)
            exact ⟨⟨u.val - 2, by omega⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; rwa [hue]⟩,
               Fin.lt_def.mpr (by have : u.val < x.val := hux; dsimp [t]; omega)⟩, hue⟩
      have hcard := card_filter_lt_eq_of_strictMonoOn σ.1 hUW hsm_U hxU
      have hWl : W.filter (· < σ.1 x) =
          Finset.univ.filter fun v : Fin (l₀ + 1) ↦ k₀ + 1 ≤ v.val ∧ v.val < (σ.1 x).val := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, W, Fin.lt_def]; omega
      have hxk : k₀ < (σ.1 x).val := (Finset.mem_filter.mp hxU).2.2.2
      rw [hSU_lt, hcard, hWl, card_fin_filter_Ico (k₀ + 1) (σ.1 x).val
        (le_of_lt (σ.1 x).isLt)]
      omega
    · dsimp only
      let t : Fin (l₀ - 2) := ⟨x.val - 2, by omega⟩
      have hxe : (⟨t.val + 2, by omega⟩ : Fin (l₀ + 1)) = x := Fin.ext (by dsimp [t]; omega)
      have hxk_le : (σ.1 x).val ≤ k₀ := by
        by_contra hgt
        exact hxt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; rw [hxe]; omega⟩)
      have hxU' : x ∈ U' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hxl, hxk_le⟩
      have hSU'_lt : (Sᶜ.filter (· < t)).card = (U'.filter (· < x)).card :=
        Finset.card_bij (fun s _ ↦ (⟨s.val + 2, by have := s.isLt; omega⟩ : Fin (l₀ + 1)))
          (fun s hs ↦ by
            rcases Finset.mem_filter.mp hs with ⟨hsS, hst⟩
            have hle_s : (σ.1 ⟨s.val + 2, by have := s.isLt; omega⟩).val ≤ k₀ := by
              by_contra hgt
              exact (Finset.mem_compl.mp hsS)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hgt⟩)
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp; omega, by have := s.isLt; dsimp; omega, hle_s⟩,
              Fin.lt_def.mpr (by have : s.val < t.val := hst; dsimp [t] at this ⊢; omega)⟩)
          (fun _ _ _ _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
          fun u hu ↦ by
            rcases Finset.mem_filter.mp hu with ⟨huU', hux⟩
            rcases (Finset.mem_filter.mp huU').2 with ⟨hu2, hul, huk⟩
            have hue : (⟨u.val - 2 + 2, by omega⟩ : Fin (l₀ + 1)) = u := Fin.ext (by dsimp; omega)
            refine ⟨⟨u.val - 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr
              fun hsS ↦ ?_, Fin.lt_def.mpr (by have : u.val < x.val := hux; dsimp [t]; omega)⟩,
              hue⟩
            have hgt := (Finset.mem_filter.mp hsS).2
            dsimp at hgt; rw [hue] at hgt; omega
      have hcard := card_filter_lt_eq_of_strictMonoOn σ.1 hU'W' hsm_U' hxU'
      have hxv1 := (Finset.mem_filter.mp (hU'W' ▸ Finset.mem_image_of_mem σ.1 hxU')).2
      have hW'l : W'.filter (· < σ.1 x) =
          Finset.univ.filter fun v : Fin (l₀ + 1) ↦ 1 ≤ v.val ∧ v.val < (σ.1 x).val := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, W', Fin.lt_def]; omega
      rw [hSU'_lt, hcard, hW'l, card_fin_filter_Ico 1 (σ.1 x).val (le_of_lt (σ.1 x).isLt)]
      omega
    · have hxe : x = Fin.last l₀ := Fin.ext (by have := x.isLt; dsimp; omega)
      dsimp; rw [hxe]; exact hlast.symm

end PrefixAndInterleavingHelpers

section MainEnumeration

/-- For every `n : ℕ`, `|F_n(321, 31524)| = pellQ n`. -/
theorem card_fishburnAvoiding_perm321_perm31524_eq_pellQ (n : ℕ) :
    (fishburnAvoiding n [PatternPerm.perm321, perm31524]).card = pellQ n := by
  refine Nat.strongRecOn n fun n ih ↦ ?_
  match n with
  | 0 => rw [pellQ_zero]; decide
  | 1 => rw [pellQ_one]; decide
  | 2 => rw [pellQ_two]; decide
  | m + 3 =>
    have hn3 : 3 ≤ m + 3 := by omega
    have h1lt : 1 < m + 3 := by omega
    have hpos1 : (fishburnAvoidingPos1 (m + 3) [perm31524]).card = pellQ (m + 2) := by
      rw [card_fishburnAvoidingPos1_succ_of_perm_zero_ne_zero (m + 2) [perm31524]
        (fun σ hσ ↦ by rw [List.mem_singleton.mp hσ]; decide)]
      exact ih (m + 2) (by omega)
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := fishburnAvoidingPos2 (m + 3) [perm31524])
      (f := fun ω : Perm (Fin (m + 3)) ↦ (ω ⟨0, by omega⟩).val)
      (t := Finset.Icc 1 (m + 2))
      (fun ω hω ↦ Finset.mem_coe.mpr <| Finset.mem_Icc.mpr <| by
        dsimp only
        exact ⟨pos_val_head_of_pos2 h1lt
          ((mem_fishburnAvoidingPos2_of_lt h1lt [perm31524] ω).mp hω).2,
          by have := (ω ⟨0, by omega⟩).isLt; omega⟩)
    have hsplit : Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) := by
      ext k₀; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hk1 : ((fishburnAvoidingPos2 (m + 3) [perm31524]).filter fun ω ↦
        (ω ⟨0, by omega⟩).val = 1).card = pellQ (m + 1) := by
      simpa using (card_pos2_head_eq_one_perm31524 (m := m + 1)).trans (ih (m + 1) (by omega))
    have hksum :
        ∑ k₀ ∈ Finset.Icc 2 (m + 2),
          ((fishburnAvoidingPos2 (m + 3) [perm31524]).filter fun ω ↦
            (ω ⟨0, by omega⟩).val = k₀).card =
        ∑ k ∈ Finset.Icc 3 (m + 3),
          (pellQ (m + 3 - k) +
            ∑ l ∈ Finset.Icc (k + 1) (m + 3),
              (l - 3).choose (l - k) * pellQ (m + 3 - l)) := by
      refine Finset.sum_bij (fun k₀ _ ↦ k₀ + 1)
        (fun k₀ hk₀ ↦ by simp only [Finset.mem_Icc] at hk₀ ⊢; omega)
        (fun _ _ _ _ heq ↦ by omega)
        (fun k hk ↦ ⟨k - 1, by simp only [Finset.mem_Icc] at hk ⊢; omega, by
          simp only [Finset.mem_Icc] at hk; omega⟩)
        fun k₀ hk₀ ↦ ?_
      rcases Finset.mem_Icc.mp hk₀ with ⟨hk2, hkm⟩
      let Fk := (fishburnAvoidingPos2 (m + 3) [perm31524]).filter fun ω ↦
        (ω ⟨0, by omega⟩).val = k₀
      have hlfib := Finset.card_eq_sum_card_fiberwise
        (s := Fk)
        (f := fun ω : Perm (Fin (m + 3)) ↦ (ω.symm ⟨k₀ - 1, by omega⟩).val)
        (t := Finset.Icc k₀ (m + 2))
        (fun ω hω ↦ Finset.mem_coe.mpr <| Finset.mem_Icc.mpr <| by
          rcases Finset.mem_filter.mp hω with ⟨hω_pos2, hk₀_eq⟩
          have hpos2 := (mem_fishburnAvoidingPos2_of_lt h1lt [perm31524] ω).mp hω_pos2
          have hf := mem_fishburnAvoiding_pair.mp hpos2.1
          dsimp only
          exact ⟨le_symm_pred_of_pos2 h1lt hf.2.1 hpos2.2 hk₀_eq hk2,
            by have := (ω.symm ⟨k₀ - 1, by omega⟩).isLt; omega⟩)
      have hlsplit : Finset.Icc k₀ (m + 2) = insert k₀ (Finset.Icc (k₀ + 1) (m + 2)) := by
        ext l₀; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hflt_eq : ∀ l₀ : ℕ,
          (Fk.filter fun ω ↦ (ω.symm ⟨k₀ - 1, by omega⟩).val = l₀) =
          (fishburnAvoidingPos2 (m + 3) [perm31524]).filter fun ω ↦
            (ω ⟨0, by omega⟩).val = k₀ ∧ (ω.symm ⟨k₀ - 1, by omega⟩).val = l₀ := by
        intro l₀; ext ω; simp only [Fk, Finset.mem_filter, and_assoc]
      rw [hlfib, hlsplit, Finset.sum_insert (by simp), hflt_eq k₀,
        card_fiber_k_l_perm31524 hn3 hk2 le_rfl (by omega), card_prefix31524Set_diag hk2, one_mul,
        ih _ (by omega)]
      have htail :
          ∑ l₀ ∈ Finset.Icc (k₀ + 1) (m + 2),
            (Fk.filter fun ω ↦ (ω.symm ⟨k₀ - 1, by omega⟩).val = l₀).card =
          ∑ l ∈ Finset.Icc (k₀ + 1 + 1) (m + 3),
            (l - 3).choose (l - (k₀ + 1)) * pellQ (m + 3 - l) := by
        refine Finset.sum_bij (fun l₀ _ ↦ l₀ + 1)
          (fun l₀ hl₀ ↦ by simp only [Finset.mem_Icc] at hl₀ ⊢; omega)
          (fun _ _ _ _ heq ↦ by omega)
          (fun l hl ↦ ⟨l - 1, by simp only [Finset.mem_Icc] at hl ⊢; omega, by
            simp only [Finset.mem_Icc] at hl; omega⟩)
          fun l₀ hl₀ ↦ ?_
        rcases Finset.mem_Icc.mp hl₀ with ⟨hkl, hlm⟩
        rw [hflt_eq l₀, card_fiber_k_l_perm31524 hn3 hk2 (by omega) (by omega),
          card_prefix31524Set_gt hk2 hkl, ih _ (by omega)]
        congr 1
        · congr 1; omega
        · congr 1; omega
      rw [htail]
      congr 2; omega
    rw [card_fishburnAvoiding_perm321_eq_add (by omega), hpos1, hfib, hsplit,
      Finset.sum_insert (by simp), hk1, hksum, ← add_assoc]
    simpa [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega] using
      eq_pellQ_double_sum (n := m + 3) (by omega)

/-- For `1 ≤ n`, the number of `(321, 31524)`-avoiding Fishburn permutations of length `n` is
`(Nat.pell n + Nat.pell (n - 1) + 1) / 2`. -/
theorem thm_31524 {n : ℕ} (hn : 1 ≤ n) :
    (fishburnAvoiding n [PatternPerm.perm321, perm31524]).card =
      (Nat.pell n + Nat.pell (n - 1) + 1) / 2 := by
  rw [card_fishburnAvoiding_perm321_perm31524_eq_pellQ, pellQ_eq_of_pos hn]

/-- Exact rational-division formulation of `|F_n(321, 31524)|` for `1 ≤ n`. -/
theorem thm_31524_rat {n : ℕ} (hn : 1 ≤ n) :
    ((fishburnAvoiding n [PatternPerm.perm321, perm31524]).card : ℚ) =
      ((Nat.pell n : ℚ) + Nat.pell (n - 1) + 1) / 2 := by
  rw [card_fishburnAvoiding_perm321_perm31524_eq_pellQ, pellQ_cast_rat_of_pos hn]

end MainEnumeration

section Witnesses

/-- Concrete evaluation and pattern-sharpness witnesses for `F_n(321, 31524)` on `Fin 4` and
`Fin 5`. -/
theorem pell_31524_witnesses :
    (fishburnAvoiding 4 [PatternPerm.perm321, perm31524]).card = 9 ∧
    (fishburnAvoidingPos1 4 [perm31524]).card = 4 ∧
    (fishburnAvoidingPos2 4 [perm31524]).card = 5 ∧
    (fishburnAvoiding 5 [PatternPerm.perm321, perm31524]).card = 21 ∧
    (fishburnAvoidingPos1 5 [perm31524]).card = 9 ∧
    (fishburnAvoidingPos2 5 [perm31524]).card = 12 ∧
    (perm31524.perm : Perm (Fin 5)).IsFishburn ∧
    (perm31524.perm : Perm (Fin 5)).AvoidsPattern PatternPerm.perm321 ∧
    (perm31524.perm : Perm (Fin 5)).ContainsPattern perm31524 := by
  refine ⟨?_, by decide, by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · simpa [pellQ_four] using card_fishburnAvoiding_perm321_perm31524_eq_pellQ 4
  · simpa [pellQ_five] using card_fishburnAvoiding_perm321_perm31524_eq_pellQ 5

end Witnesses

end Papers.arxiv_2302_13767
