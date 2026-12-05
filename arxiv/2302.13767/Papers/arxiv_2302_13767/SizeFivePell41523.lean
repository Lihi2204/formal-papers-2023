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

public import Papers.arxiv_2302_13767.SizeFivePell31452

import Mathlib.Data.Fintype.BigOperators

/-!
# Pell Enumeration of `F_n(321, 41523)`

Formalization of Subsection 4.5 from Yujie Du and Philip B. Zhang, *Enumerations of some
pattern-avoiding Fishburn permutations* (`arXiv:2302.13767v1`, staged in
`Fishburn.tex`), proving under standard Lean axioms that
`|F_n(321, 41523)| = (Nat.pell n + Nat.pell (n - 1) + 1) / 2` for all `1 ≤ n`.

## Main declarations

- `Papers.arxiv_2302_13767.card_fishburnAvoidingPos1_perm41523`:
  `|F_n^{(1)}(321, 41523)| = pellQ (n - 1)` for `1 ≤ n`.
- `Papers.arxiv_2302_13767.card_fishburnAvoidingPos2_perm41523`:
  `|F_n^{(2)}(321, 41523)| = Nat.pell (n - 1)` for `1 ≤ n`.
- `Papers.arxiv_2302_13767.card_fishburnAvoiding_perm321_perm41523_eq_pellQ`:
  `|F_n(321, 41523)| = pellQ n` for all `n : ℕ`.
- `Papers.arxiv_2302_13767.thm_321_41523`:
  `|F_n(321, 41523)| = (Nat.pell n + Nat.pell (n - 1) + 1) / 2` for `1 ≤ n`.
- `Papers.arxiv_2302_13767.thm_321_41523_rat`:
  rational-division form of `|F_n(321, 41523)|` for `1 ≤ n`.
- `Papers.arxiv_2302_13767.pell_41523_witnesses`:
  concrete evaluation and sharpness witnesses on `Fin 4` and `Fin 5`.

## Source correspondence

- `Fishburn.tex` (`arXiv:2302.13767v1`, Subsection 4.5,
  lines 1184–1242):
  - Equation `\eqref{41523}` (line 1194):
    `Papers.arxiv_2302_13767.card_fishburnAvoiding_perm321_perm41523_eq_pellQ`,
    `Papers.arxiv_2302_13767.card_fishburnAvoidingPos1_perm41523`.
  - Equation `\eqref{41523-2}` (line 1197):
    `Papers.arxiv_2302_13767.card_fishburnAvoidingPos2_perm41523`.
  - Theorem  (lines 1185–1189 & 1234–1240):
    `Papers.arxiv_2302_13767.thm_321_41523`,
    `Papers.arxiv_2302_13767.thm_321_41523_rat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13767

open Equiv
open Equiv.Perm hiding Disjoint

section AlgebraicSumHelper

private lemma pellQ_add_sum_range_pell (m : ℕ) :
    pellQ m + ∑ i ∈ Finset.range (m + 1), Nat.pell i = Nat.pell (m + 1) := by
  cases m with
  | zero => simp
  | succ k =>
    apply Nat.eq_of_mul_eq_mul_left Nat.two_pos
    have hq := two_mul_pellQ_succ k
    have hs := two_mul_sum_range_pell (k + 1)
    have hr := Nat.pell_add_two k
    rw [show k + 1 + 1 = k + 2 by omega] at hs ⊢
    rw [mul_add, hr, mul_add]; omega

end AlgebraicSumHelper

section Case3PrefixBijection

private lemma prefix_entries_case3bc_perm41523 {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r + 1 < n)
    {ω : Perm (Fin n)} (hω : ω ∈ fishburnAvoidingPos2 n [perm41523])
    (hk₀ : (ω ⟨0, by omega⟩).val = 2)
    (hp₁ : (ω.symm ⟨1, by omega⟩).val = r + 1) :
    ∀ (j : ℕ), 2 ≤ j → (hjr : j < r) → (ω ⟨j, by omega⟩).val = j + 1 := by
  have h1 : 1 < n := by omega
  have hpos2 := (mem_fishburnAvoidingPos2_of_lt h1 [perm41523] ω).mp hω
  have hf := mem_fishburnAvoiding_pair.mp hpos2.1
  have h1_val : (ω ⟨1, h1⟩).val = 0 := congrArg Fin.val hpos2.2
  have hr1_val : (ω ⟨r + 1, hrn⟩).val = 1 := by
    have hze : (⟨r + 1, hrn⟩ : Fin n) = ω.symm ⟨1, by omega⟩ := Fin.ext hp₁.symm
    rw [hze, ω.apply_symm_apply]
  intro j
  refine Nat.strongRecOn j fun j ih hj2 hjr ↦ ?_
  have hj_lt : j < n := by omega
  have hge : j + 1 ≤ (ω ⟨j, hj_lt⟩).val := by
    by_contra hlt
    have hv_le : (ω ⟨j, hj_lt⟩).val ≤ j := by omega
    by_cases hv0 : (ω ⟨j, hj_lt⟩).val = 0
    · have := congrArg Fin.val (ω.injective (Fin.ext (hv0.trans h1_val.symm)))
      change j = 1 at this; omega
    · by_cases hv1 : (ω ⟨j, hj_lt⟩).val = 1
      · have := congrArg Fin.val (ω.injective (Fin.ext (hv1.trans hr1_val.symm)))
        change j = r + 1 at this; omega
      · by_cases hv2 : (ω ⟨j, hj_lt⟩).val = 2
        · have := congrArg Fin.val (ω.injective (Fin.ext (hv2.trans hk₀.symm)))
          change j = 0 at this; omega
        · let i := (ω ⟨j, hj_lt⟩).val - 1
          have hi_eq := ih i (by omega) (by omega) (by omega)
          have heq := congrArg Fin.val (ω.injective (Fin.ext (by omega :
            (ω ⟨i, by omega⟩).val = (ω ⟨j, hj_lt⟩).val)))
          dsimp at heq; omega
  by_contra hne
  have hge2 : j + 2 ≤ (ω ⟨j, hj_lt⟩).val := by omega
  have hj1_lt : j + 1 < n := by omega
  have hne1 : (ω ⟨j + 1, hj1_lt⟩).val ≠ 0 := fun h ↦ by
    have := congrArg Fin.val (ω.injective (Fin.ext (h.trans h1_val.symm)))
    dsimp at this; omega
  have hne2 : (ω ⟨j + 1, hj1_lt⟩).val ≠ 1 := fun h ↦ by
    have := congrArg Fin.val (ω.injective (Fin.ext (h.trans hr1_val.symm)))
    dsimp at this; omega
  have hlt_succ : ω ⟨j, hj_lt⟩ < ω ⟨j + 1, hj1_lt⟩ := by
    have hne_succ : ω ⟨j, hj_lt⟩ ≠ ω ⟨j + 1, hj1_lt⟩ := fun h ↦ by
      have := congrArg Fin.val (ω.injective h); dsimp at this; omega
    rcases lt_or_gt_of_ne hne_succ with hlt | hgt
    · exact hlt
    · exfalso
      exact (avoidsPattern_perm321_iff ω).mp hf.2.1 ⟨j, hj_lt⟩ ⟨j + 1, hj1_lt⟩ ⟨r + 1, hrn⟩
        (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
        ⟨Fin.lt_def.mpr (by rw [hr1_val]; omega), hgt⟩
  let s : Fin n := ω.symm ⟨(ω ⟨j, hj_lt⟩).val - 1, by have := (ω ⟨j, hj_lt⟩).isLt; omega⟩
  have hs_val : (ω s).val = (ω ⟨j, hj_lt⟩).val - 1 := congrArg Fin.val (ω.apply_symm_apply _)
  have hs0 : s.val ≠ 0 := fun h ↦ by
    have := congrArg (fun x ↦ (ω x).val) (Fin.ext h : s = ⟨0, by omega⟩)
    rw [hk₀] at this; omega
  have hs1 : s.val ≠ 1 := fun h ↦ by
    have := congrArg (fun x ↦ (ω x).val) (Fin.ext h : s = ⟨1, h1⟩)
    rw [h1_val] at this; omega
  have hs_lt_j : ¬ s.val < j := fun hlt ↦ by
    have hs_eq : (⟨s.val, s.isLt⟩ : Fin n) = s := Fin.ext rfl
    have hih := ih s.val hlt (by omega) (by omega)
    rw [hs_eq] at hih; omega
  have hsj : s.val ≠ j := fun h ↦ by
    have := congrArg (fun x ↦ (ω x).val) (Fin.ext h : s = ⟨j, hj_lt⟩); omega
  have hsj1 : s.val ≠ j + 1 := fun h ↦ by
    have := congrArg (fun x ↦ (ω x).val) (Fin.ext h : s = ⟨j + 1, hj1_lt⟩)
    have : (ω ⟨j, hj_lt⟩).val < (ω ⟨j + 1, hj1_lt⟩).val := hlt_succ
    omega
  exact (isFishburn_iff_forall ω).mp hf.1 ⟨j, hj_lt⟩ ⟨j + 1, hj1_lt⟩ s
    rfl (Fin.lt_def.mpr (by dsimp; omega))
    (Fin.lt_def.mpr (by omega)) hlt_succ (by omega)

private def expandPrefix314Val {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r + 1 < n)
    (τ : Perm (Fin (n - r))) (x : Fin n) : Fin n :=
  if x.val = 0 then ⟨2, by omega⟩
  else if x.val = 1 then ⟨0, by omega⟩
  else if _ : x.val < r then ⟨x.val + 1, by omega⟩
  else
    let v := (τ ⟨x.val - r, by omega⟩).val
    if v = 0 then ⟨1, by omega⟩
    else ⟨r + v, by have := (τ ⟨x.val - r, by omega⟩).isLt; omega⟩

private lemma expandPrefix314Val_zero {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r + 1 < n)
    (τ : Perm (Fin (n - r))) {x : Fin n} (hx : x.val = 0) :
    (expandPrefix314Val hr2 hrn τ x).val = 2 := by
  dsimp only [expandPrefix314Val]; split_ifs; dsimp

private lemma expandPrefix314Val_one {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r + 1 < n)
    (τ : Perm (Fin (n - r))) {x : Fin n} (hx : x.val = 1) :
    (expandPrefix314Val hr2 hrn τ x).val = 0 := by
  dsimp only [expandPrefix314Val]
  rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

private lemma expandPrefix314Val_mid {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r + 1 < n)
    (τ : Perm (Fin (n - r))) {x : Fin n} (hx2 : 2 ≤ x.val) (hxr : x.val < r) :
    (expandPrefix314Val hr2 hrn τ x).val = x.val + 1 := by
  dsimp only [expandPrefix314Val]
  rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]
  split_ifs; rfl

private lemma expandPrefix314Val_hi {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r + 1 < n)
    (τ : Perm (Fin (n - r))) {x : Fin n} (hxr : r ≤ x.val) (i : Fin (n - r))
    (hi : i.val = x.val - r) :
    (expandPrefix314Val hr2 hrn τ x).val = if (τ i).val = 0 then 1 else r + (τ i).val := by
  have hτe : (τ ⟨x.val - r, by omega⟩).val = (τ i).val :=
    congrArg (fun j ↦ (τ j).val) (Fin.ext hi.symm)
  dsimp only [expandPrefix314Val]
  rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]
  split_ifs <;> first | rfl | omega | (dsimp; omega)

private lemma expandPrefix314Val_hi_lt {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r + 1 < n)
    (τ : Perm (Fin (n - r))) {x : Fin n} (hxr : r ≤ x.val) :
    (expandPrefix314Val hr2 hrn τ x).val = 1 ∨ r + 1 ≤ (expandPrefix314Val hr2 hrn τ x).val := by
  rw [expandPrefix314Val_hi hr2 hrn τ hxr ⟨x.val - r, by omega⟩ rfl]
  split_ifs with hv <;> omega

private lemma expandPrefix314Val_injective {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r + 1 < n)
    (τ : Perm (Fin (n - r))) : Function.Injective (expandPrefix314Val hr2 hrn τ) :=
  fun a b hab ↦ by
    have hv := congrArg Fin.val hab
    have hlt : ∀ x : Fin n, x.val < r →
        (x.val = 0 ∧ (expandPrefix314Val hr2 hrn τ x).val = 2) ∨
        (x.val = 1 ∧ (expandPrefix314Val hr2 hrn τ x).val = 0) ∨
        (2 ≤ x.val ∧ (expandPrefix314Val hr2 hrn τ x).val = x.val + 1) := fun x hxr ↦ by
      by_cases hx0 : x.val = 0
      · exact Or.inl ⟨hx0, expandPrefix314Val_zero hr2 hrn τ hx0⟩
      · by_cases hx1 : x.val = 1
        · exact Or.inr (Or.inl ⟨hx1, expandPrefix314Val_one hr2 hrn τ hx1⟩)
        · exact Or.inr (Or.inr ⟨by omega, expandPrefix314Val_mid hr2 hrn τ (by omega) hxr⟩)
    by_cases har : a.val < r <;> by_cases hbr : b.val < r
    · rcases hlt a har with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases hlt b hbr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> exact Fin.ext (by omega)
    · rcases hlt a har with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases expandPrefix314Val_hi_lt hr2 hrn τ (x := b) (by omega) with _ | _ <;> omega
    · rcases hlt b hbr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases expandPrefix314Val_hi_lt hr2 hrn τ (x := a) (by omega) with _ | _ <;> omega
    · let ia : Fin (n - r) := ⟨a.val - r, by omega⟩
      let ib : Fin (n - r) := ⟨b.val - r, by omega⟩
      have ha_v := expandPrefix314Val_hi hr2 hrn τ (by omega) ia rfl
      have hb_v := expandPrefix314Val_hi hr2 hrn τ (by omega) ib rfl
      rw [ha_v, hb_v] at hv
      split_ifs at hv with h1 h2
      · have := congrArg Fin.val (τ.injective (Fin.ext (h1.trans h2.symm)))
        dsimp [ia, ib] at this; exact Fin.ext (by omega)
      · omega
      · omega
      · have := congrArg Fin.val (τ.injective (Fin.ext (by omega : (τ ia).val = (τ ib).val)))
        dsimp [ia, ib] at this; exact Fin.ext (by omega)

private noncomputable def expandPrefix314 {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r + 1 < n)
    (τ : Perm (Fin (n - r))) : Perm (Fin n) :=
  Equiv.ofBijective (expandPrefix314Val hr2 hrn τ)
    (Finite.injective_iff_bijective.mp (expandPrefix314Val_injective hr2 hrn τ))

private lemma expandPrefix314_apply {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r + 1 < n)
    (τ : Perm (Fin (n - r))) (x : Fin n) :
    expandPrefix314 hr2 hrn τ x = expandPrefix314Val hr2 hrn τ x := rfl

private lemma expandPrefix314_emb_val {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r + 1 < n)
    (τ : Perm (Fin (n - r))) (i : Fin (n - r)) :
    (expandPrefix314 hr2 hrn τ ⟨r + i.val, by omega⟩).val =
      if (τ i).val = 0 then 1 else r + (τ i).val := by
  rw [expandPrefix314_apply]
  exact expandPrefix314Val_hi hr2 hrn τ (by dsimp; omega) i (by dsimp; omega)

private lemma mem_expandPrefix314_iff {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r + 1 < n)
    (τ : Perm (Fin (n - r))) (hτ1 : (τ ⟨1, by omega⟩).val = 0) :
    expandPrefix314 hr2 hrn τ ∈ fishburnAvoidingPos2 n [perm41523] ↔
      τ ∈ fishburnAvoidingPos2 (n - r) [perm41523] := by
  let ω := expandPrefix314 hr2 hrn τ
  have hω_app : ∀ x : Fin n, ω x = expandPrefix314Val hr2 hrn τ x := fun _ ↦ rfl
  let emb : Fin (n - r) → Fin n := fun i ↦ ⟨r + i.val, by omega⟩
  have hemb_sm : StrictMono emb := fun _ _ hab ↦ Fin.lt_def.mpr (by dsimp [emb]; exact by omega)
  have hemb_iso : IsOrderIsomorphic (fun i ↦ ω (emb i)) τ := by
    rw [isOrderIsomorphic_def]; intro a b
    rw [Fin.lt_def, Fin.lt_def]
    have ha := expandPrefix314_emb_val hr2 hrn τ a
    have hb := expandPrefix314_emb_val hr2 hrn τ b
    change (ω (emb a)).val = _ at ha; change (ω (emb b)).val = _ at hb
    rw [ha, hb]; split_ifs <;> omega
  have havoid_imp : ∀ π : PatternPerm, ω.AvoidsPattern π → τ.AvoidsPattern π := fun π hωπ ↦ by
    rw [avoidsPattern_iff] at hωπ ⊢; intro hc
    rcases (containsPattern_iff_exists_orderEmbedding τ π).mp hc with ⟨e, hiso⟩
    exact hωπ ((containsPattern_iff_exists_orderEmbedding ω π).mpr
      ⟨e.trans (OrderEmbedding.ofStrictMono emb hemb_sm),
        (isOrderIsomorphic_def _ _).mpr fun x y ↦
          ((isOrderIsomorphic_def _ _).mp hemb_iso (e x) (e y)).trans
            ((isOrderIsomorphic_def _ _).mp hiso x y)⟩)
  have hω0 : (ω ⟨0, by omega⟩).val = 2 := by
    rw [hω_app]; exact expandPrefix314Val_zero hr2 hrn τ rfl
  have hω1 : ω ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext <| by
    rw [hω_app]; exact expandPrefix314Val_one hr2 hrn τ rfl
  have hω_r1 : (ω ⟨r + 1, hrn⟩).val = 1 := by
    have := expandPrefix314_emb_val hr2 hrn τ ⟨1, by omega⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hτ1 h] at this; exact this
  have hτ_pos_of_ne : ∀ i : Fin (n - r), i.val ≠ 1 → 0 < (τ i).val := fun i hi ↦
    Nat.pos_of_ne_zero fun h ↦ hi <| congrArg Fin.val (τ.injective (Fin.ext (h.trans hτ1.symm)))
  have hω_hi_pos : ∀ i : Fin (n - r), i.val ≠ 1 → (ω (emb i)).val = r + (τ i).val := fun i hi ↦ by
    have hpos := hτ_pos_of_ne i hi
    have h := expandPrefix314_emb_val hr2 hrn τ i
    rwa [ite_eq_right_iff.mpr fun h0 ↦ by omega] at h
  have hle_of_lt : ∀ x : Fin n, x.val < r → (ω x).val ≤ r := fun x hxr ↦ by
    rw [hω_app]
    by_cases hx0 : x.val = 0
    · rw [expandPrefix314Val_zero hr2 hrn τ hx0]; omega
    · by_cases hx1 : x.val = 1
      · rw [expandPrefix314Val_one hr2 hrn τ hx1]; omega
      · rw [expandPrefix314Val_mid hr2 hrn τ (by omega) hxr]; omega
  change ω ∈ fishburnAvoidingPos2 n [perm41523] ↔ _
  rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoidingPos2_of_lt (by omega),
    mem_fishburnAvoiding_pair, mem_fishburnAvoiding_pair]
  constructor
  · rintro ⟨⟨hf, h321, h41523⟩, _⟩
    refine ⟨⟨?_, havoid_imp _ h321, havoid_imp _ h41523⟩, Fin.ext hτ1⟩
    rw [isFishburn_iff_forall] at hf ⊢
    intro a k b hak hkb hba hakv hsucc
    have ha2 : 2 ≤ a.val := by
      by_contra hlt
      rcases (by omega : a.val = 0 ∨ a.val = 1) with ha0 | ha1
      · have hke : k = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hke] at hakv; have : (τ a).val < 0 := hτ1 ▸ hakv; omega
      · have hae : a = ⟨1, by omega⟩ := Fin.ext ha1
        rw [hae] at hba; have : (τ b).val < 0 := hτ1 ▸ hba; omega
    have hva := hω_hi_pos a (by omega)
    have hvk := hω_hi_pos k (by omega)
    have hvb := hω_hi_pos b (by have : k.val < b.val := hkb; omega)
    exact hf (emb a) (emb k) (emb b) (by dsimp [emb]; omega) (hemb_sm hkb)
      (Fin.lt_def.mpr (by have : (τ b).val < (τ a).val := hba; omega))
      (Fin.lt_def.mpr (by have : (τ a).val < (τ k).val := hakv; omega)) (by omega)
  · rintro ⟨⟨hf', h321', h41523'⟩, _⟩
    refine ⟨⟨?_, ?_, ?_⟩, hω1⟩
    · rw [isFishburn_iff_forall]
      intro a k b hak hkb hba hakv hsucc
      have hba_lt : (ω b).val < (ω a).val := hba
      have hak_lt : (ω a).val < (ω k).val := hakv
      have hkb_lt : k.val < b.val := hkb
      by_cases har : a.val < r
      · by_cases ha0 : a.val = 0
        · have hke : k = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hke, hω1] at hak_lt; dsimp at hak_lt; omega
        · by_cases ha1 : a.val = 1
          · have hae : a = ⟨1, by omega⟩ := Fin.ext ha1
            rw [hae, hω1] at hba_lt; dsimp at hba_lt; omega
          · have hva : (ω a).val = a.val + 1 := by
              rw [hω_app]; exact expandPrefix314Val_mid hr2 hrn τ (by omega) har
            have hvb_lt : (ω b).val < r := by omega
            by_cases hbr : b.val < r
            · have hvb : (ω b).val = b.val + 1 := by
                rw [hω_app]; exact expandPrefix314Val_mid hr2 hrn τ (by omega) hbr
              omega
            · have hhi := expandPrefix314Val_hi_lt hr2 hrn τ (x := b) (by omega : r ≤ b.val)
              change (ω b).val = 1 ∨ r + 1 ≤ (ω b).val at hhi
              rcases hhi with hb1 | hbr'
              · have := congrArg Fin.val (ω.injective (Fin.ext (hb1.trans hω_r1.symm)))
                dsimp at this; omega
              · omega
      · have ha_ge : r ≤ a.val := not_lt.mp har
        by_cases har1 : a.val = r
        · have hke : k = ⟨r + 1, hrn⟩ := Fin.ext (by dsimp; omega)
          have hak1 : (ω a).val < (ω k).val := hak_lt
          rw [hke, hω_r1] at hak1
          have hae : a = emb ⟨0, by omega⟩ := Fin.ext (by dsimp [emb]; omega)
          have := hω_hi_pos ⟨0, by omega⟩ (by dsimp; omega)
          rw [← hae] at this; omega
        · by_cases har2 : a.val = r + 1
          · have hae : a = ⟨r + 1, hrn⟩ := Fin.ext har2
            rw [hae, hω_r1] at hba_lt
            have hbe : b = ⟨1, by omega⟩ := ω.injective (Fin.ext (by
              have : (ω b).val = 0 := by omega
              rw [this, congrArg Fin.val hω1]))
            have : b.val = 1 := congrArg Fin.val hbe; omega
          · let ia : Fin (n - r) := ⟨a.val - r, by have := a.isLt; omega⟩
            let ik : Fin (n - r) := ⟨ia.val + 1, by
              dsimp [ia]; have : k.val < b.val := hkb; have := b.isLt; omega⟩
            let ib : Fin (n - r) := ⟨b.val - r, by have := b.isLt; omega⟩
            have hae : a = emb ia := Fin.ext (by dsimp [emb, ia]; omega)
            have hke : k = emb ik := Fin.ext (by dsimp [emb, ik, ia]; omega)
            have hbe : b = emb ib := Fin.ext (by dsimp [emb, ib]; omega)
            have hba' : τ ib < τ ia := ((isOrderIsomorphic_def _ _).mp hemb_iso ib ia).mp
              (by rw [← hbe, ← hae]; exact hba)
            have hak' : τ ia < τ ik := ((isOrderIsomorphic_def _ _).mp hemb_iso ia ik).mp
              (by rw [← hae, ← hke]; exact hakv)
            have hva := hω_hi_pos ia (by dsimp [ia]; omega)
            have hvk := hω_hi_pos ik (by dsimp [ik, ia]; omega)
            have hvb := hω_hi_pos ib (by dsimp [ib]; omega)
            rw [← hae] at hva; rw [← hke] at hvk; rw [← hbe] at hvb
            exact (isFishburn_iff_forall τ).mp hf' ia ik ib rfl
              (Fin.lt_def.mpr (by dsimp [ik, ib, ia]; omega)) hba' hak' (by omega)
    · rw [avoidsPattern_perm321_iff]
      intro a b c hab hbc ⟨hcb, hba⟩
      have hcb_lt : (ω c).val < (ω b).val := hcb
      have hba_lt : (ω b).val < (ω a).val := hba
      have hab_lt : a.val < b.val := hab
      have hbc_lt : b.val < c.val := hbc
      have hc_ge : r ≤ c.val := by
        by_contra hlt
        have hcr : c.val < r := not_le.mp hlt
        have hc_mid : 2 ≤ c.val := by omega
        have hvc : (ω c).val = c.val + 1 := by
          rw [hω_app]; exact expandPrefix314Val_mid hr2 hrn τ hc_mid hcr
        by_cases hb0 : b.val = 0
        · omega
        · by_cases hb1 : b.val = 1
          · have hvb : (ω b).val = 0 := by
              rw [hω_app]; exact expandPrefix314Val_one hr2 hrn τ hb1
            omega
          · have hvb : (ω b).val = b.val + 1 := by
              rw [hω_app]; exact expandPrefix314Val_mid hr2 hrn τ (by omega) (by omega)
            omega
      have hc_ne1 : c.val ≠ r + 1 := by
        intro hcr1
        have hce : c = ⟨r + 1, hrn⟩ := Fin.ext hcr1
        rw [hce, hω_r1] at hcb_lt
        by_cases hbr : b.val < r
        · have hb2 : 2 ≤ b.val := by
            by_contra hlt
            rcases (by omega : b.val = 0 ∨ b.val = 1) with hb0 | hb1
            · omega
            · have : b = ⟨1, by omega⟩ := Fin.ext hb1
              rw [this, hω1] at hcb_lt; dsimp at hcb_lt; omega
          have hvb : (ω b).val = b.val + 1 := by
            rw [hω_app]; exact expandPrefix314Val_mid hr2 hrn τ hb2 hbr
          by_cases ha0 : a.val = 0
          · have : a = ⟨0, by omega⟩ := Fin.ext ha0; rw [this, hω0] at hba_lt; omega
          · have ha1 : a.val = 1 ∨ 2 ≤ a.val := by omega
            rcases ha1 with ha1 | ha2
            · have : a = ⟨1, by omega⟩ := Fin.ext ha1
              rw [this, hω1] at hba_lt; dsimp at hba_lt; omega
            · have hva : (ω a).val = a.val + 1 := by
                rw [hω_app]; exact expandPrefix314Val_mid hr2 hrn τ ha2 (by omega)
              omega
        · have hb_eq : b.val = r := by omega
          have hbe : b = emb ⟨0, by omega⟩ := Fin.ext (by dsimp [emb]; omega)
          have hvb : (ω b).val = r + (τ ⟨0, by omega⟩).val := by
            rw [hbe]; exact hω_hi_pos ⟨0, by omega⟩ (by dsimp; omega)
          have hle_a : (ω a).val ≤ r := hle_of_lt a (by omega)
          omega
      have hc_val : r + 1 ≤ (ω c).val := by
        have hhi := expandPrefix314Val_hi_lt hr2 hrn τ (x := c) hc_ge
        change (ω c).val = 1 ∨ r + 1 ≤ (ω c).val at hhi
        rcases hhi with hc1 | hcr
        · have := congrArg Fin.val (ω.injective (Fin.ext (hc1.trans hω_r1.symm)))
          dsimp at this; omega
        · exact hcr
      have hge_of_hi : ∀ x : Fin n, r + 1 < (ω x).val → r ≤ x.val := fun x hx ↦ by
        by_contra hlt; have := hle_of_lt x (not_le.mp hlt); omega
      have hb_ge : r ≤ b.val := hge_of_hi b (by omega)
      have ha_ge : r ≤ a.val := hge_of_hi a (by omega)
      let ia : Fin (n - r) := ⟨a.val - r, by have := a.isLt; omega⟩
      let ib : Fin (n - r) := ⟨b.val - r, by have := b.isLt; omega⟩
      let ic : Fin (n - r) := ⟨c.val - r, by have := c.isLt; omega⟩
      have hae : emb ia = a := Fin.ext (by dsimp [emb, ia]; omega)
      have hbe : emb ib = b := Fin.ext (by dsimp [emb, ib]; omega)
      have hce : emb ic = c := Fin.ext (by dsimp [emb, ic]; omega)
      exact (avoidsPattern_perm321_iff τ).mp h321' ia ib ic
        (Fin.lt_def.mpr (by dsimp [ia, ib]; omega)) (Fin.lt_def.mpr (by dsimp [ib, ic]; omega))
        ⟨((isOrderIsomorphic_def _ _).mp hemb_iso ic ib).mp (by rw [hce, hbe]; exact hcb),
         ((isOrderIsomorphic_def _ _).mp hemb_iso ib ia).mp (by rw [hbe, hae]; exact hba)⟩
    · rw [avoidsPattern_perm41523_iff]
      intro a b c d e hab hbc hcd hde ⟨hbd, hdl, hea, hac⟩
      have hbd_lt : (ω b).val < (ω d).val := hbd
      have hdl_lt : (ω d).val < (ω e).val := hdl
      have hea_lt : (ω e).val < (ω a).val := hea
      have ha_ge : r ≤ a.val := by
        by_contra hlt
        have har : a.val < r := not_le.mp hlt
        have ha_val : (ω a).val ≤ r := hle_of_lt a har
        have hsmall : ∀ x : Fin n, 2 ≤ x.val → a < x → (ω x).val < (ω a).val →
            x.val = r + 1 := fun x hx2 hax hxa ↦ by
          have : a.val < x.val := hax
          by_cases hxr : x.val < r
          · have ha2 : 2 ≤ a.val := by
              by_contra hlt'
              rcases (by omega : a.val = 0 ∨ a.val = 1) with ha0 | ha1
              · have : a = ⟨0, by omega⟩ := Fin.ext ha0; rw [this, hω0] at hxa
                rw [hω_app] at hxa
                have hvx : (expandPrefix314Val hr2 hrn τ x).val = x.val + 1 :=
                  expandPrefix314Val_mid hr2 hrn τ hx2 hxr
                omega
              · have : a = ⟨1, by omega⟩ := Fin.ext ha1
                rw [this, hω1] at hxa; dsimp at hxa; omega
            have hva : (ω a).val = a.val + 1 := by
              rw [hω_app]; exact expandPrefix314Val_mid hr2 hrn τ ha2 har
            have hvx : (ω x).val = x.val + 1 := by
              rw [hω_app]; exact expandPrefix314Val_mid hr2 hrn τ hx2 hxr
            omega
          · have hhi := expandPrefix314Val_hi_lt hr2 hrn τ (x := x) (not_lt.mp hxr)
            change (ω x).val = 1 ∨ r + 1 ≤ (ω x).val at hhi
            rcases hhi with hx1 | hx_hi
            · exact congrArg Fin.val (ω.injective (Fin.ext (hx1.trans hω_r1.symm)))
            · omega
        by_cases ha0 : a.val = 0
        · have : a = ⟨0, by omega⟩ := Fin.ext ha0; rw [this, hω0] at hea_lt; omega
        · by_cases ha1 : a.val = 1
          · have : a = ⟨1, by omega⟩ := Fin.ext ha1
            rw [this, hω1] at hea_lt; dsimp at hea_lt; omega
          · have had : a.val < b.val := hab
            have hbc' : b.val < c.val := hbc
            have hcd' : c.val < d.val := hcd
            have hde' : d.val < e.val := hde
            have hd_eq := hsmall d (by omega) (hab.trans (hbc.trans hcd)) (by omega)
            have he_eq := hsmall e (by omega) (hab.trans (hbc.trans (hcd.trans hde))) (by omega)
            omega
      have hle_b : r ≤ b.val := le_trans ha_ge (Nat.le_of_lt hab)
      have hle_c : r ≤ c.val := le_trans hle_b (Nat.le_of_lt hbc)
      have hle_d : r ≤ d.val := le_trans hle_c (Nat.le_of_lt hcd)
      have hle_e : r ≤ e.val := le_trans hle_d (Nat.le_of_lt hde)
      let ia : Fin (n - r) := ⟨a.val - r, by have := a.isLt; omega⟩
      let ib : Fin (n - r) := ⟨b.val - r, by have := b.isLt; omega⟩
      let ic : Fin (n - r) := ⟨c.val - r, by have := c.isLt; omega⟩
      let id' : Fin (n - r) := ⟨d.val - r, by have := d.isLt; omega⟩
      let ie : Fin (n - r) := ⟨e.val - r, by have := e.isLt; omega⟩
      have hae : emb ia = a := Fin.ext (by dsimp [emb, ia]; omega)
      have hbe : emb ib = b := Fin.ext (by dsimp [emb, ib]; omega)
      have hce : emb ic = c := Fin.ext (by dsimp [emb, ic]; omega)
      have hde' : emb id' = d := Fin.ext (by dsimp [emb, id']; omega)
      have hee : emb ie = e := Fin.ext (by dsimp [emb, ie]; omega)
      exact (avoidsPattern_perm41523_iff τ).mp h41523' ia ib ic id' ie
        (Fin.lt_def.mpr (by have : a.val < b.val := hab; dsimp [ia, ib]; omega))
        (Fin.lt_def.mpr (by have : b.val < c.val := hbc; dsimp [ib, ic]; omega))
        (Fin.lt_def.mpr (by have : c.val < d.val := hcd; dsimp [ic, id']; omega))
        (Fin.lt_def.mpr (by have : d.val < e.val := hde; dsimp [id', ie]; omega))
        ⟨((isOrderIsomorphic_def _ _).mp hemb_iso ib id').mp (by rw [hbe, hde']; exact hbd),
         ((isOrderIsomorphic_def _ _).mp hemb_iso id' ie).mp (by rw [hde', hee]; exact hdl),
         ((isOrderIsomorphic_def _ _).mp hemb_iso ie ia).mp (by rw [hee, hae]; exact hea),
         ((isOrderIsomorphic_def _ _).mp hemb_iso ia ic).mp (by rw [hae, hce]; exact hac)⟩

private lemma card_pos2_case3bc_perm41523 {n p₁ : ℕ} (hp3 : 3 ≤ p₁) (hpn : p₁ < n) :
    ((fishburnAvoidingPos2 n [perm41523]).filter fun ω ↦
      (ω ⟨0, by omega⟩).val = 2 ∧ (ω.symm ⟨1, by omega⟩).val = p₁).card =
      (fishburnAvoidingPos2 (n - (p₁ - 1)) [perm41523]).card := by
  classical
  let r := p₁ - 1
  have hr2 : 2 ≤ r := by omega
  have hrn : r + 1 < n := by omega
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  let g : {τ : Perm (Fin (n - r)) // τ ∈ fishburnAvoidingPos2 (n - r) [perm41523]} →
      {ω : Perm (Fin n) // ω ∈ (fishburnAvoidingPos2 n [perm41523]).filter fun ω ↦
        (ω ⟨0, by omega⟩).val = 2 ∧ (ω.symm ⟨1, by omega⟩).val = p₁} := fun τ ↦
    ⟨expandPrefix314 hr2 hrn τ.1, Finset.mem_filter.mpr ⟨by
      have hτ1 : (τ.1 ⟨1, by omega⟩).val = 0 := congrArg Fin.val
        ((mem_fishburnAvoidingPos2_of_lt (by omega) [perm41523] τ.1).mp τ.2).2
      exact (mem_expandPrefix314_iff hr2 hrn τ.1 hτ1).mpr τ.2,
      ⟨by rw [expandPrefix314_apply]; exact expandPrefix314Val_zero hr2 hrn τ.1 rfl,
       by
        have hτ1 : (τ.1 ⟨1, by omega⟩).val = 0 := congrArg Fin.val
          ((mem_fishburnAvoidingPos2_of_lt (by omega) [perm41523] τ.1).mp τ.2).2
        have hv := expandPrefix314_emb_val hr2 hrn τ.1 ⟨1, by omega⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hτ1 h] at hv
        have hsym : (expandPrefix314 hr2 hrn τ.1).symm ⟨1, by omega⟩ = ⟨r + 1, hrn⟩ :=
          (Equiv.symm_apply_eq _).mpr (Fin.ext hv.symm)
        rw [hsym]; dsimp; omega⟩⟩⟩
  refine (Fintype.card_congr (Equiv.ofBijective g ⟨?_, ?_⟩)).symm
  · rintro ⟨τ₁, hτ₁⟩ ⟨τ₂, hτ₂⟩ heq
    refine Subtype.ext <| Equiv.ext fun i ↦ Fin.ext ?_
    change (τ₁ i).val = (τ₂ i).val
    have hσ := congrArg (fun x ↦ (x.1 ⟨r + i.val, by omega⟩).val) heq
    change (expandPrefix314 hr2 hrn τ₁ ⟨r + i.val, by omega⟩).val =
      (expandPrefix314 hr2 hrn τ₂ ⟨r + i.val, by omega⟩).val at hσ
    have h1 := expandPrefix314_emb_val hr2 hrn τ₁ i
    have h2 := expandPrefix314_emb_val hr2 hrn τ₂ i
    rw [h1, h2] at hσ
    by_cases ha : (τ₁ i).val = 0 <;> by_cases hb : (τ₂ i).val = 0
    · omega
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hb] at hσ
      omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha,
        ite_eq_left_iff.mpr fun h ↦ absurd hb h] at hσ
      omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha,
        ite_eq_right_iff.mpr fun h ↦ absurd h hb] at hσ
      omega
  · rintro ⟨ω, hω⟩
    rcases Finset.mem_filter.mp hω with ⟨hω_pos2, hk₀, hp₁'⟩
    have hpos2 := (mem_fishburnAvoidingPos2_of_lt (by omega) [perm41523] ω).mp hω_pos2
    have h1_val : (ω ⟨1, by omega⟩).val = 0 := congrArg Fin.val hpos2.2
    have hr1_val : (ω ⟨r + 1, hrn⟩).val = 1 := by
      have hze : (⟨r + 1, hrn⟩ : Fin n) = ω.symm ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hze, ω.apply_symm_apply]
    have hpref := prefix_entries_case3bc_perm41523 hr2 hrn hω_pos2 hk₀ (by omega)
    have hge_of_ge : ∀ i : Fin (n - r), (ω ⟨r + i.val, by omega⟩).val = 1 ∨
        r + 1 ≤ (ω ⟨r + i.val, by omega⟩).val := fun i ↦ by
      by_contra hlt
      have hv_le : (ω ⟨r + i.val, by omega⟩).val ≤ r := by omega
      by_cases hv0 : (ω ⟨r + i.val, by omega⟩).val = 0
      · have := congrArg Fin.val (ω.injective (Fin.ext (hv0.trans h1_val.symm)))
        dsimp at this; omega
      · by_cases hv1 : (ω ⟨r + i.val, by omega⟩).val = 1
        · exact hlt (Or.inl hv1)
        · by_cases hv2 : (ω ⟨r + i.val, by omega⟩).val = 2
          · have := congrArg Fin.val (ω.injective (Fin.ext (hv2.trans hk₀.symm)))
            dsimp at this; omega
          · let j := (ω ⟨r + i.val, by omega⟩).val - 1
            have hj_eq := hpref j (by omega) (by omega)
            have := congrArg Fin.val (ω.injective (Fin.ext (by omega :
              (ω ⟨j, by omega⟩).val = (ω ⟨r + i.val, by omega⟩).val)))
            dsimp at this; omega
    let f : Fin (n - r) → Fin (n - r) := fun i ↦
      if (ω ⟨r + i.val, by omega⟩).val = 1 then ⟨0, by omega⟩
      else ⟨(ω ⟨r + i.val, by omega⟩).val - r,
        by have := (ω ⟨r + i.val, by omega⟩).isLt; omega⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦ by
      have hv := congrArg Fin.val heq
      have h1 := hge_of_ge i₁; have h2 := hge_of_ge i₂
      dsimp only [f] at hv; split_ifs at hv <;> dsimp at hv
      · have := congrArg Fin.val (ω.injective (Fin.ext (by omega :
          (ω ⟨r + i₁.val, by omega⟩).val = (ω ⟨r + i₂.val, by omega⟩).val)))
        dsimp at this; exact Fin.ext (by omega)
      · omega
      · omega
      · have := congrArg Fin.val (ω.injective (Fin.ext (by omega :
          (ω ⟨r + i₁.val, by omega⟩).val = (ω ⟨r + i₂.val, by omega⟩).val)))
        dsimp at this; exact Fin.ext (by omega)
    let τ : Perm (Fin (n - r)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hτ1 : (τ ⟨1, by omega⟩).val = 0 := by
      change (f ⟨1, by omega⟩).val = 0
      dsimp only [f]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hr1_val h]
    have hexp_eq : expandPrefix314 hr2 hrn τ = ω := by
      ext x
      rw [expandPrefix314_apply]
      by_cases hx0 : x.val = 0
      · rw [expandPrefix314Val_zero hr2 hrn τ hx0, (Fin.ext hx0 : x = ⟨0, by omega⟩), hk₀]
      · by_cases hx1 : x.val = 1
        · rw [expandPrefix314Val_one hr2 hrn τ hx1, (Fin.ext hx1 : x = ⟨1, by omega⟩), h1_val]
        · by_cases hxr : x.val < r
          · rw [expandPrefix314Val_mid hr2 hrn τ (by omega) hxr]
            have hxe : x = ⟨x.val, x.isLt⟩ := Fin.ext rfl
            rw [hxe, hpref x.val (by omega) hxr]
          · let i : Fin (n - r) := ⟨x.val - r, by have := x.isLt; omega⟩
            have hxe : (⟨r + i.val, by omega⟩ : Fin n) = x := Fin.ext (by dsimp [i]; omega)
            rw [expandPrefix314Val_hi hr2 hrn τ (not_lt.mp hxr) i rfl]
            have hωv : (ω ⟨r + i.val, by omega⟩).val = (ω x).val :=
              congrArg (fun p ↦ (ω p).val) hxe
            have hτv : (τ i).val = (f i).val := rfl
            dsimp only [f] at hτv
            rcases hge_of_ge i with h1 | hge1
            · have h1' : (ω x).val = 1 := hωv.symm.trans h1
              rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h] at hτv
              dsimp at hτv; rw [ite_eq_left_iff.mpr fun h ↦ absurd hτv h, h1']
            · have hge1' : r + 1 ≤ (ω x).val := hωv ▸ hge1
              rw [ite_eq_right_iff.mpr fun h ↦ by omega] at hτv; dsimp at hτv
              rw [ite_eq_right_iff.mpr fun h ↦ by omega]; omega
    exact ⟨⟨τ, (mem_expandPrefix314_iff hr2 hrn τ hτ1).mp (hexp_eq ▸ hω_pos2)⟩,
      Subtype.ext hexp_eq⟩

private lemma card_pos2_head_eq_two_base3 :
    ((fishburnAvoidingPos2 3 [perm41523]).filter fun ω ↦ (ω ⟨0, by omega⟩).val = 2).card = 1 := by
  decide

private lemma card_pos2_head_eq_two_perm41523 {n : ℕ} (hn : 3 ≤ n)
    (ih : ∀ m < n,
      (fishburnAvoiding m [PatternPerm.perm321, perm41523]).card = pellQ m ∧
      (1 ≤ m → (fishburnAvoidingPos2 m [perm41523]).card = Nat.pell (m - 1))) :
    ((fishburnAvoidingPos2 n [perm41523]).filter fun ω ↦ (ω ⟨0, by omega⟩).val = 2).card =
      Nat.pell (n - 2) := by
  obtain rfl | hn4 : n = 3 ∨ 4 ≤ n := by omega
  · rw [show 3 - 2 = 1 by rfl, Nat.pell_one]; exact card_pos2_head_eq_two_base3
  · have h1 : 1 < n := by omega
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := (fishburnAvoidingPos2 n [perm41523]).filter fun ω ↦ (ω ⟨0, by omega⟩).val = 2)
      (f := fun ω : Perm (Fin n) ↦ (ω.symm ⟨1, by omega⟩).val)
      (t := Finset.Icc 2 (n - 1))
      (fun ω hω ↦ Finset.mem_coe.mpr <| Finset.mem_Icc.mpr <| by
        rcases Finset.mem_filter.mp hω with ⟨hω_pos2, hk₀⟩
        have hpos2 := (mem_fishburnAvoidingPos2_of_lt h1 [perm41523] ω).mp hω_pos2
        dsimp only
        exact ⟨pell_symm_ge_two_of_pos2 h1 hpos2.2 (by omega) (by omega) (by omega),
          by have := (ω.symm ⟨1, by omega⟩).isLt; omega⟩)
    have hsplit : Finset.Icc 2 (n - 1) = insert 2 (Finset.Icc 3 (n - 1)) := by
      ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hflt : ∀ p₁ : ℕ,
        (((fishburnAvoidingPos2 n [perm41523]).filter fun ω ↦
            (ω ⟨0, by omega⟩).val = 2).filter fun ω ↦ (ω.symm ⟨1, by omega⟩).val = p₁) =
        (fishburnAvoidingPos2 n [perm41523]).filter fun ω ↦
          (ω ⟨0, by omega⟩).val = 2 ∧ (ω.symm ⟨1, by omega⟩).val = p₁ := by
      intro p₁; ext ω; simp only [Finset.mem_filter, and_assoc]
    have h3a : ((fishburnAvoidingPos2 n [perm41523]).filter fun ω ↦
        (ω ⟨0, by omega⟩).val = 2 ∧ (ω.symm ⟨1, by omega⟩).val = 2).card = pellQ (n - 3) := by
      have hcard := card_pos2_headLastPerm_directSum (n := n) (k₀ := 2) (by omega)
        le_rfl (by omega) isSumIndecomposable_paper_patterns.2.2.2.2.2.2 perm231_le_perm41523
      change ((fishburnAvoidingPos2 n [perm41523]).filter fun ω ↦
        (ω ⟨0, by omega⟩).val = 2 ∧ (ω.symm ⟨1, by omega⟩).val = 2).card = _ at hcard
      rw [show n - 1 - 2 = n - 3 by omega] at hcard
      exact hcard.trans (ih (n - 3) (by omega)).1
    have htail :
        ∑ p₁ ∈ Finset.Icc 3 (n - 1),
          ((fishburnAvoidingPos2 n [perm41523]).filter fun ω ↦
            (ω ⟨0, by omega⟩).val = 2 ∧ (ω.symm ⟨1, by omega⟩).val = p₁).card =
        ∑ i ∈ Finset.range (n - 2), Nat.pell i := by
      have hrange : Finset.range (n - 2) = insert 0 (Finset.Icc 1 (n - 3)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp), Nat.pell_zero, zero_add]
      refine Finset.sum_bij (fun p₁ _ ↦ n - p₁)
        (fun p₁ hp ↦ by simp only [Finset.mem_Icc] at hp ⊢; omega)
        (fun p₁ hp₁ p₂ hp₂ _ ↦ by simp only [Finset.mem_Icc] at hp₁ hp₂; omega)
        (fun i hi ↦ ⟨n - i, by simp only [Finset.mem_Icc] at hi ⊢; omega,
          by simp only [Finset.mem_Icc] at hi; omega⟩)
        fun p₁ hp ↦ ?_
      rcases Finset.mem_Icc.mp hp with ⟨hp3, hpn⟩
      rw [card_pos2_case3bc_perm41523 hp3 (by omega), (ih (n - (p₁ - 1)) (by omega)).2 (by omega)]
      congr 1; omega
    rw [hfib, hsplit, Finset.sum_insert (by simp), hflt 2, h3a]
    have hsum_tail :
        ∑ p₁ ∈ Finset.Icc 3 (n - 1),
          (((fishburnAvoidingPos2 n [perm41523]).filter fun ω ↦
              (ω ⟨0, by omega⟩).val = 2).filter fun ω ↦ (ω.symm ⟨1, by omega⟩).val = p₁).card =
        ∑ i ∈ Finset.range (n - 2), Nat.pell i := by
      rw [← htail]
      exact Finset.sum_congr rfl fun p₁ _ ↦ by rw [hflt p₁]
    rw [hsum_tail]
    simpa [show n - 3 + 1 = n - 2 by omega] using pellQ_add_sum_range_pell (n - 3)

end Case3PrefixBijection

section Case4CollapseBijection

private lemma lt_symm_ge_head_of_perm41523 {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n)
    {ω : Perm (Fin n)} (hω : ω ∈ fishburnAvoidingPos2 n [perm41523])
    (hk₀ : (ω ⟨0, by omega⟩).val = k₀) {v : ℕ} (hv : k₀ < v) (hvn : v < n) :
    (ω.symm ⟨k₀ - 2, by omega⟩).val < (ω.symm ⟨v, hvn⟩).val := by
  have h1 : 1 < n := by omega
  have hpos2 := (mem_fishburnAvoidingPos2_of_lt h1 [perm41523] ω).mp hω
  have hf := mem_fishburnAvoiding_pair.mp hpos2.1
  let px := ω.symm ⟨v, hvn⟩
  let z2 := ω.symm ⟨k₀ - 2, by omega⟩
  let z1 := ω.symm ⟨k₀ - 1, by omega⟩
  have hpx2 : 2 ≤ px.val := pell_symm_ge_two_of_pos2 h1 hpos2.2 hvn (by omega) (by omega)
  have hz21 : z2 < z1 :=
    pell_symm_lt_of_lt_head h1 hf.2.1 hpos2.2 (by omega) (by omega) (by omega)
  by_contra hle
  have hpx_lt : px < z2 := lt_of_le_of_ne (not_lt.mp hle) fun h ↦ by
    have := congrArg (fun x ↦ (ω x).val) h
    simp only [px, z2, ω.apply_symm_apply] at this; omega
  have h0_lt : (ω ⟨1, h1⟩).val = 0 := congrArg Fin.val hpos2.2
  have hpx_v : (ω px).val = v := congrArg Fin.val (ω.apply_symm_apply _)
  have hz2_v : (ω z2).val = k₀ - 2 := congrArg Fin.val (ω.apply_symm_apply _)
  have hz1_v : (ω z1).val = k₀ - 1 := congrArg Fin.val (ω.apply_symm_apply _)
  exact (avoidsPattern_perm41523_iff ω).mp hf.2.2 ⟨0, by omega⟩ ⟨1, h1⟩ px z2 z1
    (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) hpx_lt hz21
    ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega),
     Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

private lemma prefix_entries_case4_perm41523 {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n)
    {ω : Perm (Fin n)} (hω : ω ∈ fishburnAvoidingPos2 n [perm41523])
    (hk₀ : (ω ⟨0, by omega⟩).val = k₀) :
    ∀ x : Fin n, 1 ≤ x.val → x.val < k₀ → (ω x).val = x.val - 1 := by
  have h1 : 1 < n := by omega
  have hpos2 := (mem_fishburnAvoidingPos2_of_lt h1 [perm41523] ω).mp hω
  have hf := mem_fishburnAvoiding_pair.mp hpos2.1
  let z2 : Fin n := ω.symm ⟨k₀ - 2, by omega⟩
  let S : Finset (Fin n) := Finset.univ.filter fun u ↦ u.val ≤ k₀ - 2 ∨ u.val = k₀
  have hz2_ge2 : 2 ≤ z2.val :=
    pell_symm_ge_two_of_pos2 h1 hpos2.2 (by omega) (by omega) (by omega)
  have hS_sub : S.image ω.symm ⊆ Finset.Iic z2 := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
    refine Finset.mem_Iic.mpr (Fin.le_def.mpr ?_)
    rcases (Finset.mem_filter.mp hu).2 with hu_le | huk
    · by_cases hu0 : u.val = 0
      · have hue : u = ⟨0, by omega⟩ := Fin.ext hu0
        rw [hue, (Equiv.symm_apply_eq ω).mpr (by simpa using hpos2.2.symm)]; dsimp; omega
      · by_cases hu2 : u.val = k₀ - 2
        · have hue : u = ⟨k₀ - 2, by omega⟩ := Fin.ext hu2
          rw [hue]
        · have hlt := pell_symm_lt_of_lt_head h1 hf.2.1 hpos2.2 (by omega)
            (by omega : u.val < k₀ - 2) (by rw [hk₀]; omega)
          have hue : (⟨u.val, u.isLt⟩ : Fin n) = u := Fin.ext rfl
          rw [hue] at hlt; exact le_of_lt hlt
    · have hue : u = ⟨k₀, hkn⟩ := Fin.ext huk
      rw [hue, (Equiv.symm_apply_eq ω).mpr (Fin.ext hk₀).symm]; dsimp; omega
  have hIic_sub : Finset.Iic z2 ⊆ S.image ω.symm := fun p hp ↦ by
    have hpz := Fin.le_def.mp (Finset.mem_Iic.mp hp)
    refine Finset.mem_image.mpr ⟨ω p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      ω.symm_apply_apply p⟩
    by_contra hnot
    have hv_ge : (ω p).val = k₀ - 1 ∨ k₀ < (ω p).val := by omega
    rcases hv_ge with hv1 | hvk
    · have hlt := pell_symm_lt_of_lt_head h1 hf.2.1 hpos2.2 (by omega)
        (by omega : k₀ - 2 < k₀ - 1) (by rw [hk₀]; omega)
      have hpe : p = ω.symm ⟨k₀ - 1, by omega⟩ :=
        ((Equiv.symm_apply_eq ω).mpr (Fin.ext hv1.symm)).symm
      rw [← hpe] at hlt; have : z2.val < p.val := hlt; omega
    · have hlt := lt_symm_ge_head_of_perm41523 hk3 hkn hω hk₀ hvk (ω p).isLt
      have hpe : p = ω.symm ⟨(ω p).val, (ω p).isLt⟩ :=
        ((Equiv.symm_apply_eq ω).mpr (Fin.ext rfl)).symm
      rw [← hpe] at hlt; omega
  have hS_eq : S.image ω.symm = Finset.Iic z2 := Finset.Subset.antisymm hS_sub hIic_sub
  have hS_card : S.card = k₀ := by
    have hpart : S = (Finset.univ.filter fun u : Fin n ↦ 0 ≤ u.val ∧ u.val < k₀ - 1) ∪
        {⟨k₀, hkn⟩} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Fin.ext_iff, S]; omega
    rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (by simp)),
      card_fin_Ico_filter 0 (k₀ - 1) (by omega), Finset.card_singleton]
    omega
  have hz2_val : z2.val = k₀ - 1 := by
    have hc := congrArg Finset.card hS_eq
    rw [Finset.card_image_of_injective S ω.symm.injective, hS_card, Fin.card_Iic] at hc
    omega
  let P : Finset (Fin n) := Finset.univ.filter fun p ↦ 2 ≤ p.val ∧ p.val < k₀
  let T : Finset (Fin n) := Finset.univ.filter fun v ↦ 1 ≤ v.val ∧ v.val < k₀ - 1
  have hTP : T.image ω.symm = P := by
    refine Finset.eq_of_subset_of_card_le (fun p hp ↦ ?_) ?_
    · rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
      have hv' := (Finset.mem_filter.mp hv).2
      have hv_lt : v.val < k₀ := by omega
      have hlt_le : (ω.symm v).val ≤ z2.val := by
        by_cases hv2 : v.val = k₀ - 2
        · rw [(Fin.ext hv2 : v = ⟨k₀ - 2, by omega⟩)]
        · have hlt := pell_symm_lt_of_lt_head h1 hf.2.1 hpos2.2 hv'.1 (by omega : v.val < k₀ - 2)
            (by rw [hk₀]; omega)
          have hve : (⟨v.val, v.isLt⟩ : Fin n) = v := Fin.ext rfl
          rw [hve] at hlt; exact le_of_lt hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        pell_symm_ge_two_of_pos2 h1 hpos2.2 v.isLt (by omega) (by omega), by omega⟩
    · rw [Finset.card_image_of_injective T ω.symm.injective,
        card_fin_Ico_filter 2 k₀ (by omega), card_fin_Ico_filter 1 (k₀ - 1) (by omega)]
      omega
  have himg : P.image ω = T := by rw [← hTP, Finset.image_image]; ext v; simp
  have hωT : ∀ u ∈ P, ω u ∈ T := fun u hu ↦ himg ▸ Finset.mem_image_of_mem ω hu
  have hsm : ∀ u₁ ∈ P, ∀ u₂ ∈ P, u₁ < u₂ → ω u₁ < ω u₂ := fun u₁ hu₁ u₂ hu₂ hu12 ↦ by
    have hv1 := (Finset.mem_filter.mp (hωT u₁ hu₁)).2
    have hv2 := (Finset.mem_filter.mp (hωT u₂ hu₂)).2
    rcases lt_or_gt_of_ne (fun h ↦ hu12.ne (ω.injective (Fin.ext h))) with hlt | hgt
    · exact hlt
    · have hlt_p := pell_symm_lt_of_lt_head h1 hf.2.1 hpos2.2 hv2.1 hgt (by rw [hk₀]; omega)
      simp only [Fin.eta, ω.symm_apply_apply] at hlt_p
      exact absurd hlt_p (not_lt_of_gt hu12)
  intro x hx1 hxk
  rcases eq_or_lt_of_le hx1 with hx_eq1 | hx2
  · have hxe : x = ⟨1, h1⟩ := Fin.ext hx_eq1.symm
    rw [hxe, congrArg Fin.val hpos2.2]; rfl
  · have hxP : x ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2, hxk⟩
    have := (Finset.mem_filter.mp (hωT x hxP)).2
    have hcard := card_filter_lt_eq_of_strictMono_image ω himg hsm hxP
    have hPl : P.filter (· < x) =
        Finset.univ.filter fun u : Fin n ↦ 2 ≤ u.val ∧ u.val < x.val := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Fin.lt_def]; omega
    have hTl : T.filter (· < ω x) =
        Finset.univ.filter fun v : Fin n ↦ 1 ≤ v.val ∧ v.val < (ω x).val := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, Fin.lt_def]; omega
    rw [hPl, hTl, card_fin_Ico_filter 2 x.val (by omega),
      card_fin_Ico_filter 1 (ω x).val (by omega)] at hcard
    omega

private def embFourPlus {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n)
    (i : Fin (n - (k₀ - 2))) : Fin n :=
  if i.val < 2 then ⟨i.val, by omega⟩ else ⟨i.val + (k₀ - 2), by have := i.isLt; omega⟩

private lemma embFourPlus_zero {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n) :
    embFourPlus hk3 hkn ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext rfl

private lemma embFourPlus_one {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n) :
    embFourPlus hk3 hkn ⟨1, by omega⟩ = ⟨1, by omega⟩ := Fin.ext rfl

private lemma embFourPlus_hi {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n)
    {i : Fin (n - (k₀ - 2))} (hi : 2 ≤ i.val) :
    (embFourPlus hk3 hkn i).val = i.val + (k₀ - 2) := by
  dsimp only [embFourPlus]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]

private lemma embFourPlus_cases {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n)
    (i : Fin (n - (k₀ - 2))) :
    (i.val < 2 ∧ (embFourPlus hk3 hkn i).val = i.val) ∨
      (2 ≤ i.val ∧ (embFourPlus hk3 hkn i).val = i.val + (k₀ - 2)) := by
  by_cases hi2 : i.val < 2
  · exact Or.inl ⟨hi2, by dsimp only [embFourPlus]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hi2 h]⟩
  · exact Or.inr ⟨not_lt.mp hi2, embFourPlus_hi hk3 hkn (not_lt.mp hi2)⟩

private lemma embFourPlus_strictMono {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n) :
    StrictMono (embFourPlus hk3 hkn) := fun a b hab ↦ Fin.lt_def.mpr <| by
  have : a.val < b.val := hab
  rcases embFourPlus_cases hk3 hkn a with ⟨_, ha⟩ | ⟨_, ha⟩ <;>
    rcases embFourPlus_cases hk3 hkn b with ⟨_, hb⟩ | ⟨_, hb⟩ <;> omega

private def projFourPlus {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n) (x : Fin n) :
    Fin (n - (k₀ - 2)) :=
  if x.val = 0 then ⟨0, by omega⟩
  else if _ : x.val < k₀ then ⟨1, by omega⟩
  else ⟨x.val - (k₀ - 2), by have := x.isLt; omega⟩

private lemma projFourPlus_zero {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n) {x : Fin n}
    (hx : x.val = 0) : (projFourPlus hk3 hkn x).val = 0 := by
  dsimp only [projFourPlus]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]

private lemma projFourPlus_mid {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n) {x : Fin n}
    (hx1 : 1 ≤ x.val) (hxk : x.val < k₀) : (projFourPlus hk3 hkn x).val = 1 := by
  dsimp only [projFourPlus]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]; split_ifs; rfl

private lemma projFourPlus_hi {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n) {x : Fin n}
    (hxk : k₀ ≤ x.val) : (projFourPlus hk3 hkn x).val = x.val - (k₀ - 2) := by
  dsimp only [projFourPlus]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
  split_ifs <;> first | omega | rfl

private lemma projFourPlus_embFourPlus {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n)
    (i : Fin (n - (k₀ - 2))) : projFourPlus hk3 hkn (embFourPlus hk3 hkn i) = i :=
  Fin.ext <| by
    rcases embFourPlus_cases hk3 hkn i with ⟨_, he⟩ | ⟨_, he⟩
    · rcases (by omega : i.val = 0 ∨ i.val = 1) with hi0 | hi1
      · rw [projFourPlus_zero hk3 hkn (he.trans hi0), hi0]
      · rw [projFourPlus_mid hk3 hkn (by omega) (by omega), hi1]
    · rw [projFourPlus_hi hk3 hkn (by omega), he]; omega

private lemma embFourPlus_projFourPlus {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n) {x : Fin n}
    (hx : x.val = 0 ∨ x.val = 1 ∨ k₀ ≤ x.val) :
    embFourPlus hk3 hkn (projFourPlus hk3 hkn x) = x := Fin.ext <| by
  rcases hx with hx0 | hx1 | hxk
  · rw [(Fin.ext (projFourPlus_zero hk3 hkn hx0) : projFourPlus hk3 hkn x = ⟨0, by omega⟩),
      embFourPlus_zero]
    exact hx0.symm
  · rw [(Fin.ext (projFourPlus_mid hk3 hkn (by omega) (by omega)) :
        projFourPlus hk3 hkn x = ⟨1, by omega⟩), embFourPlus_one]
    exact hx1.symm
  · have hpi := projFourPlus_hi hk3 hkn hxk
    rw [embFourPlus_hi hk3 hkn (by omega), hpi]; omega

private def expandFourPlusVal {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n)
    (τ : Perm (Fin (n - (k₀ - 2)))) (x : Fin n) : Fin n :=
  if 2 ≤ x.val ∧ x.val < k₀ then ⟨x.val - 1, by omega⟩
  else
    let v := (τ (projFourPlus hk3 hkn x)).val
    if v = 0 then ⟨0, by omega⟩
    else ⟨v + (k₀ - 2), by have := (τ (projFourPlus hk3 hkn x)).isLt; omega⟩

private lemma expandFourPlusVal_mid {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n)
    (τ : Perm (Fin (n - (k₀ - 2)))) {x : Fin n} (hx2 : 2 ≤ x.val) (hxk : x.val < k₀) :
    (expandFourPlusVal hk3 hkn τ x).val = x.val - 1 := by
  dsimp only [expandFourPlusVal]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx2, hxk⟩ h]

private lemma expandFourPlusVal_nonmid {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n)
    (τ : Perm (Fin (n - (k₀ - 2)))) {x : Fin n} (hx : x.val = 0 ∨ x.val = 1 ∨ k₀ ≤ x.val) :
    (expandFourPlusVal hk3 hkn τ x).val =
      if (τ (projFourPlus hk3 hkn x)).val = 0 then 0
      else (τ (projFourPlus hk3 hkn x)).val + (k₀ - 2) := by
  dsimp only [expandFourPlusVal]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]; split_ifs <;> rfl

private lemma expandFourPlusVal_nonmid_lt {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n)
    (τ : Perm (Fin (n - (k₀ - 2)))) {x : Fin n} (hx : x.val = 0 ∨ x.val = 1 ∨ k₀ ≤ x.val) :
    (expandFourPlusVal hk3 hkn τ x).val = 0 ∨ k₀ - 1 ≤ (expandFourPlusVal hk3 hkn τ x).val := by
  rw [expandFourPlusVal_nonmid hk3 hkn τ hx]; split_ifs <;> omega

private lemma expandFourPlusVal_injective {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n)
    (τ : Perm (Fin (n - (k₀ - 2)))) : Function.Injective (expandFourPlusVal hk3 hkn τ) :=
  fun a b hab ↦ by
    have hv := congrArg Fin.val hab
    by_cases ha : 2 ≤ a.val ∧ a.val < k₀ <;> by_cases hb : 2 ≤ b.val ∧ b.val < k₀
    · rw [expandFourPlusVal_mid hk3 hkn τ ha.1 ha.2,
        expandFourPlusVal_mid hk3 hkn τ hb.1 hb.2] at hv
      exact Fin.ext (by omega)
    · rw [expandFourPlusVal_mid hk3 hkn τ ha.1 ha.2] at hv
      rcases expandFourPlusVal_nonmid_lt hk3 hkn τ (x := b) (by omega) with h | h <;> omega
    · rw [expandFourPlusVal_mid hk3 hkn τ hb.1 hb.2] at hv
      rcases expandFourPlusVal_nonmid_lt hk3 hkn τ (x := a) (by omega) with h | h <;> omega
    · rw [expandFourPlusVal_nonmid hk3 hkn τ (by omega),
        expandFourPlusVal_nonmid hk3 hkn τ (by omega)] at hv
      have hae := embFourPlus_projFourPlus hk3 hkn (x := a) (by omega)
      have hbe := embFourPlus_projFourPlus hk3 hkn (x := b) (by omega)
      split_ifs at hv with h1 h2
      · have hpe := τ.injective (Fin.ext (h1.trans h2.symm))
        exact hae.symm.trans ((congrArg (embFourPlus hk3 hkn) hpe).trans hbe)
      · omega
      · omega
      · have hpe := τ.injective (Fin.ext (by omega :
          (τ (projFourPlus hk3 hkn a)).val = (τ (projFourPlus hk3 hkn b)).val))
        exact hae.symm.trans ((congrArg (embFourPlus hk3 hkn) hpe).trans hbe)

private noncomputable def expandFourPlus {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n)
    (τ : Perm (Fin (n - (k₀ - 2)))) : Perm (Fin n) :=
  Equiv.ofBijective (expandFourPlusVal hk3 hkn τ)
    (Finite.injective_iff_bijective.mp (expandFourPlusVal_injective hk3 hkn τ))

private lemma expandFourPlus_apply {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n)
    (τ : Perm (Fin (n - (k₀ - 2)))) (x : Fin n) :
    expandFourPlus hk3 hkn τ x = expandFourPlusVal hk3 hkn τ x := rfl

private lemma expandFourPlus_emb_val {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n)
    (τ : Perm (Fin (n - (k₀ - 2)))) (i : Fin (n - (k₀ - 2))) :
    (expandFourPlus hk3 hkn τ (embFourPlus hk3 hkn i)).val =
      if (τ i).val = 0 then 0 else (τ i).val + (k₀ - 2) := by
  rw [expandFourPlus_apply, expandFourPlusVal_nonmid hk3 hkn τ (by
      rcases embFourPlus_cases hk3 hkn i with ⟨_, h⟩ | ⟨_, h⟩ <;> omega),
    projFourPlus_embFourPlus]

private lemma mem_expandFourPlus_iff {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n)
    (τ : Perm (Fin (n - (k₀ - 2))))
    (hτ0 : (τ ⟨0, by omega⟩).val = 2) (hτ1 : (τ ⟨1, by omega⟩).val = 0) :
    expandFourPlus hk3 hkn τ ∈ fishburnAvoidingPos2 n [perm41523] ↔
      τ ∈ fishburnAvoidingPos2 (n - (k₀ - 2)) [perm41523] := by
  let ω := expandFourPlus hk3 hkn τ
  have hω_app : ∀ x : Fin n, ω x = expandFourPlusVal hk3 hkn τ x := fun _ ↦ rfl
  have hemb_iso : IsOrderIsomorphic (fun i ↦ ω (embFourPlus hk3 hkn i)) τ := by
    rw [isOrderIsomorphic_def]; intro a b; rw [Fin.lt_def, Fin.lt_def]
    have ha := expandFourPlus_emb_val hk3 hkn τ a
    have hb := expandFourPlus_emb_val hk3 hkn τ b
    change (ω (embFourPlus hk3 hkn a)).val = _ at ha
    change (ω (embFourPlus hk3 hkn b)).val = _ at hb
    rw [ha, hb]; split_ifs <;> omega
  have havoid_imp : ∀ π : PatternPerm, ω.AvoidsPattern π → τ.AvoidsPattern π := fun π hωπ ↦ by
    rw [avoidsPattern_iff] at hωπ ⊢; intro hc
    rcases (containsPattern_iff_exists_orderEmbedding τ π).mp hc with ⟨e, hiso⟩
    exact hωπ ((containsPattern_iff_exists_orderEmbedding ω π).mpr
      ⟨e.trans (OrderEmbedding.ofStrictMono (embFourPlus hk3 hkn)
          (embFourPlus_strictMono hk3 hkn)),
        (isOrderIsomorphic_def _ _).mpr fun x y ↦
          ((isOrderIsomorphic_def _ _).mp hemb_iso (e x) (e y)).trans
            ((isOrderIsomorphic_def _ _).mp hiso x y)⟩)
  have hω0 : (ω ⟨0, by omega⟩).val = k₀ := by
    have h := expandFourPlus_emb_val hk3 hkn τ ⟨0, by omega⟩
    change (ω (embFourPlus hk3 hkn ⟨0, by omega⟩)).val = _ at h
    rw [embFourPlus_zero, ite_eq_right_iff.mpr (by rw [hτ0]; omega), hτ0] at h; omega
  have hω1 : ω ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext <| by
    have h := expandFourPlus_emb_val hk3 hkn τ ⟨1, by omega⟩
    change (ω (embFourPlus hk3 hkn ⟨1, by omega⟩)).val = _ at h
    rw [embFourPlus_one, ite_eq_left_iff.mpr fun h0 ↦ absurd hτ1 h0] at h; exact h
  have hτ_pos_of_ne : ∀ i : Fin (n - (k₀ - 2)), i.val ≠ 1 → 0 < (τ i).val := fun i hi ↦
    Nat.pos_of_ne_zero fun h ↦ hi <| congrArg Fin.val (τ.injective (Fin.ext (h.trans hτ1.symm)))
  have hω_hi_pos : ∀ i : Fin (n - (k₀ - 2)), i.val ≠ 1 →
      (ω (embFourPlus hk3 hkn i)).val = (τ i).val + (k₀ - 2) := fun i hi ↦ by
    have hpos := hτ_pos_of_ne i hi
    have h := expandFourPlus_emb_val hk3 hkn τ i
    change (ω (embFourPlus hk3 hkn i)).val = _ at h
    rwa [ite_eq_right_iff.mpr fun h0 ↦ by omega] at h
  have hω_mid : ∀ x : Fin n, 2 ≤ x.val → x.val < k₀ → (ω x).val = x.val - 1 :=
    fun x hx2 hxk ↦ expandFourPlusVal_mid hk3 hkn τ hx2 hxk
  have hω_ge_val : ∀ x : Fin n, x.val = 0 ∨ k₀ ≤ x.val → k₀ - 1 ≤ (ω x).val := fun x hx ↦ by
    let ix := projFourPlus hk3 hkn x
    have hne1 : ix.val ≠ 1 := by
      rcases hx with hx0 | hxk
      · rw [show ix.val = 0 from projFourPlus_zero hk3 hkn hx0]; omega
      · rw [show ix.val = x.val - (k₀ - 2) from projFourPlus_hi hk3 hkn hxk]; omega
    have hpos := hτ_pos_of_ne ix hne1
    have hv := hω_hi_pos ix hne1
    have hxe : embFourPlus hk3 hkn ix = x :=
      embFourPlus_projFourPlus hk3 hkn (by rcases hx with h | h <;> omega)
    rw [hxe] at hv; omega
  change ω ∈ fishburnAvoidingPos2 n [perm41523] ↔ _
  rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoidingPos2_of_lt (by omega),
    mem_fishburnAvoiding_pair, mem_fishburnAvoiding_pair]
  constructor
  · rintro ⟨⟨hf, h321, h41523⟩, _⟩
    refine ⟨⟨?_, havoid_imp _ h321, havoid_imp _ h41523⟩, Fin.ext hτ1⟩
    rw [isFishburn_iff_forall] at hf ⊢
    intro a k b hak hkb hba hakv hsucc
    have ha2 : 2 ≤ a.val := by
      by_contra hlt
      rcases (by omega : a.val = 0 ∨ a.val = 1) with ha0 | ha1
      · have hke : k = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hke] at hakv; have : (τ a).val < 0 := hτ1 ▸ hakv; omega
      · have hae : a = ⟨1, by omega⟩ := Fin.ext ha1
        rw [hae] at hba; have : (τ b).val < 0 := hτ1 ▸ hba; omega
    have hva := hω_hi_pos a (by omega)
    have hvk := hω_hi_pos k (by omega)
    have hvb := hω_hi_pos b (by have : k.val < b.val := hkb; omega)
    have hkak : (embFourPlus hk3 hkn k).val = (embFourPlus hk3 hkn a).val + 1 := by
      rw [embFourPlus_hi hk3 hkn ha2, embFourPlus_hi hk3 hkn (by omega)]; omega
    exact hf (embFourPlus hk3 hkn a) (embFourPlus hk3 hkn k) (embFourPlus hk3 hkn b) hkak
      (embFourPlus_strictMono hk3 hkn hkb)
      (Fin.lt_def.mpr (by have : (τ b).val < (τ a).val := hba; omega))
      (Fin.lt_def.mpr (by have : (τ a).val < (τ k).val := hakv; omega)) (by omega)
  · rintro ⟨⟨hf', h321', h41523'⟩, _⟩
    refine ⟨⟨?_, ?_, ?_⟩, hω1⟩
    · rw [isFishburn_iff_forall]
      intro a k b hak hkb hba hakv hsucc
      have hba_lt : (ω b).val < (ω a).val := hba
      have hak_lt : (ω a).val < (ω k).val := hakv
      have hkb_lt : k.val < b.val := hkb
      by_cases ha0 : a.val = 0
      · have hke : k = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hke, hω1] at hak_lt; dsimp at hak_lt; omega
      · by_cases ha1 : a.val = 1
        · have hae : a = ⟨1, by omega⟩ := Fin.ext ha1
          rw [hae, hω1] at hba_lt; dsimp at hba_lt; omega
        · by_cases hak' : a.val < k₀
          · have hva := hω_mid a (by omega) hak'
            have hvb_lt : (ω b).val ≤ k₀ - 3 := by omega
            by_cases hb1 : b.val = 1
            · omega
            · by_cases hbk : b.val < k₀
              · have := hω_mid b (by omega) hbk; omega
              · have := hω_ge_val b (Or.inr (not_lt.mp hbk)); omega
          · have ha_ge : k₀ ≤ a.val := not_lt.mp hak'
            let ia := projFourPlus hk3 hkn a
            let ik := projFourPlus hk3 hkn k
            let ib := projFourPlus hk3 hkn b
            have hia_v := projFourPlus_hi hk3 hkn ha_ge
            have hik_v := projFourPlus_hi hk3 hkn (by omega : k₀ ≤ k.val)
            have hib_v := projFourPlus_hi hk3 hkn (by omega : k₀ ≤ b.val)
            have hae := embFourPlus_projFourPlus hk3 hkn (x := a) (Or.inr (Or.inr ha_ge))
            have hke := embFourPlus_projFourPlus hk3 hkn (x := k) (Or.inr (Or.inr (by omega)))
            have hbe := embFourPlus_projFourPlus hk3 hkn (x := b) (Or.inr (Or.inr (by omega)))
            have hba' : τ ib < τ ia := ((isOrderIsomorphic_def _ _).mp hemb_iso ib ia).mp
              (by rw [hae, hbe]; exact hba)
            have hak' : τ ia < τ ik := ((isOrderIsomorphic_def _ _).mp hemb_iso ia ik).mp
              (by rw [hae, hke]; exact hakv)
            have hva := hω_hi_pos ia (by omega)
            have hvk := hω_hi_pos ik (by omega)
            have hvb := hω_hi_pos ib (by omega)
            rw [hae] at hva; rw [hke] at hvk; rw [hbe] at hvb
            exact (isFishburn_iff_forall τ).mp hf' ia ik ib
              (by rw [hik_v, hia_v]; omega) (Fin.lt_def.mpr (by omega)) hba' hak' (by omega)
    · rw [avoidsPattern_perm321_iff]
      intro a b c hab hbc ⟨hcb, hba⟩
      have hcb_lt : (ω c).val < (ω b).val := hcb
      have hba_lt : (ω b).val < (ω a).val := hba
      have hab_lt : a.val < b.val := hab
      have hbc_lt : b.val < c.val := hbc
      have hc_ge : k₀ ≤ c.val := by
        by_contra hlt
        have hvc := hω_mid c (by omega) (not_le.mp hlt)
        by_cases hb1 : b.val = 1
        · have : b = ⟨1, by omega⟩ := Fin.ext hb1
          rw [this, hω1] at hcb_lt; dsimp at hcb_lt; omega
        · have := hω_mid b (by omega) (by omega); omega
      have hck1 := hω_ge_val c (Or.inr hc_ge)
      have ha_nmid : a.val = 0 ∨ k₀ ≤ a.val := by
        by_contra hnot
        by_cases ha1 : a.val = 1
        · have : a = ⟨1, by omega⟩ := Fin.ext ha1
          rw [this, hω1] at hba_lt; dsimp at hba_lt; omega
        · have := hω_mid a (by omega) (by omega); omega
      have hb_nmid : k₀ ≤ b.val := by
        by_contra hnot
        by_cases hb1 : b.val = 1
        · have : b = ⟨1, by omega⟩ := Fin.ext hb1
          rw [this, hω1] at hcb_lt; dsimp at hcb_lt; omega
        · have := hω_mid b (by omega) (by omega); omega
      let ia := projFourPlus hk3 hkn a
      let ib := projFourPlus hk3 hkn b
      let ic := projFourPlus hk3 hkn c
      have hae := embFourPlus_projFourPlus hk3 hkn (x := a)
        (by rcases ha_nmid with h | h <;> omega)
      have hbe := embFourPlus_projFourPlus hk3 hkn (x := b) (Or.inr (Or.inr hb_nmid))
      have hce := embFourPlus_projFourPlus hk3 hkn (x := c) (Or.inr (Or.inr hc_ge))
      have hia_val : (ia.val = 0 ∧ a.val = 0) ∨ (k₀ ≤ a.val ∧ ia.val = a.val - (k₀ - 2)) := by
        rcases ha_nmid with ha0 | hak
        · exact Or.inl ⟨projFourPlus_zero hk3 hkn ha0, ha0⟩
        · exact Or.inr ⟨hak, projFourPlus_hi hk3 hkn hak⟩
      have hib_val := projFourPlus_hi hk3 hkn hb_nmid
      have hic_val := projFourPlus_hi hk3 hkn hc_ge
      have hia_lt_ib : ia.val < ib.val := by rcases hia_val with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      exact (avoidsPattern_perm321_iff τ).mp h321' ia ib ic
        (Fin.lt_def.mpr hia_lt_ib) (Fin.lt_def.mpr (by omega))
        ⟨((isOrderIsomorphic_def _ _).mp hemb_iso ic ib).mp (by rw [hce, hbe]; exact hcb),
         ((isOrderIsomorphic_def _ _).mp hemb_iso ib ia).mp (by rw [hbe, hae]; exact hba)⟩
    · rw [avoidsPattern_perm41523_iff]
      intro a b c d e hab hbc hcd hde ⟨hbd, hdl, hea, hac⟩
      have hbd_lt : (ω b).val < (ω d).val := hbd
      have hdl_lt : (ω d).val < (ω e).val := hdl
      have hea_lt : (ω e).val < (ω a).val := hea
      have hac_lt : (ω a).val < (ω c).val := hac
      have ha_nmid : a.val = 0 ∨ k₀ ≤ a.val := by
        by_contra hnot
        by_cases ha1 : a.val = 1
        · have : a = ⟨1, by omega⟩ := Fin.ext ha1
          rw [this, hω1] at hea_lt; dsimp at hea_lt; omega
        · have ha_val := hω_mid a (by omega) (by omega)
          have hle_b : (ω b).val ≤ k₀ - 3 := by omega
          have hb_mid : 2 ≤ b.val ∧ b.val < k₀ := by
            have : a.val < b.val := hab
            by_cases hbk : b.val < k₀
            · exact ⟨by omega, hbk⟩
            · have := hω_ge_val b (Or.inr (not_lt.mp hbk)); omega
          have := hω_mid b hb_mid.1 hb_mid.2
          have : a.val < b.val := hab
          omega
      have hc_ge : k₀ ≤ c.val := by
        by_contra hlt
        have hck : c.val < k₀ := not_le.mp hlt
        have hvc : (ω c).val ≤ k₀ - 2 := by
          by_cases hc1 : c.val = 1
          · have : c = ⟨1, by omega⟩ := Fin.ext hc1; rw [this, hω1]; dsimp; omega
          · have : a.val < b.val := hab; have : b.val < c.val := hbc
            have := hω_mid c (by omega) hck; omega
        have := hω_ge_val a ha_nmid
        omega
      have hd_ge : k₀ ≤ d.val := le_trans hc_ge (Nat.le_of_lt hcd)
      have he_ge : k₀ ≤ e.val := le_trans hd_ge (Nat.le_of_lt hde)
      have hpc_val := projFourPlus_hi hk3 hkn hc_ge
      have hpd_val := projFourPlus_hi hk3 hkn hd_ge
      have hpe_val := projFourPlus_hi hk3 hkn he_ge
      have hpa_val : (a.val = 0 ∧ (projFourPlus hk3 hkn a).val = 0) ∨
          (k₀ ≤ a.val ∧ (projFourPlus hk3 hkn a).val = a.val - (k₀ - 2)) := by
        rcases ha_nmid with ha0 | hak
        · exact Or.inl ⟨ha0, projFourPlus_zero hk3 hkn ha0⟩
        · exact Or.inr ⟨hak, projFourPlus_hi hk3 hkn hak⟩
      have hpb_val : (b.val < k₀ ∧ (projFourPlus hk3 hkn b).val = 1) ∨
          (k₀ ≤ b.val ∧ (projFourPlus hk3 hkn b).val = b.val - (k₀ - 2)) := by
        have ha_lt_b : a.val < b.val := hab
        by_cases hbk : b.val < k₀
        · exact Or.inl ⟨hbk, projFourPlus_mid hk3 hkn (by omega) hbk⟩
        · exact Or.inr ⟨not_lt.mp hbk, projFourPlus_hi hk3 hkn (not_lt.mp hbk)⟩
      have hproj_eq : ∀ x : Fin n, x.val = 0 ∨ k₀ ≤ x.val →
          embFourPlus hk3 hkn (projFourPlus hk3 hkn x) = x := fun x hx ↦
        embFourPlus_projFourPlus hk3 hkn (by rcases hx with h | h <;> omega)
      have hbd_tau : τ (projFourPlus hk3 hkn b) < τ (projFourPlus hk3 hkn d) := by
        by_cases hbk : b.val < k₀
        · have hpb : projFourPlus hk3 hkn b = ⟨1, by omega⟩ := Fin.ext (by
            rcases hpb_val with ⟨_, h⟩ | ⟨_, _⟩ <;> [exact h; omega])
          have hpd_ne1 : (projFourPlus hk3 hkn d).val ≠ 1 := by rw [hpd_val]; omega
          have := hτ_pos_of_ne (projFourPlus hk3 hkn d) hpd_ne1
          rw [hpb]; exact Fin.lt_def.mpr (by rw [hτ1]; omega)
        · exact ((isOrderIsomorphic_def _ _).mp hemb_iso _ _).mp
            (by rw [hproj_eq b (Or.inr (not_lt.mp hbk)), hproj_eq d (Or.inr hd_ge)]; exact hbd)
      exact (avoidsPattern_perm41523_iff τ).mp h41523'
        (projFourPlus hk3 hkn a) (projFourPlus hk3 hkn b) (projFourPlus hk3 hkn c)
        (projFourPlus hk3 hkn d) (projFourPlus hk3 hkn e)
        (Fin.lt_def.mpr (by
          have : a.val < b.val := hab
          rcases hpa_val with ⟨_, _⟩ | ⟨_, _⟩ <;>
            rcases hpb_val with ⟨_, _⟩ | ⟨_, _⟩ <;> omega))
        (Fin.lt_def.mpr (by
          have : b.val < c.val := hbc
          rcases hpb_val with ⟨_, _⟩ | ⟨_, _⟩ <;> omega))
        (Fin.lt_def.mpr (by have : c.val < d.val := hcd; omega))
        (Fin.lt_def.mpr (by have : d.val < e.val := hde; omega))
        ⟨hbd_tau,
         ((isOrderIsomorphic_def _ _).mp hemb_iso _ _).mp
           (by rw [hproj_eq d (Or.inr hd_ge), hproj_eq e (Or.inr he_ge)]; exact hdl),
         ((isOrderIsomorphic_def _ _).mp hemb_iso _ _).mp
           (by rw [hproj_eq e (Or.inr he_ge), hproj_eq a ha_nmid]; exact hea),
         ((isOrderIsomorphic_def _ _).mp hemb_iso _ _).mp
           (by rw [hproj_eq a ha_nmid, hproj_eq c (Or.inr hc_ge)]; exact hac)⟩

private lemma card_pos2_case4_perm41523 {n k₀ : ℕ} (hk3 : 3 ≤ k₀) (hkn : k₀ < n) :
    ((fishburnAvoidingPos2 n [perm41523]).filter fun ω ↦ (ω ⟨0, by omega⟩).val = k₀).card =
      ((fishburnAvoidingPos2 (n - (k₀ - 2)) [perm41523]).filter fun τ ↦
        (τ ⟨0, by omega⟩).val = 2).card := by
  classical
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  let g : {τ : Perm (Fin (n - (k₀ - 2))) //
        τ ∈ (fishburnAvoidingPos2 (n - (k₀ - 2)) [perm41523]).filter fun τ ↦
          (τ ⟨0, by omega⟩).val = 2} →
      {ω : Perm (Fin n) //
        ω ∈ (fishburnAvoidingPos2 n [perm41523]).filter fun ω ↦ (ω ⟨0, by omega⟩).val = k₀} :=
    fun τ ↦
      ⟨expandFourPlus hk3 hkn τ.1, Finset.mem_filter.mpr ⟨by
        have hτ := Finset.mem_filter.mp τ.2
        have hτ1 : (τ.1 ⟨1, by omega⟩).val = 0 := congrArg Fin.val
          ((mem_fishburnAvoidingPos2_of_lt (by omega) [perm41523] τ.1).mp hτ.1).2
        exact (mem_expandFourPlus_iff hk3 hkn τ.1 hτ.2 hτ1).mpr hτ.1,
        by
          have hτ := Finset.mem_filter.mp τ.2
          have h0 := expandFourPlus_emb_val hk3 hkn τ.1 ⟨0, by omega⟩
          rw [embFourPlus_zero, ite_eq_right_iff.mpr (by rw [hτ.2]; omega), hτ.2] at h0
          rw [h0]; omega⟩⟩
  refine (Fintype.card_congr (Equiv.ofBijective g ⟨?_, ?_⟩)).symm
  · rintro ⟨τ₁, hτ₁⟩ ⟨τ₂, hτ₂⟩ heq
    rcases Finset.mem_filter.mp hτ₁ with ⟨h1_pos2, h1_0⟩
    rcases Finset.mem_filter.mp hτ₂ with ⟨h2_pos2, h2_0⟩
    have h1_1 : (τ₁ ⟨1, by omega⟩).val = 0 := congrArg Fin.val
      ((mem_fishburnAvoidingPos2_of_lt (by omega) [perm41523] τ₁).mp h1_pos2).2
    have h2_1 : (τ₂ ⟨1, by omega⟩).val = 0 := congrArg Fin.val
      ((mem_fishburnAvoidingPos2_of_lt (by omega) [perm41523] τ₂).mp h2_pos2).2
    refine Subtype.ext <| Equiv.ext fun i ↦ Fin.ext ?_
    change (τ₁ i).val = (τ₂ i).val
    by_cases hi0 : i.val = 0
    · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this, h1_0, h2_0]
    · by_cases hi1 : i.val = 1
      · have : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [this, h1_1, h2_1]
      · have hσ := congrArg (fun x ↦ (x.1 (embFourPlus hk3 hkn i)).val) heq
        change (expandFourPlus hk3 hkn τ₁ (embFourPlus hk3 hkn i)).val =
          (expandFourPlus hk3 hkn τ₂ (embFourPlus hk3 hkn i)).val at hσ
        have hne1 : (τ₁ i).val ≠ 0 := fun h ↦
          hi1 (congrArg Fin.val (τ₁.injective (Fin.ext (h.trans h1_1.symm))))
        have hne2 : (τ₂ i).val ≠ 0 := fun h ↦
          hi1 (congrArg Fin.val (τ₂.injective (Fin.ext (h.trans h2_1.symm))))
        have hb1 := expandFourPlus_emb_val hk3 hkn τ₁ i
        have hb2 := expandFourPlus_emb_val hk3 hkn τ₂ i
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1] at hb1
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne2] at hb2
        rw [hb1, hb2] at hσ; omega
  · rintro ⟨ω, hω⟩
    rcases Finset.mem_filter.mp hω with ⟨hω_pos2, hk₀⟩
    have hpos2 := (mem_fishburnAvoidingPos2_of_lt (by omega) [perm41523] ω).mp hω_pos2
    have hpref := prefix_entries_case4_perm41523 hk3 hkn hω_pos2 hk₀
    have hge_emb : ∀ i : Fin (n - (k₀ - 2)),
        (ω (embFourPlus hk3 hkn i)).val = 0 ∨ k₀ - 1 ≤ (ω (embFourPlus hk3 hkn i)).val :=
      fun i ↦ by
        by_contra hlt
        have hv_pos : 1 ≤ (ω (embFourPlus hk3 hkn i)).val := by omega
        have hv_lt : (ω (embFourPlus hk3 hkn i)).val < k₀ - 1 := by omega
        have hidx : (ω ⟨(ω (embFourPlus hk3 hkn i)).val + 1, by omega⟩).val =
            (ω (embFourPlus hk3 hkn i)).val :=
          hpref ⟨(ω (embFourPlus hk3 hkn i)).val + 1, by omega⟩
            (by dsimp; omega) (by dsimp; omega)
        have := congrArg Fin.val (ω.injective (Fin.ext hidx))
        rcases embFourPlus_cases hk3 hkn i with ⟨_, he⟩ | ⟨_, he⟩ <;> (dsimp at this; omega)
    let f : Fin (n - (k₀ - 2)) → Fin (n - (k₀ - 2)) := fun i ↦
      if (ω (embFourPlus hk3 hkn i)).val = 0 then ⟨0, by omega⟩
      else ⟨(ω (embFourPlus hk3 hkn i)).val - (k₀ - 2),
        by have := (ω (embFourPlus hk3 hkn i)).isLt; omega⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦ by
      have hv := congrArg Fin.val heq
      have h1 := hge_emb i₁; have h2 := hge_emb i₂
      dsimp only [f] at hv; split_ifs at hv <;> dsimp at hv
      · exact (embFourPlus_strictMono hk3 hkn).injective (ω.injective (Fin.ext (by omega)))
      · omega
      · omega
      · exact (embFourPlus_strictMono hk3 hkn).injective (ω.injective (Fin.ext (by omega)))
    let τ : Perm (Fin (n - (k₀ - 2))) :=
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hω0 : (ω (embFourPlus hk3 hkn ⟨0, by omega⟩)).val = k₀ := by
      rw [embFourPlus_zero, hk₀]
    have hω1 : (ω (embFourPlus hk3 hkn ⟨1, by omega⟩)).val = 0 := by
      rw [embFourPlus_one]; exact congrArg Fin.val hpos2.2
    have hτ0 : (τ ⟨0, by omega⟩).val = 2 := by
      change (f ⟨0, by omega⟩).val = 2
      dsimp only [f]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]; dsimp; omega
    have hτ1 : (τ ⟨1, by omega⟩).val = 0 := by
      change (f ⟨1, by omega⟩).val = 0
      dsimp only [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hω1 h]
    have hexp_eq : expandFourPlus hk3 hkn τ = ω := by
      ext x
      rw [expandFourPlus_apply]
      by_cases hx_mid : 2 ≤ x.val ∧ x.val < k₀
      · rw [expandFourPlusVal_mid hk3 hkn τ hx_mid.1 hx_mid.2, hpref x (by omega) hx_mid.2]
      · have hx_nm : x.val = 0 ∨ x.val = 1 ∨ k₀ ≤ x.val := by omega
        have hxe : embFourPlus hk3 hkn (projFourPlus hk3 hkn x) = x :=
          embFourPlus_projFourPlus hk3 hkn hx_nm
        rw [expandFourPlusVal_nonmid hk3 hkn τ hx_nm]
        have hωv : (ω (embFourPlus hk3 hkn (projFourPlus hk3 hkn x))).val = (ω x).val :=
          congrArg (fun p ↦ (ω p).val) hxe
        have hfv : (τ (projFourPlus hk3 hkn x)).val = (f (projFourPlus hk3 hkn x)).val := rfl
        dsimp only [f] at hfv
        rcases hge_emb (projFourPlus hk3 hkn x) with h0 | hk1
        · have h0' : (ω x).val = 0 := hωv.symm.trans h0
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h] at hfv
          dsimp at hfv; rw [ite_eq_left_iff.mpr fun h ↦ absurd hfv h, h0']
        · have hk1' : k₀ - 1 ≤ (ω x).val := hωv ▸ hk1
          rw [ite_eq_right_iff.mpr fun h ↦ by omega] at hfv; dsimp at hfv
          rw [ite_eq_right_iff.mpr fun h ↦ by omega]; omega
    exact ⟨⟨τ, Finset.mem_filter.mpr
        ⟨(mem_expandFourPlus_iff hk3 hkn τ hτ0 hτ1).mp (hexp_eq ▸ hω_pos2), hτ0⟩⟩,
      Subtype.ext hexp_eq⟩

end Case4CollapseBijection

section MainEnumeration

private theorem main_41523_simultaneous (n : ℕ) :
    (fishburnAvoiding n [PatternPerm.perm321, perm41523]).card = pellQ n ∧
    (1 ≤ n → (fishburnAvoidingPos1 n [perm41523]).card = pellQ (n - 1)) ∧
    (1 ≤ n → (fishburnAvoidingPos2 n [perm41523]).card = Nat.pell (n - 1)) := by
  refine Nat.strongRecOn n fun n ih ↦ ?_
  match n with
  | 0 => refine ⟨by rw [pellQ_zero]; decide, fun h ↦ by omega, fun h ↦ by omega⟩
  | 1 =>
    refine ⟨by rw [pellQ_one]; decide, fun _ ↦ by rw [pellQ_zero]; decide,
      fun _ ↦ by rw [Nat.pell_zero]; decide⟩
  | 2 =>
    refine ⟨by rw [pellQ_two]; decide, fun _ ↦ by rw [pellQ_one]; decide,
      fun _ ↦ by rw [Nat.pell_one]; decide⟩
  | 3 =>
    refine ⟨by rw [pellQ_three]; decide, fun _ ↦ by rw [pellQ_two]; decide,
      fun _ ↦ by rw [Nat.pell_two]; decide⟩
  | m + 4 =>
    have h1lt : 1 < m + 4 := by omega
    have hpos1 : (fishburnAvoidingPos1 (m + 4) [perm41523]).card = pellQ (m + 3) := by
      rw [card_fishburnAvoidingPos1_succ_of_perm_zero_ne_zero (m + 3) [perm41523]
        (fun σ hσ ↦ by rw [List.mem_singleton.mp hσ]; decide)]
      exact (ih (m + 3) (by omega)).1
    have ih' : ∀ k < m + 4,
        (fishburnAvoiding k [PatternPerm.perm321, perm41523]).card = pellQ k ∧
        (1 ≤ k → (fishburnAvoidingPos2 k [perm41523]).card = Nat.pell (k - 1)) := fun k hk ↦
      ⟨(ih k hk).1, (ih k hk).2.2⟩
    have hpos2 : (fishburnAvoidingPos2 (m + 4) [perm41523]).card = Nat.pell (m + 3) := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := fishburnAvoidingPos2 (m + 4) [perm41523])
        (f := fun ω : Perm (Fin (m + 4)) ↦ (ω ⟨0, by omega⟩).val)
        (t := Finset.Icc 1 (m + 3))
        (fun ω hω ↦ Finset.mem_coe.mpr <| Finset.mem_Icc.mpr <| by
          dsimp only
          exact ⟨pell_pos_val_head_of_pos2 h1lt
            ((mem_fishburnAvoidingPos2_of_lt h1lt [perm41523] ω).mp hω).2,
            by have := (ω ⟨0, by omega⟩).isLt; omega⟩)
      have hsplit1 : Finset.Icc 1 (m + 3) = insert 1 (Finset.Icc 2 (m + 3)) := by
        ext k₀; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsplit2 : Finset.Icc 2 (m + 3) = insert 2 (Finset.Icc 3 (m + 3)) := by
        ext k₀; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hk1 : ((fishburnAvoidingPos2 (m + 4) [perm41523]).filter fun ω ↦
          (ω ⟨0, by omega⟩).val = 1).card = pellQ (m + 2) := by
        simpa using (card_pos2_head_eq_one_of_perm_head (m + 2) (π := perm41523)
          (by decide) (by decide) (by decide)).trans (ih (m + 2) (by omega)).1
      have hk2 : ((fishburnAvoidingPos2 (m + 4) [perm41523]).filter fun ω ↦
          (ω ⟨0, by omega⟩).val = 2).card = Nat.pell (m + 2) := by
        simpa using card_pos2_head_eq_two_perm41523 (n := m + 4) (by omega) ih'
      have hksum :
          ∑ k₀ ∈ Finset.Icc 3 (m + 3),
            ((fishburnAvoidingPos2 (m + 4) [perm41523]).filter fun ω ↦
              (ω ⟨0, by omega⟩).val = k₀).card =
          ∑ i ∈ Finset.Icc 1 (m + 1), Nat.pell i := by
        refine Finset.sum_bij (fun k₀ _ ↦ m + 4 - k₀)
          (fun k₀ hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
          (fun k₁ hk₁ k₂ hk₂ _ ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
          (fun i hi ↦ ⟨m + 4 - i, by simp only [Finset.mem_Icc] at hi ⊢; omega,
            by simp only [Finset.mem_Icc] at hi; omega⟩)
          fun k₀ hk ↦ ?_
        rcases Finset.mem_Icc.mp hk with ⟨hk3, hkm⟩
        rw [card_pos2_case4_perm41523 hk3 (by omega),
          card_pos2_head_eq_two_perm41523 (n := m + 4 - (k₀ - 2)) (by omega)
            (fun r hr ↦ ih' r (by omega))]
        congr 1; omega
      have hrange : Finset.range (m + 3) = insert 0 (Finset.Icc 1 (m + 2)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have hsum_all :
          Nat.pell (m + 2) + ∑ i ∈ Finset.Icc 1 (m + 1), Nat.pell i =
            ∑ i ∈ Finset.range (m + 3), Nat.pell i := by
        have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hrange, Finset.sum_insert (by simp), Nat.pell_zero, zero_add,
          hIcc, Finset.sum_insert (by simp)]
      rw [hfib, hsplit1, Finset.sum_insert (by simp), hk1, hsplit2, Finset.sum_insert (by simp),
        hk2, hksum, hsum_all]
      simpa using pellQ_add_sum_range_pell (m + 2)
    have htot : (fishburnAvoiding (m + 4) [PatternPerm.perm321, perm41523]).card =
        pellQ (m + 4) := by
      rw [card_fishburnAvoiding_perm321_eq_add (by omega), hpos1, hpos2, ← pellQ_succ_eq_add]
    exact ⟨htot, fun _ ↦ hpos1, fun _ ↦ hpos2⟩

/-- For `1 ≤ n`, `|F_n^{(1)}(321, 41523)| = pellQ (n - 1)`. -/
theorem card_fishburnAvoidingPos1_perm41523 {n : ℕ} (hn : 1 ≤ n) :
    (fishburnAvoidingPos1 n [perm41523]).card = pellQ (n - 1) :=
  (main_41523_simultaneous n).2.1 hn

/-- For `1 ≤ n`, `|F_n^{(2)}(321, 41523)| = Nat.pell (n - 1)`. -/
theorem card_fishburnAvoidingPos2_perm41523 {n : ℕ} (hn : 1 ≤ n) :
    (fishburnAvoidingPos2 n [perm41523]).card = Nat.pell (n - 1) :=
  (main_41523_simultaneous n).2.2 hn

/-- For every `n : ℕ`, `|F_n(321, 41523)| = pellQ n`. -/
theorem card_fishburnAvoiding_perm321_perm41523_eq_pellQ (n : ℕ) :
    (fishburnAvoiding n [PatternPerm.perm321, perm41523]).card = pellQ n :=
  (main_41523_simultaneous n).1

/-- For `1 ≤ n`, the number of `(321, 41523)`-avoiding Fishburn permutations of length `n` is
`(Nat.pell n + Nat.pell (n - 1) + 1) / 2`. -/
theorem thm_321_41523 {n : ℕ} (hn : 1 ≤ n) :
    (fishburnAvoiding n [PatternPerm.perm321, perm41523]).card =
      (Nat.pell n + Nat.pell (n - 1) + 1) / 2 := by
  rw [card_fishburnAvoiding_perm321_perm41523_eq_pellQ, pellQ_eq_of_pos hn]

/-- Exact rational-division formulation of `|F_n(321, 41523)|` for `1 ≤ n`. -/
theorem thm_321_41523_rat {n : ℕ} (hn : 1 ≤ n) :
    ((fishburnAvoiding n [PatternPerm.perm321, perm41523]).card : ℚ) =
      ((Nat.pell n : ℚ) + Nat.pell (n - 1) + 1) / 2 := by
  rw [card_fishburnAvoiding_perm321_perm41523_eq_pellQ, pellQ_cast_rat_of_pos hn]

end MainEnumeration

section Witnesses

/-- Concrete evaluation and pattern-sharpness witnesses for `F_n(321, 41523)` on `Fin 4` and
`Fin 5`. -/
theorem pell_41523_witnesses :
    (fishburnAvoiding 4 [PatternPerm.perm321, perm41523]).card = 9 ∧
    (fishburnAvoidingPos1 4 [perm41523]).card = 4 ∧
    (fishburnAvoidingPos2 4 [perm41523]).card = 5 ∧
    (fishburnAvoiding 5 [PatternPerm.perm321, perm41523]).card = 21 ∧
    (fishburnAvoidingPos1 5 [perm41523]).card = 9 ∧
    (fishburnAvoidingPos2 5 [perm41523]).card = 12 ∧
    (perm41523.perm : Perm (Fin 5)).IsFishburn ∧
    (perm41523.perm : Perm (Fin 5)).AvoidsPattern PatternPerm.perm321 ∧
    (perm41523.perm : Perm (Fin 5)).ContainsPattern perm41523 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · simpa [pellQ_four] using card_fishburnAvoiding_perm321_perm41523_eq_pellQ 4
  · simpa [pellQ_three] using card_fishburnAvoidingPos1_perm41523 (n := 4) (by decide)
  · simpa [Nat.pell_three] using card_fishburnAvoidingPos2_perm41523 (n := 4) (by decide)
  · simpa [pellQ_five] using card_fishburnAvoiding_perm321_perm41523_eq_pellQ 5
  · simpa [pellQ_four] using card_fishburnAvoidingPos1_perm41523 (n := 5) (by decide)
  · simpa [Nat.pell_four] using card_fishburnAvoidingPos2_perm41523 (n := 5) (by decide)

end Witnesses

end Papers.arxiv_2302_13767
