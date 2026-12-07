module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Du, Philip B. Zhang, "Enumerations of
   some pattern-avoiding Fishburn permutations", arXiv:2302.13767,
   https://arxiv.org/abs/2302.13767v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13767.InsertionHelpers

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Binomial Enumerations of `F_n(321, 1423, 2143)` and `F_n(321, 3142, 2143)`

Formalization of Subsections 3.1 and 3.2 from Yujie Du and Philip B. Zhang, *On enumeration of
pattern-avoiding Fishburn permutations* (`arXiv:2302.13767v3`, staged in
`Fishburn.tex`), proving under standard Lean axioms that
`|F_n(321, σ₁, σ₂)| = n.choose 2 + 1` for all `n : ℕ` for `(1423, 2143)` and `(3142, 2143)`:

- **Subsection 3.1 (`F_n(321, 1423, 2143)`)**: `prop_1423_2143_1`, `prop_1423_2143_2`,
  `thm_1423_2143`.
- **Subsection 3.2 (`F_n(321, 3142, 2143)`)**: `thm_3142_2143`, via
  `fishburnAvoiding_perm321_perm3142_perm2143_eq` and `card_avoids_perm231_perm321_perm2143`.

## Main declarations

- `Papers.arxiv_2302_13767.prop_1423_2143_1`: `|F_n^{(1)}(321, 1423, 2143)| = n - 1` (`2 ≤ n`).
- `Papers.arxiv_2302_13767.prop_1423_2143_2`:
  `|F_n^{(2)}(321, 1423, 2143)| = (n - 1).choose 2 + 1` (`2 ≤ n`).
- `Papers.arxiv_2302_13767.thm_1423_2143`: `|F_n(321, 1423, 2143)| = n.choose 2 + 1`.
- `Papers.arxiv_2302_13767.thm_3142_2143`: `|F_n(321, 3142, 2143)| = n.choose 2 + 1`.
- `Papers.arxiv_2302_13767.binom_first_witnesses`: concrete `Fin 4` evaluation witnesses.

## Source correspondence

- `Fishburn.tex` (`arXiv:2302.13767v3`):
  - Subsection 3.1: Proposition (line 462, `prop_1423_2143_1`), Proposition (line 485,
    `prop_1423_2143_2`), Theorem  (line 458, `thm_1423_2143`).
  - Subsection 3.2: Theorem  (line 547, `thm_3142_2143`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13767

open Equiv
open Equiv.Perm hiding Disjoint

section LocalHelpers

private lemma val_succAbove {n : ℕ} (w : Fin (n + 1)) (y : Fin n) :
    (w.succAbove y).val = if y.val < w.val then y.val else y.val + 1 := by
  by_cases h : y.castSucc < w
  · have h' : y.val < w.val := h
    rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc,
      ite_eq_left_iff.mpr fun hc ↦ absurd h' hc]
  · have h' : ¬ y.val < w.val := by have : w.val ≤ y.val := not_lt.mp h; omega
    rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h), Fin.val_succ,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc h']

private lemma exists_inversion_of_ne_one {n : ℕ} {τ : Perm (Fin n)} (h : τ ≠ 1) :
    ∃ a b : Fin n, a < b ∧ τ b < τ a := by
  by_contra hnone
  push Not at hnone
  have hsm : StrictMono τ := fun a b hab ↦
    lt_of_le_of_ne (hnone a b hab) fun heq ↦ hab.ne (τ.injective heq)
  exact h (by ext i; exact congrArg Fin.val (congrFun hsm.eq_id i))

private lemma one_avoidsPattern_of_perm21_le (n : ℕ) {π : PatternPerm}
    (h : PatternPerm.perm21 ≤ π) : (1 : Perm (Fin n)).AvoidsPattern π := by
  refine AvoidsPattern.mono_right ?_ h
  rw [avoidsPattern_iff, containsPattern_iff_exists_orderEmbedding]
  rintro ⟨e, hiso⟩
  let i0 : Fin PatternPerm.perm21.size := ⟨0, by decide⟩
  let i1 : Fin PatternPerm.perm21.size := ⟨1, by decide⟩
  have h01 : e i0 < e i1 := e.strictMono (by decide)
  have hp : ¬ PatternPerm.perm21.perm i0 < PatternPerm.perm21.perm i1 := by decide
  exact hp (((isOrderIsomorphic_def _ _).mp hiso i0 i1).mp h01)

private lemma avoidsPattern_prependTwoOne_perm2143_iff_eq_one {n : ℕ} (τ : Perm (Fin n)) :
    (prependTwoOne τ).AvoidsPattern PatternPerm.perm2143 ↔ τ = 1 := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨a, b, hab, hba⟩ := exists_inversion_of_ne_one hne
    refine (avoidsPattern_perm2143_iff (prependTwoOne τ)).mp h 0 1 a.succ.succ b.succ.succ
      (Fin.lt_def.mpr (by simp)) (Fin.lt_def.mpr (by simp))
      (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr hab)) ⟨?_, ?_, ?_⟩
    · rw [prependTwoOne_one, prependTwoOne_zero]; exact Fin.zero_lt_one
    · rw [prependTwoOne_zero, prependTwoOne_succ_succ]; exact Fin.lt_def.mpr (by simp)
    · rw [prependTwoOne_succ_succ, prependTwoOne_succ_succ]
      exact Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr hba)
  · rintro rfl
    rw [perm2143_eq_directSum, avoidsPattern_prependTwoOne_directSum_perm21_iff]
    exact one_avoidsPattern_of_perm21_le n (le_refl _)

private lemma prependTwoOne_one_isFishburn (m : ℕ) :
    (prependTwoOne (1 : Perm (Fin m))).IsFishburn :=
  (isFishburn_prependTwoOne_iff _).mpr
    (isFishburn_of_avoidsPattern_perm231 (one_avoidsPattern_of_perm21_le m (by decide)))

private lemma prependTwoOne_one_avoids_perm321 (m : ℕ) :
    (prependTwoOne (1 : Perm (Fin m))).AvoidsPattern PatternPerm.perm321 :=
  (avoidsPattern_prependTwoOne_perm321_iff _).mpr (one_avoidsPattern_of_perm21_le m (by decide))

private lemma prependTwoOne_one_avoids_perm2143 (m : ℕ) :
    (prependTwoOne (1 : Perm (Fin m))).AvoidsPattern PatternPerm.perm2143 :=
  (avoidsPattern_prependTwoOne_perm2143_iff_eq_one _).mpr rfl

private lemma eq_prependTwoOne_one_of_pos2_perm2143 {m : ℕ} {pats : List PatternPerm}
    (hp2143 : PatternPerm.perm2143 ∈ pats) {ω : Perm (Fin (m + 2))}
    (hω : ω ∈ fishburnAvoidingPos2 (m + 2) pats) (h0 : (ω ⟨0, by omega⟩).val = 1) :
    ω = prependTwoOne (1 : Perm (Fin m)) := by
  have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega) pats ω).mp hω
  have hmem := mem_fishburnAvoiding.mp h2.1
  have hω0 : ω 0 = 1 := Fin.ext h0
  have hω1 : ω 1 = 0 := h2.2
  let τ : Perm (Fin m) := prependTwoOneEquiv m ⟨ω, hω0, hω1⟩
  have hpr : prependTwoOne τ = ω := prependTwoOne_prependTwoOneEquiv m ⟨ω, hω0, hω1⟩
  have h2143 : (prependTwoOne τ).AvoidsPattern PatternPerm.perm2143 := by
    rw [hpr]; exact hmem.2 PatternPerm.perm2143 (List.mem_cons_of_mem _ hp2143)
  rw [← hpr, (avoidsPattern_prependTwoOne_perm2143_iff_eq_one τ).mp h2143]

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
  have hne0 : p ≠ ⟨0, Nat.zero_lt_of_lt hn⟩ := fun h ↦ by rw [h] at hp_v; exact hv_head hp_v.symm
  have hne1 : p ≠ ⟨1, hn⟩ := fun h ↦ by rw [h, h1_v] at hp_v; exact hv0 hp_v.symm
  have h0' : p.val ≠ 0 := fun h ↦ hne0 (Fin.ext h)
  have h1' : p.val ≠ 1 := fun h ↦ hne1 (Fin.ext h)
  omega

private lemma isFishburn_of_pred_pos_lt {n : ℕ} (ω : Perm (Fin n))
    (hpred : ∀ i k : Fin n, k.val = i.val + 1 → ω i < ω k → 0 < (ω i).val →
      ∃ p : Fin n, p < k ∧ (ω p).val + 1 = (ω i).val) :
    ω.IsFishburn := by
  rw [isFishburn_iff_forall]
  intro i k j hik hkj _ hikv hval
  obtain ⟨p, hpk, hpv⟩ := hpred i k hik hikv (by omega)
  exact (hpk.trans hkj).ne (ω.injective (Fin.ext (by omega)))

private lemma inversion_split_of_threshold_strictMono {n : ℕ} {ω : Perm (Fin n)} {B : ℕ}
    (hlo : ∀ a b : Fin n, a < b → (ω a).val < B → (ω b).val < B → ω a < ω b)
    (hhi : ∀ a b : Fin n, a < b → B ≤ (ω a).val → B ≤ (ω b).val → ω a < ω b)
    {a b : Fin n} (hab : a < b) (hba : ω b < ω a) :
    (ω b).val < B ∧ B ≤ (ω a).val := by
  have ha : B ≤ (ω a).val := by
    by_contra hlt
    have ha' : (ω a).val < B := not_le.mp hlt
    exact lt_asymm hba (hlo a b hab ha' (lt_trans (Fin.lt_def.mp hba) ha'))
  exact ⟨by by_contra hge; exact lt_asymm hba (hhi a b hab ha (not_lt.mp hge)), ha⟩

private lemma avoids_perm321_and_perm2143_of_threshold_strictMono {n : ℕ} (ω : Perm (Fin n))
    (B : ℕ)
    (hlo : ∀ a b : Fin n, a < b → (ω a).val < B → (ω b).val < B → ω a < ω b)
    (hhi : ∀ a b : Fin n, a < b → B ≤ (ω a).val → B ≤ (ω b).val → ω a < ω b) :
    ω.AvoidsPattern PatternPerm.perm321 ∧ ω.AvoidsPattern PatternPerm.perm2143 := by
  constructor
  · rw [avoidsPattern_perm321_iff]
    intro i j k hij hjk ⟨hkj, hji⟩
    have h1 := inversion_split_of_threshold_strictMono hlo hhi hij hji
    have h2 := inversion_split_of_threshold_strictMono hlo hhi hjk hkj
    omega
  · rw [avoidsPattern_perm2143_iff]
    intro i j k l hij _ hkl ⟨hji, hil, hlk⟩
    have h1 := inversion_split_of_threshold_strictMono hlo hhi hij hji
    have h2 := inversion_split_of_threshold_strictMono hlo hhi hkl hlk
    have h3 : (ω i).val < (ω l).val := hil
    omega

private lemma sum_fin_val_eq_choose_two (k : ℕ) : (∑ v : Fin k, v.val) = k.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [ih, Nat.choose_succ_succ k 1, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
    omega

end LocalHelpers

section Pos2BinomFamily

private def baseHeadPerm (m u : ℕ) (hu : u + 1 ≤ m) : Perm (Fin (m + 1)) :=
  castPerm (by omega : (u + 1) + 1 + (m - 1 - u) = m + 1)
    (directSum (headLastPerm (u + 1)) (1 : Perm (Fin (m - 1 - u))))

private lemma baseHeadPerm_val (m u : ℕ) (hu : u + 1 ≤ m) (x : Fin (m + 1)) :
    (baseHeadPerm m u hu x).val =
      if x.val = 0 then u + 1
      else if x.val ≤ u + 1 then x.val - 1
      else x.val := by
  dsimp only [baseHeadPerm]
  rw [castPerm_apply, Fin.val_cast, val_directSum]
  dsimp only [Fin.val_cast]
  by_cases hx0 : x.val = 0
  · have hlt : x.val < (u + 1) + 1 := by omega
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    have hz : (⟨x.val, hlt⟩ : Fin ((u + 1) + 1)) = 0 := Fin.ext hx0
    rw [hz, headLastPerm_zero, Fin.val_last]; simp [hx0]
  · by_cases hxu : x.val ≤ u + 1
    · have hlt : x.val < (u + 1) + 1 := by omega
      rw [dite_eq_left_of_eq_true (eq_true hlt),
        val_headLastPerm_of_pos (i := ⟨x.val, hlt⟩) (show 0 < x.val by omega)]
      simp [hx0, hxu]
    · have hge : ¬ x.val < (u + 1) + 1 := by omega
      rw [dite_eq_right_of_eq_false (eq_false hge)]
      change (u + 1) + 1 + (x.val - ((u + 1) + 1)) = _
      simp [hx0, hxu]; omega

private def pos2BinomPerm (m u v : ℕ) (huv : u < v) (hvm : v < m + 1) : Perm (Fin (m + 2)) :=
  insertAt (baseHeadPerm m u (by omega)) ⟨v + 1, by omega⟩ ⟨u + 1, by omega⟩

private lemma pos2BinomPerm_val (m u v : ℕ) (huv : u < v) (hvm : v < m + 1) (x : Fin (m + 2)) :
    (pos2BinomPerm m u v huv hvm x).val =
      if x.val = 0 then u + 2
      else if x.val ≤ u + 1 then x.val - 1
      else if x.val < v + 1 then x.val + 1
      else if x.val = v + 1 then u + 1
      else x.val := by
  dsimp only [pos2BinomPerm]
  let q : Fin (m + 2) := ⟨v + 1, by omega⟩
  let w : Fin (m + 2) := ⟨u + 1, by omega⟩
  by_cases hxq_eq : x.val = v + 1
  · have hx : x = q := Fin.ext hxq_eq
    conv_lhs => rw [hx, insertAt_apply_self]
    dsimp [w]; split_ifs <;> omega
  · by_cases hxq_lt : x.val < v + 1
    · let i : Fin (m + 1) := ⟨x.val, by omega⟩
      have hx : x = q.succAbove i := Fin.ext (by rw [val_succAbove]; dsimp [i, q]; simp [hxq_lt])
      conv_lhs => rw [hx, insertAt_apply_succAbove]
      rw [val_succAbove, baseHeadPerm_val]
      dsimp [i, w]; split_ifs <;> omega
    · let i : Fin (m + 1) := ⟨x.val - 1, by have := x.isLt; omega⟩
      have hx : x = q.succAbove i := Fin.ext <| by
        rw [val_succAbove]; dsimp [i, q]; split_ifs <;> omega
      conv_lhs => rw [hx, insertAt_apply_succAbove]
      rw [val_succAbove, baseHeadPerm_val]
      dsimp [i, w]; split_ifs <;> omega

private lemma pos2BinomPerm_zero (m u v : ℕ) (huv : u < v) (hvm : v < m + 1) :
    (pos2BinomPerm m u v huv hvm ⟨0, by omega⟩).val = u + 2 := by
  rw [pos2BinomPerm_val]; simp

private lemma pos2BinomPerm_one (m u v : ℕ) (huv : u < v) (hvm : v < m + 1) :
    (pos2BinomPerm m u v huv hvm ⟨1, by omega⟩).val = 0 := by
  rw [pos2BinomPerm_val]; simp

private lemma pos2BinomPerm_isFishburn (m u v : ℕ) (huv : u < v) (hvm : v < m + 1) :
    (pos2BinomPerm m u v huv hvm).IsFishburn := by
  refine isFishburn_of_pred_pos_lt _ fun i k hik hikv hpos ↦ ?_
  have hi_lt := i.isLt; have hk_lt := k.isLt
  have hikv' :
      (pos2BinomPerm m u v huv hvm i).val < (pos2BinomPerm m u v huv hvm k).val := hikv
  rw [pos2BinomPerm_val] at hpos hikv'
  rw [pos2BinomPerm_val (x := k)] at hikv'
  have hi_ge2 : 2 ≤ i.val := by split_ifs at hpos hikv' <;> omega
  by_cases hi_v1 : i.val = v + 1
  · refine ⟨⟨u + 1, by omega⟩, Fin.lt_def.mpr (by dsimp; omega), ?_⟩
    rw [pos2BinomPerm_val, pos2BinomPerm_val]; dsimp; split_ifs <;> omega
  · by_cases hi_u2 : i.val = u + 2
    · refine ⟨⟨0, by omega⟩, Fin.lt_def.mpr (by dsimp; omega), ?_⟩
      rw [pos2BinomPerm_val, pos2BinomPerm_val]; dsimp; split_ifs <;> omega
    · by_cases hi_v2 : i.val = v + 2
      · by_cases hvu : v = u + 1
        · refine ⟨⟨0, by omega⟩, Fin.lt_def.mpr (by dsimp; omega), ?_⟩
          rw [pos2BinomPerm_val, pos2BinomPerm_val]; dsimp; split_ifs <;> omega
        · refine ⟨⟨v, by omega⟩, Fin.lt_def.mpr (by dsimp; omega), ?_⟩
          rw [pos2BinomPerm_val, pos2BinomPerm_val]; dsimp; split_ifs <;> omega
      · refine ⟨⟨i.val - 1, by omega⟩, Fin.lt_def.mpr (by dsimp; omega), ?_⟩
        rw [pos2BinomPerm_val, pos2BinomPerm_val]; dsimp; split_ifs <;> omega

private lemma pos2BinomPerm_threshold_strictMono (m u v : ℕ) (huv : u < v) (hvm : v < m + 1) :
    (∀ a b : Fin (m + 2), a < b →
        (pos2BinomPerm m u v huv hvm a).val < u + 2 →
        (pos2BinomPerm m u v huv hvm b).val < u + 2 →
        pos2BinomPerm m u v huv hvm a < pos2BinomPerm m u v huv hvm b) ∧
      (∀ a b : Fin (m + 2), a < b →
        u + 2 ≤ (pos2BinomPerm m u v huv hvm a).val →
        u + 2 ≤ (pos2BinomPerm m u v huv hvm b).val →
        pos2BinomPerm m u v huv hvm a < pos2BinomPerm m u v huv hvm b) := by
  constructor
  · intro a b hab ha hb
    have hab' : a.val < b.val := hab
    rw [Fin.lt_def, pos2BinomPerm_val, pos2BinomPerm_val]
    rw [pos2BinomPerm_val] at ha hb
    split_ifs at ha hb ⊢ <;> omega
  · intro a b hab ha hb
    have hab' : a.val < b.val := hab
    rw [Fin.lt_def, pos2BinomPerm_val, pos2BinomPerm_val]
    rw [pos2BinomPerm_val] at ha hb
    split_ifs at ha hb ⊢ <;> omega

private lemma pos2BinomPerm_avoids_perm321_and_perm2143 (m u v : ℕ) (huv : u < v)
    (hvm : v < m + 1) :
    (pos2BinomPerm m u v huv hvm).AvoidsPattern PatternPerm.perm321 ∧
      (pos2BinomPerm m u v huv hvm).AvoidsPattern PatternPerm.perm2143 := by
  obtain ⟨hlo, hhi⟩ := pos2BinomPerm_threshold_strictMono m u v huv hvm
  exact avoids_perm321_and_perm2143_of_threshold_strictMono _ (u + 2) hlo hhi

private lemma pos2BinomPerm_avoids_perm1423 (m u v : ℕ) (huv : u < v) (hvm : v < m + 1) :
    (pos2BinomPerm m u v huv hvm).AvoidsPattern PatternPerm.perm1423 := by
  obtain ⟨hlo, hhi⟩ := pos2BinomPerm_threshold_strictMono m u v huv hvm
  rw [avoidsPattern_perm1423_iff]
  intro i j k l hij hjk hkl ⟨_, hkl_v, hlj_v⟩
  have hinv := inversion_split_of_threshold_strictMono hlo hhi (hjk.trans hkl) hlj_v
  have hk_val_le : (pos2BinomPerm m u v huv hvm k).val ≤ u := by
    have : (pos2BinomPerm m u v huv hvm k).val < (pos2BinomPerm m u v huv hvm l).val := hkl_v
    omega
  have hk_pos_le : k.val ≤ u + 1 := by
    rw [pos2BinomPerm_val] at hk_val_le
    split_ifs at hk_val_le <;> omega
  have hj_pos : 1 ≤ j.val ∧ j.val ≤ u + 1 := by
    have hij' : i.val < j.val := hij
    have hjk' : j.val < k.val := hjk
    omega
  have hj_val : (pos2BinomPerm m u v huv hvm j).val = j.val - 1 := by
    rw [pos2BinomPerm_val]
    simp [show j.val ≠ 0 by omega, hj_pos.2]
  omega

end Pos2BinomFamily

section Subsection3_1

private lemma prependZero_deleteMin_of_zero {n : ℕ} {ω : Perm (Fin (n + 1))} (h0 : ω 0 = 0) :
    prependZero (deleteMin ω) = ω :=
  congrArg Subtype.val ((prependZeroEquiv n).symm_apply_apply ⟨ω, h0⟩)

private def fishburnAvoidingPos1Perm1423Perm2143Equiv (m : ℕ) :
    {ω : Perm (Fin (m + 1)) //
        ω ∈ fishburnAvoidingPos1 (m + 1) [PatternPerm.perm1423, PatternPerm.perm2143]} ≃
      {τ : Perm (Fin m) //
        τ ∈ fishburnAvoiding m
          [PatternPerm.perm321, PatternPerm.perm312, PatternPerm.perm2143]} where
  toFun ω := ⟨deleteMin ω.1, by
    have hmem := mem_fishburnAvoidingPos1.mp ω.2
    have hω0 : ω.1 0 = 0 := by rcases hmem.2.2.2 with ⟨_, h⟩; exact h
    have hpre : prependZero (deleteMin ω.1) = ω.1 := prependZero_deleteMin_of_zero hω0
    have h321_0 : (PatternPerm.perm321.perm ⟨0, PatternPerm.perm321.size_pos⟩).val ≠ 0 := by
      decide
    have h2143_0 : (PatternPerm.perm2143.perm ⟨0, PatternPerm.perm2143.size_pos⟩).val ≠ 0 := by
      decide
    have h1423 : ω.1.AvoidsPattern (PatternPerm.perm1.directSum PatternPerm.perm312) :=
      perm1423_eq_directSum ▸ hmem.2.2.1 PatternPerm.perm1423 (by simp)
    have h2143 := hmem.2.2.1 PatternPerm.perm2143 (by simp)
    rw [mem_fishburnAvoiding_triple]
    exact ⟨(isFishburn_prependZero_iff _).mp (hpre.symm ▸ hmem.1),
      (avoidsPattern_prependZero_iff_of_perm_zero_ne_zero _ h321_0).mp (hpre.symm ▸ hmem.2.1),
      (avoidsPattern_prependZero_directSum_one_iff _ PatternPerm.perm312).mp (hpre.symm ▸ h1423),
      (avoidsPattern_prependZero_iff_of_perm_zero_ne_zero _ h2143_0).mp (hpre.symm ▸ h2143)⟩⟩
  invFun τ := ⟨prependZero τ.1, by
    have hmem := mem_fishburnAvoiding_triple.mp τ.2
    have h321_0 : (PatternPerm.perm321.perm ⟨0, PatternPerm.perm321.size_pos⟩).val ≠ 0 := by
      decide
    have h2143_0 : (PatternPerm.perm2143.perm ⟨0, PatternPerm.perm2143.size_pos⟩).val ≠ 0 := by
      decide
    rw [mem_fishburnAvoidingPos1]
    refine ⟨(isFishburn_prependZero_iff _).mpr hmem.1,
      (avoidsPattern_prependZero_iff_of_perm_zero_ne_zero _ h321_0).mpr hmem.2.1, ?_,
      Nat.succ_pos m, prependZero_zero τ.1⟩
    intro σ hσ
    rcases List.mem_cons.mp hσ with rfl | hσ'
    · rw [perm1423_eq_directSum]
      exact (avoidsPattern_prependZero_directSum_one_iff _ PatternPerm.perm312).mpr hmem.2.2.1
    · rw [List.mem_singleton.mp hσ']
      exact (avoidsPattern_prependZero_iff_of_perm_zero_ne_zero _ h2143_0).mpr hmem.2.2.2⟩
  left_inv ω := Subtype.ext <| by
    have hω0 : ω.1 0 = 0 := by rcases (mem_fishburnAvoidingPos1.mp ω.2).2.2.2 with ⟨_, h⟩; exact h
    exact prependZero_deleteMin_of_zero hω0
  right_inv τ := Subtype.ext (deleteMin_prependZero τ.1)

private lemma card_fishburnAvoiding_perm321_perm312_perm2143 {m : ℕ} (hm : 1 ≤ m) :
    (fishburnAvoiding m [PatternPerm.perm321, PatternPerm.perm312, PatternPerm.perm2143]).card =
      m := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ r =>
      rw [card_fishburnAvoiding_perm321_eq_add (by omega)
          [PatternPerm.perm312, PatternPerm.perm2143],
        card_fishburnAvoidingPos1_succ_of_perm_zero_ne_zero (r + 1)
          [PatternPerm.perm312, PatternPerm.perm2143] (fun σ hσ ↦ by
            rcases List.mem_cons.mp hσ with rfl | hσ'
            · decide
            · rw [List.mem_singleton.mp hσ']; decide),
        ih (by omega)]
      have hpos2 :
          fishburnAvoidingPos2 (r + 2) [PatternPerm.perm312, PatternPerm.perm2143] =
            {prependTwoOne (1 : Perm (Fin r))} := by
        ext ω
        simp only [Finset.mem_singleton]
        constructor
        · intro hω
          have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega)
            [PatternPerm.perm312, PatternPerm.perm2143] ω).mp hω
          have h312 := (mem_fishburnAvoiding_triple.mp h2.1).2.2.1
          have h1 : ω ⟨1, by omega⟩ = ⟨0, by omega⟩ := h2.2
          have hk_pos := pos_val_head_of_pos2 (by omega) h1
          have hk_eq1 : (ω ⟨0, by omega⟩).val = 1 := by
            by_contra hne
            have hk_ge2 : 2 ≤ (ω ⟨0, by omega⟩).val := by omega
            let p₁ : Fin (r + 2) := ω.symm ⟨1, by omega⟩
            have hp₁_v : (ω p₁).val = 1 := congrArg Fin.val (ω.apply_symm_apply _)
            have hp₁_ge2 : 2 ≤ p₁.val :=
              symm_ge_two_of_pos2 (by omega) h1 (by omega) (by omega) (by omega)
            exact (avoidsPattern_perm312_iff ω).mp h312 ⟨0, by omega⟩ ⟨1, by omega⟩ p₁
              (Fin.lt_def.mpr (show 0 < 1 by omega))
              (Fin.lt_def.mpr (show 1 < p₁.val by omega))
              ⟨Fin.lt_def.mpr (by rw [h1]; dsimp; omega), Fin.lt_def.mpr (by omega)⟩
          exact eq_prependTwoOne_one_of_pos2_perm2143 (by simp) hω hk_eq1
        · rintro rfl
          rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoiding_triple]
          refine ⟨⟨prependTwoOne_one_isFishburn r, prependTwoOne_one_avoids_perm321 r, ?_,
            prependTwoOne_one_avoids_perm2143 r⟩, prependTwoOne_one 1⟩
          exact (avoidsPattern_prependTwoOne_iff_of_perm_head (1 : Perm (Fin r))
            (by decide) (by decide) (by decide)).mpr
            (one_avoidsPattern_of_perm21_le r (by decide))
      rw [hpos2, Finset.card_singleton]

/-- For `2 ≤ n`, `|F_n^{(1)}(321, 1423, 2143)| = n - 1`. -/
theorem prop_1423_2143_1 {n : ℕ} (hn : 2 ≤ n) :
    (fishburnAvoidingPos1 n [PatternPerm.perm1423, PatternPerm.perm2143]).card = n - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcongr := Fintype.card_congr (fishburnAvoidingPos1Perm1423Perm2143Equiv (k + 1))
  rw [Fintype.card_coe, Fintype.card_coe] at hcongr
  rw [show k + 2 = (k + 1) + 1 by omega, hcongr,
    card_fishburnAvoiding_perm321_perm312_perm2143 (by omega : 1 ≤ k + 1)]
  omega

private lemma eq_pos2BinomPerm_of_head_ge_two {m : ℕ} {ω : Perm (Fin (m + 2))}
    (h321 : ω.AvoidsPattern PatternPerm.perm321)
    (h1423 : ω.AvoidsPattern PatternPerm.perm1423)
    (h2143 : ω.AvoidsPattern PatternPerm.perm2143)
    (h1 : ω ⟨1, by omega⟩ = ⟨0, by omega⟩)
    (hk2 : 2 ≤ (ω ⟨0, by omega⟩).val) :
    let u := (ω ⟨0, by omega⟩).val - 2
    let q := ω.symm ⟨u + 1, by have := (ω ⟨0, by omega⟩).isLt; omega⟩
    let v := q.val - 1
    ∃ (huv : u < v) (hvm : v < m + 1), ω = pos2BinomPerm m u v huv hvm := by
  dsimp only
  have hk_lt : (ω ⟨0, by omega⟩).val < m + 2 := (ω ⟨0, by omega⟩).isLt
  set u : ℕ := (ω ⟨0, by omega⟩).val - 2
  have hk_eq : (ω ⟨0, by omega⟩).val = u + 2 := by omega
  have h1_val : (ω ⟨1, by omega⟩).val = 0 := congrArg Fin.val h1
  set q : Fin (m + 2) := ω.symm ⟨(ω ⟨0, by omega⟩).val - 2 + 1, by omega⟩
  have hq_val : (ω q).val = u + 1 := by
    have hv : (ω q).val = (ω ⟨0, by omega⟩).val - 2 + 1 :=
      congrArg Fin.val (ω.apply_symm_apply _)
    omega
  have hlow_mono : ∀ a b : Fin (m + 2),
      1 ≤ (ω a).val → (ω a).val < (ω b).val → (ω b).val ≤ u + 1 → a < b := by
    intro a b ha1 hab hbu
    have hb_ne0 : b ≠ ⟨0, by omega⟩ := fun h ↦ by
      have hbv : (ω b).val = (ω ⟨0, by omega⟩).val := congrArg (fun x ↦ (ω x).val) h
      omega
    have hab_ne : a ≠ b := fun h ↦ by rw [h] at hab; exact lt_irrefl _ hab
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact hlt
    · exfalso
      exact (avoidsPattern_perm321_iff ω).mp h321 ⟨0, by omega⟩ b a
        (Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hb_ne0 (Fin.ext h))) hgt
        ⟨Fin.lt_def.mpr hab, Fin.lt_def.mpr (show (ω b).val < (ω ⟨0, by omega⟩).val by omega)⟩
  have hprefix : ∀ y : ℕ, (hyu : y ≤ u) → (ω ⟨y + 1, by omega⟩).val = y := by
    intro y
    induction y using Nat.strong_induction_on with
    | ind y ih =>
      intro hyu
      cases y with
      | zero => exact h1_val
      | succ z =>
        let p : Fin (m + 2) := ω.symm ⟨z + 1, by omega⟩
        have hp_val : (ω p).val = z + 1 := congrArg Fin.val (ω.apply_symm_apply _)
        have hp_q : p < q := hlow_mono p q (by omega) (by omega) (by omega)
        have hp_ge : z + 2 ≤ p.val := by
          by_contra hlt
          by_cases hp0 : p.val = 0
          · have hpeq : p = ⟨0, by omega⟩ := Fin.ext hp0
            have : (ω p).val = (ω ⟨0, by omega⟩).val := congrArg (fun x ↦ (ω x).val) hpeq
            omega
          · have hz := ih (p.val - 1) (by omega) (by omega)
            have hpeq : (⟨p.val - 1 + 1, by omega⟩ : Fin (m + 2)) = p :=
              Fin.ext (by dsimp; omega)
            rw [hpeq] at hz; omega
        have hp_eq : p.val = z + 2 := by
          by_contra hne
          let x : Fin (m + 2) := ⟨z + 2, by omega⟩
          have hxp : x < p := Fin.lt_def.mpr (by dsimp [x]; omega)
          have hx_ge : u + 3 ≤ (ω x).val := by
            by_contra hlt_x
            by_cases hx_le_z : (ω x).val ≤ z
            · have hz := ih (ω x).val (by omega) (by omega)
              have hxv : (ω x).val + 1 = z + 2 := congrArg Fin.val (ω.injective (Fin.ext hz))
              omega
            · by_cases hx_eq_z1 : (ω x).val = z + 1
              · exact hxp.ne (ω.injective (Fin.ext (hx_eq_z1.trans hp_val.symm)))
              · by_cases hx_le_u : (ω x).val ≤ u
                · exact lt_asymm hxp (hlow_mono p x (by omega) (by omega) (by omega))
                · by_cases hx_eq_u1 : (ω x).val = u + 1
                  · exact (hxp.trans hp_q).ne (ω.injective (Fin.ext (hx_eq_u1.trans hq_val.symm)))
                  · have hx_eq_u2 : (ω x).val = (ω ⟨0, by omega⟩).val := by omega
                    have hxv : z + 2 = 0 := congrArg Fin.val (ω.injective (Fin.ext hx_eq_u2))
                    omega
          exact (avoidsPattern_perm1423_iff ω).mp h1423 ⟨1, by omega⟩ x p q
            (Fin.lt_def.mpr (show 1 < x.val by dsimp [x]; omega)) hxp hp_q
            ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
        have hpeq : (⟨z + 2, by omega⟩ : Fin (m + 2)) = p := Fin.ext hp_eq.symm
        rw [hpeq]; exact hp_val
  have hq_ge : u + 2 ≤ q.val := by
    by_contra hlt
    by_cases hq0 : q.val = 0
    · have hqeq : q = ⟨0, by omega⟩ := Fin.ext hq0
      have : (ω q).val = (ω ⟨0, by omega⟩).val := congrArg (fun x ↦ (ω x).val) hqeq
      omega
    · have hz := hprefix (q.val - 1) (by omega)
      have hqeq : (⟨q.val - 1 + 1, by omega⟩ : Fin (m + 2)) = q := Fin.ext (by dsimp; omega)
      rw [hqeq] at hz; omega
  have huv : u < q.val - 1 := by omega
  have hvm : q.val - 1 < m + 1 := by have := q.isLt; omega
  refine ⟨huv, hvm, ?_⟩
  set τ : Perm (Fin (m + 1)) := deleteAt ω q
  have hτ_eq : τ = baseHeadPerm m u (by omega) := by
    have hτ_low : ∀ x : Fin (m + 1), x.val ≤ u + 1 →
        (τ x).val = if x.val = 0 then u + 1 else x.val - 1 := by
      intro x hxu
      have hsucc : ((ω q).succAbove (τ x)).val = (ω (q.succAbove x)).val :=
        congrArg Fin.val (succAbove_deleteAt ω q x)
      have hqx : q.succAbove x = ⟨x.val, by omega⟩ :=
        Fin.ext (by rw [val_succAbove]; simp [show x.val < q.val by omega])
      rw [val_succAbove, hqx, hq_val] at hsucc
      by_cases hx0 : x.val = 0
      · have h0eq : (⟨x.val, by omega⟩ : Fin (m + 2)) = ⟨0, by omega⟩ := Fin.ext hx0
        rw [h0eq, hk_eq] at hsucc
        simp only [hx0, ↓reduceIte]; split_ifs at hsucc <;> omega
      · have hz := hprefix (x.val - 1) (by omega)
        have hxeq : (⟨x.val - 1 + 1, by omega⟩ : Fin (m + 2)) = ⟨x.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hxeq] at hz; rw [hz] at hsucc
        simp only [hx0, ↓reduceIte]; split_ifs at hsucc <;> omega
    have hτ_hi_ge : ∀ x : Fin (m + 1), u + 2 ≤ x.val → u + 2 ≤ (τ x).val := by
      intro x hxu
      by_contra hlt
      by_cases hval_u1 : (τ x).val = u + 1
      · have h0 : (τ ⟨0, by omega⟩).val = u + 1 := by rw [hτ_low ⟨0, by omega⟩ (by simp)]; simp
        have : x.val = 0 := congrArg Fin.val (τ.injective (Fin.ext (hval_u1.trans h0.symm)))
        omega
      · let y : Fin (m + 1) := ⟨(τ x).val + 1, by omega⟩
        have hy : (τ y).val = (τ x).val := by rw [hτ_low y (by dsimp [y]; omega)]; simp [y]
        have : x.val = (τ x).val + 1 := congrArg Fin.val (τ.injective (Fin.ext hy.symm))
        omega
    have hτ_hi_sm : ∀ a b : Fin (m + 1), u + 2 ≤ a.val → a < b → τ a < τ b := by
      intro a b ha hab
      have hqa_ge : u + 2 ≤ (q.succAbove a).val := by rw [val_succAbove]; split_ifs <;> omega
      have hqb_gt : q.succAbove a < q.succAbove b := (Fin.strictMono_succAbove q) hab
      have hb : u + 2 ≤ b.val := by have : a.val < b.val := hab; omega
      have hωa_ge : u + 3 ≤ (ω (q.succAbove a)).val := by
        have hsucc : ((ω q).succAbove (τ a)).val = (ω (q.succAbove a)).val :=
          congrArg Fin.val (succAbove_deleteAt ω q a)
        have hge := hτ_hi_ge a ha
        rw [val_succAbove, hq_val] at hsucc; split_ifs at hsucc <;> omega
      have hωb_ge : u + 3 ≤ (ω (q.succAbove b)).val := by
        have hsucc : ((ω q).succAbove (τ b)).val = (ω (q.succAbove b)).val :=
          congrArg Fin.val (succAbove_deleteAt ω q b)
        have hge := hτ_hi_ge b hb
        rw [val_succAbove, hq_val] at hsucc; split_ifs at hsucc <;> omega
      have hω_lt : ω (q.succAbove a) < ω (q.succAbove b) := by
        rcases lt_or_gt_of_ne (fun h ↦ hqb_gt.ne (ω.injective h)) with hlt | hgt
        · exact hlt
        · exfalso
          exact (avoidsPattern_perm2143_iff ω).mp h2143 ⟨0, by omega⟩ ⟨1, by omega⟩
            (q.succAbove a) (q.succAbove b)
            (Fin.lt_def.mpr (show 0 < 1 by omega))
            (Fin.lt_def.mpr (show 1 < (q.succAbove a).val by omega)) hqb_gt
            ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), hgt⟩
      rw [← succAbove_deleteAt ω q a, ← succAbove_deleteAt ω q b] at hω_lt
      exact (Fin.strictMono_succAbove (ω q)).lt_iff_lt.mp hω_lt
    let f : Fin (m - 1 - u) → Fin (m - 1 - u) := fun i ↦
      ⟨(τ ⟨i.val + (u + 2), by omega⟩).val - (u + 2), by
        have := (τ ⟨i.val + (u + 2), by omega⟩).isLt
        have := hτ_hi_ge ⟨i.val + (u + 2), by omega⟩ (by dsimp; omega)
        omega⟩
    have hf_sm : StrictMono f := fun i j hij ↦ Fin.lt_def.mpr <| by
      have hi := hτ_hi_ge ⟨i.val + (u + 2), by omega⟩ (by dsimp; omega)
      have hlt : (τ ⟨i.val + (u + 2), by omega⟩).val < (τ ⟨j.val + (u + 2), by omega⟩).val :=
        hτ_hi_sm ⟨i.val + (u + 2), by omega⟩ ⟨j.val + (u + 2), by omega⟩ (by dsimp; omega)
          (Fin.lt_def.mpr (by dsimp; have : i.val < j.val := hij; omega))
      dsimp [f]; omega
    ext x
    rw [baseHeadPerm_val]
    by_cases hxu : x.val ≤ u + 1
    · rw [hτ_low x hxu]
      by_cases hx0 : x.val = 0 <;> simp [hx0, hxu]
    · let i : Fin (m - 1 - u) := ⟨x.val - (u + 2), by have := x.isLt; omega⟩
      have hfeq := congrArg Fin.val (congrFun hf_sm.eq_id i)
      have hidx : (⟨i.val + (u + 2), by omega⟩ : Fin (m + 1)) = x :=
        Fin.ext (by dsimp [i]; omega)
      have hxge := hτ_hi_ge x (by omega)
      dsimp [f, i] at hfeq
      rw [hidx] at hfeq
      simp only [show x.val ≠ 0 by omega, hxu, ↓reduceIte]
      omega
  have hq_eq : q = ⟨q.val - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  have hωq_eq : ω q = ⟨u + 1, by omega⟩ := Fin.ext hq_val
  conv_lhs => rw [← insertAt_deleteAt ω q]
  change insertAt τ q (ω q) = pos2BinomPerm m u (q.val - 1) huv hvm
  rw [hτ_eq]
  dsimp only [pos2BinomPerm]
  congr 1

private lemma sigma_fin_ext {k : ℕ} {a b : Σ v : Fin k, Fin v.val}
    (h1 : a.1.val = b.1.val) (h2 : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨v₁, u₁⟩; rcases b with ⟨v₂, u₂⟩
  have hv : v₁ = v₂ := Fin.ext h1
  subst hv
  exact congrArg (Sigma.mk v₁) (Fin.ext h2)

private def pos2Perm1423Perm2143Equiv (m : ℕ) :
    {ω : Perm (Fin (m + 2)) //
        ω ∈ fishburnAvoidingPos2 (m + 2) [PatternPerm.perm1423, PatternPerm.perm2143]} ≃
      Unit ⊕ Σ v : Fin (m + 1), Fin v.val where
  toFun ω :=
    if hk1 : (ω.1 ⟨0, by omega⟩).val = 1 then
      Sum.inl ()
    else
      have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega)
        [PatternPerm.perm1423, PatternPerm.perm2143] ω.1).mp ω.2
      have h1 : ω.1 ⟨1, by omega⟩ = ⟨0, by omega⟩ := h2.2
      have hk_pos := pos_val_head_of_pos2 (by omega) h1
      have hk2 : 2 ≤ (ω.1 ⟨0, by omega⟩).val := by omega
      let u := (ω.1 ⟨0, by omega⟩).val - 2
      let q := ω.1.symm ⟨u + 1, by have := (ω.1 ⟨0, by omega⟩).isLt; omega⟩
      let v := q.val - 1
      have hmem := mem_fishburnAvoiding_triple.mp h2.1
      have hex := eq_pos2BinomPerm_of_head_ge_two hmem.2.1 hmem.2.2.1 hmem.2.2.2 h1 hk2
      Sum.inr ⟨⟨v, hex.choose_spec.choose⟩, ⟨u, hex.choose⟩⟩
  invFun s :=
    match s with
    | Sum.inl () =>
      ⟨prependTwoOne (1 : Perm (Fin m)), by
        rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoiding_triple]
        refine ⟨⟨prependTwoOne_one_isFishburn m, prependTwoOne_one_avoids_perm321 m, ?_,
          prependTwoOne_one_avoids_perm2143 m⟩, prependTwoOne_one 1⟩
        rw [perm1423_eq_directSum,
          avoidsPattern_prependTwoOne_directSum_one_iff _ (by decide)]
        exact one_avoidsPattern_of_perm21_le m (by decide)⟩
    | Sum.inr ⟨v, u⟩ =>
      ⟨pos2BinomPerm m u.val v.val u.isLt v.isLt, by
        rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoiding_triple]
        have hav := pos2BinomPerm_avoids_perm321_and_perm2143 m u.val v.val u.isLt v.isLt
        exact ⟨⟨pos2BinomPerm_isFishburn m u.val v.val u.isLt v.isLt, hav.1,
          pos2BinomPerm_avoids_perm1423 m u.val v.val u.isLt v.isLt, hav.2⟩,
          Fin.ext (pos2BinomPerm_one m u.val v.val u.isLt v.isLt)⟩⟩
  left_inv ω := Subtype.ext <| by
    dsimp only
    split_ifs with hk1
    · exact (eq_prependTwoOne_one_of_pos2_perm2143 (by simp) ω.2 hk1).symm
    · have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega)
        [PatternPerm.perm1423, PatternPerm.perm2143] ω.1).mp ω.2
      have h1 : ω.1 ⟨1, by omega⟩ = ⟨0, by omega⟩ := h2.2
      have hk_pos := pos_val_head_of_pos2 (by omega) h1
      have hmem := mem_fishburnAvoiding_triple.mp h2.1
      have hex := eq_pos2BinomPerm_of_head_ge_two hmem.2.1 hmem.2.2.1 hmem.2.2.2 h1 (by omega)
      exact hex.choose_spec.choose_spec.symm
  right_inv s := by
    rcases s with ⟨⟩ | ⟨v, u⟩
    · dsimp only
      have h0 : (prependTwoOne (1 : Perm (Fin m)) ⟨0, by omega⟩).val = 1 :=
        congrArg Fin.val (prependTwoOne_zero (1 : Perm (Fin m)))
      rw [dite_eq_left_of_eq_true (eq_true h0)]
    · dsimp only
      let ω := pos2BinomPerm m u.val v.val u.isLt v.isLt
      have h0 : (ω ⟨0, by omega⟩).val = u.val + 2 :=
        pos2BinomPerm_zero m u.val v.val u.isLt v.isLt
      have hk1 : (ω ⟨0, by omega⟩).val ≠ 1 := by omega
      rw [dite_eq_right_of_eq_false (eq_false hk1)]
      congr 1
      have hsymm_val : (ω.symm ⟨(ω ⟨0, by omega⟩).val - 2 + 1,
          by have := (ω ⟨0, by omega⟩).isLt; omega⟩).val = v.val + 1 := by
        have hval_eq : (⟨(ω ⟨0, by omega⟩).val - 2 + 1,
            by have := (ω ⟨0, by omega⟩).isLt; omega⟩ : Fin (m + 2)) =
            ⟨u.val + 1, by have := u.isLt; have := v.isLt; omega⟩ :=
          Fin.ext (by change (ω ⟨0, by omega⟩).val - 2 + 1 = u.val + 1; rw [h0]; omega)
        rw [hval_eq]
        exact congrArg Fin.val (insertAt_symm_self
          (baseHeadPerm m u.val (by have := u.isLt; have := v.isLt; omega))
          ⟨v.val + 1, by have := v.isLt; omega⟩
          ⟨u.val + 1, by have := u.isLt; have := v.isLt; omega⟩)
      refine sigma_fin_ext ?_ ?_
      · dsimp only; rw [hsymm_val]; omega
      · dsimp only; rw [h0]; omega

/-- For `2 ≤ n`, `|F_n^{(2)}(321, 1423, 2143)| = (n - 1).choose 2 + 1`. -/
theorem prop_1423_2143_2 {n : ℕ} (hn : 2 ≤ n) :
    (fishburnAvoidingPos2 n [PatternPerm.perm1423, PatternPerm.perm2143]).card =
      (n - 1).choose 2 + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcongr := Fintype.card_congr (pos2Perm1423Perm2143Equiv m)
  rw [Fintype.card_coe, Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma] at hcongr
  simp only [Fintype.card_fin] at hcongr
  rw [sum_fin_val_eq_choose_two (m + 1)] at hcongr
  rw [hcongr, show m + 2 - 1 = m + 1 by omega, add_comm]

/-- For all `n : ℕ`, `|F_n(321, 1423, 2143)| = n.choose 2 + 1`. -/
theorem thm_1423_2143 (n : ℕ) :
    (fishburnAvoiding n [PatternPerm.perm321, PatternPerm.perm1423, PatternPerm.perm2143]).card =
      n.choose 2 + 1 := by
  match n with
  | 0 => decide
  | 1 => decide
  | m + 2 =>
    have hge : 2 ≤ m + 2 := by omega
    rw [card_fishburnAvoiding_perm321_eq_add (by omega)
        [PatternPerm.perm1423, PatternPerm.perm2143],
      prop_1423_2143_1 hge, prop_1423_2143_2 hge,
      show m + 2 - 1 = m + 1 by omega,
      Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
    omega

end Subsection3_1

section Subsection3_2

/-- For all `n : ℕ`, `|F_n(321, 3142, 2143)| = n.choose 2 + 1`. -/
theorem thm_3142_2143 (n : ℕ) :
    (fishburnAvoiding n [PatternPerm.perm321, PatternPerm.perm3142, PatternPerm.perm2143]).card =
      n.choose 2 + 1 := by
  rw [fishburnAvoiding_perm321_perm3142_perm2143_eq n]
  exact card_avoids_perm231_perm321_perm2143 n

end Subsection3_2

section NonVacuityWitnesses

/-- Concrete `Fin 4` evaluation witnesses verifying Subsections 3.1 and 3.2 at `n = 4`. -/
theorem binom_first_witnesses :
    (fishburnAvoidingPos1 4 [PatternPerm.perm1423, PatternPerm.perm2143]).card = 3 ∧
      (fishburnAvoidingPos2 4 [PatternPerm.perm1423, PatternPerm.perm2143]).card = 4 ∧
      (fishburnAvoiding 4
        [PatternPerm.perm321, PatternPerm.perm1423, PatternPerm.perm2143]).card = 7 ∧
      (fishburnAvoiding 4
        [PatternPerm.perm321, PatternPerm.perm3142, PatternPerm.perm2143]).card = 7 := by
  decide

end NonVacuityWitnesses

end Papers.arxiv_2302_13767
