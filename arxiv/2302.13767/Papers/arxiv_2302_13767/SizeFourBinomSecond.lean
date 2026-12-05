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

/-!
# Binomial Enumerations of `F_n(321, 2143, 3124)` and `F_n(321, 2143, 4123)`

Formalization of Subsections 3.3 and 3.4 from Yujie Du and Philip B. Zhang, *On enumeration of
pattern-avoiding Fishburn permutations* (`arXiv:2302.13767v1`, staged in
`Fishburn.tex`), proving under standard Lean axioms that
`|F_n(321, σ₁, σ₂)| = n.choose 2 + 1` for all `n : ℕ` for `(2143, 3124)` and `(2143, 4123)`:

- **Subsection 3.3 (`F_n(321, 2143, 3124)`)**: `prop_2143_3124_p2` and `thm_2143_3124`.
- **Subsection 3.4 (`F_n(321, 2143, 4123)`)**: `prop_2143_4123_2` and `thm_2143_4123`.

## Main declarations

- `Papers.arxiv_2302_13767.prop_2143_3124_p2`: `|F_n^{(2)}(321, 2143, 3124)| = n - 1` (`2 ≤ n`).
- `Papers.arxiv_2302_13767.thm_2143_3124`: `|F_n(321, 2143, 3124)| = n.choose 2 + 1`.
- `Papers.arxiv_2302_13767.prop_2143_4123_2`: `|F_n^{(2)}(321, 2143, 4123)| = n - 1` (`2 ≤ n`).
- `Papers.arxiv_2302_13767.thm_2143_4123`: `|F_n(321, 2143, 4123)| = n.choose 2 + 1`.
- `Papers.arxiv_2302_13767.binom_second_witnesses`: concrete `Fin 4` evaluation witnesses.

## Source correspondence

- `Fishburn.tex` (`arXiv:2302.13767v1`):
  - Subsection 3.3: Proposition  (line 562, `prop_2143_3124_p2`),
    Theorem  (line 558, `thm_2143_3124`).
  - Subsection 3.4: Proposition  (line 611, `prop_2143_4123_2`),
    Theorem  (line 607, `thm_2143_4123`).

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

private lemma card_filter_eq_add_of_dichotomy {α : Type*} (S : Finset α)
    (f : α → ℕ) (a b : ℕ) (hab : a ≠ b) (hmem : ∀ x ∈ S, f x = a ∨ f x = b) :
    S.card = (S.filter fun x ↦ f x = a).card + (S.filter fun x ↦ f x = b).card := by
  classical
  have hunion : S = (S.filter fun x ↦ f x = a) ∪ (S.filter fun x ↦ f x = b) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hx ↦ (hmem x hx).elim (fun ha ↦ Or.inl ⟨hx, ha⟩) (fun hb ↦ Or.inr ⟨hx, hb⟩),
      fun h ↦ h.elim (fun ha ↦ ha.1) (fun hb ↦ hb.1)⟩
  have hdisj : Disjoint (S.filter fun x ↦ f x = a) (S.filter fun x ↦ f x = b) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  conv_lhs => rw [hunion]
  rw [Finset.card_union_of_disjoint hdisj]

private lemma card_filter_eq_one_of_eq {α : Type*} (S : Finset α)
    (P : α → Prop) [DecidablePred P] (ω₀ : α)
    (hmem : ω₀ ∈ S) (hP : P ω₀) (huniq : ∀ ω ∈ S, P ω → ω = ω₀) :
    (S.filter P).card = 1 := by
  have heq : S.filter P = {ω₀} := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hS, hPω⟩ ↦ huniq ω hS hPω, fun h ↦ h ▸ ⟨hmem, hP⟩⟩
  rw [heq, Finset.card_singleton]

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

private lemma card_fishburnAvoiding_eq_choose_two_add_one_of_pos2 (pats : List PatternPerm)
    (hc0 : (fishburnAvoiding 0 (PatternPerm.perm321 :: pats)).card = 1)
    (hc1 : (fishburnAvoiding 1 (PatternPerm.perm321 :: pats)).card = 1)
    (h0 : ∀ σ ∈ pats, (σ.perm ⟨0, σ.size_pos⟩).val ≠ 0)
    (hpos2 : ∀ {n : ℕ}, 2 ≤ n → (fishburnAvoidingPos2 n pats).card = n - 1) (n : ℕ) :
    (fishburnAvoiding n (PatternPerm.perm321 :: pats)).card = n.choose 2 + 1 := by
  induction n with
  | zero => exact hc0
  | succ m ih =>
    cases m with
    | zero => exact hc1
    | succ k =>
      rw [card_fishburnAvoiding_perm321_eq_add (by omega) pats,
        card_fishburnAvoidingPos1_succ_of_perm_zero_ne_zero (k + 1) pats h0,
        ih, hpos2 (by omega : 2 ≤ k + 2),
        Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
      omega

end LocalHelpers

section Subsection3_3

private def pos2Perm3124Fun (m : ℕ) (t : Fin (m + 1)) (x : Fin (m + 2)) : Fin (m + 2) :=
  if _ : x.val = 0 then ⟨t.val + 1, by have := t.isLt; omega⟩
  else if _ : x.val = 1 then ⟨0, by omega⟩
  else if _ : x.val ≤ m + 1 - t.val then ⟨x.val + t.val, by have := t.isLt; omega⟩
  else ⟨x.val - (m + 1 - t.val), by have := x.isLt; have := t.isLt; omega⟩

private def pos2Perm3124InvFun (m : ℕ) (t : Fin (m + 1)) (y : Fin (m + 2)) : Fin (m + 2) :=
  if _ : y.val = 0 then ⟨1, by omega⟩
  else if _ : y.val ≤ t.val then ⟨y.val + (m + 1 - t.val), by have := t.isLt; omega⟩
  else if _ : y.val = t.val + 1 then ⟨0, by omega⟩
  else ⟨y.val - t.val, by have := y.isLt; omega⟩

private lemma pos2Perm3124Fun_val (m : ℕ) (t : Fin (m + 1)) (x : Fin (m + 2)) :
    (pos2Perm3124Fun m t x).val =
      if x.val = 0 then t.val + 1
      else if x.val = 1 then 0
      else if x.val ≤ m + 1 - t.val then x.val + t.val
      else x.val - (m + 1 - t.val) := by
  dsimp only [pos2Perm3124Fun]; split_ifs <;> rfl

private lemma pos2Perm3124InvFun_val (m : ℕ) (t : Fin (m + 1)) (y : Fin (m + 2)) :
    (pos2Perm3124InvFun m t y).val =
      if y.val = 0 then 1
      else if y.val ≤ t.val then y.val + (m + 1 - t.val)
      else if y.val = t.val + 1 then 0
      else y.val - t.val := by
  dsimp only [pos2Perm3124InvFun]; split_ifs <;> rfl

private def pos2Perm3124 (m : ℕ) (t : Fin (m + 1)) : Perm (Fin (m + 2)) where
  toFun := pos2Perm3124Fun m t
  invFun := pos2Perm3124InvFun m t
  left_inv x := Fin.ext <| by
    have := x.isLt; have := t.isLt
    rw [pos2Perm3124InvFun_val]
    by_cases hx0 : x.val = 0
    · have hf : (pos2Perm3124Fun m t x).val = t.val + 1 := by
        rw [pos2Perm3124Fun_val]; simp [hx0]
      rw [hf, hx0]; split_ifs <;> omega
    · by_cases hx1 : x.val = 1
      · have hf : (pos2Perm3124Fun m t x).val = 0 := by rw [pos2Perm3124Fun_val]; simp [hx1]
        rw [hf, hx1]; simp
      · by_cases hxu : x.val ≤ m + 1 - t.val
        · have hf : (pos2Perm3124Fun m t x).val = x.val + t.val := by
            rw [pos2Perm3124Fun_val]; simp [hx0, hx1, hxu]
          rw [hf]; split_ifs <;> omega
        · have hf : (pos2Perm3124Fun m t x).val = x.val - (m + 1 - t.val) := by
            rw [pos2Perm3124Fun_val]; simp [hx0, hx1, hxu]
          rw [hf]; split_ifs <;> omega
  right_inv y := Fin.ext <| by
    have := y.isLt; have := t.isLt
    rw [pos2Perm3124Fun_val]
    by_cases hy0 : y.val = 0
    · have hf : (pos2Perm3124InvFun m t y).val = 1 := by rw [pos2Perm3124InvFun_val]; simp [hy0]
      rw [hf, hy0]; simp
    · by_cases hyt : y.val ≤ t.val
      · have hf : (pos2Perm3124InvFun m t y).val = y.val + (m + 1 - t.val) := by
          rw [pos2Perm3124InvFun_val]; simp [hy0, hyt]
        rw [hf]; split_ifs <;> omega
      · by_cases hyeq : y.val = t.val + 1
        · have hf : (pos2Perm3124InvFun m t y).val = 0 := by
            rw [pos2Perm3124InvFun_val]; simp [hyeq]
          rw [hf, hyeq]; simp
        · have hf : (pos2Perm3124InvFun m t y).val = y.val - t.val := by
            rw [pos2Perm3124InvFun_val]; simp [hy0, hyt, hyeq]
          rw [hf]; split_ifs <;> omega

private lemma pos2Perm3124_val (m : ℕ) (t : Fin (m + 1)) (x : Fin (m + 2)) :
    (pos2Perm3124 m t x).val =
      if x.val = 0 then t.val + 1
      else if x.val = 1 then 0
      else if x.val ≤ m + 1 - t.val then x.val + t.val
      else x.val - (m + 1 - t.val) :=
  pos2Perm3124Fun_val m t x

private lemma pos2Perm3124_zero (m : ℕ) (t : Fin (m + 1)) :
    (pos2Perm3124 m t ⟨0, by omega⟩).val = t.val + 1 := by rw [pos2Perm3124_val]; simp

private lemma pos2Perm3124_one (m : ℕ) (t : Fin (m + 1)) :
    (pos2Perm3124 m t ⟨1, by omega⟩).val = 0 := by rw [pos2Perm3124_val]; simp

private lemma pos2Perm3124_isFishburn (m : ℕ) (t : Fin (m + 1)) :
    (pos2Perm3124 m t).IsFishburn := by
  refine isFishburn_of_pred_pos_lt _ fun i k hik hikv hpos ↦ ?_
  have hi_lt := i.isLt; have hk_lt := k.isLt; have ht_lt := t.isLt
  have hikv' : (pos2Perm3124 m t i).val < (pos2Perm3124 m t k).val := hikv
  rw [pos2Perm3124_val] at hpos hikv'
  rw [pos2Perm3124_val (x := k)] at hikv'
  have hi_ge2 : 2 ≤ i.val := by split_ifs at hpos hikv' <;> omega
  by_cases hi2_up : i.val = 2 ∧ 2 ≤ m + 1 - t.val
  · refine ⟨⟨0, by omega⟩, Fin.lt_def.mpr (show 0 < k.val by omega), ?_⟩
    rw [pos2Perm3124_zero, pos2Perm3124_val]; split_ifs <;> omega
  · by_cases hi_first : i.val = m + 2 - t.val
    · refine ⟨⟨1, by omega⟩, Fin.lt_def.mpr (show 1 < k.val by omega), ?_⟩
      rw [pos2Perm3124_one, pos2Perm3124_val]; split_ifs <;> omega
    · refine ⟨⟨i.val - 1, by omega⟩, Fin.lt_def.mpr (show i.val - 1 < k.val by omega), ?_⟩
      rw [pos2Perm3124_val, pos2Perm3124_val]; dsimp; split_ifs <;> omega

private lemma pos2Perm3124_threshold_strictMono (m : ℕ) (t : Fin (m + 1)) :
    (∀ a b : Fin (m + 2), a < b →
        (pos2Perm3124 m t a).val < t.val + 1 →
        (pos2Perm3124 m t b).val < t.val + 1 →
        pos2Perm3124 m t a < pos2Perm3124 m t b) ∧
      (∀ a b : Fin (m + 2), a < b →
        t.val + 1 ≤ (pos2Perm3124 m t a).val →
        t.val + 1 ≤ (pos2Perm3124 m t b).val →
        pos2Perm3124 m t a < pos2Perm3124 m t b) := by
  have ht := t.isLt
  constructor
  · intro a b hab ha hb
    have hab' : a.val < b.val := hab
    have hb_lt := b.isLt
    rw [Fin.lt_def, pos2Perm3124_val, pos2Perm3124_val]
    rw [pos2Perm3124_val] at ha hb
    split_ifs at ha hb ⊢ <;> omega
  · intro a b hab ha hb
    have hab' : a.val < b.val := hab
    have hb_lt := b.isLt
    rw [Fin.lt_def, pos2Perm3124_val, pos2Perm3124_val]
    rw [pos2Perm3124_val] at ha hb
    split_ifs at ha hb ⊢ <;> omega

private lemma pos2Perm3124_avoids_perm321_and_perm2143 (m : ℕ) (t : Fin (m + 1)) :
    (pos2Perm3124 m t).AvoidsPattern PatternPerm.perm321 ∧
      (pos2Perm3124 m t).AvoidsPattern PatternPerm.perm2143 := by
  obtain ⟨hlo, hhi⟩ := pos2Perm3124_threshold_strictMono m t
  exact avoids_perm321_and_perm2143_of_threshold_strictMono _ (t.val + 1) hlo hhi

private lemma pos2Perm3124_avoids_perm3124 (m : ℕ) (t : Fin (m + 1)) :
    (pos2Perm3124 m t).AvoidsPattern PatternPerm.perm3124 := by
  obtain ⟨hlo, hhi⟩ := pos2Perm3124_threshold_strictMono m t
  have ht := t.isLt
  rw [avoidsPattern_perm3124_iff]
  intro i j k l hij hjk hkl ⟨_, hki_v, hil_v⟩
  have hinv := inversion_split_of_threshold_strictMono hlo hhi (hij.trans hjk) hki_v
  have hl_ge : t.val + 2 ≤ (pos2Perm3124 m t l).val := by
    have : (pos2Perm3124 m t i).val < (pos2Perm3124 m t l).val := hil_v
    omega
  have hl_pos : l.val ≤ m + 1 - t.val := by
    have hl_lt := l.isLt
    rw [pos2Perm3124_val] at hl_ge
    split_ifs at hl_ge <;> omega
  have hk_pos : 2 ≤ k.val ∧ k.val ≤ m + 1 - t.val := by
    have hij' : i.val < j.val := hij
    have hjk' : j.val < k.val := hjk
    have hkl' : k.val < l.val := hkl
    omega
  have hk_val : (pos2Perm3124 m t k).val = k.val + t.val := by
    rw [pos2Perm3124_val]
    simp [show k.val ≠ 0 by omega, show k.val ≠ 1 by omega, hk_pos.2]
  omega

private lemma eq_pos2Perm3124_of_mem {m : ℕ} {ω : Perm (Fin (m + 2))}
    (hω : ω ∈ fishburnAvoidingPos2 (m + 2) [PatternPerm.perm2143, PatternPerm.perm3124])
    (hk_pos : 1 ≤ (ω ⟨0, by omega⟩).val) :
    ω = pos2Perm3124 m ⟨(ω ⟨0, by omega⟩).val - 1,
      by have := (ω ⟨0, by omega⟩).isLt; omega⟩ := by
  have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega)
    [PatternPerm.perm2143, PatternPerm.perm3124] ω).mp hω
  have h1 : ω ⟨1, by omega⟩ = ⟨0, by omega⟩ := h2.2
  have h1_val : (ω ⟨1, by omega⟩).val = 0 := congrArg Fin.val h1
  rcases mem_fishburnAvoiding_triple.mp h2.1 with ⟨_, h321, h2143, h3124⟩
  let t : Fin (m + 1) := ⟨(ω ⟨0, by omega⟩).val - 1,
    by have := (ω ⟨0, by omega⟩).isLt; omega⟩
  have hk_eq : (ω ⟨0, by omega⟩).val = t.val + 1 := by change _ = _ - 1 + 1; omega
  have htail_ne : ∀ x : Fin (m + 2), 2 ≤ x.val →
      (ω x).val ≠ 0 ∧ (ω x).val ≠ t.val + 1 := by
    intro x hx2
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have : x.val = 1 := congrArg Fin.val (ω.injective (Fin.ext (h.trans h1_val.symm))); omega
    · have : x.val = 0 := congrArg Fin.val (ω.injective (Fin.ext (h.trans hk_eq.symm))); omega
  let score : ℕ → ℕ := fun y ↦
    if t.val + 2 ≤ y then y - (t.val + 2) else (m - t.val) + (y - 1)
  let g : Fin m → Fin m := fun i ↦
    ⟨score (ω ⟨i.val + 2, by omega⟩).val, by
      have hv_lt := (ω ⟨i.val + 2, by omega⟩).isLt
      have hne := htail_ne ⟨i.val + 2, by omega⟩ (by dsimp; omega)
      have ht := t.isLt
      dsimp [score]; split_ifs <;> omega⟩
  have hg_sm : StrictMono g := fun i j hij ↦ Fin.lt_def.mpr <| by
    let a : Fin (m + 2) := ⟨i.val + 2, by omega⟩
    let b : Fin (m + 2) := ⟨j.val + 2, by omega⟩
    have hab : a < b := Fin.lt_def.mpr (by dsimp [a, b]; have : i.val < j.val := hij; omega)
    have hna := htail_ne a (by dsimp [a]; omega)
    have hnb := htail_ne b (by dsimp [b]; omega)
    have hva_lt := (ω a).isLt
    have hvb_lt := (ω b).isLt
    have ht := t.isLt
    change score (ω a).val < score (ω b).val
    dsimp [score]
    by_cases ha_hi : t.val + 2 ≤ (ω a).val <;> by_cases hb_hi : t.val + 2 ≤ (ω b).val
    · have hlt : (ω a).val < (ω b).val := by
        rcases lt_or_gt_of_ne (fun h ↦ hab.ne (ω.injective (Fin.ext h))) with h | h
        · exact h
        · exfalso
          exact (avoidsPattern_perm2143_iff ω).mp h2143 ⟨0, by omega⟩ ⟨1, by omega⟩ a b
            (Fin.lt_def.mpr (show 0 < 1 by omega))
            (Fin.lt_def.mpr (show 1 < a.val by dsimp [a]; omega)) hab
            ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr h⟩
      simp only [ha_hi, hb_hi, ↓reduceIte]; omega
    · simp only [ha_hi, hb_hi, ↓reduceIte]; omega
    · exfalso
      exact (avoidsPattern_perm3124_iff ω).mp h3124 ⟨0, by omega⟩ ⟨1, by omega⟩ a b
        (Fin.lt_def.mpr (show 0 < 1 by omega))
        (Fin.lt_def.mpr (show 1 < a.val by dsimp [a]; omega)) hab
        ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
    · have hlt : (ω a).val < (ω b).val := by
        rcases lt_or_gt_of_ne (fun h ↦ hab.ne (ω.injective (Fin.ext h))) with h | h
        · exact h
        · exfalso
          exact (avoidsPattern_perm321_iff ω).mp h321 ⟨0, by omega⟩ a b
            (Fin.lt_def.mpr (show 0 < a.val by dsimp [a]; omega)) hab
            ⟨Fin.lt_def.mpr h, Fin.lt_def.mpr (by omega)⟩
      simp only [ha_hi, hb_hi, ↓reduceIte]; omega
  ext x
  rw [pos2Perm3124_val]
  by_cases hx0 : x.val = 0
  · have hxeq : x = ⟨0, by omega⟩ := Fin.ext hx0
    simp only [hx0, ↓reduceIte]
    exact (congrArg (fun z ↦ (ω z).val) hxeq).trans hk_eq
  · by_cases hx1 : x.val = 1
    · have hxeq : x = ⟨1, by omega⟩ := Fin.ext hx1
      simp only [hx1, ↓reduceIte]
      exact (congrArg (fun z ↦ (ω z).val) hxeq).trans h1_val
    · have hx_lt := x.isLt; have ht := t.isLt
      let i : Fin m := ⟨x.val - 2, by omega⟩
      have hgeq := congrArg Fin.val (congrFun hg_sm.eq_id i)
      have hidx : (⟨i.val + 2, by omega⟩ : Fin (m + 2)) = x := Fin.ext (by dsimp [i]; omega)
      have hnx := htail_ne x (by omega)
      have hvx_lt := (ω x).isLt
      dsimp [g, score, i] at hgeq
      rw [hidx] at hgeq
      change (ω x).val = if x.val = 0 then t.val + 1 else if x.val = 1 then 0
        else if x.val ≤ m + 1 - t.val then x.val + t.val else x.val - (m + 1 - t.val)
      split_ifs at hgeq ⊢ <;> omega

private def pos2Perm2143Perm3124Equiv (m : ℕ) :
    {ω : Perm (Fin (m + 2)) //
        ω ∈ fishburnAvoidingPos2 (m + 2) [PatternPerm.perm2143, PatternPerm.perm3124]} ≃
      Fin (m + 1) where
  toFun ω := ⟨(ω.1 ⟨0, by omega⟩).val - 1, by have := (ω.1 ⟨0, by omega⟩).isLt; omega⟩
  invFun t := ⟨pos2Perm3124 m t, by
    rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoiding_triple]
    have hav := pos2Perm3124_avoids_perm321_and_perm2143 m t
    exact ⟨⟨pos2Perm3124_isFishburn m t, hav.1, hav.2, pos2Perm3124_avoids_perm3124 m t⟩,
      Fin.ext (pos2Perm3124_one m t)⟩⟩
  left_inv ω := Subtype.ext <| by
    have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega)
      [PatternPerm.perm2143, PatternPerm.perm3124] ω.1).mp ω.2
    have h1 : ω.1 ⟨1, by omega⟩ = ⟨0, by omega⟩ := h2.2
    exact (eq_pos2Perm3124_of_mem ω.2 (pos_val_head_of_pos2 (by omega) h1)).symm
  right_inv t := Fin.ext <| by
    change (pos2Perm3124 m t ⟨0, by omega⟩).val - 1 = t.val
    rw [pos2Perm3124_zero]; omega

/-- For `2 ≤ n`, `|F_n^{(2)}(321, 2143, 3124)| = n - 1`. -/
theorem prop_2143_3124_p2 {n : ℕ} (hn : 2 ≤ n) :
    (fishburnAvoidingPos2 n [PatternPerm.perm2143, PatternPerm.perm3124]).card = n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcongr := Fintype.card_congr (pos2Perm2143Perm3124Equiv m)
  rw [Fintype.card_coe, Fintype.card_fin] at hcongr
  rw [hcongr]; omega

/-- For all `n : ℕ`, `|F_n(321, 2143, 3124)| = n.choose 2 + 1`. -/
theorem thm_2143_3124 (n : ℕ) :
    (fishburnAvoiding n [PatternPerm.perm321, PatternPerm.perm2143, PatternPerm.perm3124]).card =
      n.choose 2 + 1 :=
  card_fishburnAvoiding_eq_choose_two_add_one_of_pos2
    [PatternPerm.perm2143, PatternPerm.perm3124] (by decide) (by decide)
    (fun σ hσ ↦ by
      rcases List.mem_cons.mp hσ with rfl | hσ'
      · decide
      · rw [List.mem_singleton.mp hσ']; decide)
    prop_2143_3124_p2 n

end Subsection3_3

section Subsection3_4

private lemma val_zero_eq_one_or_two_of_perm321_perm4123 {n : ℕ} (hn : 1 < n)
    {ω : Perm (Fin n)} (h321 : ω.AvoidsPattern PatternPerm.perm321)
    (h4123 : ω.AvoidsPattern PatternPerm.perm4123)
    (h1 : ω ⟨1, hn⟩ = ⟨0, Nat.zero_lt_of_lt hn⟩) :
    (ω ⟨0, Nat.zero_lt_of_lt hn⟩).val = 1 ∨ (ω ⟨0, Nat.zero_lt_of_lt hn⟩).val = 2 := by
  have hk_pos := pos_val_head_of_pos2 hn h1
  by_contra hnot
  have hk3 : 3 ≤ (ω ⟨0, Nat.zero_lt_of_lt hn⟩).val := by omega
  have hk_lt : (ω ⟨0, Nat.zero_lt_of_lt hn⟩).val < n := (ω ⟨0, Nat.zero_lt_of_lt hn⟩).isLt
  let p₁ : Fin n := ω.symm ⟨1, by omega⟩
  let p₂ : Fin n := ω.symm ⟨2, by omega⟩
  have hp₁_val : (ω p₁).val = 1 := congrArg Fin.val (ω.apply_symm_apply _)
  have hp₂_val : (ω p₂).val = 2 := congrArg Fin.val (ω.apply_symm_apply _)
  have hp₁_ge2 : 2 ≤ p₁.val := symm_ge_two_of_pos2 hn h1 (by omega) (by omega) (by omega)
  have hp₂_ge2 : 2 ≤ p₂.val := symm_ge_two_of_pos2 hn h1 (by omega) (by omega) (by omega)
  have hp₁₂_ne : p₁ ≠ p₂ := fun h ↦ by
    have := congrArg (fun x ↦ (ω x).val) h; omega
  have hp₁₂ : p₁ < p₂ := by
    rcases lt_or_gt_of_ne hp₁₂_ne with hlt | hgt
    · exact hlt
    · exfalso
      exact (avoidsPattern_perm321_iff ω).mp h321 ⟨0, Nat.zero_lt_of_lt hn⟩ p₂ p₁
        (Fin.lt_def.mpr (by dsimp; omega)) hgt
        ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  exact (avoidsPattern_perm4123_iff ω).mp h4123 ⟨0, Nat.zero_lt_of_lt hn⟩ ⟨1, hn⟩ p₁ p₂
    (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) hp₁₂
    ⟨Fin.lt_def.mpr (by rw [h1]; dsimp; omega), Fin.lt_def.mpr (by omega),
      Fin.lt_def.mpr (by omega)⟩

private lemma val_prependTwoOne_one {k : ℕ} (i : Fin (k + 2)) :
    (prependTwoOne (1 : Perm (Fin k)) i).val =
      if i.val = 0 then 1 else if i.val = 1 then 0 else i.val := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i' =>
    cases i' using Fin.cases with
    | zero => rfl
    | succ j => rw [prependTwoOne_succ_succ]; simp

private def pos2Perm4123HeadTwo (m : ℕ) (t : Fin (m + 2)) : Perm (Fin (m + 4)) :=
  insertAt (prependTwoOne (1 : Perm (Fin (m + 1))))
    ⟨t.val + 2, by have := t.isLt; omega⟩ ⟨1, by omega⟩

private lemma pos2Perm4123HeadTwo_val (m : ℕ) (t : Fin (m + 2)) (x : Fin (m + 4)) :
    (pos2Perm4123HeadTwo m t x).val =
      if x.val = 0 then 2
      else if x.val = 1 then 0
      else if x.val < t.val + 2 then x.val + 1
      else if x.val = t.val + 2 then 1
      else x.val := by
  have ht := t.isLt
  dsimp only [pos2Perm4123HeadTwo]
  let q : Fin (m + 4) := ⟨t.val + 2, by omega⟩
  have hw_val : (⟨1, by omega⟩ : Fin (m + 4)).val = 1 := rfl
  by_cases hxq_eq : x.val = t.val + 2
  · have hx : x = q := Fin.ext hxq_eq
    conv_lhs => rw [hx, insertAt_apply_self]
    rw [hw_val]; split_ifs <;> omega
  · by_cases hxq_lt : x.val < t.val + 2
    · let i : Fin (m + 3) := ⟨x.val, by omega⟩
      have hx : x = q.succAbove i :=
        Fin.ext (by rw [val_succAbove]; dsimp [i, q]; simp [hxq_lt])
      conv_lhs => rw [hx, insertAt_apply_succAbove]
      rw [val_succAbove, hw_val, val_prependTwoOne_one]
      dsimp [i]; split_ifs <;> omega
    · let i : Fin (m + 3) := ⟨x.val - 1, by have := x.isLt; omega⟩
      have hx : x = q.succAbove i := Fin.ext <| by
        rw [val_succAbove]; dsimp [i, q]; split_ifs <;> omega
      conv_lhs => rw [hx, insertAt_apply_succAbove]
      rw [val_succAbove, hw_val, val_prependTwoOne_one]
      dsimp [i]; split_ifs <;> omega

private lemma pos2Perm4123HeadTwo_zero (m : ℕ) (t : Fin (m + 2)) :
    (pos2Perm4123HeadTwo m t ⟨0, by omega⟩).val = 2 := by rw [pos2Perm4123HeadTwo_val]; simp

private lemma pos2Perm4123HeadTwo_one (m : ℕ) (t : Fin (m + 2)) :
    (pos2Perm4123HeadTwo m t ⟨1, by omega⟩).val = 0 := by rw [pos2Perm4123HeadTwo_val]; simp

private lemma pos2Perm4123HeadTwo_isFishburn (m : ℕ) (t : Fin (m + 2)) :
    (pos2Perm4123HeadTwo m t).IsFishburn := by
  refine isFishburn_of_pred_pos_lt _ fun i k hik hikv hpos ↦ ?_
  have hi_lt := i.isLt; have hk_lt := k.isLt; have ht_lt := t.isLt
  have hikv' : (pos2Perm4123HeadTwo m t i).val < (pos2Perm4123HeadTwo m t k).val := hikv
  rw [pos2Perm4123HeadTwo_val] at hpos hikv'
  rw [pos2Perm4123HeadTwo_val (x := k)] at hikv'
  have hi_ge2 : 2 ≤ i.val := by split_ifs at hpos hikv' <;> omega
  by_cases hi_t2 : i.val = t.val + 2
  · refine ⟨⟨1, by omega⟩, Fin.lt_def.mpr (show 1 < k.val by omega), ?_⟩
    rw [pos2Perm4123HeadTwo_one, pos2Perm4123HeadTwo_val]; split_ifs <;> omega
  · by_cases hi_2 : i.val = 2
    · refine ⟨⟨0, by omega⟩, Fin.lt_def.mpr (show 0 < k.val by omega), ?_⟩
      rw [pos2Perm4123HeadTwo_zero, pos2Perm4123HeadTwo_val]; split_ifs <;> omega
    · by_cases hi_t3 : i.val = t.val + 3
      · by_cases ht0 : t.val = 0
        · refine ⟨⟨0, by omega⟩, Fin.lt_def.mpr (show 0 < k.val by omega), ?_⟩
          rw [pos2Perm4123HeadTwo_zero, pos2Perm4123HeadTwo_val]; split_ifs <;> omega
        · refine ⟨⟨t.val + 1, by omega⟩, Fin.lt_def.mpr (show t.val + 1 < k.val by omega), ?_⟩
          rw [pos2Perm4123HeadTwo_val, pos2Perm4123HeadTwo_val]; dsimp; split_ifs <;> omega
      · refine ⟨⟨i.val - 1, by omega⟩, Fin.lt_def.mpr (show i.val - 1 < k.val by omega), ?_⟩
        rw [pos2Perm4123HeadTwo_val, pos2Perm4123HeadTwo_val]; dsimp; split_ifs <;> omega

private lemma pos2Perm4123HeadTwo_threshold_strictMono (m : ℕ) (t : Fin (m + 2)) :
    (∀ a b : Fin (m + 4), a < b →
        (pos2Perm4123HeadTwo m t a).val < 2 →
        (pos2Perm4123HeadTwo m t b).val < 2 →
        pos2Perm4123HeadTwo m t a < pos2Perm4123HeadTwo m t b) ∧
      (∀ a b : Fin (m + 4), a < b →
        2 ≤ (pos2Perm4123HeadTwo m t a).val →
        2 ≤ (pos2Perm4123HeadTwo m t b).val →
        pos2Perm4123HeadTwo m t a < pos2Perm4123HeadTwo m t b) := by
  constructor
  · intro a b hab ha hb
    have hab' : a.val < b.val := hab
    rw [Fin.lt_def, pos2Perm4123HeadTwo_val, pos2Perm4123HeadTwo_val]
    rw [pos2Perm4123HeadTwo_val] at ha hb
    split_ifs at ha hb ⊢ <;> omega
  · intro a b hab ha hb
    have hab' : a.val < b.val := hab
    rw [Fin.lt_def, pos2Perm4123HeadTwo_val, pos2Perm4123HeadTwo_val]
    rw [pos2Perm4123HeadTwo_val] at ha hb
    split_ifs at ha hb ⊢ <;> omega

private lemma pos2Perm4123HeadTwo_avoids (m : ℕ) (t : Fin (m + 2)) :
    (pos2Perm4123HeadTwo m t).AvoidsPattern PatternPerm.perm321 ∧
      (pos2Perm4123HeadTwo m t).AvoidsPattern PatternPerm.perm2143 ∧
      (pos2Perm4123HeadTwo m t).AvoidsPattern PatternPerm.perm4123 := by
  obtain ⟨hlo, hhi⟩ := pos2Perm4123HeadTwo_threshold_strictMono m t
  obtain ⟨h321, h2143⟩ := avoids_perm321_and_perm2143_of_threshold_strictMono _ 2 hlo hhi
  refine ⟨h321, h2143, ?_⟩
  rw [avoidsPattern_perm4123_iff]
  intro i j k l hij hjk hkl ⟨hjk_v, hkl_v, hli_v⟩
  have hinv := inversion_split_of_threshold_strictMono hlo hhi ((hij.trans hjk).trans hkl) hli_v
  have h1 : (pos2Perm4123HeadTwo m t j).val < (pos2Perm4123HeadTwo m t k).val := hjk_v
  have h2 : (pos2Perm4123HeadTwo m t k).val < (pos2Perm4123HeadTwo m t l).val := hkl_v
  omega

private def pos2Perm2143Perm4123HeadTwoEquiv (m : ℕ) :
    {ω : Perm (Fin (m + 4)) //
        ω ∈ (fishburnAvoidingPos2 (m + 4) [PatternPerm.perm2143, PatternPerm.perm4123]).filter
          fun ω ↦ (ω ⟨0, by omega⟩).val = 2} ≃
      Fin (m + 2) where
  toFun ω := ⟨(ω.1.symm ⟨1, by omega⟩).val - 2, by
    have := (ω.1.symm ⟨1, by omega⟩).isLt; omega⟩
  invFun t :=
    ⟨pos2Perm4123HeadTwo m t,
      Finset.mem_filter.mpr ⟨by
        rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoiding_triple]
        obtain ⟨h321, h2143, h4123⟩ := pos2Perm4123HeadTwo_avoids m t
        exact ⟨⟨pos2Perm4123HeadTwo_isFishburn m t, h321, h2143, h4123⟩,
          Fin.ext (pos2Perm4123HeadTwo_one m t)⟩,
        pos2Perm4123HeadTwo_zero m t⟩⟩
  left_inv ω := Subtype.ext <| by
    dsimp only
    have hm_f := Finset.mem_filter.mp ω.2
    have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega)
      [PatternPerm.perm2143, PatternPerm.perm4123] ω.1).mp hm_f.1
    have hmem := mem_fishburnAvoiding_triple.mp h2.1
    let q : Fin (m + 4) := ω.1.symm ⟨1, by omega⟩
    have hqv : ω.1 q = ⟨1, by omega⟩ := ω.1.apply_symm_apply _
    have hq2 : 2 ≤ q.val :=
      symm_ge_two_of_pos2 (by omega) h2.2 (by omega) (by omega) (by rw [hm_f.2]; omega)
    set τ : Perm (Fin (m + 3)) := deleteAt ω.1 q
    have hτ0 : τ 0 = 1 := by
      have hsucc : ((ω.1 q).succAbove (τ 0)).val = (ω.1 (q.succAbove 0)).val :=
        congrArg Fin.val (succAbove_deleteAt ω.1 q 0)
      have hq0 : q.succAbove 0 = ⟨0, by omega⟩ :=
        Fin.ext (by rw [val_succAbove]; simp [show (0 : ℕ) < q.val by omega])
      rw [val_succAbove, hq0, hqv, hm_f.2] at hsucc
      have hqv1 : (⟨1, by omega⟩ : Fin (m + 4)).val = 1 := rfl
      rw [hqv1] at hsucc
      apply Fin.ext; simp only [Fin.val_one]
      split_ifs at hsucc <;> omega
    have hτ1 : τ 1 = 0 := by
      have hsucc : ((ω.1 q).succAbove (τ 1)).val = (ω.1 (q.succAbove 1)).val :=
        congrArg Fin.val (succAbove_deleteAt ω.1 q 1)
      have h1val : (1 : Fin (m + 3)).val = 1 := by simp
      have hq1 : q.succAbove 1 = ⟨1, by omega⟩ :=
        Fin.ext (by rw [val_succAbove, h1val]; simp [show 1 < q.val by omega])
      rw [val_succAbove, hq1, hqv, h2.2] at hsucc
      have hqv1 : (⟨1, by omega⟩ : Fin (m + 4)).val = 1 := rfl
      have h0v : (⟨0, by omega⟩ : Fin (m + 4)).val = 0 := rfl
      rw [hqv1, h0v] at hsucc
      apply Fin.ext; simp only [Fin.val_zero]
      split_ifs at hsucc; omega
    have hτ2143 : τ.AvoidsPattern PatternPerm.perm2143 := avoidsPattern_deleteAt hmem.2.2.1 q
    let ρ : Perm (Fin (m + 1)) := prependTwoOneEquiv (m + 1) ⟨τ, hτ0, hτ1⟩
    have hpr : prependTwoOne ρ = τ := prependTwoOne_prependTwoOneEquiv (m + 1) ⟨τ, hτ0, hτ1⟩
    have hρ1 : ρ = 1 :=
      (avoidsPattern_prependTwoOne_perm2143_iff_eq_one ρ).mp (hpr.symm ▸ hτ2143)
    have hτ_eq : τ = prependTwoOne (1 : Perm (Fin (m + 1))) := by rw [← hpr, hρ1]
    conv_rhs => rw [← insertAt_deleteAt ω.1 q]
    change pos2Perm4123HeadTwo m ⟨q.val - 2, _⟩ = insertAt τ q (ω.1 q)
    rw [hτ_eq, hqv]
    dsimp only [pos2Perm4123HeadTwo]
    have hq_eq : (⟨q.val - 2 + 2, by have := q.isLt; omega⟩ : Fin (m + 4)) = q :=
      Fin.ext (by dsimp; omega)
    congr 1
  right_inv t := Fin.ext <| by
    dsimp only
    have hsymm_val : ((pos2Perm4123HeadTwo m t).symm ⟨1, by omega⟩).val = t.val + 2 :=
      congrArg Fin.val (insertAt_symm_self (prependTwoOne (1 : Perm (Fin (m + 1))))
        ⟨t.val + 2, by have := t.isLt; omega⟩ ⟨1, by omega⟩)
    rw [hsymm_val]; omega

/-- For `2 ≤ n`, `|F_n^{(2)}(321, 2143, 4123)| = n - 1`. -/
theorem prop_2143_4123_2 {n : ℕ} (hn : 2 ≤ n) :
    (fishburnAvoidingPos2 n [PatternPerm.perm2143, PatternPerm.perm4123]).card = n - 1 := by
  match n with
  | 0 | 1 => omega
  | 2 | 3 => decide
  | m + 4 =>
    let S := fishburnAvoidingPos2 (m + 4) [PatternPerm.perm2143, PatternPerm.perm4123]
    have hdi : ∀ ω ∈ S, (ω ⟨0, by omega⟩).val = 1 ∨ (ω ⟨0, by omega⟩).val = 2 := fun ω hω ↦ by
      have hmem := (mem_fishburnAvoidingPos2_of_lt (by omega)
        [PatternPerm.perm2143, PatternPerm.perm4123] ω).mp hω
      have h3 := mem_fishburnAvoiding_triple.mp hmem.1
      exact val_zero_eq_one_or_two_of_perm321_perm4123 (by omega) h3.2.1 h3.2.2.2 hmem.2
    have hpart := card_filter_eq_add_of_dichotomy S (fun ω ↦ (ω ⟨0, by omega⟩).val)
      1 2 (by omega) hdi
    have hc1 : (S.filter fun ω ↦ (ω ⟨0, by omega⟩).val = 1).card = 1 := by
      refine card_filter_eq_one_of_eq S (fun ω ↦ (ω ⟨0, by omega⟩).val = 1)
        (prependTwoOne (1 : Perm (Fin (m + 2)))) ?_
        (congrArg Fin.val (prependTwoOne_zero (1 : Perm (Fin (m + 2)))))
        fun _ hω h0 ↦ eq_prependTwoOne_one_of_pos2_perm2143 (by simp) hω h0
      rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoiding_triple]
      refine ⟨⟨prependTwoOne_one_isFishburn (m + 2), prependTwoOne_one_avoids_perm321 (m + 2),
        prependTwoOne_one_avoids_perm2143 (m + 2), ?_⟩, prependTwoOne_one 1⟩
      exact (avoidsPattern_prependTwoOne_iff_of_perm_head (1 : Perm (Fin (m + 2)))
        (by decide) (by decide) (by decide)).mpr
        (one_avoidsPattern_of_perm21_le (m + 2) (by decide))
    have hc2 : (S.filter fun ω ↦ (ω ⟨0, by omega⟩).val = 2).card = m + 2 := by
      have hcongr := Fintype.card_congr (pos2Perm2143Perm4123HeadTwoEquiv m)
      rwa [Fintype.card_coe, Fintype.card_fin] at hcongr
    change S.card = m + 4 - 1
    rw [hpart, hc1, hc2]; omega

/-- For all `n : ℕ`, `|F_n(321, 2143, 4123)| = n.choose 2 + 1`. -/
theorem thm_2143_4123 (n : ℕ) :
    (fishburnAvoiding n [PatternPerm.perm321, PatternPerm.perm2143, PatternPerm.perm4123]).card =
      n.choose 2 + 1 :=
  card_fishburnAvoiding_eq_choose_two_add_one_of_pos2
    [PatternPerm.perm2143, PatternPerm.perm4123] (by decide) (by decide)
    (fun σ hσ ↦ by
      rcases List.mem_cons.mp hσ with rfl | hσ'
      · decide
      · rw [List.mem_singleton.mp hσ']; decide)
    prop_2143_4123_2 n

end Subsection3_4

section NonVacuityWitnesses

/-- Concrete `Fin 4` evaluation witnesses verifying Subsections 3.3 and 3.4 at `n = 4`. -/
theorem binom_second_witnesses :
    (fishburnAvoidingPos2 4 [PatternPerm.perm2143, PatternPerm.perm3124]).card = 3 ∧
      (fishburnAvoiding 4
        [PatternPerm.perm321, PatternPerm.perm2143, PatternPerm.perm3124]).card = 7 ∧
      (fishburnAvoidingPos2 4 [PatternPerm.perm2143, PatternPerm.perm4123]).card = 3 ∧
      (fishburnAvoiding 4
        [PatternPerm.perm321, PatternPerm.perm2143, PatternPerm.perm4123]).card = 7 := by
  decide

end NonVacuityWitnesses

end Papers.arxiv_2302_13767
