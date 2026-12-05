module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James D. Currie, Narad Rampersad, "A small
   morphism giving Abelian repetition threshold less than 2", arXiv:2312.16665v1,
   https://arxiv.org/abs/2312.16665v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16665.PackedCounts

/-!
# Normalized Factor Catalogue and Kernel Checkers (`arXiv:2312.16665v1`)

Provides the verified kernel-reducible decision infrastructure supporting the Section 6 finite
search over `crIter 5` (`f^5(0)`) in James D. Currie and Narad Rampersad, *"A small morphism giving
Abelian repetition threshold less than 2"* (`main.tex`,
`arXiv:2312.16665v1`):

1. **Normalized length-`7` factor catalogue (`f7Words`)**: verified coverage of all length-`7`
   factors of `crWord` up to `ShiftEquiv` (`mem_f7Words_of_length_seven`).
2. **Verified sliding-window checkers** (`checkSmallWords`, `checkPreWordsBucket`,
   `checkExtExpandNoHit`, `checkExtExpandBucket`) with soundness theorems used in
   `Papers.arxiv_2312_16665.FiniteSearch`.

## Main declarations

- `Papers.arxiv_2312_16665.f7Words`, `Papers.arxiv_2312_16665.mem_f7Words_of_length_seven`.
- `Papers.arxiv_2312_16665.checkSmallWords`,
  `Papers.arxiv_2312_16665.not_isAnagram_of_checkSmallWords`.
- `Papers.arxiv_2312_16665.checkPreWordsBucket`,
  `Papers.arxiv_2312_16665.mem_bucket_of_checkPreWordsBucket`.
- `Papers.arxiv_2312_16665.checkExtExpandNoHit`,
  `Papers.arxiv_2312_16665.not_isAnagram_of_checkExtExpandNoHit`.
- `Papers.arxiv_2312_16665.checkExtExpandBucket`,
  `Papers.arxiv_2312_16665.mem_bucket_of_checkExtExpandBucket`.

## Source correspondence

Supports Section 6 (`Search result and bound`) of `main.tex`
(`arXiv:2312.16665v1`), verified in `Papers.arxiv_2312_16665.FiniteSearch`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_16665

/-! ### 1. Normalized Length-`7` Factor Catalogue `f7Words` -/

section F7Catalogue

/-- Complete catalogue of all `43` shift-normalized length-`7` factors of `crWord`. -/
def f7Words : List (List ℕ) :=
  [[0, 7, 4, 0, 1, 0, 3], [0, 5, 1, 2, 1, 4, 1], [0, 4, 5, 4, 7, 4, 1],
   [0, 1, 0, 3, 0, 5, 0], [0, 7, 2, 7, 4, 7, 1], [0, 3, 0, 5, 0, 2, 6],
   [0, 5, 2, 5, 7, 3, 5], [0, 5, 0, 2, 6, 0, 7], [0, 3, 5, 1, 3, 2, 1],
   [0, 2, 6, 0, 7, 6, 3], [0, 4, 6, 5, 4, 1, 5], [0, 2, 1, 0, 5, 1, 2],
   [0, 7, 6, 3, 7, 0, 7], [0, 5, 0, 2, 6, 0, 5], [0, 3, 5, 1, 3, 0, 7],
   [0, 2, 6, 0, 5, 4, 1], [0, 4, 6, 3, 2, 7, 3], [0, 2, 7, 6, 3, 7, 0],
   [0, 5, 4, 1, 5, 6, 5], [0, 5, 0, 2, 6, 0, 4], [0, 3, 5, 1, 3, 7, 6],
   [0, 2, 6, 0, 4, 3, 0], [0, 4, 6, 2, 1, 6, 2], [0, 2, 6, 5, 2, 6, 7],
   [0, 4, 3, 0, 4, 5, 4], [0, 5, 0, 2, 6, 0, 1], [0, 3, 5, 1, 3, 4, 3],
   [0, 2, 6, 0, 1, 0, 5], [0, 4, 6, 7, 6, 3, 7], [0, 2, 3, 2, 7, 3, 4],
   [0, 1, 0, 5, 1, 2, 1], [0, 5, 0, 2, 6, 0, 3], [0, 3, 5, 1, 3, 6, 5],
   [0, 2, 6, 0, 3, 2, 7], [0, 4, 6, 1, 0, 5, 1], [0, 2, 5, 4, 1, 5, 6],
   [0, 3, 2, 7, 3, 4, 3], [0, 5, 0, 2, 6, 0, 2], [0, 3, 5, 1, 3, 5, 4],
   [0, 2, 6, 0, 2, 1, 6], [0, 4, 6, 0, 7, 4, 0], [0, 2, 4, 3, 0, 4, 5],
   [0, 2, 1, 6, 2, 3, 2]]

private def checkInfixes7 (fw : List ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => memWord (normWord ((fw.drop k).take 7)) f7Words && checkInfixes7 fw k

private lemma checkInfixes7_prefix143 :
    checkInfixes7 (substNat [0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2]) 137 = true := by decide

private lemma checkInfixes7_sound (fw : List ℕ) :
    ∀ (m : ℕ), checkInfixes7 fw m = true →
      ∀ k < m, normWord ((fw.drop k).take 7) ∈ f7Words
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, h, k, hk => by
    simp only [checkInfixes7, Bool.and_eq_true, memWord_iff] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact checkInfixes7_sound fw m h.2 k hlt
    · exact h.1

/-- Every length-`7` factor `v` of `crWord` is shift-equivalent to `normFinWord v`, whose `Nat`
encoding belongs to `f7Words`. -/
theorem mem_f7Words_of_length_seven {v : List (Fin 8)}
    (hv : List.IsFactorOfInf v crWord) (hlen : v.length = 7) :
    ∃ w : List (Fin 8), ShiftEquiv v w ∧ toNatWord w ∈ f7Words := by
  have hg : searchStep^[1] v.length ≤ 2 := by rw [hlen]; decide
  obtain ⟨w₀, hw₀_inf, hsh₀⟩ := shiftEquiv_infix_infPrefix_of_searchStep_iter_le_two hv hg
  have hw₀_len : w₀.length = 7 := hsh₀.symm.length_eq.trans hlen
  have hpref143 : toNatWord (List.infPrefix crWord (13 ^ 1 * 11)) =
      substNat [0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2] := by
    rw [pow_one, ← subst_crSubst_infPrefix 11, crWord_prefix_eleven, ← substNat_toNatWord]
    rfl
  rcases hw₀_inf with ⟨l, r, hlr⟩
  have h143_len : (List.infPrefix crWord (13 ^ 1 * 11)).length = 143 := by simp
  have hl_lt : l.length < 137 := by
    have hc := congrArg List.length hlr
    simp only [List.length_append, hw₀_len, h143_len] at hc
    omega
  have hw₀_td : w₀ = ((List.infPrefix crWord (13 ^ 1 * 11)).drop l.length).take 7 := by
    have htd := congrArg (fun t ↦ (t.drop l.length).take 7) hlr
    rw [List.append_assoc, List.drop_left, List.take_left' hw₀_len] at htd
    exact htd
  have hmem : normWord (((substNat [0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2]).drop l.length).take 7) ∈
      f7Words :=
    checkInfixes7_sound _ 137 checkInfixes7_prefix143 l.length hl_lt
  have hmap_eq : toNatWord (normFinWord w₀) =
      normWord (((substNat [0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2]).drop l.length).take 7) := by
    rw [toNatWord_normFinWord, hw₀_td, toNatWord_take_drop, hpref143]
  rw [← hmap_eq] at hmem
  exact ⟨normFinWord w₀, hsh₀.trans (shiftEquiv_normFinWord w₀), hmem⟩

end F7Catalogue

/-! ### 2. Generic Kernel-Reducible Checkers and Soundness Theorems -/

section Checkers

/-- Maximum of two `Nat`s via `cond` and `Nat.ble`. -/
def natMax (a b : ℕ) : ℕ := cond (Nat.ble a b) b a
/-- Minimum of two `Nat`s via `cond` and `Nat.ble`. -/
def natMin (a b : ℕ) : ℕ := cond (Nat.ble a b) a b

lemma natMax_eq (a b : ℕ) : natMax a b = max a b := by
  rw [natMax]
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, Bool.cond_true, Nat.max_eq_right h]
  · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp h), Bool.cond_false, Nat.max_eq_left (by omega)]

lemma natMin_eq (a b : ℕ) : natMin a b = min a b := by
  rw [natMin]
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, Bool.cond_true, Nat.min_eq_left h]
  · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp h), Bool.cond_false, Nat.min_eq_right (by omega)]

private lemma nat_beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]

/-- Sliding-pointer inner loop checking `v1 + v2 ≠ v0 + v3` across `m` consecutive `y` steps. -/
def checkSmallYPtr (v0 v1 : ℕ) : List ℕ → List ℕ → ℕ → Bool
  | _, _, 0 => true
  | v2 :: r2, v3 :: r3, m + 1 =>
    (!Nat.beq (v1 + v2) (v0 + v3)) && checkSmallYPtr v0 v1 r2 r3 m
  | _, _, _ + 1 => false

/-- Sliding-pointer loop over `l = 1 .. tbl.length` with `m = tbl[l - 1]` `y`-values. -/
def checkSmallLPtr (v0 : ℕ) (p1 p3 : List ℕ) : List ℕ → Bool
  | [] => true
  | m :: ms =>
    match p1, p3 with
    | v1 :: r1, _ :: _ :: r3 =>
      checkSmallYPtr v0 v1 p1 p3 m && checkSmallLPtr v0 r1 r3 ms
    | _, _ => false

/-- Sliding-pointer loop over `k` starting offsets `s = 0 .. k - 1`. -/
def checkSmallSPtr (tbl : List ℕ) : List ℕ → ℕ → Bool
  | _, 0 => true
  | v0 :: pRest, k + 1 =>
    match pRest with
    | _ :: p3 => checkSmallLPtr v0 pRest p3 tbl && checkSmallSPtr tbl pRest k
    | [] => false
  | [], _ + 1 => false

/-- Checks that `substNat w` has no Abelian factor at `s < 13` with `1 ≤ l ≤ tbl.length` and
`y < tbl[l - 1]` for every `w ∈ ws`. -/
def checkSmallWords (tbl : List ℕ) : List (List ℕ) → Bool
  | [] => true
  | w :: ws => checkSmallSPtr tbl (prefPacked 0 (substNat w)) 13 && checkSmallWords tbl ws

private lemma checkSmallYPtr_sound {v0 v1 : ℕ} :
    ∀ (l2 l3 : List ℕ) (m : ℕ), checkSmallYPtr v0 v1 l2 l3 m = true →
      ∀ y < m, ∃ (h2 : y < l2.length) (h3 : y < l3.length),
        v1 + l2[y]'h2 ≠ v0 + l3[y]'h3
  | _, _, 0, _, _, hy => absurd hy (Nat.not_lt_zero _)
  | [], _, _ + 1, h, _, _ => by simp [checkSmallYPtr] at h
  | _ :: _, [], _ + 1, h, _, _ => by simp [checkSmallYPtr] at h
  | v2 :: r2, v3 :: r3, m + 1, h, y, hy => by
    simp only [checkSmallYPtr, Bool.and_eq_true, Bool.not_eq_true', nat_beq_false_iff] at h
    rcases y with _ | y'
    · exact ⟨by simp, by simp, h.1⟩
    · obtain ⟨h2, h3, hne⟩ := checkSmallYPtr_sound r2 r3 m h.2 y' (by omega)
      exact ⟨Nat.succ_lt_succ h2, Nat.succ_lt_succ h3, hne⟩

private lemma checkSmallLPtr_sound {v0 : ℕ} :
    ∀ (p1 p3 : List ℕ) (tbl : List ℕ),
      checkSmallLPtr v0 p1 p3 tbl = true →
      ∀ (j : ℕ) (hj : j < tbl.length) (y : ℕ), y < tbl[j]'hj →
        ∃ (h1 : j < p1.length) (h2 : j + y < p1.length) (h3 : 2 * j + y < p3.length),
          p1[j]'h1 + p1[j + y]'h2 ≠ v0 + p3[2 * j + y]'h3
  | _, _, [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | [], _, _ :: _, h, _, _ => by simp [checkSmallLPtr] at h
  | _ :: _, [], _ :: _, h, _, _ => by simp [checkSmallLPtr] at h
  | _ :: _, [_], _ :: _, h, _, _ => by simp [checkSmallLPtr] at h
  | v1 :: r1, a3 :: b3 :: r3, m :: ms, h, j, hj => by
    intro y hy
    simp only [checkSmallLPtr, Bool.and_eq_true] at h
    rcases j with _ | j'
    · simp only [List.getElem_cons_zero] at hy
      obtain ⟨h2, h3, hne⟩ := checkSmallYPtr_sound (v1 :: r1) (a3 :: b3 :: r3) m h.1 y hy
      exact ⟨by simp, by simpa using h2, by simpa using h3, by simpa using hne⟩
    · simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
      simp only [List.getElem_cons_succ] at hy
      obtain ⟨h1, h2, h3, hne⟩ := checkSmallLPtr_sound r1 r3 ms h.2 j' hj y hy
      have hidx2 : j' + 1 + y = (j' + y) + 1 := by omega
      have hidx3 : 2 * (j' + 1) + y = (2 * j' + y) + 2 := by omega
      refine ⟨Nat.succ_lt_succ h1, by simp only [List.length_cons]; omega,
        by simp only [List.length_cons]; omega, ?_⟩
      simpa only [List.getElem_cons_succ, hidx2, hidx3] using hne

private lemma checkSmallSPtr_sound (tbl : List ℕ) :
    ∀ (pf : List ℕ) (k : ℕ), checkSmallSPtr tbl pf k = true →
      ∀ s < k, ∀ (j : ℕ) (hj : j < tbl.length) (y : ℕ), y < tbl[j]'hj →
        ∃ (h0 : s < pf.length) (h1 : s + 1 + j < pf.length)
          (h2 : s + 1 + j + y < pf.length) (h3 : s + 2 + 2 * j + y < pf.length),
          pf[s + 1 + j]'h1 + pf[s + 1 + j + y]'h2 ≠ pf[s]'h0 + pf[s + 2 + 2 * j + y]'h3
  | _, 0, _, _, hs => absurd hs (Nat.not_lt_zero _)
  | [], _ + 1, h, _, _ => by simp [checkSmallSPtr] at h
  | [_], _ + 1, h, _, _ => by simp [checkSmallSPtr] at h
  | v0 :: v1 :: r, k + 1, h, s, hs => by
    intro j hj y hy
    simp only [checkSmallSPtr, Bool.and_eq_true] at h
    rcases s with _ | s'
    · obtain ⟨h1, h2, h3, hne⟩ := checkSmallLPtr_sound (v1 :: r) r tbl h.1 j hj y hy
      have hb0 : 0 < (v0 :: v1 :: r).length := by simp
      have hb1 : 0 + 1 + j < (v0 :: v1 :: r).length := by
        simp only [List.length_cons] at h1 ⊢; omega
      have hb2 : 0 + 1 + j + y < (v0 :: v1 :: r).length := by
        simp only [List.length_cons] at h2 ⊢; omega
      have hb3 : 0 + 2 + 2 * j + y < (v0 :: v1 :: r).length := by
        simp only [List.length_cons]; omega
      refine ⟨hb0, hb1, hb2, hb3, ?_⟩
      have e0 : (v0 :: v1 :: r)[0]'hb0 = v0 := rfl
      have e1 : (v0 :: v1 :: r)[0 + 1 + j]'hb1 = (v1 :: r)[j]'h1 := by
        simp only [show 0 + 1 + j = j + 1 by omega, List.getElem_cons_succ]
      have e2 : (v0 :: v1 :: r)[0 + 1 + j + y]'hb2 = (v1 :: r)[j + y]'h2 := by
        simp only [show 0 + 1 + j + y = (j + y) + 1 by omega, List.getElem_cons_succ]
      have e3 : (v0 :: v1 :: r)[0 + 2 + 2 * j + y]'hb3 = r[2 * j + y]'h3 := by
        simp only [show 0 + 2 + 2 * j + y = (2 * j + y) + 2 by omega, List.getElem_cons_succ]
      rw [e0, e1, e2, e3]
      exact hne
    · obtain ⟨h0, h1, h2, h3, hne⟩ := checkSmallSPtr_sound tbl (v1 :: r) k h.2 s' (by omega)
        j hj y hy
      have hb0 : s' + 1 < (v0 :: v1 :: r).length := Nat.succ_lt_succ h0
      have hb1 : s' + 1 + 1 + j < (v0 :: v1 :: r).length := by
        simp only [List.length_cons] at h1 ⊢; omega
      have hb2 : s' + 1 + 1 + j + y < (v0 :: v1 :: r).length := by
        simp only [List.length_cons] at h2 ⊢; omega
      have hb3 : s' + 1 + 2 + 2 * j + y < (v0 :: v1 :: r).length := by
        simp only [List.length_cons] at h3 ⊢; omega
      refine ⟨hb0, hb1, hb2, hb3, ?_⟩
      have e0 : (v0 :: v1 :: r)[s' + 1]'hb0 = (v1 :: r)[s']'h0 := List.getElem_cons_succ ..
      have e1 : (v0 :: v1 :: r)[s' + 1 + 1 + j]'hb1 = (v1 :: r)[s' + 1 + j]'h1 := by
        simp only [show s' + 1 + 1 + j = (s' + 1 + j) + 1 by omega, List.getElem_cons_succ]
      have e2 : (v0 :: v1 :: r)[s' + 1 + 1 + j + y]'hb2 = (v1 :: r)[s' + 1 + j + y]'h2 := by
        simp only [show s' + 1 + 1 + j + y = (s' + 1 + j + y) + 1 by omega, List.getElem_cons_succ]
      have e3 : (v0 :: v1 :: r)[s' + 1 + 2 + 2 * j + y]'hb3 = (v1 :: r)[s' + 2 + 2 * j + y]'h3 := by
        simp only [show s' + 1 + 2 + 2 * j + y = (s' + 2 + 2 * j + y) + 1 by omega,
          List.getElem_cons_succ]
      rw [e0, e1, e2, e3]
      exact hne

/-- Soundness of `checkSmallSPtr` on `substNat (toNatWord w)` for `s < k`. -/
theorem not_isAnagram_of_checkSmallSPtr {tbl : List ℕ} {w : List (Fin 8)} {k : ℕ}
    (hw_chk : checkSmallSPtr tbl (prefPacked 0 (substNat (toNatWord w))) k = true)
    {s : ℕ} (hs : s < k) {X₁ Y X₂ : List (Fin 8)}
    (hsl : ((List.subst crSubst w).drop s).take (X₁.length + Y.length + X₂.length) =
      X₁ ++ Y ++ X₂)
    (hX₁_pos : 1 ≤ X₁.length) (hX₁_le : X₁.length ≤ tbl.length)
    (hY_lt : Y.length < tbl[X₁.length - 1]'(by omega)) :
    ¬ X₁.IsAnagram X₂ := by
  intro hAna
  set fw := List.subst crSubst w
  set nw := substNat (toNatWord w)
  have hnw : nw = toNatWord fw := substNat_toNatWord w
  obtain ⟨h0, h1, h2, h3, hne⟩ :=
    checkSmallSPtr_sound tbl (prefPacked 0 nw) k hw_chk s hs (X₁.length - 1) (by omega)
      Y.length hY_lt
  have h3_nw : s + 2 * X₁.length + Y.length ≤ nw.length := by
    rw [length_prefPacked] at h3; omega
  have hX₁_sub : X₁ = (fw.drop s).take X₁.length := by
    have h := congrArg (List.take X₁.length) hsl.symm
    rw [List.take_take, Nat.min_eq_left (by omega), List.append_assoc, List.take_left] at h
    exact h
  have hX₂_sub : X₂ = (fw.drop (s + X₁.length + Y.length)).take X₁.length := by
    have h := congrArg (List.drop (X₁.length + Y.length)) hsl.symm
    have hdrop : (X₁ ++ Y ++ X₂).drop (X₁.length + Y.length) = X₂ := by
      rw [← List.length_append]; exact List.drop_left
    rw [hdrop, List.drop_take, List.drop_drop] at h
    have hrem : X₁.length + Y.length + X₂.length - (X₁.length + Y.length) = X₁.length := by
      rw [hAna.length_eq]; omega
    simpa only [hrem, show s + (X₁.length + Y.length) = s + X₁.length + Y.length by omega] using h
  have hwp := wordPack_eq_of_isAnagram hAna
  rw [hX₁_sub, hX₂_sub, toNatWord_take_drop, toNatWord_take_drop, ← hnw] at hwp
  have heq_sum := (wordPack_slice_eq_iff (w := nw) (a := s) (b := s + X₁.length)
    (c := s + X₁.length + Y.length) (d := s + 2 * X₁.length + Y.length)
    (by omega) (by omega)).mp
      (by simpa only [show s + X₁.length - s = X₁.length by omega,
        show s + 2 * X₁.length + Y.length - (s + X₁.length + Y.length) = X₁.length by omega]
        using hwp)
  have idx1 : s + 1 + (X₁.length - 1) = s + X₁.length := by omega
  have idx2 : s + 1 + (X₁.length - 1) + Y.length = s + X₁.length + Y.length := by omega
  have idx3 : s + 2 + 2 * (X₁.length - 1) + Y.length = s + 2 * X₁.length + Y.length := by omega
  have hp0 := getElem_prefPacked 0 nw (i := s) (by omega)
  have hp1 := getElem_prefPacked 0 nw (i := s + X₁.length) (by omega)
  have hp2 := getElem_prefPacked 0 nw (i := s + X₁.length + Y.length) (by omega)
  have hp3 := getElem_prefPacked 0 nw (i := s + 2 * X₁.length + Y.length) h3_nw
  simp only [Nat.zero_add] at hp0 hp1 hp2 hp3
  apply hne
  simpa only [idx1, idx2, idx3, hp0, hp1, hp2, hp3] using heq_sum

/-- Soundness of `checkSmallWords`: if `checkSmallWords tbl ws = true` and `toNatWord w ∈ ws`,
then `List.subst crSubst w` has no Abelian factor `(X₁, Y, X₂)` starting at offset `s < 13` with
`1 ≤ X₁.length ≤ tbl.length` and `Y.length < tbl[X₁.length - 1]`. -/
theorem not_isAnagram_of_checkSmallWords {tbl : List ℕ} {ws : List (List ℕ)}
    (hchk : checkSmallWords tbl ws = true)
    {w : List (Fin 8)} (hw_mem : toNatWord w ∈ ws)
    {s : ℕ} (hs : s < 13) {X₁ Y X₂ : List (Fin 8)}
    (hsl : ((List.subst crSubst w).drop s).take (X₁.length + Y.length + X₂.length) =
      X₁ ++ Y ++ X₂)
    (hX₁_pos : 1 ≤ X₁.length) (hX₁_le : X₁.length ≤ tbl.length)
    (hY_lt : Y.length < tbl[X₁.length - 1]'(by omega)) :
    ¬ X₁.IsAnagram X₂ := by
  have hw_chk : checkSmallSPtr tbl (prefPacked 0 (substNat (toNatWord w))) 13 = true := by
    induction ws with
    | nil => simp at hw_mem
    | cons u us ih =>
      simp only [checkSmallWords, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp hw_mem with rfl | hmem
      · exact hchk.1
      · exact ih hchk.2 hmem
  exact not_isAnagram_of_checkSmallSPtr hw_chk hs hsl hX₁_pos hX₁_le hY_lt

/-- Preimage-enumeration inner loop recording every Abelian hit into `bkt`. -/
def checkPreYPtr (fwExt : List ℕ) (bkt : List (ℕ × List ℕ)) (v0 v1 l : ℕ) :
    ℕ → List ℕ → List ℕ → ℕ → Bool
  | _, _, _, 0 => true
  | y, v2 :: r2, v3 :: r3, m + 1 =>
    let ok := cond (Nat.beq (v1 + v2) (v0 + v3))
      (memPair y (normWord (fwExt.take (2 * l + y + 2))) bkt)
      true
    ok && checkPreYPtr fwExt bkt v0 v1 l (y + 1) r2 r3 m
  | _, _, _, _ + 1 => false

/-- Preimage-enumeration loop over `l = 1 .. tbl.length` with per-`l` buckets `bkts`. -/
def checkPreLPtr (fwExt : List ℕ) (v0 : ℕ) (p1 p3 : List ℕ) (l : ℕ) :
    List (List (ℕ × List ℕ)) → List ℕ → Bool
  | _, [] => true
  | bkt :: bkts, m :: ms =>
    match p1, p3 with
    | v1 :: r1, _ :: _ :: r3 =>
      checkPreYPtr fwExt bkt v0 v1 l 0 p1 p3 m &&
        checkPreLPtr fwExt v0 r1 r3 (l + 1) bkts ms
    | _, _ => false
  | [], _ :: _ => false

/-- Preimage-enumeration loop over `posExt = 0 .. k - 1` (`pos = posExt + 1`). -/
def checkPrePosPtr (bkts : List (List (ℕ × List ℕ))) (tbl : List ℕ) :
    List ℕ → List ℕ → ℕ → Bool
  | _, _, 0 => true
  | fwExt, _ :: pRest, k + 1 =>
    match fwExt, pRest with
    | _ :: _, v0 :: p1 =>
      match p1 with
      | _ :: p3 =>
        checkPreLPtr fwExt v0 p1 p3 1 bkts tbl &&
          checkPrePosPtr bkts tbl fwExt.tail pRest k
      | [] => false
    | _, _ => false
  | _, _, _ + 1 => false

/-- Enumerates all preimage hits `(l, y)` inside `substNat w` across `w ∈ ws` against `bkts`. -/
def checkPreWordsBucket (bkts : List (List (ℕ × List ℕ))) (tbl : List ℕ) :
    List (List ℕ) → Bool
  | [] => true
  | w :: ws =>
    let fw := substNat w
    checkPrePosPtr bkts tbl fw (prefPacked 0 fw) 13 && checkPreWordsBucket bkts tbl ws

private lemma checkPreYPtr_sound {fwExt : List ℕ} {bkt : List (ℕ × List ℕ)} {v0 v1 l : ℕ} :
    ∀ (y₀ : ℕ) (l2 l3 : List ℕ) (m : ℕ),
      checkPreYPtr fwExt bkt v0 v1 l y₀ l2 l3 m = true →
      ∀ dy < m, ∃ (h2 : dy < l2.length) (h3 : dy < l3.length),
        (v1 + l2[dy]'h2 = v0 + l3[dy]'h3 →
          (y₀ + dy, normWord (fwExt.take (2 * l + (y₀ + dy) + 2))) ∈ bkt)
  | _, _, _, 0, _, _, hdy => absurd hdy (Nat.not_lt_zero _)
  | _, [], _, _ + 1, h, _, _ => by simp [checkPreYPtr] at h
  | _, _ :: _, [], _ + 1, h, _, _ => by simp [checkPreYPtr] at h
  | y₀, v2 :: r2, v3 :: r3, m + 1, h, dy, hdy => by
    simp only [checkPreYPtr, Bool.and_eq_true] at h
    rcases dy with _ | dy'
    · refine ⟨by simp, by simp, fun heq ↦ ?_⟩
      simp only [List.getElem_cons_zero] at heq
      have hbeq : Nat.beq (v1 + v2) (v0 + v3) = true := Nat.beq_eq.mpr heq
      have h1 := h.1
      rw [hbeq, Bool.cond_true, memPair_iff] at h1
      simpa only [Nat.add_zero] using h1
    · obtain ⟨h2, h3, himp⟩ := checkPreYPtr_sound (y₀ + 1) r2 r3 m h.2 dy' (by omega)
      refine ⟨Nat.succ_lt_succ h2, Nat.succ_lt_succ h3, fun heq ↦ ?_⟩
      simpa only [show y₀ + 1 + dy' = y₀ + (dy' + 1) by omega] using himp heq

private lemma checkPreLPtr_sound {fwExt : List ℕ} {v0 : ℕ} :
    ∀ (l₀ : ℕ) (p1 p3 : List ℕ) (bkts : List (List (ℕ × List ℕ))) (tbl : List ℕ),
      checkPreLPtr fwExt v0 p1 p3 l₀ bkts tbl = true →
      ∀ (j : ℕ) (hj : j < tbl.length) (y : ℕ), y < tbl[j]'hj →
        ∃ (hjb : j < bkts.length) (h1 : j < p1.length)
          (h2 : j + y < p1.length) (h3 : 2 * j + y < p3.length),
          (p1[j]'h1 + p1[j + y]'h2 = v0 + p3[2 * j + y]'h3 →
            (y, normWord (fwExt.take (2 * (l₀ + j) + y + 2))) ∈ bkts[j]'hjb)
  | _, _, _, _, [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _, _, _, [], _ :: _, h, _, _ => by simp [checkPreLPtr] at h
  | _, [], _, _ :: _, _ :: _, h, _, _ => by simp [checkPreLPtr] at h
  | _, _ :: _, [], _ :: _, _ :: _, h, _, _ => by simp [checkPreLPtr] at h
  | _, _ :: _, [_], _ :: _, _ :: _, h, _, _ => by simp [checkPreLPtr] at h
  | l₀, v1 :: r1, a3 :: b3 :: r3, bkt :: bkts, m :: ms, h, j, hj => by
    intro y hy
    simp only [checkPreLPtr, Bool.and_eq_true] at h
    rcases j with _ | j'
    · simp only [List.getElem_cons_zero] at hy
      obtain ⟨h2, h3, himp⟩ := checkPreYPtr_sound 0 (v1 :: r1) (a3 :: b3 :: r3) m h.1 y hy
      refine ⟨by simp, by simp, by simpa using h2, by simpa using h3, fun heq ↦ ?_⟩
      simpa only [Nat.zero_add, Nat.add_zero, List.getElem_cons_zero] using
        himp (by simpa using heq)
    · simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
      simp only [List.getElem_cons_succ] at hy
      obtain ⟨hjb, h1, h2, h3, himp⟩ := checkPreLPtr_sound (l₀ + 1) r1 r3 bkts ms h.2 j' hj y hy
      have hidx2 : j' + 1 + y = (j' + y) + 1 := by omega
      have hidx3 : 2 * (j' + 1) + y = (2 * j' + y) + 2 := by omega
      refine ⟨Nat.succ_lt_succ hjb, Nat.succ_lt_succ h1,
        by simp only [List.length_cons]; omega,
        by simp only [List.length_cons]; omega, fun heq ↦ ?_⟩
      simpa only [show l₀ + (j' + 1) = l₀ + 1 + j' by omega, List.getElem_cons_succ] using
        himp (by simpa only [List.getElem_cons_succ, hidx2, hidx3] using heq)

private lemma checkPrePosPtr_sound (bkts : List (List (ℕ × List ℕ))) (tbl : List ℕ) :
    ∀ (fw pf : List ℕ) (k : ℕ), checkPrePosPtr bkts tbl fw pf k = true →
      ∀ r < k, ∀ (j : ℕ) (hj : j < tbl.length) (y : ℕ), y < tbl[j]'hj →
        ∃ (hjb : j < bkts.length) (h0 : r + 1 < pf.length) (h1 : r + 2 + j < pf.length)
          (h2 : r + 2 + j + y < pf.length) (h3 : r + 3 + 2 * j + y < pf.length),
          (pf[r + 2 + j]'h1 + pf[r + 2 + j + y]'h2 =
              pf[r + 1]'h0 + pf[r + 3 + 2 * j + y]'h3 →
            (y, normWord ((fw.drop r).take (2 * (1 + j) + y + 2))) ∈ bkts[j]'hjb)
  | _, _, 0, _, _, hr => absurd hr (Nat.not_lt_zero _)
  | _, [], _ + 1, h, _, _ => by simp [checkPrePosPtr] at h
  | [], _ :: _, _ + 1, h, _, _ => by simp [checkPrePosPtr] at h
  | _ :: _, [_], _ + 1, h, _, _ => by simp [checkPrePosPtr] at h
  | _ :: _, [_, _], _ + 1, h, _, _ => by simp [checkPrePosPtr] at h
  | f0 :: fr, p0 :: v0 :: v1 :: pr, k + 1, h, r, hr => by
    intro j hj y hy
    simp only [checkPrePosPtr, Bool.and_eq_true, List.tail_cons] at h
    rcases r with _ | r'
    · obtain ⟨hjb, h1, h2, h3, himp⟩ := checkPreLPtr_sound 1 (v1 :: pr) pr bkts tbl h.1 j hj y hy
      have hb0 : 0 + 1 < (p0 :: v0 :: v1 :: pr).length := by simp
      have hb1 : 0 + 2 + j < (p0 :: v0 :: v1 :: pr).length := by
        simp only [List.length_cons] at h1 ⊢; omega
      have hb2 : 0 + 2 + j + y < (p0 :: v0 :: v1 :: pr).length := by
        simp only [List.length_cons] at h2 ⊢; omega
      have hb3 : 0 + 3 + 2 * j + y < (p0 :: v0 :: v1 :: pr).length := by
        simp only [List.length_cons]; omega
      refine ⟨hjb, hb0, hb1, hb2, hb3, fun heq ↦ ?_⟩
      have e0 : (p0 :: v0 :: v1 :: pr)[0 + 1]'hb0 = v0 := rfl
      have e1 : (p0 :: v0 :: v1 :: pr)[0 + 2 + j]'hb1 = (v1 :: pr)[j]'h1 := by
        simp only [show 0 + 2 + j = j + 2 by omega, List.getElem_cons_succ]
      have e2 : (p0 :: v0 :: v1 :: pr)[0 + 2 + j + y]'hb2 = (v1 :: pr)[j + y]'h2 := by
        simp only [show 0 + 2 + j + y = (j + y) + 2 by omega, List.getElem_cons_succ]
      have e3 : (p0 :: v0 :: v1 :: pr)[0 + 3 + 2 * j + y]'hb3 = pr[2 * j + y]'h3 := by
        simp only [show 0 + 3 + 2 * j + y = (2 * j + y) + 3 by omega, List.getElem_cons_succ]
      rw [e0, e1, e2, e3] at heq
      simpa only [List.drop_zero] using himp heq
    · obtain ⟨hjb, h0, h1, h2, h3, himp⟩ :=
        checkPrePosPtr_sound bkts tbl fr (v0 :: v1 :: pr) k h.2 r' (by omega) j hj y hy
      have hb0 : r' + 1 + 1 < (p0 :: v0 :: v1 :: pr).length := Nat.succ_lt_succ h0
      have hb1 : r' + 1 + 2 + j < (p0 :: v0 :: v1 :: pr).length := by
        simp only [List.length_cons] at h1 ⊢; omega
      have hb2 : r' + 1 + 2 + j + y < (p0 :: v0 :: v1 :: pr).length := by
        simp only [List.length_cons] at h2 ⊢; omega
      have hb3 : r' + 1 + 3 + 2 * j + y < (p0 :: v0 :: v1 :: pr).length := by
        simp only [List.length_cons] at h3 ⊢; omega
      refine ⟨hjb, hb0, hb1, hb2, hb3, fun heq ↦ ?_⟩
      have e0 : (p0 :: v0 :: v1 :: pr)[r' + 1 + 1]'hb0 = (v0 :: v1 :: pr)[r' + 1]'h0 :=
        List.getElem_cons_succ ..
      have e1 : (p0 :: v0 :: v1 :: pr)[r' + 1 + 2 + j]'hb1 = (v0 :: v1 :: pr)[r' + 2 + j]'h1 := by
        simp only [show r' + 1 + 2 + j = (r' + 2 + j) + 1 by omega, List.getElem_cons_succ]
      have e2 : (p0 :: v0 :: v1 :: pr)[r' + 1 + 2 + j + y]'hb2 =
          (v0 :: v1 :: pr)[r' + 2 + j + y]'h2 := by
        simp only [show r' + 1 + 2 + j + y = (r' + 2 + j + y) + 1 by omega, List.getElem_cons_succ]
      have e3 : (p0 :: v0 :: v1 :: pr)[r' + 1 + 3 + 2 * j + y]'hb3 =
          (v0 :: v1 :: pr)[r' + 3 + 2 * j + y]'h3 := by
        simp only [show r' + 1 + 3 + 2 * j + y = (r' + 3 + 2 * j + y) + 1 by omega,
          List.getElem_cons_succ]
      rw [e0, e1, e2, e3] at heq
      simpa only [List.drop_succ_cons] using himp heq

/-- Soundness of `checkPreWordsBucket`: if `checkPreWordsBucket bkts tbl ws = true` and
`toNatWord w ∈ ws`, then every Abelian factor of `List.subst crSubst w` at `pos = posExt + 1`
(`posExt < 13`) with `1 ≤ l ≤ tbl.length` and `y < tbl[l - 1]` has its normalized `(2 * l + y + 2)`
window recorded in `(bkts.drop (l - 1)).headD []`. -/
theorem mem_bucket_of_checkPreWordsBucket {bkts : List (List (ℕ × List ℕ))} {tbl : List ℕ}
    {ws : List (List ℕ)} (hchk : checkPreWordsBucket bkts tbl ws = true)
    {w : List (Fin 8)} (hw_mem : toNatWord w ∈ ws)
    {posExt l y : ℕ} (hpos : posExt < 13) (hl1 : 1 ≤ l) (hl_le : l ≤ tbl.length)
    (hy : y < tbl[l - 1]'(by omega))
    (hAna : (((List.subst crSubst w).drop (posExt + 1)).take l).IsAnagram
      (((List.subst crSubst w).drop (posExt + 1 + l + y)).take l)) :
    (y, toNatWord (normFinWord (((List.subst crSubst w).drop posExt).take (2 * l + y + 2)))) ∈
      (bkts.drop (l - 1)).headD [] := by
  have hw_c : checkPrePosPtr bkts tbl (substNat (toNatWord w))
      (prefPacked 0 (substNat (toNatWord w))) 13 = true := by
    induction ws with
    | nil => simp at hw_mem
    | cons u us ih =>
      simp only [checkPreWordsBucket, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp hw_mem with rfl | hm
      · exact hchk.1
      · exact ih hchk.2 hm
  set fw := List.subst crSubst w
  set nw := substNat (toNatWord w)
  have hnw : nw = toNatWord fw := substNat_toNatWord w
  obtain ⟨hjb, hb0, hb1, hb2, hb3, himp⟩ :=
    checkPrePosPtr_sound bkts tbl nw (prefPacked 0 nw) 13 hw_c
      posExt hpos (l - 1) (by omega) y hy
  have h3_nw : posExt + 1 + 2 * l + y ≤ nw.length := by
    rw [length_prefPacked] at hb3; omega
  have hwp := wordPack_eq_of_isAnagram hAna
  rw [toNatWord_take_drop, toNatWord_take_drop, ← hnw] at hwp
  have heq_sum := (wordPack_slice_eq_iff (w := nw) (a := posExt + 1) (b := posExt + 1 + l)
    (c := posExt + 1 + l + y) (d := posExt + 1 + 2 * l + y)
    (by omega) (by omega)).mp
      (by simpa only [show posExt + 1 + l - (posExt + 1) = l by omega,
        show posExt + 1 + 2 * l + y - (posExt + 1 + l + y) = l by omega] using hwp)
  have idx1 : posExt + 2 + (l - 1) = posExt + 1 + l := by omega
  have idx2 : posExt + 2 + (l - 1) + y = posExt + 1 + l + y := by omega
  have idx3 : posExt + 3 + 2 * (l - 1) + y = posExt + 1 + 2 * l + y := by omega
  have hp0 := getElem_prefPacked 0 nw (i := posExt + 1) (by omega)
  have hp1 := getElem_prefPacked 0 nw (i := posExt + 1 + l) (by omega)
  have hp2 := getElem_prefPacked 0 nw (i := posExt + 1 + l + y) (by omega)
  have hp3 := getElem_prefPacked 0 nw (i := posExt + 1 + 2 * l + y) h3_nw
  simp only [Nat.zero_add] at hp0 hp1 hp2 hp3
  have hmem := himp (by simpa only [idx1, idx2, idx3, hp0, hp1, hp2, hp3] using heq_sum)
  have hhead : (bkts.drop (l - 1)).headD [] = bkts[l - 1]'hjb := by
    rw [List.drop_eq_getElem_cons hjb, List.headD_cons]
  rw [hhead, toNatWord_normFinWord, toNatWord_take_drop, ← hnw]
  simpa only [show 1 + (l - 1) = l by omega] using hmem

/-- Sliding-list inner check verifying zero Abelian hits in `cnt` consecutive `s2Loc` steps. -/
def checkPairList (v0 v1 : ℕ) : List ℕ → List ℕ → ℕ → Bool
  | _, _, 0 => true
  | v2 :: r2, v3 :: r3, k + 1 =>
    (!Nat.beq (v1 + v2) (v0 + v3)) && checkPairList v0 v1 r2 r3 k
  | _, _, _ + 1 => false

/-- Expansion `e1Loc` range check (`350 * yBig < 141 * lBig`) for terminal elimination. -/
def checkExpE1NoHit (n sLoc v0 baseS2 w3Base : ℕ) (w2 w3 : List ℕ) :
    ℕ → List ℕ → ℕ → Bool
  | _, _, 0 => true
  | e1Loc, v1 :: r1, k + 1 =>
    let lBig := e1Loc - sLoc
    let s2Lo := natMax e1Loc baseS2
    let s2Hi := natMin (e1Loc + (141 * lBig - 1) / 350) (natMin (baseS2 + 24) (n - lBig))
    let cnt := cond (Nat.ble s2Lo s2Hi) (s2Hi + 1 - s2Lo) 0
    let ok := cond (Nat.beq cnt 0) true
      (checkPairList v0 v1 (w2.drop (s2Lo - baseS2)) (w3.drop (s2Lo + lBig - w3Base)) cnt)
    ok && checkExpE1NoHit n sLoc v0 baseS2 w3Base w2 w3 (e1Loc + 1) r1 k
  | _, [], _ + 1 => false

/-- Expansion `sLoc ∈ [1 .. 25]` check for terminal elimination (`25 ≤ lBig ≤ 1000`). -/
def checkExpSNoHit (n baseE1 baseS2 w3Base : ℕ) (w1 w2 w3 : List ℕ) :
    ℕ → List ℕ → Bool
  | _, [] => true
  | sLoc, v0 :: r0 =>
    let e1Lo := natMax (sLoc + 25) baseE1
    let e1Hi := natMin (sLoc + 1000) (baseE1 + 24)
    let cnt := cond (Nat.ble e1Lo e1Hi) (e1Hi + 1 - e1Lo) 0
    let ok := cond (Nat.beq cnt 0) true
      (checkExpE1NoHit n sLoc v0 baseS2 w3Base w2 w3 e1Lo (w1.drop (e1Lo - baseE1)) cnt)
    ok && checkExpSNoHit n baseE1 baseS2 w3Base w1 w2 w3 (sLoc + 1) r0

/-- Verifies that every `(l, y, se)` in `cands` expands to zero Abelian factors with `25 ≤ |X_1| ≤
1000` and `350 * |Y| < 141 * |X_1|`. -/
def checkExtExpandNoHit : List (ℕ × ℕ × List ℕ) → Bool
  | [] => true
  | (l, y, se) :: rest =>
    let baseE1 := 13 * l + 1
    let baseS2 := 13 * (l + y) + 1
    let w3Base := baseS2 + (baseE1 - 25)
    let w0 := prefRange se 1 25
    let w1 := prefRange se baseE1 25
    let w2 := prefRange se baseS2 25
    let w3 := prefRange se w3Base 73
    checkExpSNoHit (13 * se.length) baseE1 baseS2 w3Base w1 w2 w3 1 w0 &&
      checkExtExpandNoHit rest

private lemma checkPairList_sound {v0 v1 : ℕ} :
    ∀ (l2 l3 : List ℕ) (cnt : ℕ), checkPairList v0 v1 l2 l3 cnt = true →
      ∀ d < cnt, ∃ (h2 : d < l2.length) (h3 : d < l3.length),
        v1 + l2[d]'h2 ≠ v0 + l3[d]'h3
  | _, _, 0, _, _, hd => absurd hd (Nat.not_lt_zero _)
  | [], _, _ + 1, h, _, _ => by simp [checkPairList] at h
  | _ :: _, [], _ + 1, h, _, _ => by simp [checkPairList] at h
  | v2 :: r2, v3 :: r3, k + 1, h, d, hd => by
    simp only [checkPairList, Bool.and_eq_true, Bool.not_eq_true', nat_beq_false_iff] at h
    rcases d with _ | d'
    · exact ⟨by simp, by simp, h.1⟩
    · obtain ⟨h2, h3, hne⟩ := checkPairList_sound r2 r3 k h.2 d' (by omega)
      exact ⟨Nat.succ_lt_succ h2, Nat.succ_lt_succ h3, hne⟩

private lemma checkExpE1NoHit_sound {nw : List ℕ} {n sLoc v0 baseS2 w3Base : ℕ}
    {w2 w3 : List ℕ}
    (hw2 : ∀ d, d < 25 → baseS2 + d ≤ nw.length →
      ∃ h : d < w2.length, w2[d]'h = wordPack (nw.take (baseS2 + d)))
    (hw3 : ∀ d, d < 73 → w3Base + d ≤ nw.length →
      ∃ h : d < w3.length, w3[d]'h = wordPack (nw.take (w3Base + d))) :
    ∀ (e1Lo : ℕ) (r1 : List ℕ) (cnt : ℕ),
      checkExpE1NoHit n sLoc v0 baseS2 w3Base w2 w3 e1Lo r1 cnt = true →
      (∀ j, j < cnt → e1Lo + j ≤ nw.length →
        ∃ h : j < r1.length, r1[j]'h = wordPack (nw.take (e1Lo + j))) →
      ∀ e1Loc, e1Lo ≤ e1Loc → e1Loc < e1Lo + cnt → e1Loc ≤ nw.length →
        ∀ s2Loc, e1Loc ≤ s2Loc → baseS2 ≤ s2Loc → s2Loc ≤ baseS2 + 24 →
          w3Base ≤ baseS2 + (e1Loc - sLoc) →
          w3Base ≤ s2Loc + (e1Loc - sLoc) → s2Loc + (e1Loc - sLoc) < w3Base + 73 →
          s2Loc + (e1Loc - sLoc) ≤ n → s2Loc + (e1Loc - sLoc) ≤ nw.length →
          350 * (s2Loc - e1Loc) < 141 * (e1Loc - sLoc) →
          wordPack (nw.take e1Loc) + wordPack (nw.take s2Loc) ≠
            v0 + wordPack (nw.take (s2Loc + (e1Loc - sLoc)))
  | _, _, 0, _, _, _, _, he2 => absurd he2 (by omega)
  | _, [], _ + 1, h, _, _, _, _ => by simp [checkExpE1NoHit] at h
  | e1Lo, v1 :: r1, k + 1, h, hr1, e1Loc, he1, he2 => by
    intro he_nw s2Loc hs_e1 hs_b hs_b24 hw3_base hw3_lo hw3_hi hs_n hs_nw h350
    simp only [checkExpE1NoHit, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le he1 with heq | hlt
    · subst e1Lo
      set lBig := e1Loc - sLoc
      have hy_ub : s2Loc ≤ e1Loc + (141 * lBig - 1) / 350 := by
        have hdiv : s2Loc - e1Loc ≤ (141 * lBig - 1) / 350 :=
          (Nat.le_div_iff_mul_le (by decide : 0 < 350)).mpr (by omega)
        omega
      let s2Lo := natMax e1Loc baseS2
      let s2Hi := natMin (e1Loc + (141 * lBig - 1) / 350) (natMin (baseS2 + 24) (n - lBig))
      have hs2Lo_base : baseS2 ≤ s2Lo := by
        dsimp only [s2Lo]; rw [natMax_eq]; exact le_max_right _ _
      have hs2Lo : s2Lo ≤ s2Loc := by dsimp only [s2Lo]; rw [natMax_eq]; exact max_le hs_e1 hs_b
      have hs2Hi : s2Loc ≤ s2Hi := by
        dsimp only [s2Hi]; rw [natMin_eq, natMin_eq]
        exact le_min hy_ub (le_min hs_b24 (by omega))
      have hble : Nat.ble s2Lo s2Hi = true := Nat.ble_eq.mpr (hs2Lo.trans hs2Hi)
      have hcnt_ne : Nat.beq (s2Hi + 1 - s2Lo) 0 = false :=
        nat_beq_false_iff.mpr (by omega)
      have hok : cond (Nat.beq (cond (Nat.ble s2Lo s2Hi) (s2Hi + 1 - s2Lo) 0) 0) true
          (checkPairList v0 v1 (w2.drop (s2Lo - baseS2))
            (w3.drop (s2Lo + lBig - w3Base))
            (cond (Nat.ble s2Lo s2Hi) (s2Hi + 1 - s2Lo) 0)) = true := h.1
      rw [hble, Bool.cond_true, hcnt_ne, Bool.cond_false] at hok
      obtain ⟨h2, h3, hne⟩ := checkPairList_sound _ _ _ hok (s2Loc - s2Lo) (by omega)
      obtain ⟨_, hv1_eq⟩ := hr1 0 (by omega) (by simpa only [Nat.add_zero] using he_nw)
      have hv1 : v1 = wordPack (nw.take e1Loc) := by
        simpa only [Nat.add_zero, List.getElem_cons_zero] using hv1_eq
      obtain ⟨_, hw2_eq⟩ := hw2 ((s2Lo - baseS2) + (s2Loc - s2Lo)) (by omega) (by omega)
      obtain ⟨_, hw3_eq⟩ := hw3 ((s2Lo + lBig - w3Base) + (s2Loc - s2Lo)) (by omega) (by omega)
      rw [List.getElem_drop, hw2_eq, List.getElem_drop, hw3_eq, hv1] at hne
      have hidx2 : baseS2 + ((s2Lo - baseS2) + (s2Loc - s2Lo)) = s2Loc := by omega
      have hidx3 : w3Base + ((s2Lo + lBig - w3Base) + (s2Loc - s2Lo)) = s2Loc + lBig := by omega
      simpa only [hidx2, hidx3] using hne
    · refine checkExpE1NoHit_sound hw2 hw3 (e1Lo + 1) r1 k h.2 (fun j hj hjnw ↦ ?_)
        e1Loc hlt (by omega) he_nw s2Loc hs_e1 hs_b hs_b24 hw3_base hw3_lo hw3_hi hs_n hs_nw h350
      obtain ⟨hsub, heq⟩ := hr1 (j + 1) (by omega) (by omega)
      refine ⟨Nat.lt_of_succ_lt_succ hsub, ?_⟩
      simpa only [List.getElem_cons_succ, show e1Lo + (j + 1) = (e1Lo + 1) + j by omega] using heq

private lemma checkExpSNoHit_sound {nw : List ℕ} {n baseE1 baseS2 w3Base : ℕ}
    {w1 w2 w3 : List ℕ}
    (hw1 : ∀ d, d < 25 → baseE1 + d ≤ nw.length →
      ∃ h : d < w1.length, w1[d]'h = wordPack (nw.take (baseE1 + d)))
    (hw2 : ∀ d, d < 25 → baseS2 + d ≤ nw.length →
      ∃ h : d < w2.length, w2[d]'h = wordPack (nw.take (baseS2 + d)))
    (hw3 : ∀ d, d < 73 → w3Base + d ≤ nw.length →
      ∃ h : d < w3.length, w3[d]'h = wordPack (nw.take (w3Base + d))) :
    ∀ (sLo : ℕ) (w0 : List ℕ),
      checkExpSNoHit n baseE1 baseS2 w3Base w1 w2 w3 sLo w0 = true →
      (∀ j, j < w0.length → sLo + j ≤ nw.length →
        ∃ h : j < w0.length, w0[j]'h = wordPack (nw.take (sLo + j))) →
      ∀ sLoc, sLo ≤ sLoc → sLoc < sLo + w0.length → sLoc ≤ nw.length →
        ∀ e1Loc, sLoc + 25 ≤ e1Loc → e1Loc ≤ sLoc + 1000 →
          baseE1 ≤ e1Loc → e1Loc ≤ baseE1 + 24 → e1Loc ≤ nw.length →
          ∀ s2Loc, e1Loc ≤ s2Loc → baseS2 ≤ s2Loc → s2Loc ≤ baseS2 + 24 →
            w3Base ≤ baseS2 + (e1Loc - sLoc) →
            w3Base ≤ s2Loc + (e1Loc - sLoc) → s2Loc + (e1Loc - sLoc) < w3Base + 73 →
            s2Loc + (e1Loc - sLoc) ≤ n → s2Loc + (e1Loc - sLoc) ≤ nw.length →
            350 * (s2Loc - e1Loc) < 141 * (e1Loc - sLoc) →
            wordPack (nw.take e1Loc) + wordPack (nw.take s2Loc) ≠
              wordPack (nw.take sLoc) + wordPack (nw.take (s2Loc + (e1Loc - sLoc)))
  | _, [], _, _, _, _, hs2 => by simp only [List.length_nil, Nat.add_zero] at hs2; omega
  | sLo, v0 :: r0, h, hw0, sLoc, hs1, hs2 => by
    intro hs_nw e1Loc he_25 he_1000 he_b he_b24 he_nw s2Loc hs_e1 hs_b hs_b24
      hw3_base hw3_lo hw3_hi hs_n hs_nw2 h350
    simp only [checkExpSNoHit, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hs1 with heq | hlt
    · subst sLo
      let e1Lo := natMax (sLoc + 25) baseE1
      let e1Hi := natMin (sLoc + 1000) (baseE1 + 24)
      have he1Lo : e1Lo ≤ e1Loc := by dsimp only [e1Lo]; rw [natMax_eq]; exact max_le he_25 he_b
      have he1Hi : e1Loc ≤ e1Hi := by
        dsimp only [e1Hi]; rw [natMin_eq]; exact le_min he_1000 he_b24
      have hble : Nat.ble e1Lo e1Hi = true := Nat.ble_eq.mpr (he1Lo.trans he1Hi)
      have hcnt_ne : Nat.beq (e1Hi + 1 - e1Lo) 0 = false :=
        nat_beq_false_iff.mpr (by omega)
      have hok : cond (Nat.beq (cond (Nat.ble e1Lo e1Hi) (e1Hi + 1 - e1Lo) 0) 0) true
          (checkExpE1NoHit n sLoc v0 baseS2 w3Base w2 w3 e1Lo (w1.drop (e1Lo - baseE1))
            (cond (Nat.ble e1Lo e1Hi) (e1Hi + 1 - e1Lo) 0)) = true := h.1
      rw [hble, Bool.cond_true, hcnt_ne, Bool.cond_false] at hok
      obtain ⟨_, hv0_eq⟩ := hw0 0 (by simp) (by simpa only [Nat.add_zero] using hs_nw)
      have hv0 : v0 = wordPack (nw.take sLoc) := by
        simpa only [Nat.add_zero, List.getElem_cons_zero] using hv0_eq
      have hbase_e1Lo : baseE1 ≤ e1Lo := by
        dsimp only [e1Lo]; rw [natMax_eq]; exact le_max_right _ _
      have he1Hi_ub : e1Hi ≤ baseE1 + 24 := by
        dsimp only [e1Hi]; rw [natMin_eq]; exact min_le_right _ _
      have hr1 : ∀ j, j < e1Hi + 1 - e1Lo → e1Lo + j ≤ nw.length →
          ∃ hj : j < (w1.drop (e1Lo - baseE1)).length,
            (w1.drop (e1Lo - baseE1))[j]'hj = wordPack (nw.take (e1Lo + j)) := by
        intro j hj hjnw
        obtain ⟨hw1_lt, hw1_eq⟩ := hw1 ((e1Lo - baseE1) + j) (by omega) (by omega)
        refine ⟨by rw [List.length_drop]; omega, ?_⟩
        rw [List.getElem_drop, hw1_eq, show baseE1 + ((e1Lo - baseE1) + j) = e1Lo + j by omega]
      rw [← hv0]
      exact checkExpE1NoHit_sound hw2 hw3 e1Lo (w1.drop (e1Lo - baseE1)) (e1Hi + 1 - e1Lo)
        hok hr1 e1Loc he1Lo (by omega) he_nw s2Loc hs_e1 hs_b hs_b24 hw3_base hw3_lo hw3_hi
        hs_n hs_nw2 h350
    · refine checkExpSNoHit_sound hw1 hw2 hw3 (sLo + 1) r0 h.2 (fun j hj hjnw ↦ ?_)
        sLoc hlt (by simp only [List.length_cons] at hs2; omega) hs_nw
        e1Loc he_25 he_1000 he_b he_b24 he_nw s2Loc hs_e1 hs_b hs_b24
        hw3_base hw3_lo hw3_hi hs_n hs_nw2 h350
      obtain ⟨hsub, heq⟩ := hw0 (j + 1) (by simp only [List.length_cons]; omega) (by omega)
      refine ⟨Nat.lt_of_succ_lt_succ hsub, ?_⟩
      simpa only [List.getElem_cons_succ, show sLo + (j + 1) = (sLo + 1) + j by omega] using heq

/-- Soundness of `checkExtExpandNoHit`: if `(l, y, toNatWord w) ∈ cands` and
`checkExtExpandNoHit cands = true`, then `List.subst crSubst w` contains no anagram pair at
`(sLoc, e1Loc, s2Loc, s2Loc + (e1Loc - sLoc))` within the extended preimage windows satisfying
`25 ≤ e1Loc - sLoc ≤ 1000` and `350 * (s2Loc - e1Loc) < 141 * (e1Loc - sLoc)`. -/
theorem not_isAnagram_of_checkExtExpandNoHit {cands : List (ℕ × ℕ × List ℕ)}
    (hchk : checkExtExpandNoHit cands = true)
    {l y : ℕ} {w : List (Fin 8)} (hmem : (l, y, toNatWord w) ∈ cands)
    {sLoc e1Loc s2Loc : ℕ}
    (hs1 : 1 ≤ sLoc) (hs25 : sLoc ≤ 25)
    (he_25 : sLoc + 25 ≤ e1Loc) (he_1000 : e1Loc ≤ sLoc + 1000)
    (he_lo : 13 * l + 1 ≤ e1Loc) (he_hi : e1Loc ≤ 13 * l + 25)
    (hs2_ge : e1Loc ≤ s2Loc)
    (hs2_lo : 13 * (l + y) + 1 ≤ s2Loc) (hs2_hi : s2Loc ≤ 13 * (l + y) + 25)
    (hs2_end : s2Loc + (e1Loc - sLoc) ≤ 13 * w.length)
    (h350 : 350 * (s2Loc - e1Loc) < 141 * (e1Loc - sLoc)) :
    ¬ (((List.subst crSubst w).drop sLoc).take (e1Loc - sLoc)).IsAnagram
        (((List.subst crSubst w).drop s2Loc).take (e1Loc - sLoc)) := by
  set se := toNatWord w
  set baseE1 := 13 * l + 1
  set baseS2 := 13 * (l + y) + 1
  set w3Base := baseS2 + (baseE1 - 25)
  have hitem : checkExpSNoHit (13 * se.length) baseE1 baseS2 w3Base
      (prefRange se baseE1 25) (prefRange se baseS2 25) (prefRange se w3Base 73)
      1 (prefRange se 1 25) = true := by
    induction cands with
    | nil => simp at hmem
    | cons c cs ih =>
      rcases c with ⟨l', y', se'⟩
      simp only [checkExtExpandNoHit, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp hmem with heq | hm
      · cases heq; exact hchk.1
      · exact ih hchk.2 hm
  set nw := substNat se
  have hnw_len : nw.length = 13 * se.length := length_substNat se
  have hse_len : se.length = w.length := length_toNatWord w
  have hw0_len : (prefRange se 1 25).length = 25 := by
    have hstart1 : 1 ≤ 13 * se.length := by omega
    rw [prefRange_eq se 1 25 hstart1, List.length_take, List.length_drop, length_prefPacked,
      length_substNat]
    omega
  have hw0 : ∀ j, j < (prefRange se 1 25).length → 1 + j ≤ nw.length →
      ∃ h : j < (prefRange se 1 25).length,
        (prefRange se 1 25)[j]'h = wordPack (nw.take (1 + j)) := fun j hj hjnw ↦
    getElem_prefRange_of_lt (hw0_len ▸ hj) (hnw_len ▸ hjnw)
  have hw1 : ∀ d, d < 25 → baseE1 + d ≤ nw.length →
      ∃ h : d < (prefRange se baseE1 25).length,
        (prefRange se baseE1 25)[d]'h = wordPack (nw.take (baseE1 + d)) := fun d hd hdnw ↦
    getElem_prefRange_of_lt hd (hnw_len ▸ hdnw)
  have hw2 : ∀ d, d < 25 → baseS2 + d ≤ nw.length →
      ∃ h : d < (prefRange se baseS2 25).length,
        (prefRange se baseS2 25)[d]'h = wordPack (nw.take (baseS2 + d)) := fun d hd hdnw ↦
    getElem_prefRange_of_lt hd (hnw_len ▸ hdnw)
  have hw3 : ∀ d, d < 73 → w3Base + d ≤ nw.length →
      ∃ h : d < (prefRange se w3Base 73).length,
        (prefRange se w3Base 73)[d]'h = wordPack (nw.take (w3Base + d)) := fun d hd hdnw ↦
    getElem_prefRange_of_lt hd (hnw_len ▸ hdnw)
  have hne := checkExpSNoHit_sound hw1 hw2 hw3 1 (prefRange se 1 25) hitem hw0
    sLoc hs1 (by rw [hw0_len]; omega) (by omega) e1Loc he_25 he_1000 he_lo he_hi (by omega)
    s2Loc hs2_ge hs2_lo hs2_hi (by omega) (by omega) (by omega) (by omega) (by omega) h350
  intro hAna
  have hwp := wordPack_eq_of_isAnagram hAna
  have hnw : nw = toNatWord (List.subst crSubst w) := substNat_toNatWord w
  rw [toNatWord_take_drop, toNatWord_take_drop, ← hnw] at hwp
  have heq_sum := (wordPack_slice_eq_iff (w := nw) (a := sLoc) (b := e1Loc) (c := s2Loc)
    (d := s2Loc + (e1Loc - sLoc)) (by omega) (by omega)).mp
      (by simpa only [Nat.add_sub_cancel_left] using hwp)
  exact hne heq_sum

/-- Extracts `((substNat se).drop start).take len` in `O(se.length)` recursion depth by dropping
`start / 13` blocks of `se` and expanding at most `len / 13 + 3` blocks. -/
def sliceSubWord (se : List ℕ) (start len : ℕ) : List ℕ :=
  ((substNat ((se.drop (start / 13)).take (len / 13 + 3))).drop (start % 13)).take len

private lemma sliceSubWord_eq (se : List ℕ) (start len : ℕ) :
    sliceSubWord se start len = ((substNat se).drop start).take len := by
  have hsub_toNat : ∀ u : List ℕ,
      substNat u = List.subst crBlock u := by
    intro u
    induction u with
    | nil => rfl
    | cons a us ih => simp only [substNat_cons, List.subst_cons, ih]
  have hunif : List.IsUniformSubst 13 crBlock := fun _ ↦ rfl
  have hqr : 13 * (start / 13) + start % 13 = start := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod' start 13
  have hr_lt : start % 13 < 13 := Nat.mod_lt start (by decide)
  have hlen_le : start % 13 + len ≤ 13 * (len / 13 + 3) := by
    have := Nat.div_add_mod' len 13
    have := Nat.mod_lt len (by decide : 0 < 13)
    omega
  rw [sliceSubWord, hsub_toNat, hsub_toNat, ← List.take_subst_mul hunif,
    ← List.drop_subst_mul hunif, List.drop_take, List.drop_drop, hqr, List.take_take,
    Nat.min_eq_left (by omega)]

/-- Intermediate expansion inner loop recording any `(25 ≤ l1 ≤ 78)` Abelian hits into `bkts`. -/
def checkPairRecord (se : List ℕ) (bkt : List (ℕ × List ℕ))
    (sLoc v0 e1Loc v1 l1 : ℕ) : ℕ → List ℕ → List ℕ → ℕ → Bool
  | _, _, _, 0 => true
  | s2Loc, v2 :: r2, v3 :: r3, cnt + 1 =>
    let ok := cond (Nat.beq (v1 + v2) (v0 + v3))
      (memPair (s2Loc - e1Loc)
        (normWord (sliceSubWord se (sLoc - 1) (s2Loc + l1 + 2 - sLoc))) bkt)
      true
    ok && checkPairRecord se bkt sLoc v0 e1Loc v1 l1 (s2Loc + 1) r2 r3 cnt
  | _, _, _, _ + 1 => false

/-- Intermediate expansion `e1Loc` loop (`25 ≤ l1 ≤ 78`, `350 * y1 ≤ 141 * l1 + 2459`). -/
def checkExpE1Bucket (se : List ℕ) (bkts : List (List (ℕ × List ℕ)))
    (n sLoc v0 baseS2 w3Base : ℕ) (w2 w3 : List ℕ) : ℕ → List ℕ → ℕ → Bool
  | _, _, 0 => true
  | e1Loc, v1 :: r1, cnt + 1 =>
    let l1 := e1Loc - sLoc
    let s2Lo := natMax e1Loc baseS2
    let s2Hi := natMin (e1Loc + (141 * l1 + 2459) / 350) (natMin (baseS2 + 24) (n - 1 - l1))
    let pcnt := cond (Nat.ble s2Lo s2Hi) (s2Hi + 1 - s2Lo) 0
    let bkt := (bkts.drop (l1 - 25)).headD []
    let ok := cond (Nat.beq pcnt 0) true
      (checkPairRecord se bkt sLoc v0 e1Loc v1 l1 s2Lo
        (w2.drop (s2Lo - baseS2)) (w3.drop (s2Lo + l1 - w3Base)) pcnt)
    ok && checkExpE1Bucket se bkts n sLoc v0 baseS2 w3Base w2 w3 (e1Loc + 1) r1 cnt
  | _, [], _ + 1 => false

/-- Intermediate expansion `sLoc ∈ [1 .. 25]` loop (`25 ≤ l1 ≤ 78`). -/
def checkExpSBucket (se : List ℕ) (bkts : List (List (ℕ × List ℕ)))
    (n baseE1 baseS2 w3Base : ℕ) (w1 w2 w3 : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | sLoc, v0 :: r0 =>
    let e1Lo := natMax (sLoc + 25) baseE1
    let e1Hi := natMin (sLoc + 78) (baseE1 + 24)
    let cnt := cond (Nat.ble e1Lo e1Hi) (e1Hi + 1 - e1Lo) 0
    let ok := cond (Nat.beq cnt 0) true
      (checkExpE1Bucket se bkts n sLoc v0 baseS2 w3Base w2 w3 e1Lo
        (w1.drop (e1Lo - baseE1)) cnt)
    ok && checkExpSBucket se bkts n baseE1 baseS2 w3Base w1 w2 w3 (sLoc + 1) r0

/-- Verifies that every Level-2 candidate `(l2, y2, se2)` expands only into normalized Level-1
candidates recorded in `bkts` (`bkts[l1 - 25]` for `25 ≤ l1 ≤ 78`). -/
def checkExtExpandBucket (bkts : List (List (ℕ × List ℕ))) : List (ℕ × ℕ × List ℕ) → Bool
  | [] => true
  | (l, y, se) :: rest =>
    let baseE1 := 13 * l + 1
    let baseS2 := 13 * (l + y) + 1
    let w3Base := baseS2 + (baseE1 - 25)
    let w0 := prefRange se 1 25
    let w1 := prefRange se baseE1 25
    let w2 := prefRange se baseS2 25
    let w3 := prefRange se w3Base 73
    checkExpSBucket se bkts (13 * se.length) baseE1 baseS2 w3Base w1 w2 w3 1 w0 &&
      checkExtExpandBucket bkts rest

private lemma checkPairRecord_sound {se : List ℕ} {bkt : List (ℕ × List ℕ)}
    {sLoc v0 e1Loc v1 l1 : ℕ} :
    ∀ (s2Lo : ℕ) (l2 l3 : List ℕ) (cnt : ℕ),
      checkPairRecord se bkt sLoc v0 e1Loc v1 l1 s2Lo l2 l3 cnt = true →
      ∀ s2Loc, s2Lo ≤ s2Loc → s2Loc < s2Lo + cnt →
        ∃ (h2 : s2Loc - s2Lo < l2.length) (h3 : s2Loc - s2Lo < l3.length),
          (v1 + l2[s2Loc - s2Lo]'h2 = v0 + l3[s2Loc - s2Lo]'h3 →
            (s2Loc - e1Loc,
              normWord (((substNat se).drop (sLoc - 1)).take (s2Loc + l1 + 2 - sLoc))) ∈ bkt)
  | _, _, _, 0, _, _, _, hs2 => absurd hs2 (by omega)
  | _, [], _, _ + 1, h, _, _, _ => by simp [checkPairRecord] at h
  | _, _ :: _, [], _ + 1, h, _, _, _ => by simp [checkPairRecord] at h
  | s2Lo, v2 :: r2, v3 :: r3, k + 1, h, s2Loc, hs1, hs2 => by
    simp only [checkPairRecord, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hs1 with rfl | hlt
    · refine ⟨by simp, by simp, fun heq ↦ ?_⟩
      simp only [Nat.sub_self, List.getElem_cons_zero] at heq
      have hbeq : Nat.beq (v1 + v2) (v0 + v3) = true := Nat.beq_eq.mpr heq
      have h1 := h.1
      rw [hbeq, Bool.cond_true, memPair_iff, sliceSubWord_eq] at h1
      exact h1
    · obtain ⟨h2, h3, himp⟩ :=
        checkPairRecord_sound (s2Lo + 1) r2 r3 k h.2 s2Loc hlt (by omega)
      have hidx : s2Loc - s2Lo = (s2Loc - (s2Lo + 1)) + 1 := by omega
      refine ⟨by rw [hidx, List.length_cons]; exact Nat.succ_lt_succ h2,
        by rw [hidx, List.length_cons]; exact Nat.succ_lt_succ h3, fun heq ↦ ?_⟩
      apply himp
      simpa only [hidx, List.getElem_cons_succ] using heq

private lemma checkExpE1Bucket_sound {se : List ℕ} {bkts : List (List (ℕ × List ℕ))}
    {n sLoc v0 baseS2 w3Base : ℕ} {w2 w3 : List ℕ}
    (hw2 : ∀ d, d < 25 → baseS2 + d ≤ (substNat se).length →
      ∃ h : d < w2.length, w2[d]'h = wordPack ((substNat se).take (baseS2 + d)))
    (hw3 : ∀ d, d < 73 → w3Base + d ≤ (substNat se).length →
      ∃ h : d < w3.length, w3[d]'h = wordPack ((substNat se).take (w3Base + d))) :
    ∀ (e1Lo : ℕ) (r1 : List ℕ) (cnt : ℕ),
      checkExpE1Bucket se bkts n sLoc v0 baseS2 w3Base w2 w3 e1Lo r1 cnt = true →
      (∀ j, j < cnt → e1Lo + j ≤ (substNat se).length →
        ∃ h : j < r1.length, r1[j]'h = wordPack ((substNat se).take (e1Lo + j))) →
      ∀ e1Loc, e1Lo ≤ e1Loc → e1Loc < e1Lo + cnt → e1Loc ≤ (substNat se).length →
        ∀ s2Loc, e1Loc ≤ s2Loc → baseS2 ≤ s2Loc → s2Loc ≤ baseS2 + 24 →
          w3Base ≤ baseS2 + (e1Loc - sLoc) →
          w3Base ≤ s2Loc + (e1Loc - sLoc) → s2Loc + (e1Loc - sLoc) < w3Base + 73 →
          s2Loc + (e1Loc - sLoc) + 1 ≤ n → s2Loc + (e1Loc - sLoc) ≤ (substNat se).length →
          350 * (s2Loc - e1Loc) ≤ 141 * (e1Loc - sLoc) + 2459 →
          wordPack ((substNat se).take e1Loc) + wordPack ((substNat se).take s2Loc) =
            v0 + wordPack ((substNat se).take (s2Loc + (e1Loc - sLoc))) →
          (s2Loc - e1Loc,
            normWord (((substNat se).drop (sLoc - 1)).take (s2Loc + (e1Loc - sLoc) + 2 - sLoc))) ∈
            (bkts.drop (e1Loc - sLoc - 25)).headD []
  | _, _, 0, _, _, _, _, he2 => absurd he2 (by omega)
  | _, [], _ + 1, h, _, _, _, _ => by simp [checkExpE1Bucket] at h
  | e1Lo, v1 :: r1, k + 1, h, hr1, e1Loc, he1, he2 => by
    intro he_nw s2Loc hs_e1 hs_b hs_b24 hw3_base hw3_lo hw3_hi hs_n hs_nw h350 heq
    simp only [checkExpE1Bucket, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le he1 with heq1 | hlt
    · subst e1Lo
      set l1 := e1Loc - sLoc
      have hy_ub : s2Loc ≤ e1Loc + (141 * l1 + 2459) / 350 := by
        have hdiv : s2Loc - e1Loc ≤ (141 * l1 + 2459) / 350 :=
          (Nat.le_div_iff_mul_le (by decide : 0 < 350)).mpr (by omega)
        omega
      let s2Lo := natMax e1Loc baseS2
      let s2Hi := natMin (e1Loc + (141 * l1 + 2459) / 350) (natMin (baseS2 + 24) (n - 1 - l1))
      have hs2Lo_base : baseS2 ≤ s2Lo := by
        dsimp only [s2Lo]; rw [natMax_eq]; exact le_max_right _ _
      have hs2Lo : s2Lo ≤ s2Loc := by dsimp only [s2Lo]; rw [natMax_eq]; exact max_le hs_e1 hs_b
      have hs2Hi : s2Loc ≤ s2Hi := by
        dsimp only [s2Hi]; rw [natMin_eq, natMin_eq]
        exact le_min hy_ub (le_min hs_b24 (by omega))
      have hble : Nat.ble s2Lo s2Hi = true := Nat.ble_eq.mpr (hs2Lo.trans hs2Hi)
      have hcnt_ne : Nat.beq (s2Hi + 1 - s2Lo) 0 = false :=
        nat_beq_false_iff.mpr (by omega)
      have hok : cond (Nat.beq (cond (Nat.ble s2Lo s2Hi) (s2Hi + 1 - s2Lo) 0) 0) true
          (checkPairRecord se ((bkts.drop (l1 - 25)).headD []) sLoc v0 e1Loc v1 l1 s2Lo
            (w2.drop (s2Lo - baseS2)) (w3.drop (s2Lo + l1 - w3Base))
            (cond (Nat.ble s2Lo s2Hi) (s2Hi + 1 - s2Lo) 0)) = true := h.1
      rw [hble, Bool.cond_true, hcnt_ne, Bool.cond_false] at hok
      obtain ⟨h2, h3, himp⟩ := checkPairRecord_sound s2Lo _ _ _ hok s2Loc hs2Lo (by omega)
      obtain ⟨_, hv1_eq⟩ := hr1 0 (by omega) (by simpa only [Nat.add_zero] using he_nw)
      have hv1 : v1 = wordPack ((substNat se).take e1Loc) := by
        simpa only [Nat.add_zero, List.getElem_cons_zero] using hv1_eq
      obtain ⟨_, hw2_eq⟩ := hw2 ((s2Lo - baseS2) + (s2Loc - s2Lo)) (by omega) (by omega)
      obtain ⟨_, hw3_eq⟩ := hw3 ((s2Lo + l1 - w3Base) + (s2Loc - s2Lo)) (by omega) (by omega)
      apply himp
      rw [List.getElem_drop, hw2_eq, List.getElem_drop, hw3_eq, hv1]
      have hidx2 : baseS2 + ((s2Lo - baseS2) + (s2Loc - s2Lo)) = s2Loc := by omega
      have hidx3 : w3Base + ((s2Lo + l1 - w3Base) + (s2Loc - s2Lo)) = s2Loc + l1 := by omega
      simpa only [hidx2, hidx3] using heq
    · refine checkExpE1Bucket_sound hw2 hw3 (e1Lo + 1) r1 k h.2 (fun j hj hjnw ↦ ?_)
        e1Loc hlt (by omega) he_nw s2Loc hs_e1 hs_b hs_b24
        hw3_base hw3_lo hw3_hi hs_n hs_nw h350 heq
      obtain ⟨hsub, heqj⟩ := hr1 (j + 1) (by omega) (by omega)
      refine ⟨Nat.lt_of_succ_lt_succ hsub, ?_⟩
      simpa only [List.getElem_cons_succ, show e1Lo + (j + 1) = (e1Lo + 1) + j by omega] using heqj

private lemma checkExpSBucket_sound {se : List ℕ} {bkts : List (List (ℕ × List ℕ))}
    {n baseE1 baseS2 w3Base : ℕ} {w1 w2 w3 : List ℕ}
    (hw1 : ∀ d, d < 25 → baseE1 + d ≤ (substNat se).length →
      ∃ h : d < w1.length, w1[d]'h = wordPack ((substNat se).take (baseE1 + d)))
    (hw2 : ∀ d, d < 25 → baseS2 + d ≤ (substNat se).length →
      ∃ h : d < w2.length, w2[d]'h = wordPack ((substNat se).take (baseS2 + d)))
    (hw3 : ∀ d, d < 73 → w3Base + d ≤ (substNat se).length →
      ∃ h : d < w3.length, w3[d]'h = wordPack ((substNat se).take (w3Base + d))) :
    ∀ (sLo : ℕ) (w0 : List ℕ),
      checkExpSBucket se bkts n baseE1 baseS2 w3Base w1 w2 w3 sLo w0 = true →
      (∀ j, j < w0.length → sLo + j ≤ (substNat se).length →
        ∃ h : j < w0.length, w0[j]'h = wordPack ((substNat se).take (sLo + j))) →
      ∀ sLoc, sLo ≤ sLoc → sLoc < sLo + w0.length → sLoc ≤ (substNat se).length →
        ∀ e1Loc, sLoc + 25 ≤ e1Loc → e1Loc ≤ sLoc + 78 →
          baseE1 ≤ e1Loc → e1Loc ≤ baseE1 + 24 → e1Loc ≤ (substNat se).length →
          ∀ s2Loc, e1Loc ≤ s2Loc → baseS2 ≤ s2Loc → s2Loc ≤ baseS2 + 24 →
            w3Base ≤ baseS2 + (e1Loc - sLoc) →
            w3Base ≤ s2Loc + (e1Loc - sLoc) → s2Loc + (e1Loc - sLoc) < w3Base + 73 →
            s2Loc + (e1Loc - sLoc) + 1 ≤ n → s2Loc + (e1Loc - sLoc) ≤ (substNat se).length →
            350 * (s2Loc - e1Loc) ≤ 141 * (e1Loc - sLoc) + 2459 →
            wordPack ((substNat se).take e1Loc) + wordPack ((substNat se).take s2Loc) =
              wordPack ((substNat se).take sLoc) +
                wordPack ((substNat se).take (s2Loc + (e1Loc - sLoc))) →
            (s2Loc - e1Loc,
              normWord (((substNat se).drop (sLoc - 1)).take (s2Loc + (e1Loc - sLoc) + 2 - sLoc))) ∈
              (bkts.drop (e1Loc - sLoc - 25)).headD []
  | _, [], _, _, _, _, hs2 => by simp only [List.length_nil, Nat.add_zero] at hs2; omega
  | sLo, v0 :: r0, h, hw0, sLoc, hs1, hs2 => by
    intro hs_nw e1Loc he_25 he_78 he_b he_b24 he_nw s2Loc hs_e1 hs_b hs_b24
      hw3_base hw3_lo hw3_hi hs_n hs_nw2 h350 heq
    simp only [checkExpSBucket, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hs1 with heq1 | hlt
    · subst sLo
      let e1Lo := natMax (sLoc + 25) baseE1
      let e1Hi := natMin (sLoc + 78) (baseE1 + 24)
      have he1Lo : e1Lo ≤ e1Loc := by dsimp only [e1Lo]; rw [natMax_eq]; exact max_le he_25 he_b
      have he1Hi : e1Loc ≤ e1Hi := by
        dsimp only [e1Hi]; rw [natMin_eq]; exact le_min he_78 he_b24
      have hble : Nat.ble e1Lo e1Hi = true := Nat.ble_eq.mpr (he1Lo.trans he1Hi)
      have hcnt_ne : Nat.beq (e1Hi + 1 - e1Lo) 0 = false :=
        nat_beq_false_iff.mpr (by omega)
      have hok : cond (Nat.beq (cond (Nat.ble e1Lo e1Hi) (e1Hi + 1 - e1Lo) 0) 0) true
          (checkExpE1Bucket se bkts n sLoc v0 baseS2 w3Base w2 w3 e1Lo
            (w1.drop (e1Lo - baseE1)) (cond (Nat.ble e1Lo e1Hi) (e1Hi + 1 - e1Lo) 0)) = true :=
        h.1
      rw [hble, Bool.cond_true, hcnt_ne, Bool.cond_false] at hok
      obtain ⟨_, hv0_eq⟩ := hw0 0 (by simp) (by simpa only [Nat.add_zero] using hs_nw)
      have hv0 : v0 = wordPack ((substNat se).take sLoc) := by
        simpa only [Nat.add_zero, List.getElem_cons_zero] using hv0_eq
      have hbase_e1Lo : baseE1 ≤ e1Lo := by
        dsimp only [e1Lo]; rw [natMax_eq]; exact le_max_right _ _
      have he1Hi_ub : e1Hi ≤ baseE1 + 24 := by
        dsimp only [e1Hi]; rw [natMin_eq]; exact min_le_right _ _
      have hr1 : ∀ j, j < e1Hi + 1 - e1Lo → e1Lo + j ≤ (substNat se).length →
          ∃ hj : j < (w1.drop (e1Lo - baseE1)).length,
            (w1.drop (e1Lo - baseE1))[j]'hj = wordPack ((substNat se).take (e1Lo + j)) := by
        intro j hj hjnw
        obtain ⟨hw1_lt, hw1_eq⟩ := hw1 ((e1Lo - baseE1) + j) (by omega) (by omega)
        refine ⟨by rw [List.length_drop]; omega, ?_⟩
        rw [List.getElem_drop, hw1_eq, show baseE1 + ((e1Lo - baseE1) + j) = e1Lo + j by omega]
      rw [← hv0] at heq
      exact checkExpE1Bucket_sound hw2 hw3 e1Lo (w1.drop (e1Lo - baseE1)) (e1Hi + 1 - e1Lo)
        hok hr1 e1Loc he1Lo (by omega) he_nw s2Loc hs_e1 hs_b hs_b24
        hw3_base hw3_lo hw3_hi hs_n hs_nw2 h350 heq
    · refine checkExpSBucket_sound hw1 hw2 hw3 (sLo + 1) r0 h.2 (fun j hj hjnw ↦ ?_)
        sLoc hlt (by simp only [List.length_cons] at hs2; omega) hs_nw
        e1Loc he_25 he_78 he_b he_b24 he_nw s2Loc hs_e1 hs_b hs_b24
        hw3_base hw3_lo hw3_hi hs_n hs_nw2 h350 heq
      obtain ⟨hsub, heqj⟩ := hw0 (j + 1) (by simp only [List.length_cons]; omega) (by omega)
      refine ⟨Nat.lt_of_succ_lt_succ hsub, ?_⟩
      simpa only [List.getElem_cons_succ, show sLo + (j + 1) = (sLo + 1) + j by omega] using heqj

/-- Soundness of `checkExtExpandBucket`: if `(l, y, toNatWord w) ∈ cands` and
`checkExtExpandBucket bkts cands = true`, then any Abelian pair at `(sLoc, e1Loc, s2Loc)` in
`List.subst crSubst w` with `25 ≤ l1 ≤ 78` and `350 * y1 ≤ 141 * l1 + 2459` has its normalized
`(2 * l1 + y1 + 2)` window recorded in `(bkts.drop (l1 - 25)).headD []`. -/
theorem mem_bucket_of_checkExtExpandBucket {bkts : List (List (ℕ × List ℕ))}
    {cands : List (ℕ × ℕ × List ℕ)} (hchk : checkExtExpandBucket bkts cands = true)
    {l y : ℕ} {w : List (Fin 8)} (hmem : (l, y, toNatWord w) ∈ cands)
    {sLoc e1Loc s2Loc : ℕ}
    (hs1 : 1 ≤ sLoc) (hs25 : sLoc ≤ 25)
    (he_25 : sLoc + 25 ≤ e1Loc) (he_78 : e1Loc ≤ sLoc + 78)
    (he_lo : 13 * l + 1 ≤ e1Loc) (he_hi : e1Loc ≤ 13 * l + 25)
    (hs2_ge : e1Loc ≤ s2Loc)
    (hs2_lo : 13 * (l + y) + 1 ≤ s2Loc) (hs2_hi : s2Loc ≤ 13 * (l + y) + 25)
    (hs2_end : s2Loc + (e1Loc - sLoc) + 1 ≤ 13 * w.length)
    (h350 : 350 * (s2Loc - e1Loc) ≤ 141 * (e1Loc - sLoc) + 2459)
    (hAna : (((List.subst crSubst w).drop sLoc).take (e1Loc - sLoc)).IsAnagram
      (((List.subst crSubst w).drop s2Loc).take (e1Loc - sLoc))) :
    (s2Loc - e1Loc,
      toNatWord (normFinWord (((List.subst crSubst w).drop (sLoc - 1)).take
        (2 * (e1Loc - sLoc) + (s2Loc - e1Loc) + 2)))) ∈
      (bkts.drop (e1Loc - sLoc - 25)).headD [] := by
  set se := toNatWord w
  set baseE1 := 13 * l + 1
  set baseS2 := 13 * (l + y) + 1
  set w3Base := baseS2 + (baseE1 - 25)
  have hitem : checkExpSBucket se bkts (13 * se.length) baseE1 baseS2 w3Base
      (prefRange se baseE1 25) (prefRange se baseS2 25) (prefRange se w3Base 73)
      1 (prefRange se 1 25) = true := by
    induction cands with
    | nil => simp at hmem
    | cons c cs ih =>
      rcases c with ⟨l', y', se'⟩
      simp only [checkExtExpandBucket, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp hmem with heq | hm
      · cases heq; exact hchk.1
      · exact ih hchk.2 hm
  set nw := substNat se
  have hnw_len : nw.length = 13 * se.length := length_substNat se
  have hse_len : se.length = w.length := length_toNatWord w
  have hsub_len : (substNat se).length = 13 * w.length := by rw [length_substNat, hse_len]
  have hw0_len : (prefRange se 1 25).length = 25 := by
    have hstart1 : 1 ≤ 13 * se.length := by omega
    rw [prefRange_eq se 1 25 hstart1, List.length_take, List.length_drop, length_prefPacked,
      length_substNat]
    omega
  have hw0 : ∀ j, j < (prefRange se 1 25).length → 1 + j ≤ nw.length →
      ∃ h : j < (prefRange se 1 25).length,
        (prefRange se 1 25)[j]'h = wordPack (nw.take (1 + j)) := fun j hj hjnw ↦
    getElem_prefRange_of_lt (hw0_len ▸ hj) (hnw_len ▸ hjnw)
  have hw1 : ∀ d, d < 25 → baseE1 + d ≤ nw.length →
      ∃ h : d < (prefRange se baseE1 25).length,
        (prefRange se baseE1 25)[d]'h = wordPack (nw.take (baseE1 + d)) := fun d hd hdnw ↦
    getElem_prefRange_of_lt hd (hnw_len ▸ hdnw)
  have hw2 : ∀ d, d < 25 → baseS2 + d ≤ nw.length →
      ∃ h : d < (prefRange se baseS2 25).length,
        (prefRange se baseS2 25)[d]'h = wordPack (nw.take (baseS2 + d)) := fun d hd hdnw ↦
    getElem_prefRange_of_lt hd (hnw_len ▸ hdnw)
  have hw3 : ∀ d, d < 73 → w3Base + d ≤ nw.length →
      ∃ h : d < (prefRange se w3Base 73).length,
        (prefRange se w3Base 73)[d]'h = wordPack (nw.take (w3Base + d)) := fun d hd hdnw ↦
    getElem_prefRange_of_lt hd (hnw_len ▸ hdnw)
  have hnw : nw = toNatWord (List.subst crSubst w) := substNat_toNatWord w
  have hwp := wordPack_eq_of_isAnagram hAna
  rw [toNatWord_take_drop, toNatWord_take_drop, ← hnw] at hwp
  have heq_sum := (wordPack_slice_eq_iff (w := nw) (a := sLoc) (b := e1Loc) (c := s2Loc)
    (d := s2Loc + (e1Loc - sLoc)) (by omega) (by omega)).mp
      (by simpa only [Nat.add_sub_cancel_left] using hwp)
  have hres := checkExpSBucket_sound hw1 hw2 hw3 1 (prefRange se 1 25) hitem hw0
    sLoc hs1 (by rw [hw0_len]; omega) (by omega) e1Loc he_25 he_78 he_lo he_hi (by omega)
    s2Loc hs2_ge hs2_lo hs2_hi (by omega) (by omega) (by omega) (by omega) (by omega) h350 heq_sum
  have hlen_win : s2Loc + (e1Loc - sLoc) + 2 - sLoc =
      2 * (e1Loc - sLoc) + (s2Loc - e1Loc) + 2 := by omega
  rw [hlen_win] at hres
  rw [toNatWord_normFinWord, toNatWord_take_drop, ← hnw]
  exact hres

lemma checkSmallWords_append {tbl : List ℕ} {xs ys : List (List ℕ)}
    (hx : checkSmallWords tbl xs = true) (hy : checkSmallWords tbl ys = true) :
    checkSmallWords tbl (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    simp only [List.cons_append, checkSmallWords, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩

lemma checkPreWordsBucket_append {bkts : List (List (ℕ × List ℕ))} {tbl : List ℕ}
    {xs ys : List (List ℕ)}
    (hx : checkPreWordsBucket bkts tbl xs = true) (hy : checkPreWordsBucket bkts tbl ys = true) :
    checkPreWordsBucket bkts tbl (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    simp only [List.cons_append, checkPreWordsBucket, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩

lemma checkExtExpandBucket_append {bkts : List (List (ℕ × List ℕ))}
    {xs ys : List (ℕ × ℕ × List ℕ)}
    (hx : checkExtExpandBucket bkts xs = true) (hy : checkExtExpandBucket bkts ys = true) :
    checkExtExpandBucket bkts (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    rcases x with ⟨l, y, se⟩
    simp only [List.cons_append, checkExtExpandBucket, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩

lemma checkExtExpandNoHit_append {xs ys : List (ℕ × ℕ × List ℕ)}
    (hx : checkExtExpandNoHit xs = true) (hy : checkExtExpandNoHit ys = true) :
    checkExtExpandNoHit (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    rcases x with ⟨l, y, se⟩
    simp only [List.cons_append, checkExtExpandNoHit, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩

end Checkers

end Papers.arxiv_2312_16665
