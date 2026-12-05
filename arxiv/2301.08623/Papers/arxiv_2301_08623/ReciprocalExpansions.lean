module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karma Dajani, Slade Sanderson, "Ergodic
   properties of a parameterised family of symmetric golden maps: the matching phenomenon
   revisited", arXiv:2301.08623, https://arxiv.org/abs/2301.08623. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08623.MatchingWords

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix Lemmas A.1–A.2 and Lemma 2.15 (Reciprocal Endpoint Expansions)

Formalizes the technical appendix lemmas and Lemma 2.15 of Dajani and Sanderson
(arXiv:2301.08623):
- Lemma A.1 (`reciprocal_expansions`): periodic `β`-expansions of `1 / α_d^-`, `1 / α_d^+`,
  and `1 - 1 / α_d^+` for `d ∈ ℳ_U`,
- Lemma A.2 (`lex_ineq_lemma`): lexicographical shift dominance for the periodic blocks,
- Lemma 2.15 (`reciprocal_endpt_lem`): `B^j(1 / α_d^-) ≤ 1 / α_d^-` and
  `B^j(1 - 1 / α_d^+) ≤ 1 / α_d^+` for all `j : ℕ` (in particular for `j > 0`).
-/

public section

namespace Papers.arxiv_2301_08623

open Set

/-! ### Appendix Lemma A.1: Periodic `β`-expansions of `1/α_d^-`, `1/α_d^+`, and `1 - 1/α_d^+` -/

private lemma getD_eq_getElem {α : Type*} {l : List α} {i : ℕ} {d : α} (hi : i < l.length) :
    l.getD i d = l[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
private lemma getLastD_eq_getD {α : Type*} {l : List α} {d : α} :
    l.getLastD d = l.getD (l.length - 1) d := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
private lemma getLastD_eq_getLast {α : Type*} {l : List α} {d : α} (hne : l ≠ []) :
    l.getLastD d = l.getLast hne := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]; rfl
private lemma getD_append_left {α : Type*} {u v : List α} {i : ℕ} {d : α} (h : i < u.length) :
    (u ++ v).getD i d = u.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
private lemma getD_append_right {α : Type*} {u v : List α} {i : ℕ} {d : α} (h : u.length ≤ i) :
    (u ++ v).getD i d = v.getD (i - u.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]
private lemma getD_take {α : Type*} {u : List α} {n i : ℕ} {d : α} (h : i < n) :
    (u.take n).getD i d = u.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]
private lemma getD_drop {α : Type*} {u : List α} {n i : ℕ} {d : α} :
    (u.drop n).getD i d = u.getD (n + i) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
private lemma getD_map {α γ : Type*} {f : α → γ} {u : List α} {i : ℕ} {da : α} {dc : γ}
    (hi : i < u.length) : (u.map f).getD i dc = f (u.getD i da) := by
  rw [getD_eq_getElem (by simp; omega), List.getElem_map, getD_eq_getElem hi]
private lemma list_split_at {α : Type*} (l : List α) {k : ℕ} (hk : k < l.length) (d : α) :
    l = l.take k ++ [l.getD k d] ++ l.drop (k + 1) := by
  rw [getD_eq_getElem hk]
  conv_lhs => rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hk]
  simp
private lemma list_split_last {α : Type*} {l : List α} (hne : l ≠ []) (d : α) :
    l = l.take (l.length - 1) ++ [l.getLastD d] := by
  conv_lhs =>
    rw [← List.dropLast_append_getLast hne, ← getLastD_eq_getLast (d := d) hne,
      List.dropLast_eq_take]
private lemma take_succ_getD {α : Type*} (l : List α) {k : ℕ} (hk : k < l.length) (d : α) :
    l.take (k + 1) = l.take k ++ [l.getD k d] := by
  rw [getD_eq_getElem hk, List.take_succ_eq_append_getElem hk]
private lemma rot_at_append {α : Type*} (u v : List α) :
    (u ++ v).drop u.length ++ (u ++ v).take u.length = v ++ u := by
  rw [List.drop_left, List.take_left]
private lemma isBinary_of_fin {w : List ℤ} (h1 : ∀ a ∈ w, a = 0 ∨ a = 1)
    (h2 : ∀ i : Fin w.length, i.1 + 1 < w.length → w.getD i.1 0 = 0 ∨ w.getD (i.1 + 1) 0 = 0) :
    IsBinaryNoConsecOnes w := ⟨h1, fun i hi => h2 ⟨i, by omega⟩ hi⟩
private lemma drop_sub_of_drop3 {w : List ℤ} {a b c : ℤ} {m : ℕ} (hm : 3 ≤ m)
    (h : w.drop (m - 3) = [a, b, c]) :
    w.drop (m - 2) = [b, c] ∧ w.drop (m - 1) = [c] ∧
    w.getD (m - 3) 0 = a ∧ w.getD (m - 2) 0 = b ∧ w.getD (m - 1) 0 = c :=
  ⟨by simpa [List.drop_drop, show m - 3 + 1 = m - 2 by omega] using congrArg (List.drop 1) h,
   by simpa [List.drop_drop, show m - 3 + 2 = m - 1 by omega] using congrArg (List.drop 2) h,
   by simpa [getD_drop] using congrArg (fun l => l.getD 0 0) h,
   by simpa [getD_drop, show m - 3 + 1 = m - 2 by omega] using congrArg (fun l => l.getD 1 0) h,
   by simpa [getD_drop, show m - 3 + 2 = m - 1 by omega] using congrArg (fun l => l.getD 2 0) h⟩

/-- The purely periodic sequence `w^∞` obtained by repeating a finite word `w`. -/
def periodicSeq (w : List ℤ) : ℕ → ℤ := fun k => w.getD (k % w.length) 0

/-- Evaluating `periodicSeq w` at index `k` returns `w.getD (k % w.length) 0`. -/
@[simp, grind =]
lemma periodicSeq_apply (w : List ℤ) (k : ℕ) : periodicSeq w k = w.getD (k % w.length) 0 := by rfl

/-- Unfolding equation for `periodicSeq` at index `k`. -/
lemma periodicSeq_def (w : List ℤ) (k : ℕ) : periodicSeq w k = w.getD (k % w.length) 0 := by rfl

private lemma wBlock_vals : wBlock 0 = [0, 0] ∧ wBlock 1 = [0, 0, 1] ∧ wBlock 2 = [0, 1] ∧
    (∀ h0, wBlock ⟨0, h0⟩ = [0, 0]) ∧ (∀ h1, wBlock ⟨1, h1⟩ = [0, 0, 1]) ∧
    (∀ h2, wBlock ⟨2, h2⟩ = [0, 1]) :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
private lemma dualBlock_vals : dualBlock 0 = 2 ∧ dualBlock 1 = 1 ∧ dualBlock 2 = 0 ∧
    (∀ h0, dualBlock ⟨0, h0⟩ = 2) ∧ (∀ h1, dualBlock ⟨1, h1⟩ = 1) ∧
    (∀ h2, dualBlock ⟨2, h2⟩ = 0) :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
private lemma blockEndDigit_vals :
    blockEndDigit 0 = 1 ∧ blockEndDigit 1 = 0 ∧ blockEndDigit 2 = 0 := ⟨rfl, rfl, rfl⟩

/-- The `β`-expansion sequence of an iterate `B^[j] x` equals the `j`-fold shift of `bSeq x`. -/
lemma bSeq_iterate (x : ℝ) (j : ℕ) : bSeq (B^[j] x) = shift j (bSeq x) := by
  ext k; rw [bSeq_def, shift_def, bSeq_def, ← Function.iterate_add_apply]

private lemma bSeq_eq_periodicSeq_of_fixed {x : ℝ} {p : List ℤ}
    (hp : IsBinaryNoConsecOnes p) (hlen : 2 ≤ p.length) (hx0 : 0 ≤ x)
    (hx_lt : if p.getLastD 0 = 0 then x < 1 else x < 1 / β)
    (hfix : β ^ p.length * (x - wordVal p) = x) : bSeq x = periodicSeq p := by
  have hpow := pow_pos β_pos p.length
  have hdiff : x - wordVal p = x / β ^ p.length := by rw [eq_div_iff hpow.ne', mul_comm, hfix]
  have hx_cyl : x ∈ betaCyl p := by
    rw [betaCyl_eq_Ico hp hlen]; split_ifs at hx_lt ⊢
    · exact ⟨by nlinarith [div_nonneg hx0 hpow.le],
        by linarith [div_lt_div_of_pos_right hx_lt hpow]⟩
    · have : x / β ^ p.length < 1 / β ^ (p.length + 1) := by
        rw [pow_succ', ← div_div]; exact div_lt_div_of_pos_right hx_lt hpow
      exact ⟨by nlinarith [div_nonneg hx0 hpow.le], by linarith⟩
  have hfixB : B^[p.length] x = x := by
    rw [B_iterate_eq hx_cyl.1 p.length,
      show ∑ j ∈ Finset.range p.length, (bSeq x j : ℝ) / β ^ (j + 1) = wordVal p from
        Finset.sum_congr rfl fun j hj => by rw [hx_cyl.2 j (Finset.mem_range.mp hj)], hfix]
  have hiter : ∀ q, B^[q * p.length] x = x := fun q => by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, hfixB]
  ext k; rw [bSeq_def, periodicSeq_apply]
  conv_lhs =>
    rw [show k = k % p.length + (k / p.length) * p.length by rw [mul_comm, Nat.mod_add_div],
      Function.iterate_add_apply, hiter, ← bSeq_def]
  exact hx_cyl.2 _ (Nat.mod_lt k (by omega))
private lemma bSeq_eq_periodicSeq_zero {x : ℝ} {u : List ℤ}
    (hu : IsBinaryNoConsecOnes u) (hlen : 1 ≤ u.length) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hfix : β ^ (u.length + 1) * (x - wordVal u) = x) : bSeq x = periodicSeq (u ++ [0]) :=
  bSeq_eq_periodicSeq_of_fixed
    (isBinaryNoConsecOnes_append hu (isBinary_of_fin (by decide) (by decide)) (Or.inr rfl))
    (by simp; omega) hx0 (by simp only [List.getLastD_concat, ↓reduceIte]; exact hx1)
    (by rwa [List.length_append, List.length_singleton, wordVal_append, wordVal_singleton,
      Int.cast_zero, zero_div, mul_zero, add_zero])
private lemma unexceptional_last_one_len {d : List ℤ} (hd : IsUnexceptionalM d)
    (hlast : d.getLastD 0 = 1) : 6 ≤ d.length := by
  obtain ⟨_, _, _, _, htake4, _⟩ := unexceptional_blocks hd
  have hlen4 := adm_length_ge_four hd.1.1 hd.2.1
  rcases adm_last_three hd.1.1 hd.2.1 with ⟨_, hdrop, _⟩ | ⟨h0, _, _⟩
  · by_contra hlt; push Not at hlt
    rcases show d.length = 4 ∨ d.length = 5 by omega with h4 | h5
    · rw [← List.take_of_length_le (l := d) (by omega : d.length ≤ 4), htake4] at hlast
      norm_num at hlast
    · have h1 : d.getD 2 0 = 1 := by
        have h := congrArg (fun l => l.getD 2 0) htake4
        rw [getD_take (by omega)] at h; exact h
      have h2 : d.getD (5 - 3) 0 = 0 := h5 ▸ (drop_sub_of_drop3 (by omega) hdrop).2.2.1
      rw [h1] at h2; norm_num at h2
  · omega
private lemma wordVal_take_of_drop {w s : List ℤ} {k : ℕ} (hk : k ≤ w.length)
    (hdrop : w.drop k = s) : wordVal (w.take k) = wordVal w - (1 / β ^ k) * wordVal s := by
  have h := congrArg wordVal (by rw [← hdrop, List.take_append_drop] : w = w.take k ++ s)
  rw [wordVal_append, List.length_take_of_le hk] at h; linarith

/-- Exact periodic and preperiodic `β`-expansions of `1 / α_d^-`, `1 / α_d^+`, and
`1 - 1 / α_d^+` for every unexceptional word `d ∈ ℳ_U`. -/
theorem reciprocal_expansions {d : List ℤ} (hd : IsUnexceptionalM d) :
    let m := d.length
    let ebar := negWord (phiWord d)
    (d.getLastD 0 = 1 →
      bSeq (1 / alphaMinus d) = periodicSeq (d ++ (ebar.drop 1).take (m - 3) ++ [0]) ∧
      bSeq (1 / alphaPlus d) = periodicSeq (d.take (m - 1) ++ [0]) ∧
      bSeq (1 - 1 / alphaPlus d) = periodicSeq ebar) ∧
    (d.getLastD 0 = 0 →
      bSeq (1 / alphaMinus d) = periodicSeq (d ++ ebar.take (m - 1) ++ [0]) ∧
      bSeq (1 / alphaPlus d) = periodicSeq (d.take (m - 2) ++ [0]) ∧
      bSeq (1 - 1 / alphaPlus d) = fun k => match k with
        | 0 => 0
        | k + 1 => periodicSeq ebar.tail k) := by
  intro m ebar; have hm : m = d.length := rfl
  have hadm := hd.1.1; have h10 := hd.2.1; have hlen4 := adm_length_ge_four hadm h10
  have hd_bin := isBinaryNoConsecOnes_of_adm hadm
  have he_bin : IsBinaryNoConsecOnes ebar := isBinaryNoConsecOnes_negPhi_of_adm hadm
  have he_len : ebar.length = m := by rw [negWord_length, phiWord_length hadm]
  have hdiff_v : wordVal ebar = 1 - wordVal d := by
    have := (property_M_difference hadm).1; rw [wordVal_negWord]; linarith
  obtain ⟨_, _, _, _, _, he_take3⟩ := unexceptional_blocks hd
  have he_cons3 : ebar = 0 :: 0 :: 0 :: ebar.drop 3 := by
    change ebar = [0, 0, 0] ++ ebar.drop 3
    rw [show ([0, 0, 0] : List ℤ) = ebar.take 3 from he_take3.symm, List.take_append_drop]
  have htail_v : wordVal ebar.tail = β * (1 - wordVal d) := by
    have hv := congrArg wordVal (show ebar = 0 :: ebar.tail by rw [he_cons3]; rfl)
    rw [hdiff_v, wordVal_cons] at hv; simp only [Int.cast_zero, zero_div, zero_add] at hv
    have := congrArg (β * ·) hv; have hβ := β_ne_zero; field_simp at this ⊢; linarith
  obtain ⟨ham_gt1, _⟩ := one_lt_alphaMinus_and_alphaPlus_lt_β hadm h10
  obtain ⟨ham_lt, hinv_lt⟩ := alphaMinus_lt_inv_wordVal_lt_alphaPlus hadm h10
  have hap_gt1 : 1 < alphaPlus d := by linarith
  have ham_inv_lt1 : 1 / alphaMinus d < 1 := (div_lt_one (by linarith)).mpr ham_gt1
  have hap_inv_lt1 : 1 / alphaPlus d < 1 := (div_lt_one (by linarith)).mpr hap_gt1
  have hpow_m : β ^ m = β ^ (m - 1) * β := by rw [← pow_succ]; congr 1; omega
  have hβ := β_ne_zero
  constructor
  · intro hlast
    have hlen6 := unexceptional_last_one_len hd hlast
    have htoNat : (d.getLastD 0).toNat = 1 := by rw [hlast]; rfl
    rcases adm_last_three hadm h10 with ⟨_, hd_drop, he_drop⟩ | ⟨h0, _, _⟩
    · obtain ⟨_, hd_m1, _, _, _⟩ := drop_sub_of_drop3 (by omega) hd_drop
      obtain ⟨he_m2, _, _, _, he_last1⟩ := drop_sub_of_drop3 (by omega) he_drop
      have hp_pos : 0 < β ^ m - 1 := by linarith [one_lt_pow₀ one_lt_β (by omega : m ≠ 0)]
      have hap_inv : 1 / alphaPlus d = (β ^ m * wordVal d - 1) / (β ^ m - 1) := by
        simp only [alphaPlus_def, h10, ↓reduceIte, htoNat, Nat.sub_self, pow_zero]
        rw [one_div_div]
      refine ⟨?_, ?_, ?_⟩
      · refine bSeq_eq_periodicSeq_zero
          (isBinaryNoConsecOnes_append hd_bin
            (isBinaryNoConsecOnes_take (isBinaryNoConsecOnes_drop he_bin 1) (m - 3))
            (Or.inr (by rw [getD_take (by omega), getD_drop, he_cons3]; rfl)))
          (by simp; omega) (div_nonneg zero_le_one (by linarith)) ham_inv_lt1 ?_
        have htk := wordVal_take_of_drop (w := ebar.drop 1) (s := [1, 0]) (k := m - 3)
          (by simp [he_len]; omega)
          (by rw [List.drop_drop, show 1 + (m - 3) = m - 2 by omega]; exact he_m2)
        rw [List.drop_one, htail_v, show wordVal [1, 0] = 1 / β by simp [wordVal_cons, wordVal_nil]]
          at htk
        have hmid_val : wordVal ((ebar.drop 1).take (m - 3)) =
            β * (1 - wordVal d - 1 / β ^ (m - 1)) := by
          rw [List.drop_one, htk,
            show β ^ (m - 1) = β ^ (m - 3) * β ^ 2 by rw [← pow_add]; congr 1; omega]; field_simp
        rw [show (d ++ (ebar.drop 1).take (m - 3)).length + 1 = 2 * m - 2 by
            simp [hm, he_len]; omega, wordVal_append, ← hm, hmid_val,
          show 1 / alphaMinus d = (β ^ m * wordVal d + β) / (β ^ m + β) by
            simp only [alphaMinus_def, h10, ↓reduceIte, htoNat, pow_one, ← hm]; rw [one_div_div],
          hpow_m, show β ^ (2 * m - 2) = β ^ (m - 1) * β ^ (m - 1) by
            rw [← pow_add]; congr 1; omega,
          show β ^ (m - 1) * β + β = β * (β ^ (m - 1) + 1) by ring]
        have hden' : β ^ (m - 1) + 1 ≠ 0 := by linarith [pow_pos β_pos (m - 1)]
        field_simp [hden']; ring
      · refine bSeq_eq_periodicSeq_zero (isBinaryNoConsecOnes_take hd_bin _) (by simp [hm]; omega)
          (div_nonneg zero_le_one (by linarith)) hap_inv_lt1 ?_
        rw [show (d.take (m - 1)).length + 1 = m by simp [hm]; omega,
          wordVal_take_of_drop (by omega) hd_m1, wordVal_singleton, hap_inv, ← hm, hpow_m]
        push_cast; field_simp [show β ^ (m - 1) * β - 1 ≠ 0 by rw [← hpow_m]; exact hp_pos.ne']
        ring
      · exact bSeq_eq_periodicSeq_of_fixed he_bin (by omega) (by linarith)
          (by rw [getLastD_eq_getD, he_len, he_last1]; simp only [↓reduceIte]
              linarith [div_pos zero_lt_one (by linarith : (0 : ℝ) < alphaPlus d)])
          (by rw [he_len, hap_inv, one_sub_div hp_pos.ne', hdiff_v]; field_simp [hp_pos.ne']; ring)
    · omega
  · intro hlast
    have htoNat : (d.getLastD 0).toNat = 0 := by rw [hlast]; rfl
    rcases adm_last_three hadm h10 with ⟨h1, _, _⟩ | ⟨_, hd_drop, he_drop⟩
    · omega
    · obtain ⟨hd_m2, _, _, _, _⟩ := drop_sub_of_drop3 (by omega) hd_drop
      obtain ⟨_, he_m1, _, _, he_last1⟩ := drop_sub_of_drop3 (by omega) he_drop
      have hm_pos : 0 < β ^ m + 1 := by linarith [pow_pos β_pos m]
      have hp_pos : 0 < β ^ (m - 1) - 1 := by linarith [one_lt_pow₀ one_lt_β (by omega : m - 1 ≠ 0)]
      have hap_inv : 1 / alphaPlus d = (β ^ (m - 1) * wordVal d - 1) / (β ^ (m - 1) - 1) := by
        simp only [alphaPlus_def, h10, ↓reduceIte, htoNat, Nat.sub_zero, pow_one, ← hm]
        rw [one_div_div, hpow_m,
          show β ^ (m - 1) * β * wordVal d - β = β * (β ^ (m - 1) * wordVal d - 1) by ring,
          show β ^ (m - 1) * β - β = β * (β ^ (m - 1) - 1) by ring]
        exact mul_div_mul_left _ _ hβ
      refine ⟨?_, ?_, ?_⟩
      · refine bSeq_eq_periodicSeq_zero
          (isBinaryNoConsecOnes_append hd_bin (isBinaryNoConsecOnes_take he_bin _) (Or.inl hlast))
          (by simp; omega) (div_nonneg zero_le_one (by linarith)) ham_inv_lt1 ?_
        rw [show (d ++ ebar.take (m - 1)).length + 1 = 2 * m by simp [hm, he_len]; omega,
          wordVal_append, ← hm, wordVal_take_of_drop (by rw [he_len]; omega) he_m1, hdiff_v,
          wordVal_singleton,
          show 1 / alphaMinus d = (β ^ m * wordVal d + 1) / (β ^ m + 1) by
            simp only [alphaMinus_def, h10, ↓reduceIte, htoNat, pow_zero, ← hm]; rw [one_div_div],
          hpow_m, show β ^ (2 * m) = (β ^ (m - 1) * β) * (β ^ (m - 1) * β) by
            rw [← pow_succ, ← pow_add]; congr 1; omega]
        push_cast; field_simp [show β ^ (m - 1) * β + 1 ≠ 0 by
          rw [← hpow_m]; exact hm_pos.ne']; ring
      · refine bSeq_eq_periodicSeq_zero (isBinaryNoConsecOnes_take hd_bin _) (by simp [hm]; omega)
          (div_nonneg zero_le_one (by linarith)) hap_inv_lt1 ?_
        rw [show (d.take (m - 2)).length + 1 = m - 1 by simp [hm]; omega,
          wordVal_take_of_drop (by omega) hd_m2, ← hm,
          show wordVal [1, 0] = 1 / β by simp [wordVal_cons, wordVal_nil], hap_inv,
          show β ^ (m - 1) = β ^ (m - 2) * β by rw [← pow_succ]; congr 1; omega]
        field_simp [show β ^ (m - 2) * β - 1 ≠ 0 by
          rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]; exact hp_pos.ne']; ring
      · have hx_ub : 1 - 1 / alphaPlus d ≤ 1 - β / 2 := by
          have hap_ub : alphaPlus d ≤ 2 / β :=
            one_add_inv_β_cube_eq ▸ alphaPlus_le_one_add_inv_β_cube hd
          have : β / 2 ≤ 1 / alphaPlus d := by
            rw [div_le_div_iff₀ zero_lt_two (by linarith)]
            rw [le_div_iff₀ β_pos] at hap_ub; linarith
          linarith
        have hlt_invβ : 1 - 1 / alphaPlus d < 1 / β := by
          rw [inv_β_eq]; linarith [three_halves_lt_β]
        have hdig0 : digitB (1 - 1 / alphaPlus d) = 0 := by
          rw [digitB_def]; simp only [hlt_invβ, ↓reduceIte]
        have hBx : B (1 - 1 / alphaPlus d) = β * (1 - 1 / alphaPlus d) := by
          rw [B_eq_of_mem_Icc ⟨by linarith, by linarith [inv_β_lt_one]⟩, hdig0]; simp
        have hb_tail : bSeq (B (1 - 1 / alphaPlus d)) = periodicSeq ebar.tail :=
          bSeq_eq_periodicSeq_of_fixed
            (by simpa [List.drop_one] using isBinaryNoConsecOnes_drop he_bin 1)
            (by simp [he_len]; omega) (by rw [hBx]; exact mul_nonneg β_pos.le (by linarith))
            (by rw [getLastD_eq_getD, List.length_tail, he_len, ← List.drop_one, getD_drop,
                  show 1 + (m - 1 - 1) = m - 1 by omega, he_last1]
                simp only [one_ne_zero, ↓reduceIte]; rw [hBx, inv_β_eq]
                have := mul_le_mul_of_nonneg_left hx_ub β_pos.le
                have : β * (1 - β / 2) = (β - 1) / 2 := by nlinarith [β_sq]
                linarith [one_lt_β])
            (by rw [List.length_tail, he_len, hBx, hap_inv, one_sub_div hp_pos.ne', htail_v]
                field_simp [hp_pos.ne']; ring)
        ext k; cases k with
        | zero => rw [bSeq_def]; simpa only [Function.iterate_zero_apply] using hdig0
        | succ k => rw [bSeq_succ, hb_tail]

/-! ### Appendix Lemma A.2 and Lemma 2.15: Shift inequalities and endpoint orbit bounds -/

private lemma padZero_append_replicate_zero (w : List ℤ) (n : ℕ) :
    padZero (w ++ List.replicate n 0) = padZero w := by
  ext k; simp only [padZero_append]; split_ifs with h
  · rfl
  · rw [padZero_getD_eq_zero (Nat.le_of_not_lt h)]
    by_cases hlt : k - w.length < n
    · rw [padZero_def, getD_eq_getElem (by simp; omega)]; simp
    · exact padZero_getD_eq_zero (by simp; omega)
private lemma padZero_append_zero (w : List ℤ) : padZero (w ++ [0]) = padZero w :=
  padZero_append_replicate_zero w 1
private lemma seqLt_of_getD_0 {u v : List ℤ} (h : u.getD 0 0 < v.getD 0 0) :
    seqLt (padZero u) (padZero v) := ⟨0, fun _ h => absurd h (Nat.not_lt_zero _), h⟩
private lemma seqLt_cons_01 (u v : List ℤ) : seqLt (padZero (0 :: u)) (padZero (1 :: v)) :=
  ⟨0, fun _ h => absurd h (Nat.not_lt_zero _), by norm_num [padZero_def]⟩
private lemma seqLt_cons_001 (u v : List ℤ) :
    seqLt (padZero (0 :: 0 :: u)) (padZero (0 :: 1 :: v)) :=
  ⟨1, fun i hi => by rcases Nat.lt_one_iff.mp hi with rfl; rfl, by norm_num [padZero_def]⟩
private lemma seqLt_cons_100_101 (u v : List ℤ) :
    seqLt (padZero (1 :: 0 :: 0 :: u)) (padZero (1 :: 0 :: 1 :: v)) :=
  ⟨2, fun i hi => by interval_cases i <;> rfl, by norm_num [padZero_def]⟩
private lemma seqLt_of_append_cancel {u v₁ v₂ : List ℤ}
    (h : seqLt (padZero (u ++ v₁)) (padZero (u ++ v₂))) : seqLt (padZero v₁) (padZero v₂) := by
  rcases h with ⟨k, hk, hlt⟩
  have hku : u.length ≤ k := by by_contra h'; push Not at h'; simp [padZero_append, h'] at hlt
  exact ⟨k - u.length, fun j hj => by
    simpa [padZero_append, show ¬(u.length + j < u.length) by omega] using
      hk (u.length + j) (by omega),
    by simpa [padZero_append, show ¬(k < u.length) by omega] using hlt⟩
private lemma shift_padZero_eq_drop (w : List ℤ) (k : ℕ) :
    shift k (padZero w) = padZero (w.drop k) := by
  ext n; simp only [shift_def, padZero_def, getD_drop, Nat.add_comm]
private lemma shift_periodicSeq (w : List ℤ) (j : ℕ) (hw : w ≠ []) :
    shift j (periodicSeq w) = periodicSeq (w.drop (j % w.length) ++ w.take (j % w.length)) := by
  have hL := List.length_pos_of_ne_nil hw; set L := w.length; set r := j % L
  have hr : r < L := Nat.mod_lt j hL
  have hlen : (w.drop r ++ w.take r).length = L := by simp [L]; omega
  ext k; simp only [shift_def, periodicSeq_apply, hlen]; rw [Nat.add_mod k j L]
  set i := k % L; have hi : i < L := Nat.mod_lt k hL
  by_cases h : i < L - r
  · rw [getD_append_left (by simp; omega), getD_drop, Nat.mod_eq_of_lt (by omega), Nat.add_comm r i]
  · rw [getD_append_right (by simp; omega), getD_take (by simp; omega),
      show (i + r) % L = i + r - L by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]]
    congr 1; simp [L]; omega
private lemma seqLe_periodic_of_padZero {u v : List ℤ} (hlen : u.length = v.length)
    (h : seqLe (padZero u) (padZero v)) : seqLe (periodicSeq u) (periodicSeq v) := by
  rcases h with heq | ⟨k, hk, hlt⟩
  · left; ext i; simpa [periodicSeq_apply, hlen, padZero_def] using congrFun heq (i % u.length)
  · have hklt : k < u.length := by
      by_contra hge; push Not at hge
      rw [padZero_getD_eq_zero hge, padZero_getD_eq_zero (by omega)] at hlt; exact lt_irrefl _ hlt
    exact Or.inr ⟨k, fun j hj => by
      simp only [periodicSeq_apply, ← hlen, Nat.mod_eq_of_lt (hj.trans hklt)]; exact hk j hj,
      by simp only [periodicSeq_apply, ← hlen, Nat.mod_eq_of_lt hklt]; exact hlt⟩
private lemma seqLe_append_of_same_len {u₁ u₂ v₁ v₂ : List ℤ} (hlen : u₁.length = u₂.length)
    (hu : seqLe (padZero u₁) (padZero u₂)) (hv : u₁ = u₂ → seqLe (padZero v₁) (padZero v₂)) :
    seqLe (padZero (u₁ ++ v₁)) (padZero (u₂ ++ v₂)) := by
  rcases hu with heq | ⟨k, hk, hlt⟩
  · have hlist : u₁ = u₂ := List.ext_getElem hlen fun i h1 h2 => by
      have h := congrFun heq i
      rwa [padZero_def, padZero_def, getD_eq_getElem h1, getD_eq_getElem h2] at h
    subst hlist; exact seqLe_of_append (hv rfl)
  · have hklt : k < u₁.length := by
      by_contra hge; push Not at hge
      rw [padZero_getD_eq_zero hge, padZero_getD_eq_zero (by omega)] at hlt; exact lt_irrefl _ hlt
    exact Or.inr ⟨k, fun j hj => by
      simp only [padZero_append, hj.trans hklt, hlen ▸ hj.trans hklt, ↓reduceIte]; exact hk j hj,
      by simp only [padZero_append, hklt, hlen ▸ hklt, ↓reduceIte]; exact hlt⟩
private lemma seqLe_of_lt_le_prefix {a b c e f : List ℤ} (hlen : c.length = b.length)
    (hlt : seqLt (padZero c) (padZero a)) (hle : seqLe (padZero a) (padZero b)) :
    seqLe (padZero (c ++ e)) (padZero (b ++ f)) :=
  seqLe_append_of_same_len hlen (Or.inr (hle.elim (· ▸ hlt) (seqLt_trans hlt))) fun heq =>
    absurd (congrArg padZero heq) fun h' =>
      seqLt_irrefl _ (h' ▸ hle.elim (· ▸ hlt) (seqLt_trans hlt))
private lemma seqLe_drop_take_of_hasPropertyM {d : List ℤ} (hM : HasPropertyM d) {r : ℕ}
    (hr : r ≤ d.length) : seqLe (padZero (d.drop r)) (padZero (d.take (d.length - r))) := by
  rw [← not_seqLt_iff_seqLe]; rintro ⟨k, hk, hlt⟩
  have hklt : k < d.length - r := by
    by_contra hge; push Not at hge
    rw [padZero_getD_eq_zero (by simp; omega), padZero_getD_eq_zero (by simp; omega)] at hlt
    exact lt_irrefl _ hlt
  refine not_seqLt_iff_seqLe.mpr (hM.2 r).1 ⟨k, fun j hj => ?_, ?_⟩
  · have h := hk j hj; rw [padZero_def, padZero_def] at h
    rw [shift_def, padZero_def, padZero_def]
    rwa [getD_take (hj.trans hklt), getD_drop, Nat.add_comm r j] at h
  · rw [padZero_def, padZero_def] at hlt
    rw [shift_def, padZero_def, padZero_def]
    rwa [getD_take hklt, getD_drop, Nat.add_comm r k] at hlt
private lemma seqLe_padZero_append_of_binary {u w : List ℤ} (hw : IsBinaryNoConsecOnes w) :
    seqLe (padZero u) (padZero (u ++ w)) := by
  rw [← not_seqLt_iff_seqLe]; rintro ⟨k, _, hlt⟩
  by_cases hk : k < u.length
  · simp [padZero_append, hk] at hlt
  · rw [padZero_getD_eq_zero (Nat.le_of_not_lt hk), padZero_append,
      ite_eq_right_iff.mpr fun h => absurd h hk] at hlt
    have : (0 : ℤ) ≤ w.getD (k - u.length) 0 := by exact_mod_cast getD_nonneg_of_binary hw _
    rw [padZero_def] at hlt; omega

private lemma rot_p_le_of_eq {d : List ℤ} (hM : HasPropertyM d) {c k : ℕ}
    (hck : c + k < (negWord (phiWord d)).length)
    (he1 : (negWord (phiWord d)).getD (c + k) 0 = 1) (j : ℕ)
    (hmid : ∀ r, 0 < r → r < d.length → d.drop r = d.take (d.length - r) →
      seqLe (padZero (((negWord (phiWord d)).drop c).take k ++ [0] ++ d.take r))
        (padZero (d.drop (d.length - r) ++ ((negWord (phiWord d)).drop c).take k ++ [0]))) :
    seqLe (shift j (periodicSeq (d ++ ((negWord (phiWord d)).drop c).take k ++ [0])))
      (periodicSeq (d ++ ((negWord (phiWord d)).drop c).take k ++ [0])) := by
  set ebar := negWord (phiWord d); set mid := (ebar.drop c).take k; set p := d ++ mid ++ [0]
  have hml : mid.length = k := by simp only [mid, List.length_take, List.length_drop]; omega
  have hpl : p.length = d.length + k + 1 := by simp [p, hml, Nat.add_assoc]
  rw [shift_periodicSeq p j (by intro h; rw [h] at hpl; simp at hpl)]
  set r := j % p.length
  have hr_lt : r < d.length + k + 1 := by rw [← hpl]; exact Nat.mod_lt j (by omega)
  refine seqLe_periodic_of_padZero (by simp [hpl]; omega) ?_
  by_cases hr0 : r = 0
  · simp [hr0, seqLe_refl]
  · by_cases hrm : d.length ≤ r
    · set s := r - d.length
      have h1 : seqLt (padZero (p.drop r ++ p.take r)) (shift (s + c) (padZero ebar)) :=
        ⟨k - s, fun i hi => by
          rw [padZero_append, ite_eq_left_iff.mpr fun h => absurd (by simp [hpl]; omega) h]
          simp only [padZero_def, shift_def, getD_drop, p,
            getD_append_left (show r + i < (d ++ mid).length by simp [hml]; omega),
            getD_append_right (show d.length ≤ r + i by omega), mid,
            getD_take (show r + i - d.length < k by omega)]; congr 1; omega, by
          rw [padZero_append, ite_eq_left_iff.mpr fun h => absurd (by simp [hpl]; omega) h]
          simp only [padZero_def, shift_def, getD_drop, p,
            getD_append_right (show (d ++ mid).length ≤ r + (k - s) by simp [hml]; omega),
            show r + (k - s) - (d ++ mid).length = 0 by simp [hml]; omega,
            show k - s + (s + c) = c + k by omega, he1]; decide⟩
      refine seqLe_trans (Or.inr h1) (seqLe_trans (hM.2 (s + c)).2 ?_)
      rw [show p = d ++ (mid ++ [0]) by simp [p, List.append_assoc]]
      exact seqLe_padZero_append_of_binary (isBinaryNoConsecOnes_append
        (isBinaryNoConsecOnes_take (isBinaryNoConsecOnes_drop
          (isBinaryNoConsecOnes_negPhi_of_adm hM.1) c) k)
        (isBinary_of_fin (by decide) (by decide)) (Or.inr rfl))
    · have hr_m : r < d.length := Nat.lt_of_not_le hrm
      rw [show p.drop r ++ p.take r = d.drop r ++ (mid ++ [0] ++ d.take r) by
          rw [show p = d ++ (mid ++ [0]) by simp [p, List.append_assoc],
            List.drop_append_of_le_length hr_m.le, List.take_append_of_le_length hr_m.le]
          simp [List.append_assoc],
        show p = d.take (d.length - r) ++ (d.drop (d.length - r) ++ mid ++ [0]) by
          simp only [p, ← List.append_assoc, List.take_append_drop]]
      exact seqLe_append_of_same_len (by simp)
        (seqLe_drop_take_of_hasPropertyM hM hr_m.le) (hmid r (by omega) hr_m)

private lemma dualBlock_lt_iff {a b : Fin 3} : dualBlock a < dualBlock b ↔ b < a := by
  fin_cases a <;> fin_cases b <;> decide
private lemma dualBlock_eq_iff {a b : Fin 3} : dualBlock a = b ↔ a = dualBlock b := by
  fin_cases a <;> fin_cases b <;> decide
private lemma wBlock_dual_eq_zeros_one {b : Fin 3} (hb : b ≠ 2) :
    ∃ n, wBlock (dualBlock b) = List.replicate n 0 ++ [1] := by
  fin_cases b
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact absurd rfl hb
private lemma drop_split_last {α : Type*} {l : List α} {k : ℕ} (hk : k < l.length) (d : α) :
    l.drop k = (l.drop k).take (l.length - 1 - k) ++ [l.getLastD d] := by
  have hne : l.drop k ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
  conv_lhs => rw [list_split_last hne d]
  rw [List.length_drop, show l.length - k - 1 = l.length - 1 - k by omega,
    getLastD_eq_getLast (d := d) hne, List.getLast_drop,
    ← getLastD_eq_getLast (d := d) (by intro h; simp [h] at hk)]
private def blockPos (bs : List (Fin 3)) (r : ℕ) : ℕ := 1 + ((bs.take r).flatMap wBlock).length
private lemma blockPos_succ {bs : List (Fin 3)} {r : ℕ} (hr : r < bs.length) :
    blockPos bs (r + 1) = blockPos bs r + (wBlock (bs.getD r 0)).length := by
  simp only [blockPos, take_succ_getD bs hr 0, List.flatMap_append, List.flatMap_singleton,
    List.length_append]; omega
private lemma flatMap_dual_split_at (bs : List (Fin 3)) {k : ℕ} (hk : k < bs.length) :
    (bs.map dualBlock).flatMap wBlock =
      ((bs.take k).map dualBlock).flatMap wBlock ++ wBlock (dualBlock (bs.getD k 0)) ++
        ((bs.drop (k + 1)).map dualBlock).flatMap wBlock := by
  conv_lhs => rw [list_split_at bs hk 0]
  simp only [List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_singleton]
private lemma flatMap_wBlock_injective {as bs : List (Fin 3)}
    (h : as.flatMap wBlock = bs.flatMap wBlock) : as = bs := by
  induction as generalizing bs with
  | nil => cases bs with | nil => rfl | cons b _ => fin_cases b <;> simp [wBlock_vals] at h
  | cons a as' ih =>
    cases bs with
    | nil => fin_cases a <;> simp [wBlock_vals] at h
    | cons b bs' =>
      fin_cases a <;> fin_cases b <;>
        simp only [List.flatMap_cons, wBlock_vals, List.cons_append, List.nil_append,
          List.cons.injEq, true_and] at h
      · exact congrArg (0 :: ·) (ih h)
      · have h0 := flatMap_wBlock_head_zero (bs := as'); rw [h] at h0; cases h0
      · exact absurd h.1 (by decide)
      · have h0 := flatMap_wBlock_head_zero (bs := bs'); rw [← h] at h0; cases h0
      · exact congrArg (1 :: ·) (ih h)
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
      · exact congrArg (2 :: ·) (ih h)
private lemma flatMap_wBlock_eq_one {bs : List (Fin 3)} {i : ℕ}
    (hi : i < (bs.flatMap wBlock).length) (h1 : (bs.flatMap wBlock).getD i 0 = 1) :
    ∃ r < bs.length, ((bs.take (r + 1)).flatMap wBlock).length = i + 1 ∧
      (bs.getD r 0 = 1 ∨ bs.getD r 0 = 2) := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs' ih =>
    rw [List.flatMap_cons] at hi h1
    by_cases hlt : i < (wBlock b).length
    · rw [getD_append_left hlt] at h1
      fin_cases b <;> simp only [wBlock_vals, List.length_cons, List.length_nil] at hlt
      · interval_cases i <;> simp [wBlock_vals] at h1
      · interval_cases i <;> simp [wBlock_vals] at h1
        exact ⟨0, by simp, by simp [wBlock_vals], Or.inl rfl⟩
      · interval_cases i <;> simp [wBlock_vals] at h1
        exact ⟨0, by simp, by simp [wBlock_vals], Or.inr rfl⟩
    · rw [getD_append_right (Nat.le_of_not_lt hlt)] at h1; rw [List.length_append] at hi
      obtain ⟨r', hr', hlen', h12⟩ := ih (by omega) h1
      refine ⟨r' + 1, by simp; omega, ?_, by simpa using h12⟩
      rw [List.take_succ_cons, List.flatMap_cons, List.length_append, hlen']; omega
private lemma seqLt_flatMap_wBlock_of_lt {as bs : List (Fin 3)} {k : ℕ}
    (hka : k < as.length) (hkb : k < bs.length)
    (heq : ∀ i < k, as.getD i 0 = bs.getD i 0) (hlt : as.getD k 0 < bs.getD k 0)
    {s t : List ℤ} (hzero : k + 1 < as.length ∨ s.getD 0 0 = 0) :
    seqLt (padZero (as.flatMap wBlock ++ s)) (padZero (bs.flatMap wBlock ++ t)) := by
  induction k generalizing as bs with
  | zero =>
    cases as with | nil => simp at hka | cons a as' =>
    cases bs with | nil => simp at hkb | cons b bs' =>
    simp only [List.flatMap_cons, List.append_assoc]
    have hs0 : (as'.flatMap wBlock ++ s).getD 0 0 = 0 := by
      cases as' with
      | nil => cases hzero with | inl h => simp at h | inr h => simpa using h
      | cons a' _ => fin_cases a' <;> rfl
    have hab : a < b := by simpa using hlt
    fin_cases a <;> fin_cases b <;> try (exfalso; revert hab; decide)
    · simp only [wBlock_vals, List.cons_append, List.nil_append]
      refine ⟨2, fun j hj => by interval_cases j <;> rfl, ?_⟩
      rw [padZero_def, padZero_def]; simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [hs0]; decide
    · simp only [wBlock_vals, List.cons_append, List.nil_append]; exact seqLt_cons_001 _ _
    · simp only [wBlock_vals, List.cons_append, List.nil_append]; exact seqLt_cons_001 _ _
  | succ k ih =>
    cases as with | nil => simp at hka | cons a as' =>
    cases bs with | nil => simp at hkb | cons b bs' =>
    have hab : a = b := by simpa using heq 0 (Nat.zero_lt_succ k)
    subst hab; simp only [List.flatMap_cons, List.append_assoc]
    exact seqLt_of_append (ih (by simpa using hka) (by simpa using hkb)
      (fun i hi => by simpa using heq (i + 1) (by omega)) (by simpa using hlt)
      (hzero.elim (fun h => Or.inl (by simp at h; omega)) Or.inr))
private lemma exists_block_gt_of_seqLt {as bs : List (Fin 3)} (hlen : as.length ≤ bs.length)
    (h : seqLt (padZero (bs.flatMap wBlock)) (padZero (as.flatMap wBlock))) :
    ∃ k < as.length, (∀ i < k, as.getD i 0 = bs.getD i 0) ∧ bs.getD k 0 < as.getD k 0 := by
  induction as generalizing bs with
  | nil =>
    rcases h with ⟨k, _, hlt⟩
    have : (0 : ℤ) ≤ (bs.flatMap wBlock).getD k 0 := by
      exact_mod_cast getD_nonneg_of_binary (isBinaryNoConsecOnes_flatMap_wBlock bs) k
    rw [padZero_def, padZero_def] at hlt
    have hnil : ([] : List ℤ).getD k 0 = 0 := rfl
    rw [List.flatMap_nil, hnil] at hlt; omega
  | cons a as' ih =>
    cases bs with | nil => simp at hlen | cons b bs' =>
    rcases lt_trichotomy b a with hba | rfl | hab
    · exact ⟨0, by simp, fun _ hj => absurd hj (Nat.not_lt_zero _), by simpa using hba⟩
    · simp only [List.flatMap_cons] at h
      obtain ⟨k, hk, heq, hlt⟩ := ih (by simpa using hlen) (seqLt_of_append_cancel h)
      exact ⟨k + 1, by simp; omega, fun i hi => by
        cases i with | zero => rfl | succ i => simpa using heq i (by omega), by simpa using hlt⟩
    · have hc := seqLt_flatMap_wBlock_of_lt (as := a :: as') (bs := b :: bs') (k := 0)
        (s := []) (t := []) (by simp) (by simp) (fun _ hj => absurd hj (Nat.not_lt_zero _))
        (by simpa using hab) (Or.inr rfl)
      simp only [List.append_nil] at hc; exact absurd hc (seqLt_asymm h)

private def dualTail (bs : List (Fin 3)) (l : ℕ) : List (Fin 3) :=
  if bs.getLastD 0 = 0 then (bs.drop l).map dualBlock
  else ((bs.drop l).take (bs.length - 1 - l)).map dualBlock ++ [1]
private lemma dualTail_length {bs : List (Fin 3)} (hne : bs ≠ []) {l : ℕ}
    (hl : l ≤ if bs.getLastD 0 = 0 then bs.length else bs.length - 1) :
    (dualTail bs l).length = bs.length - l := by
  have := List.length_pos_of_ne_nil hne; unfold dualTail
  split_ifs with h0
  · simp
  · simp only [h0, ↓reduceIte] at hl; simp; omega
private lemma dualTail_getD_lt {bs : List (Fin 3)} {l j : ℕ} (hj : j < bs.length - 1 - l) :
    (dualTail bs l).getD j 0 = dualBlock (bs.getD (l + j) 0) := by
  unfold dualTail; split_ifs
  · rw [getD_map (by simp; omega), getD_drop]
  · rw [getD_append_left (by simp; omega), getD_map (by simp; omega), getD_take hj, getD_drop]
private lemma dualTail_getD_last {bs : List (Fin 3)} {l : ℕ} (hl : l < bs.length) :
    (dualTail bs l).getD (bs.length - 1 - l) 0 = if bs.getLastD 0 = 0 then 2 else 1 := by
  unfold dualTail; split_ifs with h0
  · rw [getD_map (by simp; omega), getD_drop,
      show l + (bs.length - 1 - l) = bs.length - 1 by omega, ← getLastD_eq_getD, h0]; rfl
  · rw [getD_append_right (by simp),
      show (((bs.drop l).take (bs.length - 1 - l)).map dualBlock).length = bs.length - 1 - l by
        rw [List.length_map, List.length_take_of_le (by simp; omega)], Nat.sub_self]; rfl
private lemma ebar_drop_blockPos_pred {bs : List (Fin 3)} (hbs : ValidBlocks bs)
    {l : ℕ} (hl0 : 0 < l) (hl : l ≤ bs.length) (hprev : bs.getD (l - 1) 0 ≠ 2) :
    (negWord (phiWord (blockWord bs))).drop (blockPos bs l - 1) =
      [1] ++ ((bs.drop l).map dualBlock).flatMap wBlock ++
        [blockEndDigit (dualBlock (bs.getLastD 0))] := by
  obtain ⟨n, hn⟩ := wBlock_dual_eq_zeros_one hprev
  set pfx := [0] ++ ((bs.take (l - 1)).map dualBlock).flatMap wBlock
  set suf := ((bs.drop l).map dualBlock).flatMap wBlock ++
    [blockEndDigit (dualBlock (bs.getLastD 0))]
  have hfm := flatMap_dual_split_at bs (k := l - 1) (by omega)
  have hbp := blockPos_succ (bs := bs) (r := l - 1) (by omega)
  rw [show l - 1 + 1 = l by omega] at hfm hbp
  rw [ebar_eq_blockWord hbs, hfm,
    show [0] ++ (((bs.take (l - 1)).map dualBlock).flatMap wBlock ++
        wBlock (dualBlock (bs.getD (l - 1) 0)) ++ ((bs.drop l).map dualBlock).flatMap wBlock) ++
        [blockEndDigit (dualBlock (bs.getLastD 0))] = (pfx ++ List.replicate n 0) ++ ([1] ++ suf) by
      rw [hn]; simp [pfx, suf, List.append_assoc],
    show blockPos bs l - 1 = (pfx ++ List.replicate n 0).length by
      have hw := congrArg List.length hn; rw [wBlock_length_dual] at hw
      simp only [List.length_append, List.length_replicate, List.length_singleton] at hw ⊢
      simp only [pfx, blockPos, List.length_append, List.length_singleton,
        flatMap_wBlock_dual_length] at hbp ⊢; omega, List.drop_left]; simp [suf]
private lemma not_bs_lt_dualTail {bs : List (Fin 3)} (hbs : ValidBlocks bs)
    (hM : HasPropertyM (blockWord bs)) {l : ℕ} (hl0 : 0 < l) (hl : l < bs.length)
    (hprev : bs.getD (l - 1) 0 ≠ 2) {k : ℕ} (hk : k < bs.length - l)
    (heq : ∀ i < k, bs.getD i 0 = (dualTail bs l).getD i 0)
    (hlt : bs.getD k 0 < (dualTail bs l).getD k 0) : False := by
  have hshift : shift (blockPos bs l - 1) (padZero (negWord (phiWord (blockWord bs)))) =
      padZero ([1] ++ (dualTail bs l).flatMap wBlock) := by
    rw [shift_padZero_eq_drop, ebar_drop_blockPos_pred hbs hl0 hl.le hprev]
    rcases bs_getLastD_0_or_2 hbs with h0 | h2
    · simp only [dualTail, h0, ↓reduceIte, dualBlock_vals, blockEndDigit_vals]
      exact padZero_append_zero _
    · simp only [dualTail, h2, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, dualBlock_vals,
        blockEndDigit_vals]
      conv_lhs => rw [drop_split_last hl 0, h2]
      simp [List.map_append, List.flatMap_append, wBlock_vals, dualBlock_vals, List.append_assoc]
  have hstep := seqLt_flatMap_wBlock_of_lt (as := bs) (bs := dualTail bs l) (k := k)
    (s := [blockEndDigit (bs.getLastD 0)]) (t := []) (by omega)
    (by rw [dualTail_length hbs.1 (by split_ifs <;> omega)]; omega) heq hlt (Or.inl (by omega))
  simp only [List.append_nil] at hstep
  exact not_seqLt_iff_seqLe.mpr (hM.2 (blockPos bs l - 1)).2
    (by rw [hshift, blockWord_def, List.append_assoc]; exact seqLt_of_append hstep)
private lemma block_LR_le {bs L R : List (Fin 3)} (hbs : ValidBlocks bs)
    (hM : HasPropertyM (blockWord bs)) {l : ℕ} (hl0 : 0 < l) (hl : l < bs.length)
    (hprev : bs.getD (l - 1) 0 ≠ 2) (hLlen : L.length = bs.length) (hRlen : R.length = bs.length)
    (hL : ∀ i ≤ bs.length - 1 - l, L.getD i 0 = dualBlock (bs.getD i 0))
    (hR_lt : ∀ i < bs.length - 1 - l, R.getD i 0 = bs.getD (l + i) 0)
    (hR_last : R.getD (bs.length - 1 - l) 0 = if bs.getLastD 0 = 0 then 1 else 2) :
    seqLe (padZero (L.flatMap wBlock)) (padZero (R.flatMap wBlock)) := by
  rw [← not_seqLt_iff_seqLe]; intro hgt
  obtain ⟨k, hk, heq_k, hlt_k⟩ := exists_block_gt_of_seqLt (by omega) hgt
  set t := bs.length - 1 - l
  have hpref : ∀ i < min k t, bs.getD i 0 = (dualTail bs l).getD i 0 := fun i hi => by
    have hit := lt_of_lt_of_le hi (min_le_right _ _)
    have h := heq_k i (lt_of_lt_of_le hi (min_le_left _ _))
    rw [hL i hit.le, hR_lt i hit] at h; rw [dualTail_getD_lt hit]; exact dualBlock_eq_iff.mp h
  by_cases hkt : k < t
  · refine not_bs_lt_dualTail hbs hM hl0 hl hprev (k := k) (by omega)
      (fun i hi => hpref i (lt_min hi (hi.trans hkt))) ?_
    rw [hL k hkt.le, hR_lt k hkt] at hlt_k; rw [dualTail_getD_lt hkt]
    exact dualBlock_lt_iff.mp (by rwa [dualBlock_dualBlock])
  · refine not_bs_lt_dualTail hbs hM hl0 hl hprev (k := t) (by omega)
      (fun i hi => hpref i (lt_min (by omega) hi)) ?_
    have hle : R.getD t 0 ≤ L.getD t 0 :=
      if h : k = t then (h ▸ hlt_k).le else (heq_k t (by omega)).symm.le
    rw [hL t le_rfl, hR_last] at hle; rw [dualTail_getD_last hl]
    split_ifs at hle ⊢ <;> generalize hx : bs.getD t 0 = x at hle ⊢ <;> fin_cases x <;>
      simp_all [dualBlock_vals]

private def rotBlocks (bs : List (Fin 3)) (l : ℕ) : List (Fin 3) :=
  dualTail bs l ++ (if bs.getLastD 0 = 0 then [0] else []) ++ (bs.take (l - 1)).map dualBlock
private lemma block_rot_le {bs : List (Fin 3)} (hbs : ValidBlocks bs)
    (hM : HasPropertyM (blockWord bs)) {l : ℕ} (hl0 : 0 < l)
    (hl_le : l ≤ if bs.getLastD 0 = 0 then bs.length else bs.length - 1)
    (hprev : bs.getD (l - 1) 0 ≠ 2) :
    seqLe (padZero ((rotBlocks bs l).flatMap wBlock))
      (padZero ((bs.take (if bs.getLastD 0 = 0 then bs.length else bs.length - 1)).flatMap
        wBlock)) := by
  have hbs_pos : 0 < bs.length := List.length_pos_of_ne_nil hbs.1
  set A := rotBlocks bs l; set N := if bs.getLastD 0 = 0 then bs.length else bs.length - 1
  have hN_le : N ≤ bs.length := by dsimp only [N]; split_ifs <;> omega
  have hl_N : l ≤ N := hl_le
  have hdt_len : (dualTail bs l).length = bs.length - l := dualTail_length hbs.1 hl_le
  have hAlen : A.length = N := by
    simp only [A, rotBlocks, List.length_append, hdt_len, List.length_map, List.length_take]
    dsimp only [N] at hl_N ⊢; split_ifs at hl_N ⊢ <;> (simp; omega)
  have hA_pref : ∀ i < bs.length - l, A.getD i 0 = (dualTail bs l).getD i 0 := fun i hi => by
    simp only [A, rotBlocks]; rw [getD_append_left (by simp [hdt_len]; omega),
      getD_append_left (by omega)]
  have hA_sep : bs.getLastD 0 = 0 → A.getD (bs.length - l) 0 = 0 := fun h0 => by
    simp only [A, rotBlocks, h0, ↓reduceIte]
    rw [getD_append_left (by simp [hdt_len]), getD_append_right (by omega), hdt_len, Nat.sub_self]
    rfl
  set s := if bs.getLastD 0 = 0 then bs.length - l else bs.length - 1 - l; set l' := s + 1
  have hl'_eq : l' = if bs.getLastD 0 = 0 then bs.length - l + 1 else bs.length - l := by
    dsimp only [l', s]; dsimp only [N] at hl_N; split_ifs at hl_N ⊢ <;> omega
  have hA_suf : ∀ p, l' + p < N → A.getD (l' + p) 0 = dualBlock (bs.getD p 0) := fun p hp => by
    have hpre : (dualTail bs l ++ (if bs.getLastD 0 = 0 then [0] else [])).length = l' := by
      rw [hl'_eq]; simp only [List.length_append, hdt_len]; split_ifs <;> simp
    have hp_lt : p < l - 1 := by
      dsimp only [N] at hl_N hp; rw [hl'_eq] at hp; split_ifs at hl_N hp <;> omega
    simp only [A, rotBlocks]; rw [getD_append_right (by omega), hpre, Nat.add_sub_cancel_left,
      getD_map (by simp; omega), getD_take hp_lt]
  rw [← not_seqLt_iff_seqLe]; intro hgt
  obtain ⟨q, hq, heq_q, hlt_q⟩ := exists_block_gt_of_seqLt
    (by rw [hAlen, List.length_take_of_le hN_le]) hgt
  have hqN : q < N := hAlen ▸ hq
  by_cases hq1 : q < bs.length - l
  · exact not_bs_lt_dualTail hbs hM hl0 (by omega) hprev (k := q) hq1
      (fun i hi => by
        have h := heq_q i hi; rw [getD_take (hi.trans hqN), hA_pref i (hi.trans hq1)] at h
        exact h.symm)
      (by rwa [getD_take hqN, hA_pref q hq1] at hlt_q)
  · have hlt_sq : s < q := by
      by_cases h0 : bs.getLastD 0 = 0
      · simp only [s, h0, ↓reduceIte]; by_contra hle; have hqs : q = bs.length - l := by omega
        rw [hqs, hA_sep h0] at hlt_q; exact absurd hlt_q (Fin.not_lt_zero _)
      · have hl_N' : l ≤ bs.length - 1 := by simpa only [N, h0, ↓reduceIte] using hl_N
        simp only [s, h0, ↓reduceIte]; omega
    have hprev' : bs.getD (l' - 1) 0 ≠ 2 := by
      have hs_eq := heq_q s hlt_sq; rw [getD_take (hlt_sq.trans hqN)] at hs_eq
      simp only [l', Nat.add_sub_cancel]; rw [← hs_eq]
      by_cases h0 : bs.getLastD 0 = 0
      · simp only [s, h0, ↓reduceIte, hA_sep h0]; decide
      · have hl_N' : l ≤ bs.length - 1 := by simpa only [N, h0, ↓reduceIte] using hl_N
        simp only [s, h0, ↓reduceIte]
        rw [hA_pref (bs.length - 1 - l) (by omega), dualTail_getD_last (by omega)]
        simp only [h0, ↓reduceIte]; decide
    set p := q - l'
    have hq_bs : q < bs.length := lt_of_lt_of_le hqN hN_le
    have hdt' : ∀ i ≤ p, (dualTail bs l').getD i 0 = dualBlock (bs.getD (l' + i) 0) :=
      fun i hi => by
        by_cases h0 : bs.getLastD 0 = 0
        · have hl'_val : l' = bs.length - l + 1 := by simp only [hl'_eq, h0, ↓reduceIte]
          have hN_val : N = bs.length := by simp only [N, h0, ↓reduceIte]
          simp only [dualTail, h0, ↓reduceIte]; rw [getD_map (by simp; omega), getD_drop]
        · have hl'_val : l' = bs.length - l := by simp only [hl'_eq, h0, ↓reduceIte]
          have hN_val : N = bs.length - 1 := by simp only [N, h0, ↓reduceIte]
          exact dualTail_getD_lt (by omega)
    have hl'_lt : l' < bs.length := by omega
    have hp_lt' : p < bs.length - l' := by omega
    refine not_bs_lt_dualTail hbs hM (by omega) hl'_lt hprev' (k := p) hp_lt'
      (fun i hi => ?_) ?_
    · have h := heq_q (l' + i) (by omega)
      rw [getD_take (by omega), hA_suf i (by omega)] at h
      rw [hdt' i hi.le]; exact dualBlock_eq_iff.mp h
    · rw [show q = l' + p by omega, getD_take (by omega), hA_suf p (by omega)] at hlt_q
      rw [hdt' p le_rfl]; exact dualBlock_lt_iff.mp (by rwa [dualBlock_dualBlock])
private lemma padZero_rot_dualBlock (P Q : List ℤ) {b : Fin 3} (hb : b ≠ 2) :
    let r := P.length + (wBlock (dualBlock b)).length - 1
    padZero ((P ++ wBlock (dualBlock b) ++ Q).drop r ++ (P ++ wBlock (dualBlock b) ++ Q).take r) =
      padZero ([1] ++ Q ++ P) := by
  intro r; obtain ⟨n, hn⟩ := wBlock_dual_eq_zeros_one hb
  rw [show P ++ wBlock (dualBlock b) ++ Q = (P ++ List.replicate n 0) ++ ([1] ++ Q) by
      rw [hn]; simp [List.append_assoc],
    show r = (P ++ List.replicate n 0).length by simp [r, hn], rot_at_append,
    show ([1] ++ Q) ++ (P ++ List.replicate n 0) = ([1] ++ Q ++ P) ++ List.replicate n 0 by
      simp [List.append_assoc], padZero_append_replicate_zero]
private lemma getD_eq_one_of_rot_gt {u v : List ℤ} (hu : IsBinaryNoConsecOnes u)
    {r : ℕ} (hr : r < u.length) (hv0 : v.getD 0 0 = 1)
    (hgt : seqLt (padZero v) (padZero (u.drop r ++ u.take r))) : u.getD r 0 = 1 := by
  by_contra hne
  have hu0 : u.getD r 0 = 0 := by
    rw [getD_eq_getElem hr] at hne ⊢; exact (hu.1 _ (List.getElem_mem hr)).resolve_right hne
  refine seqLt_asymm hgt (seqLt_of_getD_0 ?_)
  rw [getD_append_left (by simp; omega), getD_drop, Nat.add_zero, hu0, hv0]; decide

/-- Lexicographical shift dominance for the periodic and preperiodic expansion blocks associated
with an unexceptional word `d ∈ ℳ_U`. -/
theorem lex_ineq_lemma {d : List ℤ} (hd : IsUnexceptionalM d) (j : ℕ) :
    let m := d.length
    let ebar := negWord (phiWord d)
    (d.getLastD 0 = 1 →
      seqLe (shift j (periodicSeq (d ++ (ebar.drop 1).take (m - 3) ++ [0])))
        (periodicSeq (d ++ (ebar.drop 1).take (m - 3) ++ [0])) ∧
      seqLe (shift j (periodicSeq ebar)) (periodicSeq (d.take (m - 1) ++ [0]))) ∧
    (d.getLastD 0 = 0 →
      seqLe (shift j (periodicSeq (d ++ ebar.take (m - 1) ++ [0])))
        (periodicSeq (d ++ ebar.take (m - 1) ++ [0])) ∧
      seqLe (shift j (fun k => match k with | 0 => 0 | k + 1 => periodicSeq ebar.tail k))
        (periodicSeq (d.take (m - 2) ++ [0]))) := by
  intro m ebar; have hm : m = d.length := rfl
  obtain ⟨bs, hbs, hd_eq, _, htake4, he_take3⟩ := unexceptional_blocks hd
  have hM := hd.1; have hadm := hd.1.1; have h10 := hd.2.1
  have hlen4 := adm_length_ge_four hadm h10
  have he_bin : IsBinaryNoConsecOnes ebar := isBinaryNoConsecOnes_negPhi_of_adm hadm
  have he_len : ebar.length = m := by rw [negWord_length, phiWord_length hadm]
  have hd_cons4 : d = 1 :: 0 :: 1 :: 0 :: d.drop 4 := by
    change d = [1, 0, 1, 0] ++ d.drop 4; rw [← htake4, List.take_append_drop]
  have he_cons3 : ebar = 0 :: 0 :: 0 :: ebar.drop 3 := by
    change ebar = [0, 0, 0] ++ ebar.drop 3
    rw [show ([0, 0, 0] : List ℤ) = ebar.take 3 from he_take3.symm, List.take_append_drop]
  have hfm_len : (bs.flatMap wBlock).length = m - 2 := by
    have h := congrArg List.length hd_eq
    simp only [blockWord_def, List.length_append, List.length_singleton] at h; omega
  have hebar_bw : ebar = [0] ++ (bs.map dualBlock).flatMap wBlock ++
      [blockEndDigit (dualBlock (bs.getLastD 0))] := by
    change negWord (phiWord d) = _; rw [hd_eq]; exact ebar_eq_blockWord hbs
  have hd_last_iff : bs.getLastD 0 = 0 ↔ d.getLastD 0 = 1 := by
    rw [hd_eq, blockWord_def, List.getLastD_concat]
    rcases bs_getLastD_0_or_2 hbs with h | h <;> rw [h] <;> decide
  have hdr_of_eq : ∀ {r}, r < m → d.drop r = d.take (m - r) → d.getD r 0 = 1 := fun hr hdeq => by
    have h := congrArg (fun l => l.getD 0 0) hdeq
    rwa [getD_drop, getD_take (by omega), Nat.add_zero, adm_head_digit hadm] at h
  have hd_align : ∀ {t : ℕ}, 0 < t → t < m - 2 → d.getD t 0 = 1 →
      ∃ l < bs.length, 0 < l ∧ blockPos bs l = t + 1 := fun {t} ht0 htm h1 => by
    have h1' : (bs.flatMap wBlock).getD (t - 1) 0 = 1 := by
      rwa [hd_eq, blockWord_def,
        getD_append_left (by simp only [List.length_append, List.length_singleton, hfm_len]; omega),
        getD_append_right (by simp; omega)] at h1
    obtain ⟨r, _, hlen_r, _⟩ := flatMap_wBlock_eq_one (by omega) h1'
    have hrl : r + 1 < bs.length := by
      by_contra hge
      rw [show r + 1 = bs.length by omega, List.take_length, hfm_len] at hlen_r; omega
    exact ⟨r + 1, hrl, Nat.succ_pos _, by unfold blockPos; omega⟩
  have he_align : ∀ {t : ℕ}, t < m - 1 → ebar.getD t 0 = 1 →
      ∃ l ≤ bs.length, 0 < l ∧ blockPos bs l = t + 1 ∧ bs.getD (l - 1) 0 ≠ 2 := fun {t} htm h1 => by
    have ht0 : 0 < t := by
      by_contra h0; rw [show t = 0 by omega, he_cons3] at h1; norm_num at h1
    have h1' : ((bs.map dualBlock).flatMap wBlock).getD (t - 1) 0 = 1 := by
      rwa [hebar_bw, getD_append_left (by simp only [List.length_append, List.length_singleton,
        flatMap_wBlock_dual_length, hfm_len]; omega), getD_append_right (by simp; omega)] at h1
    obtain ⟨r, hr, hlen_r, h12⟩ :=
      flatMap_wBlock_eq_one (by rw [flatMap_wBlock_dual_length]; omega) h1'
    rw [List.length_map] at hr; rw [← List.map_take, flatMap_wBlock_dual_length] at hlen_r
    rw [getD_map (da := 0) hr] at h12
    exact ⟨r + 1, by omega, Nat.succ_pos _, by unfold blockPos; omega, fun h2 => by
      rw [Nat.add_sub_cancel] at h2; rw [h2] at h12; simp [dualBlock_vals] at h12⟩
  have hd_split_pos : ∀ {l : ℕ}, d = ([1] ++ (bs.take l).flatMap wBlock) ++
      ((bs.drop l).flatMap wBlock ++ [blockEndDigit (bs.getLastD 0)]) := fun {l} => by
    rw [hd_eq, blockWord_def, show bs.flatMap wBlock = (bs.take l).flatMap wBlock ++
      (bs.drop l).flatMap wBlock by
        conv_lhs => rw [← List.take_append_drop l bs, List.flatMap_append]]
    simp [List.append_assoc]
  have hd_take_pos : ∀ {l : ℕ}, d.take (blockPos bs l) = [1] ++ (bs.take l).flatMap wBlock := by
    intro l; rw [show blockPos bs l = ([1] ++ (bs.take l).flatMap wBlock).length by
      simp only [blockPos, List.length_append, List.length_singleton]]
    conv_lhs => rw [hd_split_pos (l := l)]; exact List.take_left
  have hd_drop_pos : ∀ {l : ℕ}, d.drop (blockPos bs l) =
      (bs.drop l).flatMap wBlock ++ [blockEndDigit (bs.getLastD 0)] := by
    intro l; rw [show blockPos bs l = ([1] ++ (bs.take l).flatMap wBlock).length by
      simp only [blockPos, List.length_append, List.length_singleton]]
    conv_lhs => rw [hd_split_pos (l := l)]; exact List.drop_left
  constructor
  · intro hlast
    have hlen6 := unexceptional_last_one_len hd hlast; have hbs_last := hd_last_iff.mpr hlast
    rcases adm_last_three hadm h10 with ⟨_, hd_drop, he_drop⟩ | ⟨h0, _, _⟩
    · obtain ⟨_, _, hd_m3, hd_m2, _⟩ := drop_sub_of_drop3 (by omega) hd_drop
      obtain ⟨_, _, _, he_m2, he_m1⟩ := drop_sub_of_drop3 (by omega) he_drop
      constructor
      · -- Inequality 1 (d_m = 1)
        refine rot_p_le_of_eq hM (c := 1) (k := m - 3) (by rw [he_len]; omega)
          (by rwa [show 1 + (m - 3) = m - 2 by omega]) j fun r hr0 hr_m hdeq => ?_
        set mid := (ebar.drop 1).take (m - 3)
        have hmid_len : mid.length = m - 3 := by simp [mid, he_len]; omega
        have hdr := hdr_of_eq hr_m hdeq
        by_cases hrm1 : r = m - 1
        · right; change seqLt (padZero (mid ++ [0] ++ d.take r))
            (padZero (d.drop (m - r) ++ mid ++ [0]))
          rw [show mid = 0 :: 0 :: (ebar.drop 3).take (m - 5) by
              rw [show mid = (ebar.drop 1).take ((m - 5) + 2) by simp only [mid]; congr 1; omega,
                he_cons3]; rfl,
            show d.drop (m - r) = 0 :: 1 :: 0 :: d.drop 4 by
              rw [hrm1, show m - (m - 1) = 1 by omega, hd_cons4]; rfl]
          simpa only [List.cons_append] using seqLt_cons_001 _ _
        · have hr_lt3 : r < m - 3 := by
            by_contra hge; rcases show r = m - 3 ∨ r = m - 2 by omega with rfl | rfl
            · rw [hm] at hdr; omega
            · rw [hm] at hdr; omega
          have hr_ge2 : 2 ≤ r := by
            by_contra hlt; rw [show r = 1 by omega, hd_cons4] at hdr; norm_num at hdr
          have hdmr : d.getD (m - r - 1) 0 = 1 := by
            have h := congrArg (fun l => l.getD (m - r - 1) 0) hdeq
            rw [getD_drop, getD_take (by omega), show r + (m - r - 1) = m - 1 by omega,
              hm, ← getLastD_eq_getD, hlast] at h; exact h.symm
          obtain ⟨p, hp_lt, _, hp_pos⟩ := hd_align (by omega) (by omega) hdr
          obtain ⟨l, hl_lt, hl0, hl_pos⟩ := hd_align (by omega) (by omega) hdmr
          have hdrop_end : ∀ {k}, k < bs.length → d.drop (blockPos bs k) =
              ((bs.drop k).take (bs.length - 1 - k) ++ [1]).flatMap wBlock := fun hk => by
            rw [hd_drop_pos, hbs_last]; conv_lhs => rw [drop_split_last hk 0, hbs_last]
            simp [List.flatMap_append, wBlock_vals, blockEndDigit_vals]
          have htake_eq : bs.take l = (bs.drop p).take (bs.length - 1 - p) ++ [1] := by
            have h1 : d.take (m - r) = [1] ++ (bs.take l).flatMap wBlock := by
              rw [show m - r = blockPos bs l by omega]; exact hd_take_pos
            have h2 : d.drop r =
                [1] ++ ((bs.drop p).take (bs.length - 1 - p) ++ [1]).flatMap wBlock := by
              rw [List.drop_eq_getElem_cons (by omega), ← getD_eq_getElem (by omega), hdr,
                show r + 1 = blockPos bs p by omega, hdrop_end hp_lt]; rfl
            rw [h1, h2] at hdeq; exact flatMap_wBlock_injective (by simpa using hdeq.symm)
          have hbs_lm1 : bs.getD (l - 1) 0 = 1 := by
            have hlen_p : ((bs.drop p).take (bs.length - 1 - p)).length = l - 1 := by
              have h := congrArg List.length htake_eq
              rw [List.length_take, min_eq_left hl_lt.le, List.length_append,
                List.length_singleton] at h
              omega
            have h := congrArg (fun s => s.getD (l - 1) 0) htake_eq
            rwa [getD_take (by omega), getD_append_right (by omega), hlen_p, Nat.sub_self] at h
          set L := bs.map dualBlock
          set R := (bs.drop l).take (bs.length - 1 - l) ++ [1] ++
            (bs.take (l - 1)).map dualBlock ++ [0]
          have hL_eq : (ebar.drop 1).take (m - 2) = L.flatMap wBlock := by
            rw [show ebar.drop 1 = L.flatMap wBlock ++
                [blockEndDigit (dualBlock (bs.getLastD 0))] by rw [hebar_bw]; rfl,
              show m - 2 = (L.flatMap wBlock).length by rw [flatMap_wBlock_dual_length, hfm_len],
              List.take_left]
          have hR_eq : d.drop (m - r) ++ mid.take (m - r - 2) = R.flatMap wBlock := by
            have he_part : mid.take (m - r - 2) =
                ((bs.take (l - 1)).map dualBlock ++ [0]).flatMap wBlock := by
              rw [show mid.take (m - r - 2) = (ebar.drop 1).take (m - r - 2) by
                simp [mid, List.take_take, min_eq_left (by omega : m - r - 2 ≤ m - 3)]]
              have hbp := blockPos_succ (bs := bs) (r := l - 1) (by omega)
              have hfm_sp := flatMap_dual_split_at bs (k := l - 1) (by omega)
              rw [show l - 1 + 1 = l by omega, hbs_lm1] at hbp hfm_sp
              rw [show ebar.drop 1 = (((bs.take (l - 1)).map dualBlock).flatMap wBlock ++ [0, 0]) ++
                    ([1] ++ ((bs.drop l).map dualBlock).flatMap wBlock ++
                      [blockEndDigit (dualBlock (bs.getLastD 0))]) by
                  rw [hebar_bw, hfm_sp]; simp [dualBlock_vals, wBlock_vals, List.append_assoc],
                show m - r - 2 =
                    (((bs.take (l - 1)).map dualBlock).flatMap wBlock ++ [0, 0]).length by
                  simp only [List.length_append, List.length_cons, List.length_nil,
                    flatMap_wBlock_dual_length]
                  simp only [blockPos, wBlock_vals, List.length_cons, List.length_nil] at hl_pos hbp
                  omega, List.take_left]; simp [List.flatMap_append, wBlock_vals]
            rw [he_part, show m - r = blockPos bs l by omega, hdrop_end hl_lt]
            simp [R, List.flatMap_append, List.append_assoc]
          have hLR : seqLe (padZero (L.flatMap wBlock)) (padZero (R.flatMap wBlock)) := by
            refine block_LR_le hbs (hd_eq ▸ hM) hl0 hl_lt (by rw [hbs_lm1]; decide)
              (by simp [L]) (by simp [R]; omega) (fun i hi => getD_map (by omega))
              (fun i hi => by
                rw [getD_append_left (by simp; omega), getD_append_left (by simp; omega),
                  getD_append_left (by simp; omega), getD_take hi, getD_drop]) ?_
            simp only [hbs_last, ↓reduceIte, R]
            rw [getD_append_left (by simp; omega), getD_append_left (by simp; omega),
              getD_append_right (by simp),
              show ((bs.drop l).take (bs.length - 1 - l)).length = bs.length - 1 - l by
                rw [List.length_take_of_le (by simp; omega)],
              Nat.sub_self]; rfl
          have hmid_lt : seqLt (padZero (mid ++ [0])) (padZero ((ebar.drop 1).take (m - 2))) :=
            ⟨m - 3, fun i hi => by
              rw [padZero_def, padZero_def, getD_append_left (by omega), getD_take hi,
                getD_take (by omega)],
              by rw [padZero_def, padZero_def, getD_append_right (by omega), hmid_len, Nat.sub_self,
                getD_take (by omega), getD_drop, show 1 + (m - 3) = d.length - 2 by omega]
                 change (0 : ℤ) < (negWord (phiWord d)).getD (d.length - 2) 0
                 rw [he_m2]; decide⟩
          rw [← hL_eq, ← hR_eq] at hLR
          change seqLe (padZero (mid ++ [0] ++ d.take r)) (padZero (d.drop (m - r) ++ mid ++ [0]))
          rw [show d.drop (m - r) ++ mid ++ [0] =
              (d.drop (m - r) ++ mid.take (m - r - 2)) ++ (mid.drop (m - r - 2) ++ [0]) by
            conv_lhs => rw [← List.take_append_drop (m - r - 2) mid]
            simp only [List.append_assoc]]
          exact seqLe_of_lt_le_prefix (by simp [m, hmid_len]; omega) hmid_lt hLR
      · -- Inequality 2 (d_m = 1)
        set p2 := d.take (m - 1) ++ [0]
        rw [shift_periodicSeq ebar j (by intro h; rw [h] at he_len; simp at he_len; omega)]
        set r := j % ebar.length
        have hr_lt : r < m := by rw [← he_len]; exact Nat.mod_lt j (by omega)
        refine seqLe_periodic_of_padZero (by simp [p2, m, he_len]; omega) ?_
        rw [← not_seqLt_iff_seqLe]; intro hgt
        have her := getD_eq_one_of_rot_gt he_bin (by rw [he_len]; exact hr_lt)
          (by rw [getD_append_left (by simp [m]; omega), getD_take (by omega), adm_head_digit hadm])
          hgt
        have hr_ltm1 : r < m - 1 := by
          by_contra hge
          have h1 : (negWord (phiWord d)).getD (d.length - 1) 0 = 1 := by
            simpa only [ebar, hm, show r = m - 1 by omega] using her
          omega
        obtain ⟨l, hl_le, hl0, hl_pos, hprev⟩ := he_align hr_ltm1 her
        have hp2_bw : padZero p2 = padZero ([1] ++ bs.flatMap wBlock) := by
          rw [show p2 = [1] ++ bs.flatMap wBlock ++ [0] by
            rw [show p2 = d.take (m - 1) ++ [0] from rfl, hd_eq, blockWord_def,
              List.take_append_of_le_length (by simp [hfm_len]; omega),
              List.take_of_length_le (by simp [hfm_len]; omega)], padZero_append_zero]
        have hrot_bw : padZero (ebar.drop r ++ ebar.take r) =
            padZero ([1] ++ (rotBlocks bs l).flatMap wBlock) := by
          set P := [0] ++ ((bs.take (l - 1)).map dualBlock).flatMap wBlock
          set Q := ((bs.drop l).map dualBlock).flatMap wBlock ++ [0]
          have hfm_sp := flatMap_dual_split_at bs (k := l - 1) (by omega)
          have hbp := blockPos_succ (bs := bs) (r := l - 1) (by omega)
          rw [show l - 1 + 1 = l by omega] at hfm_sp hbp
          have hw_pos : 0 < (wBlock (bs.getD (l - 1) 0)).length := by
            generalize bs.getD (l - 1) 0 = x; fin_cases x <;> decide
          rw [show ebar = P ++ wBlock (dualBlock (bs.getD (l - 1) 0)) ++ Q by
              rw [hebar_bw, hbs_last, hfm_sp]
              simp [P, Q, dualBlock_vals, blockEndDigit_vals, List.append_assoc],
            show r = P.length + (wBlock (dualBlock (bs.getD (l - 1) 0))).length - 1 by
              rw [wBlock_length_dual]; simp only [P, blockPos, List.length_append,
                List.length_singleton, flatMap_wBlock_dual_length] at hl_pos hbp ⊢; omega,
            padZero_rot_dualBlock P Q hprev]
          congr 1; simp only [rotBlocks, dualTail, hbs_last, ↓reduceIte, P, Q,
            List.flatMap_append, List.flatMap_cons, wBlock_vals,
            List.append_assoc, List.cons_append, List.nil_append]
        rw [hp2_bw, hrot_bw] at hgt
        have hle := block_rot_le hbs (hd_eq ▸ hM) hl0
          (by simp only [hbs_last, ↓reduceIte]; exact hl_le) hprev
        simp only [hbs_last, ↓reduceIte, List.take_length] at hle
        exact not_seqLt_iff_seqLe.mpr hle (seqLt_of_append_cancel hgt)
    · omega
  · intro hlast
    have hbs_last : bs.getLastD 0 = 2 :=
      (bs_getLastD_0_or_2 hbs).resolve_left fun h0 => absurd (hd_last_iff.mp h0) (by omega)
    rcases adm_last_three hadm h10 with ⟨h1, _, _⟩ | ⟨_, hd_drop, he_drop⟩
    · omega
    · obtain ⟨_, _, hd_m3, hd_m2, _⟩ := drop_sub_of_drop3 (by omega) hd_drop
      obtain ⟨_, _, _, _, he_m1⟩ := drop_sub_of_drop3 (by omega) he_drop
      have hebar_block : ebar =
          [0] ++ ((bs.take (bs.length - 1)).map dualBlock ++ [1]).flatMap wBlock := by
        rw [hebar_bw, hbs_last]; conv_lhs => rw [list_split_last hbs.1 0, hbs_last]
        simp [List.map_append, List.flatMap_append, dualBlock_vals, wBlock_vals,
          blockEndDigit_vals, List.append_assoc]
      constructor
      · -- Inequality 3 (d_m = 0)
        have hres := rot_p_le_of_eq hM (c := 0) (k := m - 1) (by rw [he_len]; omega)
          (by simpa [hm] using he_m1) j fun r hr0 hr_m hdeq => ?_
        · simpa only [List.drop_zero] using hres
        simp only [List.drop_zero]
        have hdr := hdr_of_eq hr_m hdeq
        have hr_ne_m1 : r ≠ m - 1 := fun h => by rw [h, hm, ← getLastD_eq_getD, hlast] at hdr; omega
        by_cases hrm2 : r = m - 2
        · right; change seqLt (padZero (ebar.take (m - 1) ++ [0] ++ d.take r))
            (padZero (d.drop (m - r) ++ ebar.take (m - 1) ++ [0]))
          rw [show ebar.take (m - 1) = 0 :: (ebar.drop 1).take (m - 2) by
              rw [show m - 1 = (m - 2) + 1 by omega, he_cons3]; rfl,
            show d.drop (m - r) = 1 :: 0 :: d.drop 4 by
              rw [hrm2, show m - (m - 2) = 2 by omega, hd_cons4]; rfl]
          simpa only [List.cons_append] using seqLt_cons_01 _ _
        · have hr_lt3 : r < m - 3 := by
            by_contra hge
            have h1 : d.getD (d.length - 3) 0 = 1 := by
              simpa only [hm, show r = m - 3 by omega] using hdr
            omega
          have hdmr2 : d.getD (m - r - 2) 0 = 1 := by
            have h := congrArg (fun l => l.getD (m - r - 2) 0) hdeq
            rw [getD_drop, getD_take (by omega), show r + (m - r - 2) = d.length - 2 by omega,
              hd_m2] at h
            exact h.symm
          obtain ⟨l, hl_lt, _, hl_pos⟩ := hd_align (by omega) (by omega) hdmr2
          have hd_mr : d.drop (m - r) =
              ((bs.getD l 0 :: bs.drop (l + 1)).flatMap wBlock ++ [0]).drop 1 := by
            rw [show m - r = (m - r - 1) + 1 by omega, ← List.drop_drop,
              show m - r - 1 = blockPos bs l by omega, hd_drop_pos, hbs_last,
              blockEndDigit_two, List.drop_eq_getElem_cons hl_lt, getD_eq_getElem hl_lt]
          have hL2 : ebar.take (m - 1) = 0 :: 0 :: (ebar.drop 2).take (m - 3) := by
            rw [show m - 1 = (m - 3) + 2 by omega, he_cons3]; rfl
          generalize hbl : bs.getD l 0 = bl
          fin_cases bl <;> dsimp only at hbl ⊢
          · have hbl0 : bs.getD l 0 = 0 := hbl
            have hl_lt1 : l < bs.length - 1 := by
              by_contra hge
              rw [show l = bs.length - 1 by omega, ← getLastD_eq_getD, hbs_last] at hbl0
              cases hbl0
            set L := (bs.take (bs.length - 1)).map dualBlock ++ [1]
            set R := bs.drop (l + 1) ++ [0] ++ (bs.take l).map dualBlock
            have hR_eq : d.drop (m - r) ++ ebar.take (m - r) = [0] ++ R.flatMap wBlock ++ [0] := by
              have hd_t : d.drop (m - r) = [0] ++ (bs.drop (l + 1)).flatMap wBlock ++ [0] := by
                rw [hd_mr, hbl0]; simp [wBlock_vals]
              have he_p : ebar.take (m - r) =
                  [0] ++ ((bs.take l).map dualBlock).flatMap wBlock ++ [0] := by
                have hfm_sp := flatMap_dual_split_at bs hl_lt; rw [hbl0] at hfm_sp
                rw [show ebar = ([0] ++ ((bs.take l).map dualBlock).flatMap wBlock ++ [0]) ++
                    ([1] ++ ((bs.drop (l + 1)).map dualBlock).flatMap wBlock ++
                      [blockEndDigit (dualBlock (bs.getLastD 0))]) by
                    rw [hebar_bw, hfm_sp]; simp [dualBlock_vals, wBlock_vals, List.append_assoc],
                  show m - r = ([0] ++ ((bs.take l).map dualBlock).flatMap wBlock ++ [0]).length by
                    simp only [List.length_append, List.length_singleton,
                      flatMap_wBlock_dual_length]
                    unfold blockPos at hl_pos; omega, List.take_left]
              rw [hd_t, he_p]; simp [R, List.flatMap_append, wBlock_vals, List.append_assoc]
            have hLR : seqLe (padZero (L.flatMap wBlock)) (padZero (R.flatMap wBlock)) := by
              refine block_LR_le hbs (hd_eq ▸ hM) (l := l + 1) (by omega) (by omega)
                (by rw [Nat.add_sub_cancel, hbl0]; decide) (by simp [L]; omega) (by simp [R]; omega)
                (fun i hi => by
                  simp only [L]; rw [getD_append_left (by simp; omega),
                    getD_map (by simp; omega), getD_take (by omega)])
                (fun i hi => by
                  simp only [R]; rw [getD_append_left (by simp; omega),
                    getD_append_left (by simp; omega), getD_drop]) ?_
              simp only [hbs_last, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, R]
              rw [getD_append_left (by simp; omega), getD_append_left (by simp; omega), getD_drop,
                show l + 1 + (bs.length - 1 - (l + 1)) = bs.length - 1 by omega,
                ← getLastD_eq_getD, hbs_last]
            have he_lt : seqLt (padZero (ebar.take (m - 1) ++ [0])) (padZero ebar) :=
              ⟨m - 1, fun i hi => by
                rw [padZero_def, padZero_def, getD_append_left (by simp [he_len]; omega),
                  getD_take hi],
                by rw [padZero_def, padZero_def, getD_append_right (by simp [he_len]),
                  show (ebar.take (m - 1)).length = m - 1 by simp [he_len], Nat.sub_self]
                   change (0 : ℤ) < (negWord (phiWord d)).getD (d.length - 1) 0
                   rw [he_m1]; decide⟩
            have hLR' : seqLe (padZero ebar) (padZero (d.drop (m - r) ++ ebar.take (m - r))) := by
              rw [hR_eq, hebar_block, padZero_append_zero]; exact seqLe_of_append hLR
            change seqLe (padZero (ebar.take (m - 1) ++ [0] ++ d.take r))
              (padZero (d.drop (m - r) ++ ebar.take (m - 1) ++ [0]))
            rw [show d.drop (m - r) ++ ebar.take (m - 1) ++ [0] =
                (d.drop (m - r) ++ ebar.take (m - r)) ++
                  ((ebar.take (m - 1)).drop (m - r) ++ [0]) by
              have hsp : ebar.take (m - 1) =
                  ebar.take (m - r) ++ (ebar.take (m - 1)).drop (m - r) := by
                conv_lhs => rw [← List.take_append_drop (m - r) (ebar.take (m - 1))]
                rw [List.take_take, min_eq_left (by omega : m - r ≤ m - 1)]
              conv_lhs => rw [hsp]
              simp only [List.append_assoc]]
            exact seqLe_of_lt_le_prefix (by simp [m, he_len]; omega) he_lt hLR'
          · right; change seqLt (padZero (ebar.take (m - 1) ++ [0] ++ d.take r))
              (padZero (d.drop (m - r) ++ ebar.take (m - 1) ++ [0]))
            rw [hd_mr, hbl, hL2]
            simpa only [List.flatMap_cons, wBlock_vals, List.cons_append, List.nil_append,
              List.drop_succ_cons, List.drop_zero, List.append_assoc] using seqLt_cons_001 _ _
          · right; change seqLt (padZero (ebar.take (m - 1) ++ [0] ++ d.take r))
              (padZero (d.drop (m - r) ++ ebar.take (m - 1) ++ [0]))
            rw [hd_mr, hbl, hL2]
            simpa only [List.flatMap_cons, wBlock_vals, List.cons_append, List.nil_append,
              List.drop_succ_cons, List.drop_zero, List.append_assoc] using seqLt_cons_01 _ _
      · -- Inequality 4 (d_m = 0)
        set u := ebar.tail; set v := d.take (m - 2) ++ [0]
        have hu_len : u.length = m - 1 := by simp [u, he_len]
        have hv_len : v.length = m - 1 := by simp [v, m]; omega
        have hv0 : v.getD 0 0 = 1 := by
          rw [getD_append_left (by simp [m]; omega), getD_take (by omega), adm_head_digit hadm]
        cases j with
        | zero =>
          rw [shift_zero]; right; refine ⟨0, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
          change (0 : ℤ) < periodicSeq v 0
          rw [periodicSeq_apply, Nat.zero_mod, hv0]; decide
        | succ j' =>
          have hsh : shift (j' + 1) (fun k => match k with | 0 => 0 | k + 1 => periodicSeq u k) =
              shift j' (periodicSeq u) := by
            ext k; rw [shift_def, shift_def, show k + (j' + 1) = (k + j') + 1 by omega]
          rw [hsh, shift_periodicSeq u j' (by intro h; rw [h] at hu_len; simp at hu_len; omega)]
          set r := j' % u.length
          have hr_lt : r < m - 1 := by rw [← hu_len]; exact Nat.mod_lt j' (by omega)
          refine seqLe_periodic_of_padZero (by simp [hu_len, hv_len]; omega) ?_
          rw [← not_seqLt_iff_seqLe]; intro hgt
          have hur := getD_eq_one_of_rot_gt
            (by simpa [u, List.drop_one] using isBinaryNoConsecOnes_drop he_bin 1)
            (by omega) hv0 hgt
          by_cases hrm2 : r = m - 2
          · have hu_cons2 : u = 0 :: 0 :: ebar.drop 3 := by
              change ebar.tail = _; rw [he_cons3]; rfl
            have hrot_eq : u.drop r ++ u.take r = 1 :: u.take (m - 2) := by
              rw [hrm2, show u.drop (m - 2) = [1] by
                rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega),
                  ← getD_eq_getElem (by omega), ← hrm2, hur]]; rfl
            by_cases hm4 : m = 4
            · have hd4 : d = [1, 0, 1, 0] := by
                rw [← List.take_of_length_le (show d.length ≤ 4 by omega), htake4]
              rw [show v = [1, 0, 0] by change d.take (m - 2) ++ [0] = _; rw [hm4, hd4]; rfl,
                show u.drop r ++ u.take r = [1, 0, 0] by rw [hrot_eq, hm4, hu_cons2]; rfl] at hgt
              exact seqLt_irrefl _ hgt
            · rw [show u.drop r ++ u.take r = 1 :: 0 :: 0 :: (ebar.drop 3).take (m - 4) by
                  rw [hrot_eq, show m - 2 = (m - 4) + 2 by omega, hu_cons2]; rfl,
                show v = 1 :: 0 :: 1 :: ((0 :: d.drop 4).take (m - 5) ++ [0]) by
                  change d.take (m - 2) ++ [0] = _
                  rw [show m - 2 = (m - 5) + 3 by omega, hd_cons4]; rfl] at hgt
              exact seqLt_asymm hgt (seqLt_cons_100_101 _ _)
          · have her1 : ebar.getD (r + 1) 0 = 1 := by
              rwa [show u = ebar.drop 1 from List.drop_one.symm, getD_drop, Nat.add_comm 1 r] at hur
            obtain ⟨l, _, hl0, hl_pos, hprev⟩ := he_align (by omega) her1
            have hl_lt : l < bs.length := by
              by_contra hge; rw [show l = bs.length by omega, ← getLastD_eq_getD] at hprev
              exact hprev hbs_last
            have hv_bw : padZero v = padZero ([1] ++ (bs.take (bs.length - 1)).flatMap wBlock) := by
              have hfm_sp :
                  bs.flatMap wBlock = (bs.take (bs.length - 1)).flatMap wBlock ++ [0, 1] := by
                conv_lhs => rw [list_split_last hbs.1 0, hbs_last]
                simp only [List.flatMap_append, List.flatMap_singleton, wBlock_vals]
              have hlen_p :
                  ([1] ++ (bs.take (bs.length - 1)).flatMap wBlock ++ [0]).length = m - 2 := by
                have := congrArg List.length hfm_sp
                simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢; omega
              rw [show v = ([1] ++ (bs.take (bs.length - 1)).flatMap wBlock ++ [0]) ++ [0] by
                  rw [show v = d.take (m - 2) ++ [0] from rfl, ← hlen_p]
                  conv_lhs => rw [show d = ([1] ++ (bs.take (bs.length - 1)).flatMap wBlock ++
                    [0]) ++ [1, blockEndDigit (bs.getLastD 0)] by
                      rw [hd_eq, blockWord_def, hfm_sp]; simp]
                  rw [List.take_left], padZero_append_zero, padZero_append_zero]
            have hrot_bw : padZero (u.drop r ++ u.take r) =
                padZero ([1] ++ (rotBlocks bs l).flatMap wBlock) := by
              have hsp : bs.take (bs.length - 1) = bs.take (l - 1) ++ [bs.getD (l - 1) 0] ++
                  (bs.drop l).take (bs.length - 1 - l) := by
                have h1 := list_split_at (bs.take (bs.length - 1)) (k := l - 1) (by simp; omega) 0
                rwa [List.take_take, min_eq_left (by omega), getD_take (by omega), List.drop_take,
                  show l - 1 + 1 = l by omega] at h1
              set P := ((bs.take (l - 1)).map dualBlock).flatMap wBlock
              set Q := (dualTail bs l).flatMap wBlock
              have hbp := blockPos_succ (bs := bs) (r := l - 1) (by omega)
              rw [show l - 1 + 1 = l by omega] at hbp
              have hw_pos : 0 < (wBlock (bs.getD (l - 1) 0)).length := by
                generalize bs.getD (l - 1) 0 = x; fin_cases x <;> decide
              rw [show u = P ++ wBlock (dualBlock (bs.getD (l - 1) 0)) ++ Q by
                  rw [show u = ((bs.take (bs.length - 1)).map dualBlock ++ [1]).flatMap wBlock by
                      rw [show u = ebar.tail from rfl, hebar_block]; rfl, hsp]
                  simp only [P, Q, dualTail, hbs_last, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte,
                    List.map_append, List.flatMap_append, List.map_singleton,
                    List.flatMap_singleton, List.append_assoc],
                show r = P.length + (wBlock (dualBlock (bs.getD (l - 1) 0))).length - 1 by
                  rw [wBlock_length_dual]; simp only [P, blockPos, flatMap_wBlock_dual_length]
                    at hl_pos hbp ⊢; omega,
                padZero_rot_dualBlock P Q hprev]
              congr 1; simp only [rotBlocks, hbs_last, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte,
                P, Q, List.flatMap_append, List.append_nil, List.append_assoc]
            rw [hv_bw, hrot_bw] at hgt
            have hle := block_rot_le hbs (hd_eq ▸ hM) hl0
              (by simp only [hbs_last, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]; omega) hprev
            simp only [hbs_last, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte] at hle
            exact not_seqLt_iff_seqLe.mpr hle (seqLt_of_append_cancel hgt)

/-- For every unexceptional word `d ∈ ℳ_U` and `j : ℕ`,
`B^j(1/α_d^-) ≤ 1/α_d^-` and `B^j(1 - 1/α_d^+) ≤ 1/α_d^+`. -/
theorem reciprocal_endpt_lem {d : List ℤ} (hd : IsUnexceptionalM d) (j : ℕ) :
    B^[j] (1 / alphaMinus d) ≤ 1 / alphaMinus d ∧
    B^[j] (1 - 1 / alphaPlus d) ≤ 1 / alphaPlus d := by
  have hadm := hd.1.1; have h10 := hd.2.1
  obtain ⟨ham_gt1, _⟩ := one_lt_alphaMinus_and_alphaPlus_lt_β hadm h10
  obtain ⟨ham_lt, hinv_lt⟩ := alphaMinus_lt_inv_wordVal_lt_alphaPlus hadm h10
  have hap_gt1 : 1 < alphaPlus d := by linarith
  have ham_Icc : 1 / alphaMinus d ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg zero_le_one (by linarith), ((div_lt_one (by linarith)).mpr ham_gt1).le⟩
  have hap_Icc : 1 / alphaPlus d ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg zero_le_one (by linarith), ((div_lt_one (by linarith)).mpr hap_gt1).le⟩
  have h1map_Icc : 1 - 1 / alphaPlus d ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hap_Icc.2], by linarith [hap_Icc.1]⟩
  rw [lexicographical_ordering_B_le (B_iterate_mem_Icc ham_Icc j) ham_Icc,
    lexicographical_ordering_B_le (B_iterate_mem_Icc h1map_Icc j) hap_Icc,
    bSeq_iterate, bSeq_iterate]
  have hexp := reciprocal_expansions hd; have hineq := lex_ineq_lemma hd j
  rcases adm_last_three hadm h10 with ⟨h1, _, _⟩ | ⟨h0, _, _⟩
  · obtain ⟨e1, e2, e3⟩ := hexp.1 h1; obtain ⟨i1, i2⟩ := hineq.1 h1; rw [e1, e2, e3]; exact ⟨i1, i2⟩
  · obtain ⟨e1, e2, e3⟩ := hexp.2 h0; obtain ⟨i1, i2⟩ := hineq.2 h0; rw [e1, e2, e3]; exact ⟨i1, i2⟩

end Papers.arxiv_2301_08623
