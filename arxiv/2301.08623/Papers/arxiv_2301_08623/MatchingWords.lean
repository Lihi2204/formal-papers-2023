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

public import Papers.arxiv_2301_08623.WordDefs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matching Words, Valuations, Cylinder Intervals, and Appendix Lemmas

Formalizes Subsection 2.2 (first part) and the Appendix of Dajani and Sanderson (arXiv:2301.08623):
Lemma 2.10 (`lexicographical_ordering_S`, `lexicographical_ordering_B`), word valuation bounds and
admissible block structure (`NoConsecNonzero`, `IsBinaryNoConsecOnes`, `wordVal_lt_iff_seqLt`,
`wordVal_signed_counterexample`), Lemma 2.12 (`valuation_of_blocks`), Proposition 2.13
(`property_M_difference`), Proposition 2.14 (`I_delta_nonempty_etc`), Equation (10)
(`betaCyl_eq_Ico`, `betaCyl_inter_Ico`), Appendix Lemmas A.1–A.2 (`reciprocal_expansions`,
`lex_ineq_lemma`), and Lemma 2.15 (`reciprocal_endpt_lem`).
-/

@[expose] public section

namespace Papers.arxiv_2301_08623

open Set

/-! ### Lemma 2.10: Lexicographical ordering of `S_α`- and `B`-expansions -/

private lemma lt_iff_seqLt_of_orbit {T : ℝ → ℝ} {dig : ℝ → ℤ} {P : ℝ → Prop}
    (hmono : ∀ {u v}, u ≤ v → dig u ≤ dig v)
    (hstep : ∀ {u v}, P u → P v → u < v → dig u = dig v → T u < T v)
    (hinv : ∀ {u} (k : ℕ), P u → P (T^[k] u))
    (hinj : ∀ {u v}, P u → P v → (fun k => dig (T^[k] u)) = (fun k => dig (T^[k] v)) → u = v)
    {x y : ℝ} (hx : P x) (hy : P y) :
    x < y ↔ seqLt (fun k => dig (T^[k] x)) (fun k => dig (T^[k] y)) := by
  have hfwd : ∀ {a b}, P a → P b → a < b →
      seqLt (fun k => dig (T^[k] a)) (fun k => dig (T^[k] b)) := fun {a b} ha hb hab => by
    have hex : ∃ k, dig (T^[k] a) ≠ dig (T^[k] b) := by
      by_contra hall; push Not at hall; exact hab.ne (hinj ha hb (funext hall))
    classical
    let n := Nat.find hex
    have hn : ∀ j < n, dig (T^[j] a) = dig (T^[j] b) := fun j hj =>
      by_contra fun h => Nat.find_min hex hj h
    have hiter : ∀ j ≤ n, T^[j] a < T^[j] b := fun j hj => by
      induction j with
      | zero => simpa using hab
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hstep (hinv j ha) (hinv j hb) (ih (Nat.lt_of_succ_le hj).le)
          (hn j (Nat.lt_of_succ_le hj))
    exact ⟨n, hn, lt_of_le_of_ne (hmono (hiter n le_rfl).le) (Nat.find_spec hex)⟩
  refine ⟨hfwd hx hy, fun hlt => ?_⟩
  rcases lt_trichotomy x y with h | rfl | h
  · exact h
  · exact absurd hlt (seqLt_irrefl _)
  · exact absurd (hfwd hy hx h) (seqLt_asymm hlt)

/-- Lemma 2.10 (first part): `x < y ↔ sSeq α x ≺ sSeq α y` for `α ∈ [1, β]`, `x, y ∈ [-1, 1]`. -/
theorem lexicographical_ordering_S {α x y : ℝ} (hα : α ∈ Icc (1 : ℝ) β)
    (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    x < y ↔ seqLt (sSeq α x) (sSeq α y) :=
  lt_iff_seqLt_of_orbit (T := S α) (dig := digitT) (P := (· ∈ Icc (-1 : ℝ) 1))
    (fun h => by have := inv_β_pos; rw [digitT_def, digitT_def]; split_ifs <;> linarith)
    (fun _ _ huv hdig => by
      change β * _ - (digitT _ : ℝ) * α < β * _ - (digitT _ : ℝ) * α; rw [hdig]; nlinarith [β_pos])
    (fun k hu => S_iterate_mem_Icc hα hu k) (fun hu hv h => eq_of_sSeq_eq hα hu hv h) hx hy

/-- Non-strict version of Lemma 2.10 for `S_α`-expansions. -/
theorem lexicographical_ordering_S_le {α x y : ℝ} (hα : α ∈ Icc (1 : ℝ) β)
    (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    x ≤ y ↔ seqLe (sSeq α x) (sSeq α y) := by
  rw [← not_lt, lexicographical_ordering_S hα hy hx, not_seqLt_iff_seqLe]

/-- Lemma 2.10 (second part): `x < y ↔ bSeq x ≺ bSeq y` for `x, y ∈ [0, 1]`. -/
theorem lexicographical_ordering_B {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    x < y ↔ seqLt (bSeq x) (bSeq y) :=
  lt_iff_seqLt_of_orbit (T := B) (dig := digitB) (P := (· ∈ Icc (0 : ℝ) 1))
    (fun h => by rw [digitB_def, digitB_def]; split_ifs <;> linarith)
    (fun hu hv huv hdig => by
      rw [B_eq_of_mem_Icc hu, B_eq_of_mem_Icc hv, hdig]; nlinarith [β_pos])
    (fun k hu => B_iterate_mem_Icc hu k) (fun hu hv h => eq_of_bSeq_eq hu hv h) hx hy

/-- Non-strict version of Lemma 2.10 for `β`-expansions. -/
theorem lexicographical_ordering_B_le {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    x ≤ y ↔ seqLe (bSeq x) (bSeq y) := by
  rw [← not_lt, lexicographical_ordering_B hy hx, not_seqLt_iff_seqLe]

/-! ### Word valuation properties and admissible block word structure -/

/-- A finite word over `{-1, 0, 1}` with no two consecutive nonzero digits. -/
def NoConsecNonzero (w : List ℤ) : Prop :=
  (∀ a ∈ w, a = -1 ∨ a = 0 ∨ a = 1) ∧
    ∀ i, i + 1 < w.length → w.getD i 0 = 0 ∨ w.getD (i + 1) 0 = 0

/-- A finite binary word over `{0, 1}` with no two consecutive `1`s. -/
def IsBinaryNoConsecOnes (w : List ℤ) : Prop :=
  (∀ a ∈ w, a = 0 ∨ a = 1) ∧
    ∀ i, i + 1 < w.length → w.getD i 0 = 0 ∨ w.getD (i + 1) 0 = 0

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
private lemma noConsec_of_fin {w : List ℤ} (h1 : ∀ a ∈ w, a = -1 ∨ a = 0 ∨ a = 1)
    (h2 : ∀ i : Fin w.length, i.1 + 1 < w.length → w.getD i.1 0 = 0 ∨ w.getD (i.1 + 1) 0 = 0) :
    NoConsecNonzero w := ⟨h1, fun i hi => h2 ⟨i, by omega⟩ hi⟩
private lemma drop_sub_of_drop3 {w : List ℤ} {a b c : ℤ} {m : ℕ} (hm : 3 ≤ m)
    (h : w.drop (m - 3) = [a, b, c]) :
    w.drop (m - 2) = [b, c] ∧ w.drop (m - 1) = [c] ∧
    w.getD (m - 3) 0 = a ∧ w.getD (m - 2) 0 = b ∧ w.getD (m - 1) 0 = c :=
  ⟨by simpa [List.drop_drop, show m - 3 + 1 = m - 2 by omega] using congrArg (List.drop 1) h,
   by simpa [List.drop_drop, show m - 3 + 2 = m - 1 by omega] using congrArg (List.drop 2) h,
   by simpa [getD_drop] using congrArg (fun l => l.getD 0 0) h,
   by simpa [getD_drop, show m - 3 + 1 = m - 2 by omega] using congrArg (fun l => l.getD 1 0) h,
   by simpa [getD_drop, show m - 3 + 2 = m - 1 by omega] using congrArg (fun l => l.getD 2 0) h⟩

lemma IsBinaryNoConsecOnes.noConsecNonzero {w : List ℤ} (hw : IsBinaryNoConsecOnes w) :
    NoConsecNonzero w := ⟨fun a ha => Or.inr (hw.1 a ha), hw.2⟩

lemma getD_nonneg_of_binary {w : List ℤ} (hw : IsBinaryNoConsecOnes w) (i : ℕ) :
    (0 : ℝ) ≤ (w.getD i 0 : ℝ) := by
  by_cases h : i < w.length
  · rw [getD_eq_getElem h]; rcases hw.1 _ (List.getElem_mem h) with h0 | h0 <;> rw [h0] <;> simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]; simp

lemma wordVal_nonneg_of_binary {w : List ℤ} (hw : IsBinaryNoConsecOnes w) : 0 ≤ wordVal w :=
  Finset.sum_nonneg fun i _ => div_nonneg (getD_nonneg_of_binary hw i) (pow_nonneg β_pos.le _)

private lemma wordVal_split_at {w : List ℤ} {i : ℕ} (hi : i < w.length) :
    wordVal w = wordVal (w.take i) + (w.getD i 0 : ℝ) / β ^ (i + 1) +
      (1 / β ^ (i + 1)) * wordVal (w.drop (i + 1)) := by
  conv_lhs => rw [list_split_at w hi 0]
  rw [wordVal_append, wordVal_append, wordVal_singleton, List.length_append, List.length_singleton,
    List.length_take_of_le hi.le, pow_succ]
  have hβ := β_ne_zero; field_simp
lemma isBinaryNoConsecOnes_drop {w : List ℤ} (hw : IsBinaryNoConsecOnes w) (k : ℕ) :
    IsBinaryNoConsecOnes (w.drop k) :=
  ⟨fun a ha => hw.1 a (List.mem_of_mem_drop ha), fun i hi => by
    rw [List.length_drop] at hi; simp only [getD_drop, ← Nat.add_assoc]
    exact hw.2 (k + i) (by omega)⟩
lemma isBinaryNoConsecOnes_take {w : List ℤ} (hw : IsBinaryNoConsecOnes w) (k : ℕ) :
    IsBinaryNoConsecOnes (w.take k) :=
  ⟨fun a ha => hw.1 a (List.mem_of_mem_take ha), fun i hi => by
    rw [List.length_take] at hi; rw [getD_take (by omega), getD_take (by omega)]
    exact hw.2 i (by omega)⟩
lemma isBinaryNoConsecOnes_append {u v : List ℤ}
    (hu : IsBinaryNoConsecOnes u) (hv : IsBinaryNoConsecOnes v)
    (hjoin : u.getLastD 0 = 0 ∨ v.getD 0 0 = 0) : IsBinaryNoConsecOnes (u ++ v) := by
  refine ⟨fun a ha => (List.mem_append.mp ha).elim (hu.1 a) (hv.1 a), fun i hi => ?_⟩
  rw [List.length_append] at hi
  by_cases h1 : i + 1 < u.length
  · rw [getD_append_left (by omega), getD_append_left h1]; exact hu.2 i h1
  · by_cases h2 : i < u.length
    · rw [getD_append_left h2, getD_append_right (by omega), show i = u.length - 1 by omega,
        show u.length - 1 + 1 - u.length = 0 by omega, ← getLastD_eq_getD]; exact hjoin
    · rw [getD_append_right (by omega), getD_append_right (by omega),
        show i + 1 - u.length = i - u.length + 1 by omega]; exact hv.2 _ (by omega)
private lemma wordVal_le_of_binary_aux (w : List ℤ) (hw : IsBinaryNoConsecOnes w) :
    wordVal w ≤ 1 - 1 / β ^ (w.length + 1) ∧
      (w.getLastD 0 = 0 → wordVal w ≤ 1 - 1 / β ^ w.length) := by
  induction w using List.reverseRecOn with
  | nil =>
    have hlt : β⁻¹ < 1 := by simpa using inv_β_lt_one
    simp [wordVal_nil]; linarith
  | append_singleton u a ih =>
    obtain ⟨ih1, ih0⟩ := ih (by simpa [List.take_left] using isBinaryNoConsecOnes_take hw u.length)
    have hval : wordVal (u ++ [a]) = wordVal u + (a : ℝ) / β ^ (u.length + 1) := by
      rw [wordVal_append, wordVal_singleton, pow_succ]; have hβ := β_ne_zero; field_simp
    have hpow_le : 1 / β ^ (u.length + 2) ≤ 1 / β ^ (u.length + 1) :=
      div_le_div_of_nonneg_left zero_le_one (pow_pos β_pos _)
        (pow_le_pow_right₀ one_lt_β.le (by omega))
    rcases hw.1 a (by simp) with rfl | rfl
    · simp only [hval, List.length_append, List.length_singleton, List.getLastD_concat,
        Int.cast_zero, zero_div, add_zero]; exact ⟨by linarith, fun _ => ih1⟩
    · have hu_last : u.getLastD 0 = 0 := by
        cases u with
        | nil => rfl
        | cons x xs =>
          have h := hw.2 xs.length (by simp)
          rw [getD_append_left (by simp), getD_append_right (by simp)] at h
          rw [getLastD_eq_getD]; simpa only [List.length_cons, add_tsub_cancel_right, Nat.sub_self,
            List.getD_cons_zero, one_ne_zero, or_false] using h
      have := ih0 hu_last; have := inv_β_pow_add u.length
      simp only [hval, List.length_append, List.length_singleton, List.getLastD_concat,
        Int.cast_one]; exact ⟨by linarith, fun h => absurd h (by norm_num)⟩

/-- Sharp valuation upper bound for binary words with no consecutive `1`s. -/
lemma wordVal_le_of_binary {w : List ℤ} (hw : IsBinaryNoConsecOnes w) :
    wordVal w ≤ 1 - 1 / β ^ (w.length + 1) := (wordVal_le_of_binary_aux w hw).1

/-- Sharper valuation upper bound when a binary word with no consecutive `1`s ends in `0`. -/
lemma wordVal_le_of_binary_last_zero {w : List ℤ} (hw : IsBinaryNoConsecOnes w)
    (hlast : w.getLastD 0 = 0) : wordVal w ≤ 1 - 1 / β ^ w.length :=
  (wordVal_le_of_binary_aux w hw).2 hlast

/-- Every binary word with no consecutive `1`s has valuation strictly less than `1`. -/
theorem wordVal_lt_one_of_binary {w : List ℤ} (hw : IsBinaryNoConsecOnes w) : wordVal w < 1 := by
  linarith [wordVal_le_of_binary hw, div_pos zero_lt_one (pow_pos β_pos (w.length + 1))]

private lemma bSeq_wordVal {w : List ℤ} (hw : IsBinaryNoConsecOnes w) :
    bSeq (wordVal w) = padZero w := by
  induction w with
  | nil =>
    have h0 : ∀ n, B^[n] 0 = 0 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, B_zero]
    ext k
    rw [wordVal_nil, bSeq_def, h0, digitB_def, padZero_def, ite_eq_left inv_β_pos]
    rfl
  | cons a v ih =>
    have hv : IsBinaryNoConsecOnes v := isBinaryNoConsecOnes_drop hw 1
    have hv_nn := wordVal_nonneg_of_binary hv; have hv_lt := wordVal_lt_one_of_binary hv
    have hβ := β_ne_zero
    have hB : digitB (wordVal (a :: v)) = a ∧ B (wordVal (a :: v)) = wordVal v := by
      rw [B_eq_of_mem_Icc ⟨wordVal_nonneg_of_binary hw, (wordVal_lt_one_of_binary hw).le⟩,
        wordVal_cons]
      rcases hw.1 a List.mem_cons_self with rfl | rfl
      · have hlt : ((0 : ℤ) : ℝ) / β + 1 / β * wordVal v < 1 / β := by
          push_cast; rw [zero_div, zero_add]; exact mul_lt_of_lt_one_right inv_β_pos hv_lt
        have hd : digitB (((0 : ℤ) : ℝ) / β + 1 / β * wordVal v) = 0 := by
          rw [digitB_def, ite_eq_left hlt]
        exact ⟨hd, by rw [hd]; push_cast; field_simp; ring⟩
      · have hnlt : ¬(((1 : ℤ) : ℝ) / β + 1 / β * wordVal v < 1 / β) := by
          push_cast; linarith [mul_nonneg inv_β_pos.le hv_nn]
        have hd : digitB (((1 : ℤ) : ℝ) / β + 1 / β * wordVal v) = 1 := by
          rw [digitB_def, ite_eq_right hnlt]
        exact ⟨hd, by rw [hd]; push_cast; field_simp; ring⟩
    ext k; cases k with
    | zero => simpa [bSeq_def, padZero_def] using hB.1
    | succ k => rw [bSeq_succ, hB.2, ih hv]; rfl

/-- For binary words with no consecutive `1`s, lexicographical order agrees with valuation order. -/
theorem wordVal_lt_iff_seqLt {u v : List ℤ}
    (hu : IsBinaryNoConsecOnes u) (hv : IsBinaryNoConsecOnes v) :
    wordVal u < wordVal v ↔ seqLt (padZero u) (padZero v) := by
  rw [lexicographical_ordering_B ⟨wordVal_nonneg_of_binary hu, (wordVal_lt_one_of_binary hu).le⟩
    ⟨wordVal_nonneg_of_binary hv, (wordVal_lt_one_of_binary hv).le⟩,
    bSeq_wordVal hu, bSeq_wordVal hv]

/-- Counterexample showing the signed-word remark on p. 9 (line 483) fails over `{-1, 0, 1}^*`:
`[-1, 0, 1, 0, 1] ≺ [0, -1]` satisfy `NoConsecNonzero`, yet `v([0, -1]) < v([-1, 0, 1, 0, 1])`. -/
theorem wordVal_signed_counterexample :
    NoConsecNonzero [-1, 0, 1, 0, 1] ∧ NoConsecNonzero [0, -1] ∧
      seqLt (padZero [-1, 0, 1, 0, 1]) (padZero [0, -1]) ∧
      wordVal [0, -1] < wordVal [-1, 0, 1, 0, 1] := by
  refine ⟨noConsec_of_fin (by decide) (by decide), noConsec_of_fin (by decide) (by decide),
    ⟨0, fun _ h => absurd h (Nat.not_lt_zero _), by decide⟩, ?_⟩
  simp only [wordVal_cons, wordVal_nil, Int.cast_neg, Int.cast_one, Int.cast_zero, zero_div,
    mul_zero, add_zero, zero_add]
  have hβ := β_ne_zero; have h12 : 1 / β ^ 2 + 1 / β ^ 3 = 1 / β := by simpa using inv_β_pow_add 1
  rw [show (-1 : ℝ) / β + 1 / β * (1 / β * (1 / β + 1 / β * (1 / β * (1 / β)))) =
      -(1 / β) + 1 / β ^ 3 + 1 / β ^ 5 by field_simp; ring,
    show (1 : ℝ) / β * (-1 / β) = -(1 / β ^ 2) by field_simp]
  linarith [div_pos zero_lt_one (pow_pos β_pos 5)]

lemma flatMap_wBlock_head_zero {bs : List (Fin 3)} : (bs.flatMap wBlock).getD 0 0 = 0 := by
  cases bs with | nil => rfl | cons b _ => fin_cases b <;> rfl
lemma flatMap_wBlock_dual_length (bs : List (Fin 3)) :
    ((bs.map dualBlock).flatMap wBlock).length = (bs.flatMap wBlock).length := by
  simp only [List.length_flatMap, List.map_map]
  congr 1; exact List.map_congr_left fun i _ => wBlock_length_dual i
lemma bs_getLastD_0_or_2 {bs : List (Fin 3)} (hbs : ValidBlocks bs) :
    bs.getLastD 0 = 0 ∨ bs.getLastD 0 = 2 := by
  rw [getLastD_eq_getLast hbs.1]; have hlast := hbs.2.1
  generalize hx : bs.getLast hbs.1 = x at hlast; fin_cases x <;> simp_all
lemma ebar_eq_blockWord {bs : List (Fin 3)} (hbs : ValidBlocks bs) :
    negWord (phiWord (blockWord bs)) =
      [0] ++ (bs.map dualBlock).flatMap wBlock ++ [blockEndDigit (dualBlock (bs.getLastD 0))] := by
  simp [phiWord_blockWord hbs, phiBlocks_def, negWord_negWord, List.flatMap_map]
lemma isBinaryNoConsecOnes_flatMap_wBlock (bs : List (Fin 3)) :
    IsBinaryNoConsecOnes (bs.flatMap wBlock) := by
  induction bs with
  | nil => exact ⟨by simp, by simp⟩
  | cons b bs' ih =>
    exact isBinaryNoConsecOnes_append
      (by fin_cases b <;> exact isBinary_of_fin (by decide) (by decide)) ih
      (Or.inr flatMap_wBlock_head_zero)
private lemma blockWord_decomp_last {bs : List (Fin 3)} (hbs : ValidBlocks bs) :
    ∃ bsInit : List (Fin 3), ∃ bLast : Fin 3,
      bs = bsInit ++ [bLast] ∧ (bLast = 0 ∨ bLast = 2) ∧
      blockWord bs =
        ([1] ++ bsInit.flatMap wBlock) ++ (if bLast = 0 then [0, 0, 1] else [0, 1, 0]) ∧
      negWord (phiWord (blockWord bs)) =
        ([0] ++ (bsInit.map dualBlock).flatMap wBlock) ++
          (if bLast = 0 then [0, 1, 0] else [0, 0, 1]) := by
  have h02 := bs_getLastD_0_or_2 hbs; rw [getLastD_eq_getLast hbs.1] at h02
  refine ⟨bs.dropLast, bs.getLast hbs.1, (List.dropLast_append_getLast hbs.1).symm, h02, ?_, ?_⟩
  · rw [blockWord_def]; conv_lhs => rw [← List.dropLast_append_getLast hbs.1]
    rw [List.flatMap_append, List.flatMap_singleton, List.getLastD_concat, ← List.append_assoc,
      List.append_assoc ([1] ++ bs.dropLast.flatMap wBlock)]
    rcases h02 with h | h <;> rw [h] <;> rfl
  · rw [ebar_eq_blockWord hbs]; conv_lhs => rw [← List.dropLast_append_getLast hbs.1]
    rw [List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_singleton,
      List.getLastD_concat, ← List.append_assoc,
      List.append_assoc ([0] ++ (bs.dropLast.map dualBlock).flatMap wBlock)]
    rcases h02 with h | h <;> rw [h] <;> rfl
private lemma isBinary_block_triple {h t : List ℤ} (hh : IsBinaryNoConsecOnes h)
    (bs : List (Fin 3)) (ht : IsBinaryNoConsecOnes t) (ht0 : t.getD 0 0 = 0) :
    IsBinaryNoConsecOnes ((h ++ bs.flatMap wBlock) ++ t) :=
  isBinaryNoConsecOnes_append (isBinaryNoConsecOnes_append hh
    (isBinaryNoConsecOnes_flatMap_wBlock bs) (Or.inr flatMap_wBlock_head_zero)) ht (Or.inr ht0)

lemma isBinaryNoConsecOnes_of_adm {d : List ℤ} (hd : IsAdmissibleBlockForm d) :
    IsBinaryNoConsecOnes d := by
  rcases hd with rfl | ⟨bs, hbs, rfl⟩
  · exact isBinary_of_fin (by decide) (by decide)
  · obtain ⟨bsInit, _, _, _, hd_eq, _⟩ := blockWord_decomp_last hbs; rw [hd_eq]
    exact isBinary_block_triple (isBinary_of_fin (by decide) (by decide)) bsInit
      (by split_ifs <;> exact isBinary_of_fin (by decide) (by decide)) (by split_ifs <;> rfl)

lemma isBinaryNoConsecOnes_negPhi_of_adm {d : List ℤ} (hd : IsAdmissibleBlockForm d) :
    IsBinaryNoConsecOnes (negWord (phiWord d)) := by
  rcases hd with rfl | ⟨bs, hbs, rfl⟩
  · exact isBinary_of_fin (by decide) (by decide)
  · obtain ⟨bsInit, _, _, _, _, he_eq⟩ := blockWord_decomp_last hbs; rw [he_eq]
    exact isBinary_block_triple (isBinary_of_fin (by decide) (by decide)) (bsInit.map dualBlock)
      (by split_ifs <;> exact isBinary_of_fin (by decide) (by decide)) (by split_ifs <;> rfl)

lemma adm_head_digit {d : List ℤ} (hd : IsAdmissibleBlockForm d) : d.getD 0 0 = 1 := by
  rcases hd with rfl | ⟨_, _, rfl⟩ <;> rfl

lemma adm_phi_head_digit {d : List ℤ} (hd : IsAdmissibleBlockForm d) :
    (phiWord d).getD 0 0 = 0 := by
  rcases hd with rfl | ⟨_, hbs, rfl⟩
  · rfl
  · rw [phiWord_blockWord hbs]; rfl

lemma adm_length_ge_two {d : List ℤ} (hd : IsAdmissibleBlockForm d) : 2 ≤ d.length := by
  rcases hd with rfl | ⟨_, hbs, rfl⟩
  · decide
  · have := blockWord_length_ge_four hbs.1; omega

lemma adm_length_ge_four {d : List ℤ} (hd : IsAdmissibleBlockForm d) (hne : d ≠ [1, 0]) :
    4 ≤ d.length := by
  rcases hd with rfl | ⟨_, hbs, rfl⟩
  · exact absurd rfl hne
  · exact blockWord_length_ge_four hbs.1

lemma adm_last_three {d : List ℤ} (hd : IsAdmissibleBlockForm d) (hne : d ≠ [1, 0]) :
    (d.getLastD 0 = 1 ∧ d.drop (d.length - 3) = [0, 0, 1] ∧
      (negWord (phiWord d)).drop (d.length - 3) = [0, 1, 0]) ∨
    (d.getLastD 0 = 0 ∧ d.drop (d.length - 3) = [0, 1, 0] ∧
      (negWord (phiWord d)).drop (d.length - 3) = [0, 0, 1]) := by
  rcases hd with rfl | ⟨bs, hbs, rfl⟩
  · exact absurd rfl hne
  · obtain ⟨bsInit, _, _, h02, hd_eq, he_eq⟩ := blockWord_decomp_last hbs
    have hlen_eq : ([1] ++ bsInit.flatMap wBlock).length =
        ([0] ++ (bsInit.map dualBlock).flatMap wBlock).length := by
      simp only [List.length_append, List.length_singleton, flatMap_wBlock_dual_length]
    rcases h02 with rfl | rfl <;> [left; right] <;>
    · have hdm : (blockWord bs).length = ([1] ++ bsInit.flatMap wBlock).length + 3 := by
        rw [hd_eq]; simp
      refine ⟨?_, by rw [hdm, Nat.add_sub_cancel, hd_eq]; simp,
        by rw [hdm, Nat.add_sub_cancel, hlen_eq, he_eq]; simp⟩
      rw [hd_eq, List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ (by decide)]; rfl

lemma unexceptional_blocks {d : List ℤ} (hd : IsUnexceptionalM d) :
    ∃ bs : List (Fin 3), ValidBlocks bs ∧ d = blockWord bs ∧
      bs.headD 0 = 2 ∧ d.take 4 = [1, 0, 1, 0] ∧ (negWord (phiWord d)).take 3 = [0, 0, 0] := by
  obtain ⟨⟨hadm, _⟩, h10, h1001⟩ := hd
  rcases hadm with rfl | ⟨bs, ⟨hne, hlast, hhead⟩, rfl⟩
  · exact absurd rfl h10
  · cases bs with
    | nil => exact absurd rfl hne
    | cons b bs' =>
      have hb0 : b = 2 := by
        cases bs' with
        | nil =>
          simp only [List.getLast_singleton] at hlast
          fin_cases b
          · exact absurd rfl h1001
          · exact absurd rfl hlast
          · rfl
        | cons _ _ => exact hhead (by simp)
      subst hb0; refine ⟨2 :: bs', ⟨hne, hlast, hhead⟩, rfl, rfl, ?_, ?_⟩
      · cases bs' with | nil => rfl | cons b' _ => fin_cases b' <;> rfl
      · rw [ebar_eq_blockWord ⟨hne, hlast, hhead⟩]; rfl

/-! ### Lemma 2.12 and Proposition 2.13: Valuations of `{01, 002}`-blocks and `v(d) - v(φ(d))` -/

/-- Words built solely from blocks `01` and `002` (including the empty word). -/
inductive Is01Or002 : List ℤ → Prop
  | nil : Is01Or002 []
  | cons_01 {w : List ℤ} : Is01Or002 w → Is01Or002 (0 :: 1 :: w)
  | cons_002 {w : List ℤ} : Is01Or002 w → Is01Or002 (0 :: 0 :: 2 :: w)

/-- Lemma 2.12 (`valuation_of_blocks`): `v(w) = 1/β - 1/β^{k+1}` for `{01, 002}`-block words. -/
theorem valuation_of_blocks {w : List ℤ} (hw : Is01Or002 w) :
    wordVal w = 1 / β - 1 / β ^ (w.length + 1) := by
  have hβ := β_ne_zero
  have h12 : 1 / β ^ 2 + 1 / β ^ 3 = 1 / β := by simpa using inv_β_pow_add 1
  have h23 : 1 / β ^ 3 + 1 / β ^ 4 = 1 / β ^ 2 := by simpa using inv_β_pow_add 2
  induction hw with
  | nil => simp [wordVal_nil]
  | @cons_01 w _ ih =>
    simp only [wordVal_cons, ih, List.length_cons, Int.cast_zero, Int.cast_one, zero_div, zero_add]
    rw [show 1 / β * (1 / β + 1 / β * (1 / β - 1 / β ^ (w.length + 1))) =
        (1 / β ^ 2 + 1 / β ^ 3) - 1 / (β ^ 2 * β ^ (w.length + 1)) by field_simp; ring,
      h12, ← pow_add, show 2 + (w.length + 1) = w.length + 1 + 1 + 1 by omega]
  | @cons_002 w _ ih =>
    simp only [wordVal_cons, ih, List.length_cons, Int.cast_zero, Int.cast_ofNat, zero_div,
      zero_add]
    rw [show 1 / β * (1 / β * (2 / β + 1 / β * (1 / β - 1 / β ^ (w.length + 1)))) =
        (1 / β ^ 3 + 1 / β ^ 4) + 1 / β ^ 3 - 1 / (β ^ 3 * β ^ (w.length + 1)) by field_simp; ring,
      h23, h12, ← pow_add, show 3 + (w.length + 1) = w.length + 1 + 1 + 1 + 1 by omega]

private lemma subWord_flatMap_dual (bs : List (Fin 3)) :
    Is01Or002 (subWord (bs.flatMap wBlock) (negWord ((bs.map dualBlock).flatMap wBlock))) := by
  induction bs with
  | nil => exact Is01Or002.nil
  | cons b bs' ih =>
    simp only [List.flatMap_cons, List.map_cons, negWord_append, subWord_def]
    rw [List.zipWith_append (by simp [negWord_length, wBlock_length_dual]), ← subWord_def]
    fin_cases b
    · exact Is01Or002.cons_01 ih
    · exact Is01Or002.cons_002 ih
    · exact Is01Or002.cons_01 ih

/-- Proposition 2.13 (`property_M_difference`): `v(d) - v(φ(d)) = v(d - φ(d)) = 1` for `d ∈ ℬ`. -/
theorem property_M_difference {d : List ℤ} (hd : IsAdmissibleBlockForm d) :
    wordVal d - wordVal (phiWord d) = 1 ∧ wordVal (subWord d (phiWord d)) = 1 := by
  have hsub : wordVal (subWord d (phiWord d)) = wordVal d - wordVal (phiWord d) :=
    wordVal_subWord (phiWord_length hd).symm
  suffices h : wordVal (subWord d (phiWord d)) = 1 from ⟨hsub ▸ h, h⟩
  have hβ := β_ne_zero
  rcases hd with rfl | ⟨bs, hbs, rfl⟩
  · simp only [phiWord_one_zero, subWord_def, List.zipWith_cons_cons, List.zipWith_nil_left,
      sub_zero, sub_neg_eq_add, zero_add, wordVal_cons, wordVal_nil, Int.cast_one, mul_zero,
      add_zero]
    rw [show (1 : ℝ) / β + 1 / β * (1 / β) = 1 / β + 1 / β ^ 2 by ring, inv_β_add_inv_β_sq]
  · rw [phiWord_blockWord hbs]
    set w := subWord (bs.flatMap wBlock) (negWord ((bs.map dualBlock).flatMap wBlock))
    have hsub_eq : subWord (blockWord bs) (phiBlocks bs) = [1] ++ w ++ [1] := by
      rw [blockWord_def, phiBlocks_def, subWord_def,
        show bs.flatMap (fun i => wBlock (dualBlock i)) = (bs.map dualBlock).flatMap wBlock by
          simp [List.flatMap_map], negWord_append, negWord_append,
        List.zipWith_append (by simp only [List.length_append, List.length_singleton,
          negWord_length, flatMap_wBlock_dual_length]),
        List.zipWith_append (by simp [negWord_def])]
      simp only [w, negWord_def, subWord_def, List.zipWith_cons_cons, List.zipWith_nil_left,
        List.map_cons, List.map_nil, sub_zero, neg_zero, sub_neg_eq_add, List.cons_append,
        List.nil_append, List.cons.injEq, List.append_cancel_left_eq, true_and, and_true]
      rcases bs_getLastD_0_or_2 hbs with h | h <;> rw [h] <;> rfl
    rw [hsub_eq, wordVal_append, wordVal_append, wordVal_singleton,
      valuation_of_blocks (subWord_flatMap_dual bs)]
    simp only [List.length_append, List.length_cons, List.length_nil, Int.cast_one, zero_add]
    rw [show (1 : ℝ) / β + 1 / β ^ 1 * (1 / β - 1 / β ^ (w.length + 1)) +
        1 / β ^ (1 + w.length) * (1 / β) = 1 / β + 1 / β ^ 2 by
      rw [pow_one, show 1 + w.length = w.length + 1 by omega]; field_simp; ring, inv_β_add_inv_β_sq]

/-- Corollary of Proposition 2.13 for words `d ∈ ℳ`. -/
theorem property_M_difference_of_hasPropertyM {d : List ℤ} (hd : HasPropertyM d) :
    wordVal d - wordVal (phiWord d) = 1 ∧ wordVal (subWord d (phiWord d)) = 1 :=
  property_M_difference hd.1

/-! ### Proposition 2.14: Nonemptiness and bounds for matching intervals `I_d` -/

private lemma wordVal_ge_pair {w : List ℤ} (hw : IsBinaryNoConsecOnes w)
    {i j : ℕ} (hi : i < w.length) (hj : j < w.length) (hne : i ≠ j) :
    (w.getD i 0 : ℝ) / β ^ (i + 1) + (w.getD j 0 : ℝ) / β ^ (j + 1) ≤ wordVal w := by
  rw [wordVal_def]
  have hsub : ({i, j} : Finset ℕ) ⊆ Finset.range w.length := fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_range]; rcases hk with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun k => (w.getD k 0 : ℝ) / β ^ (k + 1))
    (fun k _ _ => div_nonneg (getD_nonneg_of_binary hw k) (pow_nonneg β_pos.le (k + 1)))
  rwa [Finset.sum_pair hne] at hle

lemma wordVal_ge_inv_β_add_end {d : List ℤ} (hd : IsAdmissibleBlockForm d) (hne : d ≠ [1, 0]) :
    1 / β + β ^ (1 - (d.getLastD 0).toNat) / β ^ d.length ≤ wordVal d := by
  have hlen := adm_length_ge_four hd hne; have hbin := isBinaryNoConsecOnes_of_adm hd
  have h0 := adm_head_digit hd; have hβ := β_ne_zero
  rcases adm_last_three hd hne with ⟨hlast, hdrop, _⟩ | ⟨hlast, hdrop, _⟩
  · have hp := wordVal_ge_pair hbin (by omega : 0 < d.length) (by omega : d.length - 1 < d.length)
      (by omega)
    rw [h0, (drop_sub_of_drop3 (by omega) hdrop).2.2.2.2,
      show d.length - 1 + 1 = d.length by omega] at hp; rw [hlast]; simpa using hp
  · have hp := wordVal_ge_pair hbin (by omega : 0 < d.length) (by omega : d.length - 2 < d.length)
      (by omega)
    rw [h0, (drop_sub_of_drop3 (by omega) hdrop).2.2.2.1,
      show d.length - 2 + 1 = d.length - 1 by omega] at hp
    have heq : (1 : ℝ) / β ^ (d.length - 1) = β / β ^ d.length := by
      conv_rhs => rw [show d.length = (d.length - 1) + 1 by omega, pow_succ]
      field_simp
    rw [hlast]; simpa [heq] using hp

lemma alphaPlus_denom_pos {d : List ℤ} (hd : IsAdmissibleBlockForm d) (hne : d ≠ [1, 0]) :
    0 < β ^ d.length * wordVal d - β ^ (1 - (d.getLastD 0).toNat) := by
  have hpow := pow_pos β_pos d.length
  have hmul := mul_le_mul_of_nonneg_left (wordVal_ge_inv_β_add_end hd hne) hpow.le
  rw [mul_add, mul_div_cancel₀ _ hpow.ne'] at hmul; linarith [mul_pos hpow inv_β_pos]

lemma alphaMinus_denom_pos {d : List ℤ} (hd : IsAdmissibleBlockForm d) (hne : d ≠ [1, 0]) :
    0 < β ^ d.length * wordVal d + β ^ (d.getLastD 0).toNat := by
  linarith [alphaPlus_denom_pos hd hne, pow_pos β_pos (1 - (d.getLastD 0).toNat),
    pow_pos β_pos (d.getLastD 0).toNat]

lemma alphaMinus_lt_inv_wordVal_lt_alphaPlus {d : List ℤ}
    (hd : IsAdmissibleBlockForm d) (hne : d ≠ [1, 0]) :
    alphaMinus d < 1 / wordVal d ∧ 1 / wordVal d < alphaPlus d := by
  have hv_lt := wordVal_lt_one_of_binary (isBinaryNoConsecOnes_of_adm hd)
  have hdp := alphaPlus_denom_pos hd hne; have hdm := alphaMinus_denom_pos hd hne
  have hv_pos : 0 < wordVal d := by
    linarith [wordVal_ge_inv_β_add_end hd hne, inv_β_pos,
      div_pos (pow_pos β_pos (1 - (d.getLastD 0).toNat)) (pow_pos β_pos d.length)]
  simp only [alphaMinus_def, alphaPlus_def, hne, ↓reduceIte]
  exact ⟨(div_lt_div_iff₀ hdm hv_pos).mpr (by nlinarith [pow_pos β_pos (d.getLastD 0).toNat]),
    (div_lt_div_iff₀ hv_pos hdp).mpr (by nlinarith [pow_pos β_pos (1 - (d.getLastD 0).toNat)])⟩

lemma one_lt_alphaMinus_and_alphaPlus_lt_β {d : List ℤ}
    (hd : IsAdmissibleBlockForm d) (hne : d ≠ [1, 0]) :
    1 < alphaMinus d ∧ alphaPlus d < β := by
  have hv_lt := wordVal_lt_one_of_binary (isBinaryNoConsecOnes_of_adm hd)
  have hdp := alphaPlus_denom_pos hd hne; have hdm := alphaMinus_denom_pos hd hne
  have hpow := pow_pos β_pos d.length; have hβ := β_ne_zero
  simp only [alphaMinus_def, alphaPlus_def, hne, ↓reduceIte]
  refine ⟨(one_lt_div hdm).mpr (by nlinarith), (div_lt_iff₀ hdp).mpr ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (wordVal_ge_inv_β_add_end hd hne) (mul_pos β_pos hpow).le
  rw [show β * β ^ d.length * (1 / β + β ^ (1 - (d.getLastD 0).toNat) / β ^ d.length) =
    β ^ d.length + β * β ^ (1 - (d.getLastD 0).toNat) by field_simp, mul_assoc] at h1
  linarith [pow_pos β_pos (1 - (d.getLastD 0).toNat)]

lemma alphaPlus_le_one_add_inv_β_cube {d : List ℤ} (hd : IsUnexceptionalM d) :
    alphaPlus d ≤ 1 + 1 / β ^ 3 := by
  obtain ⟨bs, hbs, rfl, _, htake4, _⟩ := unexceptional_blocks hd
  have hadm : IsAdmissibleBlockForm (blockWord bs) := Or.inr ⟨bs, hbs, rfl⟩
  have hne := hd.2.1; have hlen := adm_length_ge_four hadm hne
  have hdp := alphaPlus_denom_pos hadm hne; have hβ := β_ne_zero
  have hv_ge : 1 / β + 1 / β ^ 3 ≤ wordVal (blockWord bs) := by
    rw [show blockWord bs = [1, 0, 1, 0] ++ (blockWord bs).drop 4 by
      rw [← htake4, List.take_append_drop], wordVal_append,
      show wordVal [1, 0, 1, 0] = 1 / β + 1 / β ^ 3 by simp [wordVal_cons, wordVal_nil]; field_simp]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg zero_le_one (pow_nonneg β_pos.le _))
      (wordVal_nonneg_of_binary (isBinaryNoConsecOnes_drop (isBinaryNoConsecOnes_of_adm hadm) 4)))
  rw [one_add_inv_β_cube_eq]
  simp only [alphaPlus_def, hne, ↓reduceIte, div_le_div_iff₀ hdp β_pos]
  have h2mβ : 0 < 2 - β := by linarith [β_lt_two]
  have h5 : 2 * (1 / β + 1 / β ^ 3) - β = (2 - β) * β / β ^ 4 := by
    rw [inv_β_eq, inv_β_cube_eq, β_pow_four, eq_div_iff (by linarith [β_pos])]; nlinarith [β_sq]
  have hpow1 : β ^ (1 - ((blockWord bs).getLastD 0).toNat) ≤ β := by
    simpa using pow_le_pow_right₀ one_lt_β.le (Nat.sub_le 1 _)
  have hkey : (2 - β) * β ^ (1 - ((blockWord bs).getLastD 0).toNat) ≤
      β ^ (blockWord bs).length * (2 * (1 / β + 1 / β ^ 3) - β) := by
    rw [h5]
    have h1 := mul_le_mul_of_nonneg_left hpow1 h2mβ.le
    have h2 : (2 - β) * β = β ^ 4 * ((2 - β) * β / β ^ 4) :=
      (mul_div_cancel₀ _ (pow_ne_zero 4 hβ)).symm
    have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_lt_β.le hlen)
      (div_nonneg (mul_nonneg h2mβ.le β_pos.le) (pow_nonneg β_pos.le 4))
    linarith
  nlinarith [pow_pos β_pos (blockWord bs).length]

/-- Prop. 2.14 (`I_delta_nonempty_etc`): for `d ∈ ℳ`, `I_d` is a nonempty subset of `(1, β]`. -/
theorem I_delta_nonempty_etc {d : List ℤ} (hd : HasPropertyM d) :
    (matchingInterval d).Nonempty ∧ matchingInterval d ⊆ Ioc (1 : ℝ) β := by
  by_cases h10 : d = [1, 0]
  · subst h10; simp only [matchingInterval_def, alphaMinus_def, alphaPlus_def, ↓reduceIte]
    have := div_pos zero_lt_one (pow_pos β_pos 2)
    exact ⟨⟨β, one_add_inv_β_sq_lt_β, le_rfl⟩, fun x hx => ⟨by linarith [hx.1], hx.2⟩⟩
  · obtain ⟨h1, h2⟩ := alphaMinus_lt_inv_wordVal_lt_alphaPlus hd.1 h10
    obtain ⟨h3, h4⟩ := one_lt_alphaMinus_and_alphaPlus_lt_β hd.1 h10
    simp only [matchingInterval_def, h10, ↓reduceIte]
    exact ⟨⟨1 / wordVal d, h1, h2⟩, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

/-! ### Equation (10): Cylinder intervals for the `β`-transformation -/

/-- Equation (10) on `[0, 1)`: exact interval characterization of `Δ(u) ∩ [0, 1)`. -/
theorem betaCyl_inter_Ico {u : List ℤ} (hu : IsBinaryNoConsecOnes u) (hlen : 1 ≤ u.length) :
    betaCyl u ∩ Ico (0 : ℝ) 1 =
      if u.getLastD 0 = 0 then Ico (wordVal u) (wordVal u + 1 / β ^ u.length)
      else Ico (wordVal u) (wordVal u + 1 / β ^ (u.length + 1)) := by
  set hi : List ℤ → ℝ := fun w =>
    wordVal w + if w.getLastD 0 = 0 then 1 / β ^ w.length else 1 / β ^ (w.length + 1)
  have hhi_le : ∀ {w : List ℤ}, IsBinaryNoConsecOnes w → hi w ≤ 1 := fun hw => by
    simp only [hi]; split_ifs with h0
    · linarith [wordVal_le_of_binary_last_zero hw h0]
    · linarith [wordVal_le_of_binary hw]
  rw [show (if u.getLastD 0 = 0 then Ico (wordVal u) (wordVal u + 1 / β ^ u.length)
      else Ico (wordVal u) (wordVal u + 1 / β ^ (u.length + 1))) = Ico (wordVal u) (hi u) by
    simp only [hi]; split_ifs <;> rfl]
  ext x; simp only [betaCyl_def, mem_inter_iff, mem_ofPred_eq, mem_Ico]
  constructor
  · rintro ⟨⟨hxIcc, hdig⟩, hxIco⟩
    have hBn : B^[u.length] x = β ^ u.length * (x - wordVal u) := by
      rw [B_iterate_eq hxIcc u.length, wordVal_def]
      congr 2; exact Finset.sum_congr rfl fun j hj => by rw [hdig j (Finset.mem_range.mp hj)]
    have hBn_mem : B^[u.length] x ∈ Ico (0 : ℝ) 1 := by
      rw [show u.length = (u.length - 1) + 1 by omega, Function.iterate_succ_apply']
      exact B_mem_Ico _
    have hpow := pow_pos β_pos u.length
    refine ⟨by nlinarith [hBn_mem.1], ?_⟩
    simp only [hi]; split_ifs with hlast
    · linarith [(lt_div_iff₀' hpow).mpr (hBn ▸ hBn_mem.2)]
    · have hne : u ≠ [] := by intro h; simp [h] at hlen
      have hlast1 : u.getLastD 0 = 1 := by
        rw [getLastD_eq_getLast hne] at hlast ⊢
        exact (hu.1 _ (List.getLast_mem hne)).resolve_left hlast
      have h0 := bSeq_succ_eq_zero_of_eq_one hxIco
        (by rw [hdig (u.length - 1) (by omega), ← getLastD_eq_getD, hlast1])
      rw [show u.length - 1 + 1 = u.length by omega] at h0
      have hBn_lt : B^[u.length] x < 1 / β := by
        rw [bSeq_def, digitB_def] at h0; split_ifs at h0 with hlt
        · exact hlt
        · exact absurd h0 (by norm_num)
      have : x - wordVal u < 1 / β ^ (u.length + 1) := by
        rw [pow_succ', ← div_div]; exact (lt_div_iff₀' hpow).mpr (hBn ▸ hBn_lt)
      linarith
  · intro hx
    have hxIcc : x ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans (wordVal_nonneg_of_binary hu) hx.1, (lt_of_lt_of_le hx.2 (hhi_le hu)).le⟩
    refine ⟨⟨hxIcc, fun i hi_lt => ?_⟩, hxIcc.1, lt_of_lt_of_le hx.2 (hhi_le hu)⟩
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hBi : B^[i] x = β ^ i * (x - wordVal (u.take i)) := by
        rw [B_iterate_eq hxIcc i, wordVal_def, List.length_take_of_le hi_lt.le]
        congr 2
        exact Finset.sum_congr rfl fun j hj => by
          rw [ih j (Finset.mem_range.mp hj) ((Finset.mem_range.mp hj).trans hi_lt),
            getD_take (Finset.mem_range.mp hj)]
      have hval := wordVal_split_at hi_lt; have hr_bin := isBinaryNoConsecOnes_drop hu (i + 1)
      have hpowi := pow_pos β_pos i; have hβ := β_ne_zero
      have hmul_eq : β ^ i * (1 / β ^ (i + 1)) = 1 / β := by rw [pow_succ']; field_simp
      rcases hu.1 (u.getD i 0) (by rw [getD_eq_getElem hi_lt]; exact List.getElem_mem hi_lt) with
        h0 | h1
      · rw [h0, bSeq_def, digitB_def]; split_ifs with hlt
        · rfl
        · exfalso; push Not at hlt
          have hlast_eq : (u.drop (i + 1)).getLastD 0 = u.getLastD 0 := by
            by_cases hrem : u.drop (i + 1) = []
            · have := congrArg List.length hrem; simp at this
              rw [hrem, getLastD_eq_getD (l := u), show u.length - 1 = i by omega, h0]; rfl
            · rw [getLastD_eq_getLast hrem, getLastD_eq_getLast (by intro h; simp [h] at hi_lt),
                List.getLast_drop]
          have hrew : hi u = wordVal (u.take i) + (1 / β ^ (i + 1)) * hi (u.drop (i + 1)) := by
            simp only [hi, hlast_eq, hval, h0, Int.cast_zero, zero_div, add_zero]; split_ifs
            · rw [mul_add, show β ^ u.length = β ^ (i + 1) * β ^ (u.drop (i + 1)).length by
                rw [← pow_add, List.length_drop]; congr 1; omega]; field_simp; ring
            · rw [mul_add, show β ^ (u.length + 1) =
                β ^ (i + 1) * β ^ ((u.drop (i + 1)).length + 1) by
                rw [← pow_add, List.length_drop]; congr 1; omega]; field_simp; ring
          have hhi_ub : hi u ≤ wordVal (u.take i) + 1 / β ^ (i + 1) := by
            rw [hrew]; nlinarith [hhi_le hr_bin, div_pos zero_lt_one (pow_pos β_pos (i + 1))]
          linarith [mul_lt_mul_of_pos_left (by linarith [hx.2] :
            x - wordVal (u.take i) < 1 / β ^ (i + 1)) hpowi]
      · rw [h1, bSeq_def, digitB_def]; split_ifs with hlt
        · exfalso
          have hx_ge : 1 / β ^ (i + 1) ≤ x - wordVal (u.take i) := by
            have h1' := hx.1; rw [hval, h1] at h1'; push_cast at h1'
            nlinarith [wordVal_nonneg_of_binary hr_bin,
              div_nonneg zero_le_one (pow_nonneg β_pos.le (i + 1))]
          linarith [mul_le_mul_of_nonneg_left hx_ge hpowi.le]
        · rfl

/-- Equation (10) (`cylinder_interval`): exact interval formula for `Δ(u)` when `u.length ≥ 2`. -/
theorem betaCyl_eq_Ico {u : List ℤ} (hu : IsBinaryNoConsecOnes u) (hlen : 2 ≤ u.length) :
    betaCyl u =
      if u.getLastD 0 = 0 then Ico (wordVal u) (wordVal u + 1 / β ^ u.length)
      else Ico (wordVal u) (wordVal u + 1 / β ^ (u.length + 1)) := by
  have hsub : betaCyl u ⊆ Ico (0 : ℝ) 1 := by
    rw [betaCyl_def]
    rintro x ⟨hxIcc, hdig⟩; refine ⟨hxIcc.1, lt_of_le_of_ne hxIcc.2 ?_⟩; rintro rfl
    have h1nlt : ¬((1 : ℝ) < 1 / β) := not_lt.mpr inv_β_lt_one.le
    have hB1 : B 1 = 1 / β := by
      rw [B_eq_of_mem_Icc ⟨zero_le_one, le_rfl⟩,
        show digitB 1 = 1 by rw [digitB_def, ite_eq_right h1nlt], inv_β_eq]
      push_cast; ring
    have h01 := hu.2 0 (by omega); simp only [zero_add] at h01
    have hu0 : u.getD 0 0 = 1 := (hdig 0 (by omega)).symm.trans (by
      rw [bSeq_def, Function.iterate_zero_apply, digitB_def, ite_eq_right h1nlt])
    have hu1 : u.getD 1 0 = 1 := (hdig 1 (by omega)).symm.trans (by
      rw [bSeq_def, Function.iterate_one, hB1, digitB_def, ite_eq_right (lt_irrefl _)])
    omega
  rw [← Set.inter_eq_left.mpr hsub, betaCyl_inter_Ico hu (by omega)]


end Papers.arxiv_2301_08623
