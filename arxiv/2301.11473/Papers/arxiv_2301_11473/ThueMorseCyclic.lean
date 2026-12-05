module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Proof of a conjecture of
   Krawchuk and Rampersad", arXiv:2301.11473v1, https://arxiv.org/abs/2301.11473v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2301_11473.Defs
public import «Papers».arxiv_2301_11473.AutomataInvariant
public import «Papers».arxiv_2301_11473.ThueMorseFactors

import PaperLib.Combinatorics.Words.CyclicComplexity
import PaperLib.Combinatorics.Words.Antipower.ThueMorseOverlap
import Mathlib.Tactic

/-!
# Cyclic Complexity of Thue–Morse and Lemma 2

This module proves that the cyclic complexity `c n` of `TauCeti.thueMorse` agrees with the
computable recurrence `cRec n` for all `n : ℕ` (`c_eq_cRec`), and transfers the three `2`-automatic
difference identities and bounds from `AutomataInvariant` to `c` (`c_eq0`, `c_eq1`, `c_eq3`, and
`lemma_two`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2301.11473».c_two_mul`: even step `c (2 * m) = c m + dCount m` (`m ≥ 4`).
* `Papers.«arxiv-2301.11473».c_two_mul_add_one`: odd step
  `c (2 * m + 1) = 2 * pCount (m + 1) - eoCount m - dCount m` (`m ≥ 4`).
* `Papers.«arxiv-2301.11473».c_eq_cRec`: exact agreement `c n = cRec n` for all `n : ℕ`.
* `Papers.«arxiv-2301.11473».c_eq0`, `c_eq1`, `c_eq3`, `lemma_two`: Lemma 2 on `c`.

## Source correspondence

Corresponds to Lemma 2 and the exact cyclic complexity analysis for
`kraw4.tex` (`arXiv:2301.11473`):
* Base values (`kraw4.tex:160`, `Table 1`): `c n = cRec n` for `n ≤ 7`
* Lemma 2 (`kraw4.tex:195-215`): `c_eq0`, `c_eq1`, `c_eq3`, `lemma_two`
-/

public section

namespace Papers.arxiv_2301_11473

private lemma thueMorse_two_mul_ne_succ (k : ℕ) :
    TauCeti.thueMorse (2 * k) ≠ TauCeti.thueMorse (2 * k + 1) := by
  rw [TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul_add_one]
  cases TauCeti.thueMorse k <;> decide

private lemma not_thueMorse_three_consec (i : ℕ) :
    ¬ (TauCeti.thueMorse i = TauCeti.thueMorse (i + 1) ∧
       TauCeti.thueMorse (i + 1) = TauCeti.thueMorse (i + 2)) := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · rintro ⟨h1, _⟩
    exact absurd h1 (thueMorse_two_mul_ne_succ k)
  · rintro ⟨_, h2⟩
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
        show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega] at h2
    exact absurd h2 (thueMorse_two_mul_ne_succ (k + 1))

private lemma not_thueMorse_odd_alt_four (j : ℕ) :
    ¬ (TauCeti.thueMorse (2 * j + 1) ≠ TauCeti.thueMorse (2 * j + 2) ∧
       TauCeti.thueMorse (2 * j + 2) ≠ TauCeti.thueMorse (2 * j + 3) ∧
       TauCeti.thueMorse (2 * j + 3) ≠ TauCeti.thueMorse (2 * j + 4)) := by
  rintro ⟨h1, _, h3⟩
  rw [TauCeti.thueMorse_two_mul_add_one,
      show 2 * j + 2 = 2 * (j + 1) by omega, TauCeti.thueMorse_two_mul] at h1
  rw [show 2 * j + 3 = 2 * (j + 1) + 1 by omega, TauCeti.thueMorse_two_mul_add_one,
      show 2 * j + 4 = 2 * (j + 2) by omega, TauCeti.thueMorse_two_mul] at h3
  have h1' : TauCeti.thueMorse j = TauCeti.thueMorse (j + 1) := by
    cases h : TauCeti.thueMorse j <;> cases h' : TauCeti.thueMorse (j + 1) <;> simp_all
  have h3' : TauCeti.thueMorse (j + 1) = TauCeti.thueMorse (j + 2) := by
    cases h : TauCeti.thueMorse (j + 1) <;> cases h' : TauCeti.thueMorse (j + 2) <;> simp_all
  exact not_thueMorse_three_consec j ⟨h1', h3'⟩

/-! ### Shared necklace and list-rotation helpers -/

private lemma tmL_len {n : ℕ} {u : List Bool} (hu : u ∈ tmL n) : u.length = n :=
  InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu

private lemma ne_nil_of_mem_tmL {n : ℕ} {v : List Bool} (hv : v ∈ tmL (n + 1)) : v ≠ [] :=
  List.ne_nil_of_length_pos (by rw [tmL_len hv]; omega)

private lemma mem_tmLEven_len {n : ℕ} {u : List Bool} (hu : u ∈ tmLEven n) : u.length = n := by
  rw [mem_tmLEven_iff] at hu; obtain ⟨_, rfl⟩ := hu; exact InfiniteWord.length_infSlice _ _ _

private lemma mem_tmLOdd_len {n : ℕ} {u : List Bool} (hu : u ∈ tmLOdd n) : u.length = n := by
  rw [mem_tmLOdd_iff] at hu; obtain ⟨_, rfl⟩ := hu; exact InfiniteWord.length_infSlice _ _ _

private noncomputable def mkNeck (n : ℕ) (u : List Bool) : Necklace Bool n :=
  if h : u.length = n then InfiniteWord.necklaceOfList u h else Necklace.mk (fun _ ↦ false)

private lemma mkNeck_of_length {n : ℕ} {u : List Bool} (hu : u.length = n) :
    mkNeck n u = InfiniteWord.necklaceOfList u hu := by
  simp [mkNeck, hu]

private lemma mkNeck_eq_mkNeck_iff {n : ℕ} {u v : List Bool}
    (hu : u.length = n) (hv : v.length = n) :
    mkNeck n u = mkNeck n v ↔ ∃ k : ℕ, u.rotate k = v := by
  rw [mkNeck_of_length hu, mkNeck_of_length hv, InfiniteWord.necklaceOfList_eq_iff_exists_rotate]

private lemma mkNeck_eq_mkNeck_iff_append {n : ℕ} {u v : List Bool}
    (hu : u.length = n) (hv : v.length = n) :
    mkNeck n u = mkNeck n v ↔ ∃ x y : List Bool, u = x ++ y ∧ v = y ++ x := by
  rw [mkNeck_of_length hu, mkNeck_of_length hv, InfiniteWord.necklaceOfList_eq_iff_exists_append]

private lemma mkNeck_rotate {n : ℕ} {u : List Bool} (hu : u.length = n) (k : ℕ) :
    mkNeck n (u.rotate k) = mkNeck n u := by
  symm; exact (mkNeck_eq_mkNeck_iff hu (by simpa [List.length_rotate] using hu)).mpr ⟨k, rfl⟩

private lemma cyclicFactorLanguage_eq_image_mkNeck (n : ℕ) :
    InfiniteWord.cyclicFactorLanguage TauCeti.thueMorse n = mkNeck n '' tmL n := by
  ext q
  simp only [InfiniteWord.mem_cyclicFactorLanguage_iff, Set.mem_image,
    InfiniteWord.mem_oneSidedLanguageOfLength_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨InfiniteWord.infSlice TauCeti.thueMorse i n, ⟨i, rfl⟩,
      by rw [mkNeck_of_length (InfiniteWord.length_infSlice _ _ _),
        InfiniteWord.necklaceOfList_infSlice]⟩
  · rintro ⟨u, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, by rw [mkNeck_of_length (InfiniteWord.length_infSlice _ _ _),
      InfiniteWord.necklaceOfList_infSlice]⟩

private lemma ncard_image_eq_ncard_image {α β γ : Type*} {S : Set α}
    (y₀ : γ) (f : α → β) (g : α → γ) (h : ∀ x ∈ S, ∀ y ∈ S, f x = f y ↔ g x = g y) :
    (f '' S).ncard = (g '' S).ncard := by
  classical
  let φ : β → γ := fun y ↦ if hy : ∃ x ∈ S, f x = y then g hy.choose else y₀
  refine Set.ncard_congr (fun y _ ↦ φ y) ?_ ?_ ?_
  · rintro y ⟨x, hx, rfl⟩
    have hy : ∃ z ∈ S, f z = f x := ⟨x, hx, rfl⟩
    simp only [φ, hy, ↓reduceDIte]
    exact ⟨hy.choose, hy.choose_spec.1, rfl⟩
  · rintro y₁ y₂ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ hEq
    have h1 : ∃ z ∈ S, f z = f x₁ := ⟨x₁, hx₁, rfl⟩
    have h2 : ∃ z ∈ S, f z = f x₂ := ⟨x₂, hx₂, rfl⟩
    simp only [φ, h1, h2, ↓reduceDIte] at hEq
    exact (h x₁ hx₁ x₂ hx₂).mpr
      ((h h1.choose h1.choose_spec.1 x₁ hx₁).mp h1.choose_spec.2 ▸
        (h h2.choose h2.choose_spec.1 x₂ hx₂).mp h2.choose_spec.2 ▸ hEq)
  · rintro z ⟨x, hx, rfl⟩
    have hy : ∃ w ∈ S, f w = f x := ⟨x, hx, rfl⟩
    refine ⟨f x, ⟨x, hx, rfl⟩, ?_⟩
    simp only [φ, hy, ↓reduceDIte]
    exact (h hy.choose hy.choose_spec.1 x hx).mp hy.choose_spec.2

private lemma list_rotate_one_eq {u : List Bool} (hu : u ≠ []) :
    u.rotate 1 = u.drop 1 ++ [u.headD false] := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a t => simp

private lemma getLast_eq_getLastD {v : List Bool} (hv : v ≠ []) :
    v.getLast hv = v.getLastD false := by
  cases v with
  | nil => exact absurd rfl hv
  | cons _ _ => rw [List.getLast_eq_getLastD, List.getLastD_cons]

private lemma mem_mismatchSet_iff_headD {n : ℕ} {v : List Bool} (hv : v ∈ tmL (n + 1)) :
    v ∈ mismatchSet n ↔ v.headD false ≠ v.getLastD false := by
  have hv0 := ne_nil_of_mem_tmL hv
  rw [mem_mismatchSet_iff, and_iff_right hv]
  cases v with
  | nil => exact absurd rfl hv0
  | cons a w =>
    rw [List.head?_cons, List.headD_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil a w),
      List.getLast_eq_getLastD, List.getLastD_cons, ne_eq, Option.some.injEq]

private lemma getLastD_cons_ne_nil {a : Bool} {t : List Bool} (ht : t ≠ []) :
    (a :: t).getLastD false = t.getLastD false := by
  cases t with
  | nil => exact absurd rfl ht
  | cons b s => rfl

private lemma getLastD_evenExpand {v : List Bool} (hv : v ≠ []) :
    (evenExpand v).getLastD false = !(v.getLastD false) := by
  induction v with
  | nil => exact absurd rfl hv
  | cons a t ih =>
    cases t with
    | nil => simp [evenExpand_cons, evenExpand_nil]
    | cons b s =>
      have hbs : b :: s ≠ [] := List.cons_ne_nil b s
      have hev : evenExpand (b :: s) ≠ [] :=
        List.ne_nil_of_length_pos (by simp [length_evenExpand])
      rw [evenExpand_cons, getLastD_cons_ne_nil (List.cons_ne_nil _ _),
        getLastD_cons_ne_nil hev, ih hbs, getLastD_cons_ne_nil hbs]

private lemma oddEvenWord_ends {v : List Bool} (hv : 2 ≤ v.length) :
    (oddEvenWord v).headD false = !(v.headD false) ∧
      (oddEvenWord v).getLastD false = v.getLastD false := by
  have hv0 := List.ne_nil_of_length_pos (by omega : 0 < v.length)
  have hdl := List.ne_nil_of_length_pos (by simp; omega : 0 < v.dropLast.length)
  refine ⟨?_, ?_⟩
  · cases v with
    | nil => simp at hv
    | cons _ _ =>
      rw [oddEvenWord_cons (List.ne_nil_of_length_pos (by simp at hv; omega))]; rfl
  · conv_lhs => rw [← List.dropLast_append_getLast hv0]
    rw [oddEvenWord_append_singleton hdl, List.getLastD_concat, getLast_eq_getLastD]

private lemma evenOddWord_ends {v : List Bool} (hv : v ≠ []) :
    (evenOddWord v).headD false = v.headD false ∧
      (evenOddWord v).getLastD false = v.getLastD false := by
  refine ⟨?_, by rw [evenOddWord_eq_evenExpand_dropLast hv, List.getLastD_concat,
    getLast_eq_getLastD]⟩
  cases v with
  | nil => exact absurd rfl hv
  | cons a v =>
    rw [evenOddWord_def, evenExpand_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
    rfl

private lemma oddWord_ends {v : List Bool} (hv : v ≠ []) :
    (oddWord v).headD false = !(v.headD false) ∧
      (oddWord v).getLastD false = !(v.getLastD false) := by
  refine ⟨by cases v with | nil => exact absurd rfl hv | cons => simp [oddWord_cons], ?_⟩
  rcases v with _ | ⟨a, t⟩
  · exact absurd rfl hv
  · rw [oddWord_cons]
    cases t with
    | nil => simp [evenExpand_nil]
    | cons b s =>
      have hbs : b :: s ≠ [] := List.cons_ne_nil b s
      have hev : evenExpand (b :: s) ≠ [] :=
        List.ne_nil_of_length_pos (by simp [length_evenExpand])
      rw [getLastD_cons_ne_nil hev, getLastD_evenExpand hbs, getLastD_cons_ne_nil hbs]

private lemma getElem_congr_idx {α : Type*} {l : List α} {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) (h : a = b) : l[a]'ha = l[b]'hb := by
  subst h; rfl

private lemma getElem_zero_eq_headD {u : List Bool} (hu : 0 < u.length) :
    u[0]'hu = u.headD false := by
  cases u with
  | nil => simp at hu
  | cons _ _ => rfl

private lemma getElem_last_eq_getLastD {n : ℕ} {u : List Bool} (hn : n + 1 = u.length) :
    u[n]'(by omega) = u.getLastD false := by
  have hne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  have h1 : u[u.length - 1]'(by omega) = u.getLastD false := by
    rw [← getLast_eq_getLastD hne, List.getLast_eq_getElem]
  rw [← h1]
  exact getElem_congr_idx (by omega) (by omega) (by omega)

private lemma getElem_of_rotate_eq {u v : List Bool} {r : ℕ} (hrot : u.rotate r = v)
    {j : ℕ} (hj : j < v.length) :
    v[j] = u[(j + r) % u.length]'(by
      have hlen : u.length = v.length := by rw [← List.length_rotate u r, hrot]
      exact Nat.mod_lt _ (by omega)) := by
  have hq := congrArg (fun l ↦ l[j]?) hrot.symm
  have hlen : (u.rotate r).length = v.length := by rw [hrot]
  rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega),
    List.getElem_rotate, Option.some.injEq] at hq
  exact hq

private lemma getElem_of_rotate_eq_idx {u v : List Bool} {r L j idx : ℕ}
    (hrot : u.rotate r = v) (hul : u.length = L) (hL : 0 < L) (hj : j < L)
    (hidx : (j + r) % L = idx) :
    v[j]'(by rw [← hrot, List.length_rotate, hul]; exact hj) =
      u[idx]'(by rw [hul, ← hidx]; exact Nat.mod_lt _ hL) := by
  have h1 := getElem_of_rotate_eq hrot (by rw [← hrot, List.length_rotate, hul]; exact hj)
  exact h1.trans (getElem_congr_idx _ _ (by rw [hul]; exact hidx))

private lemma getElem_infSlice_of_eq {i n : ℕ} {v : List Bool}
    (h : InfiniteWord.infSlice TauCeti.thueMorse i n = v) {j : ℕ} (hj : j < v.length) :
    v[j] = TauCeti.thueMorse (i + j) := by
  subst h; exact InfiniteWord.getElem_infSlice _ _ _ _ hj

private lemma thueMorse_of_rotate_infSlice_eq {i₁ i₂ n r : ℕ}
    (h : (InfiniteWord.infSlice TauCeti.thueMorse i₁ n).rotate r =
      InfiniteWord.infSlice TauCeti.thueMorse i₂ n)
    {j : ℕ} (hj : j < n) :
    TauCeti.thueMorse (i₂ + j) = TauCeti.thueMorse (i₁ + (j + r) % n) := by
  have h1 := getElem_of_rotate_eq h (by simpa using hj)
  simpa [InfiniteWord.getElem_infSlice] using h1

private lemma bool_eq_of_ne_ne {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private lemma getElem_evenExpand_even {v : List Bool} {m k : ℕ}
    (hvl : v.length = m) (hk : k < m) :
    (evenExpand v)[2 * k]'(by rw [length_evenExpand, hvl]; omega) = v[k]'(by omega) := by
  rw [getElem_evenExpand (by rw [length_evenExpand, hvl]; omega)]
  simp only [show (2 * k) % 2 = 0 by omega, ↓reduceIte]
  exact getElem_congr_idx (by omega) (by omega) (by omega)

private lemma getElem_evenExpand_odd {v : List Bool} {m k : ℕ}
    (hvl : v.length = m) (hk : k < m) :
    (evenExpand v)[2 * k + 1]'(by rw [length_evenExpand, hvl]; omega) = !(v[k]'(by omega)) := by
  rw [getElem_evenExpand (by rw [length_evenExpand, hvl]; omega)]
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  simp only [hmod, ↓reduceIte]
  congr 1
  exact getElem_congr_idx (by omega) (by omega) (by omega)

/-! ### Base cases `c n = cRec n` for `n ≤ 7` -/

private def winSlice (n i : ℕ) : List Bool :=
  (List.range n).map fun k ↦ tmTable32[i + k]!

private def winNeck (n i : ℕ) : Necklace Bool n :=
  InfiniteWord.necklaceOfList (winSlice n i) (by simp [winSlice])

private def sameWinNecklace (n i j : ℕ) : Bool :=
  (List.range (max 1 n)).any fun k ↦ (winSlice n i).rotate k == winSlice n j

private def winNecklaceReps : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 1]
  | 2 => [0, 1, 5]
  | 3 => [0, 3]
  | 4 => [0, 1, 2, 3]
  | 5 => [0, 2, 4, 5]
  | 6 => [0, 5, 6, 11, 15, 21]
  | _ => [0, 1, 3, 7, 9, 10, 14, 19]

private lemma sameWinNecklace_iff {n i j : ℕ} :
    sameWinNecklace n i j = true ↔ winNeck n i = winNeck n j := by
  rw [winNeck, winNeck, InfiniteWord.necklaceOfList_eq_iff_exists_rotate]
  simp only [sameWinNecklace, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨k, _, hk⟩; exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨0, by simp, ?_⟩
      simp [winSlice]
    · refine ⟨k % n, lt_of_lt_of_le (Nat.mod_lt _ hn) (le_max_right _ _), ?_⟩
      have hlen : (winSlice n i).length = n := by simp [winSlice]
      rwa [show k % n = k % (winSlice n i).length by rw [hlen], List.rotate_mod]

private lemma winNeck_eq_tupleSlice {n i : ℕ} (hn : n ≤ 7) (hi : i < 24) :
    Necklace.mk (InfiniteWord.tupleSlice TauCeti.thueMorse i n) = winNeck n i := by
  have h1 := infSlice_thueMorse_eq_of_lt_32 (i := i) (n := n) (by omega)
  rw [← InfiniteWord.necklaceOfList_infSlice TauCeti.thueMorse i n
    (InfiniteWord.length_infSlice _ _ _)]
  congr 1

private lemma winNecklaceReps_all_lt (n : ℕ) (hn : n ≤ 7) :
    (winNecklaceReps n).all (fun j ↦ decide (j < 24)) = true := by
  interval_cases n <;> decide

private lemma winNecklaceReps_pairwise (n : ℕ) (hn : n ≤ 7) :
    (winNecklaceReps n).Pairwise (fun i j ↦ !sameWinNecklace n i j) := by
  have h : ∀ k ≤ 7, (winNecklaceReps k).Pairwise (fun i j ↦ !sameWinNecklace k i j) := by
    intro k hk; interval_cases k <;> decide
  exact h n hn

private lemma winNecklaceReps_cover (n : ℕ) (hn : n ≤ 7) :
    (List.range 24).all (fun i ↦ (winNecklaceReps n).any (fun j ↦ sameWinNecklace n i j)) =
      true := by
  interval_cases n <;> decide

private lemma winNecklaceReps_len (n : ℕ) (hn : n ≤ 7) :
    (winNecklaceReps n).length = cRec n := by
  interval_cases n <;> decide

private lemma c_le_seven {n : ℕ} (hn : n ≤ 7) : c n = cRec n := by
  rw [c_def, InfiniteWord.cyclicComplexity_eq_ncard_range_of_subset TauCeti.thueMorse n 24
    (tmL_subset_range_of_lt_8 hn)]
  have him : (Finset.range 24).image (fun i ↦ Necklace.mk (InfiniteWord.tupleSlice
      TauCeti.thueMorse i n)) = ((winNecklaceReps n).map (winNeck n)).toFinset := by
    ext q
    simp only [Finset.mem_image, Finset.mem_range, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hcov := List.all_eq_true.mp (winNecklaceReps_cover n hn) i (List.mem_range.mpr hi)
      simp only [List.any_eq_true] at hcov
      obtain ⟨j, hj, hjEq⟩ := hcov
      exact ⟨j, hj, (winNeck_eq_tupleSlice hn hi).trans (sameWinNecklace_iff.mp hjEq) |>.symm⟩
    · rintro ⟨j, hj, rfl⟩
      have hj24 : j < 24 := by
        simpa using List.all_eq_true.mp (winNecklaceReps_all_lt n hn) j hj
      exact ⟨j, hj24, winNeck_eq_tupleSlice hn hj24⟩
  have hnodup : ((winNecklaceReps n).map (winNeck n)).Nodup := by
    refine List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr ?_)
    exact (winNecklaceReps_pairwise n hn).imp fun {i j} hij hEq ↦ by
      simp [sameWinNecklace_iff.mpr hEq] at hij
  rw [him, List.toFinset_card_of_nodup hnodup, List.length_map, winNecklaceReps_len n hn]

/-! ### Even step `c (2 * m) = c m + dCount m` for `m ≥ 4` -/

private lemma oddEvenWord_eq_rotate_evenExpand {w : List Bool} (hw : 2 ≤ w.length)
    (heq : w.head? = w.getLast?) :
    oddEvenWord w = (evenExpand w.dropLast).rotate 1 := by
  rcases w with _ | ⟨a, t⟩
  · simp at hw
  · have ht : t ≠ [] := List.ne_nil_of_length_pos (by simp at hw; omega)
    rw [List.head?_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil a t),
      List.getLast_cons ht, Option.some.injEq] at heq
    rw [oddEvenWord_cons ht, evenOddWord_eq_evenExpand_dropLast ht,
      List.dropLast_cons_of_ne_nil ht, evenExpand_cons,
      list_rotate_one_eq (List.cons_ne_nil _ _), heq]
    simp

private lemma evenExpand_rotate_two_mul (u : List Bool) (q : ℕ) :
    (evenExpand u).rotate (2 * q) = evenExpand (u.rotate q) := by
  rcases eq_or_ne u [] with rfl | hu
  · simp [evenExpand_nil]
  · have hpos : 0 < u.length := List.length_pos_of_ne_nil hu
    have hlen : (evenExpand u).length = 2 * u.length := length_evenExpand u
    refine List.ext_getElem (by simp [length_evenExpand, List.length_rotate]) fun j hj₁ hj₂ ↦ ?_
    have hj : j < 2 * u.length := by simpa [List.length_rotate, length_evenExpand] using hj₁
    have hlt1 : (j + 2 * q) % (evenExpand u).length < (evenExpand u).length :=
      Nat.mod_lt _ (by rw [hlen]; omega)
    rw [List.getElem_rotate, getElem_evenExpand hlt1, getElem_evenExpand hj₂, List.getElem_rotate]
    have hdm := Nat.div_add_mod (j + 2 * q) (2 * u.length)
    have hlt2 : (j + 2 * q) % (2 * u.length) / 2 < u.length :=
      Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by omega))
    have hmod : ((j + 2 * q) % (evenExpand u).length) % 2 = j % 2 := by
      rw [hlen, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 u.length)]; omega
    have hdiv : ((j + 2 * q) % (evenExpand u).length) / 2 = (j / 2 + q) % u.length := by
      rw [hlen]
      rw [show 2 * u.length * ((j + 2 * q) / (2 * u.length)) =
        2 * (u.length * ((j + 2 * q) / (2 * u.length))) by ring] at hdm
      have hq : j / 2 + q = u.length * ((j + 2 * q) / (2 * u.length)) +
          (j + 2 * q) % (2 * u.length) / 2 := by omega
      rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
    simp only [hmod, hdiv]

private lemma mkNeck_evenExpand_iff {m : ℕ} (hm : 3 ≤ m) {u v : List Bool}
    (hu : u ∈ tmL m) (hv : v ∈ tmL m) :
    mkNeck (2 * m) (evenExpand u) = mkNeck (2 * m) (evenExpand v) ↔ mkNeck m u = mkNeck m v := by
  have hul := tmL_len hu
  have hvl := tmL_len hv
  constructor
  · intro h
    rw [mkNeck_eq_mkNeck_iff (by simp [hul]) (by simp [hvl])] at h
    obtain ⟨k, hk⟩ := h
    rw [← List.rotate_mod, length_evenExpand, hul] at hk
    set r := k % (2 * m)
    have hr : r < 2 * m := Nat.mod_lt k (by omega)
    rcases Nat.mod_two_eq_zero_or_one r with hev | hodd
    · have hrot : evenExpand (u.rotate (r / 2)) = evenExpand v := by
        rw [← evenExpand_rotate_two_mul, show 2 * (r / 2) = r by omega]; exact hk
      exact (mkNeck_eq_mkNeck_iff hul hvl).mpr ⟨r / 2, evenExpand_injective hrot⟩
    · let u' := u.rotate (r / 2)
      have hu'len : u'.length = m := by simp [u', hul]
      have hstep : (evenExpand u').rotate 1 = evenExpand v := by
        dsimp [u']
        rw [← evenExpand_rotate_two_mul, List.rotate_rotate, show 2 * (r / 2) + 1 = r by omega]
        exact hk
      have hrotlen : ((evenExpand u').rotate 1).length = 2 * m := by
        rw [List.length_rotate, length_evenExpand, hu'len]
      have hevlen : (evenExpand u').length = 2 * m := by rw [length_evenExpand, hu'len]
      have hvlen : (evenExpand v).length = 2 * m := by rw [length_evenExpand, hvl]
      have hv_eq : ∀ j : ℕ, (hj : j < m) → v[j]'(by omega) = !(u'[j]'(by omega)) := by
        intro j hj
        have hget := congrArg (fun l ↦ l[2 * j]?) hstep
        rw [List.getElem?_eq_getElem (by rw [hrotlen]; omega),
          List.getElem?_eq_getElem (by rw [hvlen]; omega), List.getElem_rotate,
          getElem_evenExpand (by rw [hevlen]; exact Nat.mod_lt _ (by omega)),
          getElem_evenExpand (by rw [hvlen]; omega)] at hget
        simp only [hevlen, Nat.mod_eq_of_lt (by omega : 2 * j + 1 < 2 * m),
          show (2 * j + 1) % 2 ≠ 0 by omega, ↓reduceIte,
          show (2 * j + 1) / 2 = j by omega,
          show (2 * j) % 2 = 0 by omega, show (2 * j) / 2 = j by omega,
          Option.some.injEq] at hget
        exact hget.symm
      have hu'_eq : ∀ j : ℕ, (hj : j < m) →
          u'[(j + 1) % m]'(hu'len ▸ Nat.mod_lt _ (by omega)) = !(v[j]'(hvl ▸ hj)) := by
        intro j hj
        have hget := congrArg (fun l ↦ l[2 * j + 1]?) hstep
        rw [List.getElem?_eq_getElem (by rw [hrotlen]; omega),
          List.getElem?_eq_getElem (by rw [hvlen]; omega), List.getElem_rotate,
          getElem_evenExpand (by rw [hevlen]; exact Nat.mod_lt _ (by omega)),
          getElem_evenExpand (by rw [hvlen]; omega)] at hget
        have hdiv2 : (2 * j + 1 + 1) % (2 * m) / 2 = (j + 1) % m := by
          by_cases hlt : 2 * j + 2 < 2 * m
          · rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega, Nat.mod_eq_of_lt hlt,
              Nat.mod_eq_of_lt (by omega : j + 1 < m)]; omega
          · have hj1 : j + 1 = m := by omega
            rw [show 2 * j + 1 + 1 = 2 * m by omega, hj1, Nat.mod_self, Nat.mod_self]
        have hmod2 : (2 * j + 1 + 1) % (2 * m) % 2 = 0 := by
          by_cases hlt : 2 * j + 2 < 2 * m
          · rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega, Nat.mod_eq_of_lt hlt]; omega
          · rw [show 2 * j + 1 + 1 = 2 * m by omega, Nat.mod_self]
        simp only [hevlen, hmod2, hdiv2, ↓reduceIte,
          show (2 * j + 1) % 2 ≠ 0 by omega, show (2 * j + 1) / 2 = j by omega,
          Option.some.injEq] at hget
        exact hget
      have hv_step : ∀ j : ℕ, (hj : j + 1 < m) →
          v[j]'(by omega) = v[j + 1]'(by omega) := by
        intro j hj
        have h1 := hv_eq (j + 1) (by omega)
        have h2 := hu'_eq j (by omega)
        have h2' : u'[j + 1]'(by rw [hu'len]; omega) = !(v[j]'(hvl ▸ (by omega))) :=
          (getElem_congr_idx (hu'len ▸ Nat.mod_lt _ (by omega)) (by rw [hu'len]; omega)
            (Nat.mod_eq_of_lt hj)).symm.trans h2
        rw [h1, h2', Bool.not_not]
      obtain ⟨i, rfl⟩ := hv
      refine False.elim (not_thueMorse_three_consec i ⟨?_, ?_⟩)
      · simpa [InfiniteWord.getElem_infSlice] using hv_step 0 (by omega)
      · simpa [InfiniteWord.getElem_infSlice, Nat.add_assoc] using hv_step 1 (by omega)
  · intro h
    rw [mkNeck_eq_mkNeck_iff_append hul hvl] at h
    obtain ⟨x, y, rfl, rfl⟩ := h
    exact (mkNeck_eq_mkNeck_iff (by simp [hul]) (by simp [hvl])).mpr
      ((List.exists_rotate_eq_iff_exists_append _ _).mpr
        ⟨evenExpand x, evenExpand y, evenExpand_append x y, evenExpand_append y x⟩)

private lemma mkNeck_oddEvenWord_ne_evenExpand {m : ℕ} (hm : 2 ≤ m) {w v : List Bool}
    (hw : w ∈ mismatchSet m) (hv : v ∈ tmL m) :
    mkNeck (2 * m) (oddEvenWord w) ≠ mkNeck (2 * m) (evenExpand v) := by
  intro heq
  have hwT := mismatchSet_subset_tmL m hw
  have hwl := tmL_len hwT
  have hvl := tmL_len hv
  have hul : (oddEvenWord w).length = 2 * m := by simp [hwl]; omega
  have hvel : (evenExpand v).length = 2 * m := by simp [hvl]
  rw [eq_comm, mkNeck_eq_mkNeck_iff hvel hul] at heq
  obtain ⟨k, hk⟩ := heq
  rw [← List.rotate_mod, hvel] at hk
  set r := k % (2 * m)
  have hr : r < 2 * m := Nat.mod_lt k (by omega)
  let u := oddEvenWord w
  have hu_len : u.length = 2 * m := hul
  have ⟨i, hiw⟩ := hwT
  have hu_slice : u = InfiniteWord.infSlice TauCeti.thueMorse (2 * i + 1) (2 * m) := by
    dsimp [u]; rw [← hiw, infSlice_two_mul_add_one_even]
  have hend : u[0]'(by rw [hu_len]; omega) = u[2 * m - 1]'(by rw [hu_len]; omega) := by
    rw [getElem_zero_eq_headD (by rw [hu_len]; omega),
      getElem_last_eq_getLastD (by rw [hu_len]; omega)]
    dsimp [u]
    have hwe := oddEvenWord_ends (by omega : 2 ≤ w.length)
    have hmis := (mem_mismatchSet_iff_headD hwT).mp hw
    rw [hwe.1, hwe.2]
    cases h1 : w.headD false <;> cases h2 : w.getLastD false <;> simp_all
  rcases Nat.mod_two_eq_zero_or_one r with hev | hodd
  · have hget : ∀ j, (hj : j < 2 * m) → u[j]'(by rw [hu_len]; exact hj) =
        (evenExpand v)[(j + r) % (2 * m)]'(by rw [hvel]; exact Nat.mod_lt _ (by omega)) := by
      intro j hj
      have hq := getElem_of_rotate_eq hk (by rw [hul]; exact hj)
      exact hq.trans (getElem_congr_idx _ _ (by rw [hvel]))
    have hne01 : u[0]'(by rw [hu_len]; omega) ≠ u[1]'(by rw [hu_len]; omega) := by
      have h0r : (0 + r) % (2 * m) = r := by rw [Nat.zero_add, Nat.mod_eq_of_lt hr]
      have h1r : (1 + r) % (2 * m) = r + 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hget 0 (by omega), hget 1 (by omega),
        getElem_evenExpand (by rw [hvel]; exact Nat.mod_lt _ (by omega)),
        getElem_evenExpand (by rw [hvel]; exact Nat.mod_lt _ (by omega))]
      simp only [h0r, h1r, hev, ↓reduceIte, show (r + 1) % 2 ≠ 0 by omega,
        show (r + 1) / 2 = r / 2 by omega]
      exact Bool.ne_not.mpr rfl
    have hne23 : u[2]'(by rw [hu_len]; omega) ≠ u[3]'(by rw [hu_len]; omega) := by
      have h2r : (2 + r) % (2 * m) % 2 = 0 := by
        by_cases hlt : 2 + r < 2 * m
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have : r = 2 * m - 2 := by omega
          rw [this, show 2 + (2 * m - 2) = 2 * m by omega, Nat.mod_self]
      have h3r : (3 + r) % (2 * m) % 2 ≠ 0 := by
        by_cases hlt : 3 + r < 2 * m
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have : r = 2 * m - 2 := by omega
          rw [this, show 3 + (2 * m - 2) = 2 * m + 1 by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
          omega
      have hdiv : (3 + r) % (2 * m) / 2 = (2 + r) % (2 * m) / 2 := by
        by_cases hlt : 3 + r < 2 * m
        · rw [Nat.mod_eq_of_lt (by omega : 2 + r < 2 * m), Nat.mod_eq_of_lt hlt]; omega
        · have : r = 2 * m - 2 := by omega
          rw [this, show 2 + (2 * m - 2) = 2 * m by omega,
            show 3 + (2 * m - 2) = 2 * m + 1 by omega, Nat.mod_self,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
      rw [hget 2 (by omega), hget 3 (by omega),
        getElem_evenExpand (by rw [hvel]; exact Nat.mod_lt _ (by omega)),
        getElem_evenExpand (by rw [hvel]; exact Nat.mod_lt _ (by omega))]
      simp only [h2r, h3r, ↓reduceIte, hdiv]
      exact Bool.ne_not.mpr rfl
    have huf : ∀ j, (hj : j < 2 * m) → u[j]'(by rw [hu_len]; exact hj) =
        TauCeti.thueMorse (2 * i + 1 + j) :=
      fun j hj ↦ getElem_infSlice_of_eq hu_slice.symm (by rw [hu_len]; exact hj)
    have h12 : TauCeti.thueMorse (2 * i + 1 + 1) ≠ TauCeti.thueMorse (2 * i + 1 + 2) := by
      rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega,
        show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by omega]
      exact thueMorse_two_mul_ne_succ (i + 1)
    rw [huf 0 (by omega), huf 1 (by omega)] at hne01
    rw [huf 2 (by omega), huf 3 (by omega)] at hne23
    refine not_thueMorse_odd_alt_four i ⟨hne01, ?_, ?_⟩
    · simpa [Nat.add_assoc] using h12
    · simpa [Nat.add_assoc] using hne23
  · have hidx1 : (2 * m - 1 + r) % (2 * m) = r - 1 := by
      rw [show 2 * m - 1 + r = 2 * m + (r - 1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    have hidx0 : (0 + r) % (2 * m) = r := by rw [Nat.zero_add, Nat.mod_eq_of_lt hr]
    have hget_last := getElem_of_rotate_eq_idx hk hvel (by omega) (by omega) hidx1
    have hget_zero := getElem_of_rotate_eq_idx hk hvel (by omega) (by omega) hidx0
    rw [getElem_evenExpand (by rw [hvel]; omega)] at hget_last hget_zero
    simp only [show (r - 1) % 2 = 0 by omega, ↓reduceIte, show r % 2 ≠ 0 by omega,
      show (r - 1) / 2 = r / 2 by omega] at hget_last hget_zero
    rw [hget_zero, hget_last] at hend
    exact (Bool.ne_not.mpr rfl) hend.symm

private lemma injOn_mkNeck_oddEvenWord {m : ℕ} (hm : 4 ≤ m) :
    Set.InjOn (fun w ↦ mkNeck (2 * m) (oddEvenWord w)) (mismatchSet m) := by
  intro w₁ hw₁ w₂ hw₂ hEq
  have hw1T := mismatchSet_subset_tmL m hw₁
  have hw2T := mismatchSet_subset_tmL m hw₂
  have h1l := tmL_len hw1T
  have h2l := tmL_len hw2T
  have hu1l : (oddEvenWord w₁).length = 2 * m := by simp [h1l]; omega
  have hu2l : (oddEvenWord w₂).length = 2 * m := by simp [h2l]; omega
  rw [mkNeck_eq_mkNeck_iff hu1l hu2l] at hEq
  obtain ⟨k, hk⟩ := hEq
  rw [← List.rotate_mod, hu1l] at hk
  set r := k % (2 * m)
  have hr : r < 2 * m := Nat.mod_lt k (by omega)
  rcases eq_or_ne r 0 with hr0 | hrpos
  · rw [hr0, List.rotate_zero] at hk
    exact oddEvenWord_injective_of_length (by omega) h1l h2l hk
  · let u₁ := oddEvenWord w₁
    let u₂ := oddEvenWord w₂
    have hu1_len : u₁.length = 2 * m := hu1l
    have hu2_len : u₂.length = 2 * m := hu2l
    have ⟨i₁, hi1⟩ := hw1T
    have ⟨i₂, hi2⟩ := hw2T
    have hu1_slice : u₁ = InfiniteWord.infSlice TauCeti.thueMorse (2 * i₁ + 1) (2 * m) := by
      dsimp [u₁]; rw [← hi1, infSlice_two_mul_add_one_even]
    have hu2_slice : u₂ = InfiniteWord.infSlice TauCeti.thueMorse (2 * i₂ + 1) (2 * m) := by
      dsimp [u₂]; rw [← hi2, infSlice_two_mul_add_one_even]
    rcases Nat.mod_two_eq_zero_or_one r with hev | hodd
    · have hend2 : u₂[0]'(by rw [hu2_len]; omega) = u₂[2 * m - 1]'(by rw [hu2_len]; omega) := by
        rw [getElem_zero_eq_headD (by rw [hu2_len]; omega),
          getElem_last_eq_getLastD (by rw [hu2_len]; omega)]
        dsimp [u₂]
        have hwe := oddEvenWord_ends (by omega : 2 ≤ w₂.length)
        have hmis := (mem_mismatchSet_iff_headD hw2T).mp hw₂
        rw [hwe.1, hwe.2]
        cases h1 : w₂.headD false <;> cases h2 : w₂.getLastD false <;> simp_all
      have hidx0 : (0 + r) % (2 * m) = r := by rw [Nat.zero_add, Nat.mod_eq_of_lt hr]
      have hidxL : (2 * m - 1 + r) % (2 * m) = r - 1 := by
        rw [show 2 * m - 1 + r = 2 * m + (r - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      have hg0 := getElem_of_rotate_eq_idx hk hu1l (by omega) (by omega) hidx0
      have hgL := getElem_of_rotate_eq_idx hk hu1l (by omega) (by omega) hidxL
      have hcon : u₁[r - 1]'(by rw [hu1_len]; omega) = u₁[r]'(by rw [hu1_len]; omega) := by
        rw [← hgL, ← hg0, hend2]
      rw [getElem_infSlice_of_eq hu1_slice.symm (by rw [hu1_len]; omega),
        getElem_infSlice_of_eq hu1_slice.symm (by rw [hu1_len]; omega)] at hcon
      have h2q : 2 * i₁ + 1 + (r - 1) = 2 * (i₁ + r / 2) := by omega
      have h2q1 : 2 * i₁ + 1 + r = 2 * (i₁ + r / 2) + 1 := by omega
      rw [h2q, h2q1] at hcon
      exact absurd hcon (thueMorse_two_mul_ne_succ (i₁ + r / 2))
    · have hstep : ∀ j, (hj : j < m) → j ≠ r / 2 →
          w₁[j]'(by omega) = w₁[j + 1]'(by omega) := by
        intro j hj hjne
        let q := r / 2
        let s := if q < j then j - q - 1 else m + j - q - 1
        have hs : s + 1 < m := by
          dsimp [s]; split_ifs <;> omega
        have hrot : (2 * s + 1 + r) % (2 * m) = 2 * j := by
          dsimp [s]; split_ifs
          · rw [show 2 * (j - q - 1) + 1 + r = 2 * j by omega, Nat.mod_eq_of_lt (by omega)]
          · rw [show 2 * (m + j - q - 1) + 1 + r = 2 * m + 2 * j by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hrot1 : (2 * s + 2 + r) % (2 * m) = 2 * j + 1 := by
          dsimp [s]; split_ifs
          · rw [show 2 * (j - q - 1) + 2 + r = 2 * j + 1 by omega, Nat.mod_eq_of_lt (by omega)]
          · rw [show 2 * (m + j - q - 1) + 2 + r = 2 * m + (2 * j + 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hg1 := getElem_of_rotate_eq_idx hk hu1l (by omega) (by omega) hrot
        have hg2 := getElem_of_rotate_eq_idx hk hu1l (by omega) (by omega) hrot1
        have hne2 : u₂[2 * s + 1]'(by rw [hu2_len]; omega) ≠
            u₂[2 * s + 2]'(by rw [hu2_len]; omega) := by
          rw [getElem_infSlice_of_eq hu2_slice.symm (by rw [hu2_len]; omega),
            getElem_infSlice_of_eq hu2_slice.symm (by rw [hu2_len]; omega),
            show 2 * i₂ + 1 + (2 * s + 1) = 2 * (i₂ + s + 1) by omega,
            show 2 * i₂ + 1 + (2 * s + 2) = 2 * (i₂ + s + 1) + 1 by omega]
          exact thueMorse_two_mul_ne_succ (i₂ + s + 1)
        have hne1 : u₁[2 * j]'(by rw [hu1_len]; omega) ≠
            u₁[2 * j + 1]'(by rw [hu1_len]; omega) := by
          rw [← hg1, ← hg2]; exact hne2
        rw [getElem_infSlice_of_eq hu1_slice.symm (by rw [hu1_len]; omega),
          getElem_infSlice_of_eq hu1_slice.symm (by rw [hu1_len]; omega)] at hne1
        rw [show 2 * i₁ + 1 + 2 * j = 2 * (i₁ + j) + 1 by omega,
          show 2 * i₁ + 1 + (2 * j + 1) = 2 * (i₁ + j + 1) by omega,
          TauCeti.thueMorse_two_mul_add_one, TauCeti.thueMorse_two_mul] at hne1
        rw [getElem_infSlice_of_eq hi1 (by rw [h1l]; omega),
          getElem_infSlice_of_eq hi1 (by rw [h1l]; omega),
          show i₁ + (j + 1) = i₁ + j + 1 by omega]
        exact (Bool.ne_not.mp hne1.symm).symm
      by_cases hq : 2 ≤ r / 2
      · have h0 := hstep 0 (by omega) (by omega)
        have h1 := hstep 1 (by omega) (by omega)
        rw [getElem_infSlice_of_eq hi1 (by rw [h1l]; omega),
          getElem_infSlice_of_eq hi1 (by rw [h1l]; omega)] at h0
        rw [getElem_infSlice_of_eq hi1 (by rw [h1l]; omega),
          getElem_infSlice_of_eq hi1 (by rw [h1l]; omega)] at h1
        simp only [Nat.add_zero] at h0 h1
        exact absurd ⟨h0, h1⟩ (not_thueMorse_three_consec i₁)
      · have h2 := hstep 2 (by omega) (by omega)
        have h3 := hstep 3 (by omega) (by omega)
        rw [getElem_infSlice_of_eq hi1 (by rw [h1l]; omega),
          getElem_infSlice_of_eq hi1 (by rw [h1l]; omega)] at h2
        rw [getElem_infSlice_of_eq hi1 (by rw [h1l]; omega),
          getElem_infSlice_of_eq hi1 (by rw [h1l]; omega)] at h3
        exact absurd ⟨h2, h3⟩ (not_thueMorse_three_consec (i₁ + 2))

/-- Even-step cyclic complexity identity `c (2 * m) = c m + dCount m` for `m ≥ 4`. -/
theorem c_two_mul {m : ℕ} (hm : 4 ≤ m) : c (2 * m) = c m + dCount m := by
  have hunion : InfiniteWord.cyclicFactorLanguage TauCeti.thueMorse (2 * m) =
      (mkNeck (2 * m) '' (evenExpand '' tmL m)) ∪
        (mkNeck (2 * m) '' (oddEvenWord '' mismatchSet m)) := by
    rw [cyclicFactorLanguage_eq_image_mkNeck, tmL_eq_even_union_odd, tmLEven_two_mul,
      tmLOdd_two_mul, Set.image_union]
    refine Set.Subset.antisymm (Set.union_subset Set.subset_union_left ?_) ?_
    · rintro q ⟨u, ⟨w, hw, rfl⟩, rfl⟩
      by_cases hmis : w ∈ mismatchSet m
      · exact Or.inr ⟨oddEvenWord w, ⟨w, hmis, rfl⟩, rfl⟩
      · have hwl := tmL_len hw
        have heq : w.head? = w.getLast? := by
          by_contra hne
          exact hmis (mem_mismatchSet_iff.mpr ⟨hw, hne⟩)
        have hrot := oddEvenWord_eq_rotate_evenExpand (by omega) heq
        have hdl : w.dropLast ∈ tmL m := (tmL_take_drop hw).1
        rw [hrot, mkNeck_rotate (by simp [length_evenExpand, hwl])]
        exact Or.inl ⟨evenExpand w.dropLast, ⟨w.dropLast, hdl, rfl⟩, rfl⟩
    · refine Set.union_subset Set.subset_union_left ?_
      rintro q ⟨u, ⟨w, hw, rfl⟩, rfl⟩
      exact Or.inr ⟨oddEvenWord w, ⟨w, mismatchSet_subset_tmL m hw, rfl⟩, rfl⟩
  have hdisj : Disjoint (mkNeck (2 * m) '' (evenExpand '' tmL m))
      (mkNeck (2 * m) '' (oddEvenWord '' mismatchSet m)) := by
    rw [Set.disjoint_left]
    rintro q ⟨_, ⟨v, hv, rfl⟩, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, hEq⟩
    exact mkNeck_oddEvenWord_ne_evenExpand (by omega) hw hv hEq
  have hfin1 : (mkNeck (2 * m) '' (evenExpand '' tmL m)).Finite :=
    ((tmL_finite m).image evenExpand).image (mkNeck (2 * m))
  have hfin2 : (mkNeck (2 * m) '' (oddEvenWord '' mismatchSet m)).Finite :=
    ((mismatchSet_finite m).image oddEvenWord).image (mkNeck (2 * m))
  have hcard1 : (mkNeck (2 * m) '' (evenExpand '' tmL m)).ncard = c m := by
    rw [Set.image_image, c_def, InfiniteWord.cyclicComplexity_def,
      cyclicFactorLanguage_eq_image_mkNeck]
    exact ncard_image_eq_ncard_image (Necklace.mk (fun _ ↦ false))
      (fun x ↦ mkNeck (2 * m) (evenExpand x)) (mkNeck m)
      fun x hx y hy ↦ mkNeck_evenExpand_iff (by omega) hx hy
  have hcard2 : (mkNeck (2 * m) '' (oddEvenWord '' mismatchSet m)).ncard = dCount m := by
    rw [Set.image_image, (injOn_mkNeck_oddEvenWord hm).ncard_image, dCount_def]
  rw [c_def, InfiniteWord.cyclicComplexity_def, hunion, Set.ncard_union_eq hdisj hfin1 hfin2,
    hcard1, hcard2]

/-! ### Odd step `c (2 * m + 1) = 2 * pCount (m + 1) - eoCount m - dCount m` for `m ≥ 4` -/

private lemma drop_one_evenOddWord (v : List Bool) : (evenOddWord v).drop 1 = oddEvenWord v := by
  cases v with
  | nil => simp [evenOddWord_nil, oddEvenWord_nil]
  | cons a t =>
    rw [evenOddWord_def, oddEvenWord_def, evenExpand_cons,
      List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
    rfl

private lemma oddWord_eq_oddEvenWord_append {v : List Bool} (hv : v ≠ []) :
    oddWord v = oddEvenWord v ++ [!(v.getLastD false)] := by
  rcases v with _ | ⟨a, t⟩
  · exact absurd rfl hv
  · cases t with
    | nil => simp [oddWord_cons, evenExpand_nil, oddEvenWord_def, evenExpand_cons]
    | cons b s =>
      have hbs : b :: s ≠ [] := List.cons_ne_nil b s
      have hev : evenExpand (b :: s) ≠ [] :=
        List.ne_nil_of_length_pos (by simp [length_evenExpand])
      rw [oddWord_cons, oddEvenWord_cons hbs, List.cons_append, evenOddWord_def,
        getLastD_cons_ne_nil hbs, ← getLastD_evenExpand hbs,
        ← getLast_eq_getLastD hev, List.dropLast_append_getLast hev]

private def oddRotEdge (m : ℕ) : Set (List Bool) :=
  {u ∈ tmL (2 * m + 1) | u.rotate 1 ∈ tmL (2 * m + 1)}

private lemma oddRotEdge_eq_union {m : ℕ} (hm : 4 ≤ m) :
    oddRotEdge m = (evenOddWord '' mismatchSet m) ∪ (oddWord '' eoSet m) := by
  have hdrop_ev : ∀ u : List Bool, u ∈ tmLEven (2 * m + 1) →
      (u.rotate 1 ∈ tmL (2 * m + 1) ↔ u.rotate 1 ∈ tmLOdd (2 * m + 1)) := by
    intro u hu
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [tmL_eq_even_union_odd]; exact Or.inr h⟩
    rw [tmL_eq_even_union_odd] at h
    rcases h with hev | hodd
    · rw [mem_tmLEven_iff] at hu hev
      obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, hj⟩ := hev
      have hne : InfiniteWord.infSlice TauCeti.thueMorse (2 * i) (2 * m + 1) ≠ [] :=
        List.ne_nil_of_length_pos (by simp)
      rw [list_rotate_one_eq hne] at hj
      have hdl := congrArg List.dropLast hj
      rw [List.dropLast_concat, InfiniteWord.infSlice_drop, Nat.add_sub_cancel,
        InfiniteWord.infSlice_add, InfiniteWord.infSlice_one, List.dropLast_concat] at hdl
      exact absurd ((mem_tmLEven_iff).mpr ⟨j, rfl⟩)
        (Set.disjoint_right.mp (disjoint_tmLEven_tmLOdd (by omega : 4 ≤ 2 * m))
          (hdl ▸ (mem_tmLOdd_iff.mpr ⟨i, rfl⟩)))
    · exact hodd
  have hdrop_od : ∀ u : List Bool, u ∈ tmLOdd (2 * m + 1) →
      (u.rotate 1 ∈ tmL (2 * m + 1) ↔ u.rotate 1 ∈ tmLEven (2 * m + 1)) := by
    intro u hu
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [tmL_eq_even_union_odd]; exact Or.inl h⟩
    rw [tmL_eq_even_union_odd] at h
    rcases h with hev | hodd
    · exact hev
    · rw [mem_tmLOdd_iff] at hu hodd
      obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, hj⟩ := hodd
      have hne : InfiniteWord.infSlice TauCeti.thueMorse (2 * i + 1) (2 * m + 1) ≠ [] :=
        List.ne_nil_of_length_pos (by simp)
      rw [list_rotate_one_eq hne] at hj
      have hdl := congrArg List.dropLast hj
      rw [List.dropLast_concat, InfiniteWord.infSlice_drop, Nat.add_sub_cancel,
        show 2 * i + 1 + 1 = 2 * (i + 1) by omega, InfiniteWord.infSlice_add,
        InfiniteWord.infSlice_one, List.dropLast_concat] at hdl
      exact absurd (mem_tmLEven_iff.mpr ⟨i + 1, hdl.symm⟩)
        (Set.disjoint_right.mp (disjoint_tmLEven_tmLOdd (by omega : 4 ≤ 2 * m))
          (mem_tmLOdd_iff.mpr ⟨j, rfl⟩))
  ext u
  simp only [oddRotEdge, Set.mem_sep_iff, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨hu, hrot⟩
    have hu0 := ne_nil_of_mem_tmL hu
    rw [tmL_eq_even_union_odd] at hu
    rcases hu with hev | hodd
    · have hev' := hev
      rw [tmLEven_two_mul_add_one] at hev
      obtain ⟨v, hv, rfl⟩ := hev
      have hv0 := ne_nil_of_mem_tmL hv
      have hvl := tmL_len hv
      rw [hdrop_ev _ hev', tmLOdd_two_mul_add_one] at hrot
      obtain ⟨w, hw, hwEq⟩ := hrot
      have hw0 := ne_nil_of_mem_tmL hw
      have hwl := tmL_len hw
      rw [list_rotate_one_eq hu0, drop_one_evenOddWord, (evenOddWord_ends hv0).1,
        oddWord_eq_oddEvenWord_append hw0] at hwEq
      obtain ⟨h1, h2⟩ := List.append_inj hwEq (by simp [hvl, hwl])
      have hvw : v = w := oddEvenWord_injective_of_length (by omega) hvl hwl h1.symm
      subst hvw
      have hne : v.headD false ≠ v.getLastD false := by
        have hs := List.singleton_inj.mp h2
        rw [← hs]; exact (Bool.ne_not.mpr rfl).symm
      exact Or.inl ⟨v, (mem_mismatchSet_iff_headD hv).mpr hne, rfl⟩
    · have hodd' := hodd
      rw [tmLOdd_two_mul_add_one] at hodd
      obtain ⟨v, hv, rfl⟩ := hodd
      have hv0 := ne_nil_of_mem_tmL hv
      have hvl := tmL_len hv
      rw [hdrop_od _ hodd', tmLEven_two_mul_add_one] at hrot
      obtain ⟨w, hw, hwEq⟩ := hrot
      have hw0 := ne_nil_of_mem_tmL hw
      have hwl := tmL_len hw
      have hdrop : (oddWord v).drop 1 = evenExpand (v.drop 1) := by
        cases v with | nil => exact absurd rfl hv0 | cons => simp [oddWord_cons]
      rw [list_rotate_one_eq hu0, hdrop, (oddWord_ends hv0).1,
        evenOddWord_eq_evenExpand_dropLast hw0] at hwEq
      obtain ⟨h1, h2⟩ := List.append_inj hwEq (by simp [hvl, hwl])
      have hdrop_eq : w.dropLast = v.drop 1 := evenExpand_injective h1
      have hlast : w.getLast hw0 = !(v.headD false) := List.singleton_inj.mp h2
      have hw_eq : v.drop 1 ++ [!(v.headD false)] = w := by
        rw [← hdrop_eq, ← hlast, List.dropLast_append_getLast hw0]
      exact Or.inr ⟨v, mem_eoSet_iff.mpr ⟨hv, hw_eq ▸ hw⟩, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · have hvT := mismatchSet_subset_tmL m hv
      have hv0 := ne_nil_of_mem_tmL hvT
      have hmis := (mem_mismatchSet_iff_headD hvT).mp hv
      have hu : evenOddWord v ∈ tmL (2 * m + 1) := by
        rw [tmL_eq_even_union_odd, tmLEven_two_mul_add_one]; exact Or.inl ⟨v, hvT, rfl⟩
      refine ⟨hu, ?_⟩
      rw [list_rotate_one_eq (ne_nil_of_mem_tmL hu), drop_one_evenOddWord,
        (evenOddWord_ends hv0).1, show v.headD false = !(v.getLastD false) by
          cases h1 : v.headD false <;> cases h2 : v.getLastD false <;> simp_all,
        ← oddWord_eq_oddEvenWord_append hv0, tmL_eq_even_union_odd, tmLOdd_two_mul_add_one]
      exact Or.inr ⟨v, hvT, rfl⟩
    · obtain ⟨hvT, hmem⟩ := mem_eoSet_iff.mp hv
      have hv0 := ne_nil_of_mem_tmL hvT
      have hu : oddWord v ∈ tmL (2 * m + 1) := by
        rw [tmL_eq_even_union_odd, tmLOdd_two_mul_add_one]; exact Or.inr ⟨v, hvT, rfl⟩
      refine ⟨hu, ?_⟩
      have hdrop : (oddWord v).drop 1 = evenExpand (v.drop 1) := by
        cases v with | nil => exact absurd rfl hv0 | cons => simp [oddWord_cons]
      rw [list_rotate_one_eq (ne_nil_of_mem_tmL hu), hdrop, (oddWord_ends hv0).1,
        ← evenOddWord_append_singleton (v.drop 1) !(v.headD false),
        tmL_eq_even_union_odd, tmLEven_two_mul_add_one]
      exact Or.inl ⟨v.drop 1 ++ [!(v.headD false)], hmem, rfl⟩

private lemma oddRotEdge_ncard {m : ℕ} (hm : 4 ≤ m) :
    (oddRotEdge m).ncard = dCount m + eoCount m := by
  have hdisj : Disjoint (evenOddWord '' mismatchSet m) (oddWord '' eoSet m) := by
    refine (disjoint_tmLEven_tmLOdd (by omega : 4 ≤ 2 * m + 1)).mono ?_ ?_
    · rw [tmLEven_two_mul_add_one]; exact Set.image_mono (mismatchSet_subset_tmL m)
    · rw [tmLOdd_two_mul_add_one]; exact Set.image_mono fun _ h ↦ (mem_eoSet_iff.mp h).1
  have hfin1 : (evenOddWord '' mismatchSet m).Finite := (mismatchSet_finite m).image evenOddWord
  have hfin2 : (oddWord '' eoSet m).Finite := (eoSet_finite m).image oddWord
  have hinj1 : Set.InjOn evenOddWord (mismatchSet m) := fun _ hx _ hy h ↦
    evenOddWord_injective_of_length (tmL_len (mismatchSet_subset_tmL m hx))
      (tmL_len (mismatchSet_subset_tmL m hy)) h
  have hinj2 : Set.InjOn oddWord (eoSet m) := fun _ hx _ hy h ↦
    oddWord_injective_of_length (tmL_len (mem_eoSet_iff.mp hx).1)
      (tmL_len (mem_eoSet_iff.mp hy).1) h
  rw [oddRotEdge_eq_union hm, Set.ncard_union_eq hdisj hfin1 hfin2,
    hinj1.ncard_image, hinj2.ncard_image, ← dCount_def, ← eoCount_def]

private lemma tmLEven_adj_odd {m : ℕ} {u : List Bool} (hu : u ∈ tmLEven (2 * m + 1))
    {j : ℕ} (hj : j < 2 * m)
    (heq : u[j]'(by rw [mem_tmLEven_len hu]; omega) =
      u[j + 1]'(by rw [mem_tmLEven_len hu]; omega)) : j % 2 = 1 := by
  rw [mem_tmLEven_iff] at hu; obtain ⟨i, rfl⟩ := hu
  simp only [InfiniteWord.getElem_infSlice] at heq
  by_contra hodd
  have hev : j % 2 = 0 := by omega
  have h2 : 2 * i + j = 2 * (i + j / 2) := by omega
  have h21 : 2 * i + (j + 1) = 2 * (i + j / 2) + 1 := by omega
  rw [h2, h21] at heq
  exact thueMorse_two_mul_ne_succ (i + j / 2) heq

private lemma tmLOdd_adj_even {m : ℕ} {u : List Bool} (hu : u ∈ tmLOdd (2 * m + 1))
    {j : ℕ} (hj : j < 2 * m)
    (heq : u[j]'(by rw [mem_tmLOdd_len hu]; omega) =
      u[j + 1]'(by rw [mem_tmLOdd_len hu]; omega)) : j % 2 = 0 := by
  rw [mem_tmLOdd_iff] at hu; obtain ⟨i, rfl⟩ := hu
  simp only [InfiniteWord.getElem_infSlice] at heq
  by_contra hev
  have hodd : j % 2 = 1 := by omega
  have h2 : 2 * i + 1 + j = 2 * (i + j / 2 + 1) := by omega
  have h21 : 2 * i + 1 + (j + 1) = 2 * (i + j / 2 + 1) + 1 := by omega
  rw [h2, h21] at heq
  exact thueMorse_two_mul_ne_succ (i + j / 2 + 1) heq

private lemma thueMorse_odd_window_adj (k : ℕ) :
    TauCeti.thueMorse (2 * k + 1) = TauCeti.thueMorse (2 * k + 2) ∨
      TauCeti.thueMorse (2 * k + 3) = TauCeti.thueMorse (2 * k + 4) := by
  by_contra h
  push Not at h
  exact not_thueMorse_odd_alt_four k ⟨h.1, thueMorse_two_mul_ne_succ (k + 1), h.2⟩

private lemma tmLEven_adj_bounds {m : ℕ} (hm : 2 ≤ m) {u : List Bool}
    (hu : u ∈ tmLEven (2 * m + 1)) :
    (∃ j ≤ 3, ∃ hj : j < 2 * m,
        u[j]'(by rw [mem_tmLEven_len hu]; omega) =
        u[j + 1]'(by rw [mem_tmLEven_len hu]; omega)) ∧
      (∃ j : ℕ, 2 * m - 3 ≤ j ∧ ∃ hj : j < 2 * m,
        u[j]'(by rw [mem_tmLEven_len hu]; omega) =
        u[j + 1]'(by rw [mem_tmLEven_len hu]; omega)) := by
  rw [mem_tmLEven_iff] at hu; obtain ⟨i, rfl⟩ := hu
  refine ⟨?_, ?_⟩
  · rcases thueMorse_odd_window_adj i with h1 | h3
    · exact ⟨1, by omega, by omega, by simpa [InfiniteWord.getElem_infSlice] using h1⟩
    · exact ⟨3, by omega, by omega, by simpa [InfiniteWord.getElem_infSlice] using h3⟩
  · rcases thueMorse_odd_window_adj (i + m - 2) with h1 | h3
    · refine ⟨2 * m - 3, le_rfl, by omega, ?_⟩
      simp only [InfiniteWord.getElem_infSlice]
      rwa [show 2 * i + (2 * m - 3) = 2 * (i + m - 2) + 1 by omega,
        show 2 * i + (2 * m - 3 + 1) = 2 * (i + m - 2) + 2 by omega]
    · refine ⟨2 * m - 1, by omega, by omega, ?_⟩
      simp only [InfiniteWord.getElem_infSlice]
      rwa [show 2 * i + (2 * m - 1) = 2 * (i + m - 2) + 3 by omega,
        show 2 * i + (2 * m - 1 + 1) = 2 * (i + m - 2) + 4 by omega]

private lemma tmLOdd_adj_bounds {m : ℕ} (hm : 2 ≤ m) {u : List Bool}
    (hu : u ∈ tmLOdd (2 * m + 1)) :
    (∃ j ≤ 2, ∃ hj : j < 2 * m,
        u[j]'(by rw [mem_tmLOdd_len hu]; omega) =
        u[j + 1]'(by rw [mem_tmLOdd_len hu]; omega)) ∧
      (∃ j : ℕ, 2 * m - 4 ≤ j ∧ ∃ hj : j < 2 * m,
        u[j]'(by rw [mem_tmLOdd_len hu]; omega) =
        u[j + 1]'(by rw [mem_tmLOdd_len hu]; omega)) := by
  rw [mem_tmLOdd_iff] at hu; obtain ⟨i, rfl⟩ := hu
  refine ⟨?_, ?_⟩
  · rcases thueMorse_odd_window_adj i with h0 | h2
    · exact ⟨0, by omega, by omega, by simpa [InfiniteWord.getElem_infSlice] using h0⟩
    · exact ⟨2, by omega, by omega, by simpa [InfiniteWord.getElem_infSlice] using h2⟩
  · rcases thueMorse_odd_window_adj (i + m - 2) with h1 | h3
    · refine ⟨2 * m - 4, le_rfl, by omega, ?_⟩
      simp only [InfiniteWord.getElem_infSlice]
      rwa [show 2 * i + 1 + (2 * m - 4) = 2 * (i + m - 2) + 1 by omega,
        show 2 * i + 1 + (2 * m - 4 + 1) = 2 * (i + m - 2) + 2 by omega]
    · refine ⟨2 * m - 2, by omega, by omega, ?_⟩
      simp only [InfiniteWord.getElem_infSlice]
      rwa [show 2 * i + 1 + (2 * m - 2) = 2 * (i + m - 2) + 3 by omega,
        show 2 * i + 1 + (2 * m - 2 + 1) = 2 * (i + m - 2) + 4 by omega]

private lemma rotate_adj_shift {m k j : ℕ} {u v : List Bool} (hul : u.length = 2 * m + 1)
    (hrot : u.rotate k = v) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * m) (hj : j < 2 * m)
    (heq : u[j]'(by omega) = u[j + 1]'(by omega)) :
    (∀ (hkj : k ≤ j), v[j - k]'(by rw [← hrot, List.length_rotate, hul]; omega) =
      v[j - k + 1]'(by rw [← hrot, List.length_rotate, hul]; omega)) ∧
    (∀ (hjk : j + 1 < k),
      v[2 * m + 1 + j - k]'(by rw [← hrot, List.length_rotate, hul]; omega) =
      v[2 * m + 1 + j - k + 1]'(by rw [← hrot, List.length_rotate, hul]; omega)) := by
  refine ⟨fun hkj ↦ ?_, fun hjk ↦ ?_⟩
  · have h1 := getElem_of_rotate_eq_idx hrot hul (by omega) (by omega : j - k < 2 * m + 1)
      (by rw [show j - k + k = j by omega, Nat.mod_eq_of_lt (by omega : j < 2 * m + 1)] :
        (j - k + k) % (2 * m + 1) = j)
    have h2 := getElem_of_rotate_eq_idx hrot hul (by omega) (by omega : j - k + 1 < 2 * m + 1)
      (by rw [show j - k + 1 + k = j + 1 by omega, Nat.mod_eq_of_lt (by omega)] :
        (j - k + 1 + k) % (2 * m + 1) = j + 1)
    exact h1.trans (heq.trans h2.symm)
  · have h1 := getElem_of_rotate_eq_idx hrot hul (by omega)
      (by omega : 2 * m + 1 + j - k < 2 * m + 1)
      (by rw [show 2 * m + 1 + j - k + k = 2 * m + 1 + j by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)] :
        (2 * m + 1 + j - k + k) % (2 * m + 1) = j)
    have h2 := getElem_of_rotate_eq_idx hrot hul (by omega)
      (by omega : 2 * m + 1 + j - k + 1 < 2 * m + 1)
      (by rw [show 2 * m + 1 + j - k + 1 + k = 2 * m + 1 + (j + 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)] :
        (2 * m + 1 + j - k + 1 + k) % (2 * m + 1) = j + 1)
    exact h1.trans (heq.trans h2.symm)

private lemma tmL_odd_rotate_four_not_mem {m : ℕ} (hm : 4 ≤ m) {u : List Bool}
    (hu : u ∈ tmL (2 * m + 1)) : u.rotate 4 ∉ tmL (2 * m + 1) := by
  intro hrot
  set v := u.rotate 4
  have hul : u.length = 2 * m + 1 := tmL_len hu
  have hvl : v.length = 2 * m + 1 := by simp [v, hul]
  have hdisj := disjoint_tmLEven_tmLOdd (by omega : 4 ≤ 2 * m + 1)
  rw [tmL_eq_even_union_odd] at hu hrot
  rcases hu with hue | huo
  · obtain ⟨_, ⟨j₂, hj2ge, hj2lt, heq2⟩⟩ := tmLEven_adj_bounds (by omega) hue
    have h2 : v[j₂ - 4]'(by omega) = v[j₂ - 4 + 1]'(by omega) :=
      (rotate_adj_shift hul rfl (by omega) (by omega) hj2lt heq2).1 (by omega)
    have hp2 : (j₂ - 4) % 2 = 1 := by
      have := tmLEven_adj_odd hue hj2lt heq2; omega
    have hv_ev : v ∈ tmLEven (2 * m + 1) := by
      rcases hrot with hve | hvo
      · exact hve
      · have := tmLOdd_adj_even hvo (by omega) h2; omega
    obtain ⟨_, ⟨r₂, hr2ge, hr2lt, hreq2⟩⟩ := tmLEven_adj_bounds (by omega) hv_ev
    have hr_odd : r₂ % 2 = 1 := tmLEven_adj_odd hv_ev hr2lt hreq2
    have hidx : r₂ = 2 * m - 3 ∨ r₂ = 2 * m - 1 := by omega
    rcases hidx with rfl | rfl
    · rw [getElem_of_rotate_eq rfl (by rw [hvl]; omega),
        getElem_of_rotate_eq rfl (by rw [hvl]; omega)] at hreq2
      simp only [hul, show 2 * m - 3 + 4 = 2 * m + 1 by omega,
        show 2 * m - 3 + 1 + 4 = (2 * m + 1) + 1 by omega, Nat.mod_self,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)] at hreq2
      exact absurd (tmLEven_adj_odd hue (by omega : 0 < 2 * m) hreq2) (by decide)
    · rw [getElem_of_rotate_eq rfl (by rw [hvl]; omega),
        getElem_of_rotate_eq rfl (by rw [hvl]; omega)] at hreq2
      simp only [hul, show 2 * m - 1 + 4 = (2 * m + 1) + 2 by omega,
        show 2 * m - 1 + 1 + 4 = (2 * m + 1) + 3 by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : 2 < 2 * m + 1),
        Nat.mod_eq_of_lt (by omega : 3 < 2 * m + 1)] at hreq2
      exact absurd (tmLEven_adj_odd hue (by omega : 2 < 2 * m) hreq2) (by decide)
  · obtain ⟨⟨j₁, hj1le, hj1lt, heq1⟩, ⟨j₂, hj2ge, hj2lt, heq2⟩⟩ :=
      tmLOdd_adj_bounds (by omega) huo
    have hp1 : j₁ % 2 = 0 := tmLOdd_adj_even huo hj1lt heq1
    have hp2 : j₂ % 2 = 0 := tmLOdd_adj_even huo hj2lt heq2
    have h1 := (rotate_adj_shift (k := 4) hul rfl (by omega) (by omega) hj1lt heq1).2 (by omega)
    have h2 := (rotate_adj_shift (k := 4) hul rfl (by omega) (by omega) hj2lt heq2).1 (by omega)
    rcases hrot with hve | hvo
    · have := tmLEven_adj_odd hve (by omega) h2; omega
    · have := tmLOdd_adj_even hvo (by omega) h1; omega

private lemma tmL_odd_rotate_mid_not_mem {m : ℕ} (hm : 4 ≤ m) {u : List Bool}
    (hu : u ∈ tmL (2 * m + 1)) {k : ℕ} (hk1 : 4 ≤ k) (hk2 : k ≤ 2 * m - 3) :
    u.rotate k ∉ tmL (2 * m + 1) := by
  rcases eq_or_lt_of_le hk1 with rfl | hk5
  · exact tmL_odd_rotate_four_not_mem hm hu
  · rcases eq_or_lt_of_le hk2 with rfl | hkhi
    · intro hrot
      have h4 : (u.rotate (2 * m - 3)).rotate 4 = u := by
        rw [List.rotate_rotate, show 2 * m - 3 + 4 = 2 * m + 1 by omega, ← tmL_len hu,
          List.rotate_length]
      exact tmL_odd_rotate_four_not_mem hm hrot (h4.symm ▸ hu)
    · intro hrot
      set v := u.rotate k
      have hul : u.length = 2 * m + 1 := tmL_len hu
      rw [tmL_eq_even_union_odd] at hu hrot
      rcases hu with hue | huo
      · obtain ⟨⟨j₁, hj1le, hj1lt, heq1⟩, ⟨j₂, hj2ge, hj2lt, heq2⟩⟩ :=
          tmLEven_adj_bounds (by omega) hue
        have hp1 : j₁ % 2 = 1 := tmLEven_adj_odd hue hj1lt heq1
        have hp2 : j₂ % 2 = 1 := tmLEven_adj_odd hue hj2lt heq2
        have h1 :=
          (rotate_adj_shift (k := k) hul rfl (by omega) (by omega) hj1lt heq1).2 (by omega)
        have h2 :=
          (rotate_adj_shift (k := k) hul rfl (by omega) (by omega) hj2lt heq2).1 (by omega)
        rcases hrot with hve | hvo
        · have q1 := tmLEven_adj_odd hve (by omega) h1
          have q2 := tmLEven_adj_odd hve (by omega) h2
          omega
        · have q1 := tmLOdd_adj_even hvo (by omega) h1
          have q2 := tmLOdd_adj_even hvo (by omega) h2
          omega
      · obtain ⟨⟨j₁, hj1le, hj1lt, heq1⟩, ⟨j₂, hj2ge, hj2lt, heq2⟩⟩ :=
          tmLOdd_adj_bounds (by omega) huo
        have hp1 : j₁ % 2 = 0 := tmLOdd_adj_even huo hj1lt heq1
        have hp2 : j₂ % 2 = 0 := tmLOdd_adj_even huo hj2lt heq2
        have h1 :=
          (rotate_adj_shift (k := k) hul rfl (by omega) (by omega) hj1lt heq1).2 (by omega)
        have h2 :=
          (rotate_adj_shift (k := k) hul rfl (by omega) (by omega) hj2lt heq2).1 (by omega)
        rcases hrot with hve | hvo
        · have q1 := tmLEven_adj_odd hve (by omega) h1
          have q2 := tmLEven_adj_odd hve (by omega) h2
          omega
        · have q1 := tmLOdd_adj_even hvo (by omega) h1
          have q2 := tmLOdd_adj_even hvo (by omega) h2
          omega

private lemma tmL_odd_rotate_two_three_mem_edge {m : ℕ} (hm : 4 ≤ m) {u : List Bool}
    (hu : u ∈ tmL (2 * m + 1)) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 3)
    (hrot : u.rotate k ∈ tmL (2 * m + 1)) : u ∈ oddRotEdge m := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
  · exact ⟨hu, hrot⟩
  · set v := u.rotate 2
    have hul : u.length = 2 * m + 1 := tmL_len hu
    have hvl : v.length = 2 * m + 1 := by simp [v, hul]
    have hu0 := hu
    have hrot0 := hrot
    rw [tmL_eq_even_union_odd] at hu hrot
    rcases hu with hue | huo
    · obtain ⟨_, ⟨j₂, hj2ge, hj2lt, heq2⟩⟩ := tmLEven_adj_bounds (by omega) hue
      have hp2 := tmLEven_adj_odd hue hj2lt heq2
      have h2 := (rotate_adj_shift (k := 2) hul rfl (by omega) (by omega) hj2lt heq2).1 (by omega)
      have hv_ev : v ∈ tmLEven (2 * m + 1) := by
        rcases hrot with hve | hvo
        · exact hve
        · have := tmLOdd_adj_even hvo (by omega) h2; omega
      have hne_v : v[2 * m - 2]'(by omega) ≠ v[2 * m - 1]'(by omega) := by
        rw [mem_tmLEven_iff] at hv_ev; obtain ⟨i', hi'⟩ := hv_ev
        rw [getElem_infSlice_of_eq hi' (by rw [hvl]; omega),
          getElem_infSlice_of_eq hi' (by rw [hvl]; omega)]
        simp [show 2 * i' + (2 * m - 2) = 2 * (i' + m - 1) by omega,
          show 2 * i' + (2 * m - 1) = 2 * (i' + m - 1) + 1 by omega]
      have hv1 := getElem_of_rotate_eq_idx (rfl : u.rotate 2 = v) hul (by omega)
        (by omega : 2 * m - 2 < 2 * m + 1)
        (by
          rw [show 2 * m - 2 + 2 = 2 * m by omega,
            Nat.mod_eq_of_lt (by omega : 2 * m < 2 * m + 1)] :
          (2 * m - 2 + 2) % (2 * m + 1) = 2 * m)
      have hv2 := getElem_of_rotate_eq_idx (rfl : u.rotate 2 = v) hul (by omega)
        (by omega : 2 * m - 1 < 2 * m + 1)
        (by rw [show 2 * m - 1 + 2 = 2 * m + 1 by omega, Nat.mod_self] :
          (2 * m - 1 + 2) % (2 * m + 1) = 0)
      rw [hv1, hv2] at hne_v
      rw [tmLEven_two_mul_add_one] at hue
      obtain ⟨w, hw, rfl⟩ := hue
      have hw0 := ne_nil_of_mem_tmL hw
      have hwe := evenOddWord_ends hw0
      rw [getElem_last_eq_getLastD hul.symm,
        getElem_zero_eq_headD (by rw [hul]; omega), hwe.2, hwe.1] at hne_v
      have hmis : w ∈ mismatchSet m := (mem_mismatchSet_iff_headD hw).mpr hne_v.symm
      rw [oddRotEdge_eq_union hm]; exact Or.inl ⟨w, hmis, rfl⟩
    · obtain ⟨_, ⟨j₂, hj2ge, hj2lt, heq2⟩⟩ := tmLOdd_adj_bounds (by omega) huo
      have hp2 := tmLOdd_adj_even huo hj2lt heq2
      have h2 := (rotate_adj_shift (k := 2) hul rfl (by omega) (by omega) hj2lt heq2).1 (by omega)
      have hv_od : v ∈ tmLOdd (2 * m + 1) := by
        rcases hrot with hve | hvo
        · have := tmLEven_adj_odd hve (by omega) h2; omega
        · exact hvo
      rw [mem_tmLOdd_iff] at huo hv_od
      obtain ⟨i, rfl⟩ := huo
      obtain ⟨i', hi'⟩ := hv_od
      have hw' : InfiniteWord.infSlice TauCeti.thueMorse i' (m + 1) =
          (InfiniteWord.infSlice TauCeti.thueMorse i (m + 1)).drop 1 ++
            [!(InfiniteWord.infSlice TauCeti.thueMorse i (m + 1)).headD false] := by
        refine List.ext_getElem (by simp) fun t ht₁ ht₂ ↦ ?_
        have ht : t < m + 1 := by simpa using ht₁
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with htm | htm
        · subst t
          have hget := getElem_of_rotate_eq (r := 2) hi'.symm (j := 2 * m - 1) (by simp)
          simp only [InfiniteWord.length_infSlice,
            show 2 * m - 1 + 2 = (2 * m + 1) + 0 by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega : 0 < 2 * m + 1), InfiniteWord.getElem_infSlice,
            show 2 * i' + 1 + (2 * m - 1) = 2 * (i' + m) by omega,
            show 2 * i + 1 + 0 = 2 * i + 1 by omega,
            TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul_add_one] at hget
          rw [InfiniteWord.getElem_infSlice, List.getElem_append_right (by simp),
            List.getElem_singleton, hget]
          simp [InfiniteWord.infSlice_eq_cons]
        · by_cases ht0 : t = 0
          · subst ht0
            have hget := getElem_of_rotate_eq (r := 2) hi'.symm (j := 0) (by simp)
            simp only [InfiniteWord.length_infSlice, Nat.zero_add,
              Nat.mod_eq_of_lt (by omega : 2 < 2 * m + 1), InfiniteWord.getElem_infSlice,
              show 2 * i' + 1 + 0 = 2 * i' + 1 by omega,
              show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by omega,
              TauCeti.thueMorse_two_mul_add_one, Bool.not_inj_iff] at hget
            rw [InfiniteWord.getElem_infSlice, List.getElem_append_left (by simp; omega),
              List.getElem_drop, InfiniteWord.getElem_infSlice, Nat.add_zero, Nat.add_zero, hget]
          · have hget := getElem_of_rotate_eq (r := 2) hi'.symm (j := 2 * t - 1) (by simp; omega)
            simp only [InfiniteWord.length_infSlice,
              Nat.mod_eq_of_lt (by omega : 2 * t - 1 + 2 < 2 * m + 1),
              InfiniteWord.getElem_infSlice,
              show 2 * i' + 1 + (2 * t - 1) = 2 * (i' + t) by omega,
              show 2 * i + 1 + (2 * t - 1 + 2) = 2 * (i + t + 1) by omega,
              TauCeti.thueMorse_two_mul] at hget
            rw [InfiniteWord.getElem_infSlice, List.getElem_append_left (by simp; omega),
              List.getElem_drop, InfiniteWord.getElem_infSlice, hget,
              show 1 + t = t + 1 by omega, show i + t + 1 = i + (t + 1) by omega]
      rw [infSlice_two_mul_add_one_odd, oddRotEdge_eq_union hm]
      refine Or.inr ⟨InfiniteWord.infSlice TauCeti.thueMorse i (m + 1), ?_, rfl⟩
      exact mem_eoSet_iff.mpr ⟨⟨i, rfl⟩, hw' ▸ ⟨i', rfl⟩⟩
  · set v := u.rotate 3
    have hul : u.length = 2 * m + 1 := tmL_len hu
    have hvl : v.length = 2 * m + 1 := by simp [v, hul]
    rw [tmL_eq_even_union_odd] at hu hrot
    rcases hu with hue | huo
    · obtain ⟨_, ⟨j₂, hj2ge, hj2lt, heq2⟩⟩ := tmLEven_adj_bounds (by omega) hue
      have hp2 := tmLEven_adj_odd hue hj2lt heq2
      have h2 := (rotate_adj_shift (k := 3) hul rfl (by omega) (by omega) hj2lt heq2).1 (by omega)
      have hv_od : v ∈ tmLOdd (2 * m + 1) := by
        rcases hrot with hve | hvo
        · have := tmLEven_adj_odd hve (by omega) h2; omega
        · exact hvo
      have hne_v : v[2 * m - 3]'(by omega) ≠ v[2 * m - 2]'(by omega) := by
        rw [mem_tmLOdd_iff] at hv_od; obtain ⟨i', hi'⟩ := hv_od
        rw [getElem_infSlice_of_eq hi' (by rw [hvl]; omega),
          getElem_infSlice_of_eq hi' (by rw [hvl]; omega)]
        simp [show 2 * i' + 1 + (2 * m - 3) = 2 * (i' + m - 1) by omega,
          show 2 * i' + 1 + (2 * m - 2) = 2 * (i' + m - 1) + 1 by omega]
      have hv1 := getElem_of_rotate_eq_idx (rfl : u.rotate 3 = v) hul (by omega)
        (by omega : 2 * m - 3 < 2 * m + 1)
        (by
          rw [show 2 * m - 3 + 3 = 2 * m by omega,
            Nat.mod_eq_of_lt (by omega : 2 * m < 2 * m + 1)] :
          (2 * m - 3 + 3) % (2 * m + 1) = 2 * m)
      have hv2 := getElem_of_rotate_eq_idx (rfl : u.rotate 3 = v) hul (by omega)
        (by omega : 2 * m - 2 < 2 * m + 1)
        (by rw [show 2 * m - 2 + 3 = 2 * m + 1 by omega, Nat.mod_self] :
          (2 * m - 2 + 3) % (2 * m + 1) = 0)
      rw [hv1, hv2] at hne_v
      rw [tmLEven_two_mul_add_one] at hue
      obtain ⟨w, hw, rfl⟩ := hue
      have hw0 := ne_nil_of_mem_tmL hw
      have hwe := evenOddWord_ends hw0
      rw [getElem_last_eq_getLastD hul.symm,
        getElem_zero_eq_headD (by rw [hul]; omega), hwe.2, hwe.1] at hne_v
      rw [oddRotEdge_eq_union hm]
      exact Or.inl ⟨w, (mem_mismatchSet_iff_headD hw).mpr hne_v.symm, rfl⟩
    · obtain ⟨_, ⟨j₂, hj2ge, hj2lt, heq2⟩⟩ := tmLOdd_adj_bounds (by omega) huo
      have hp2 := tmLOdd_adj_even huo hj2lt heq2
      have h2 := (rotate_adj_shift (k := 3) hul rfl (by omega) (by omega) hj2lt heq2).1 (by omega)
      have hv_ev : v ∈ tmLEven (2 * m + 1) := by
        rcases hrot with hve | hvo
        · exact hve
        · have := tmLOdd_adj_even hvo (by omega) h2; omega
      rw [mem_tmLOdd_iff] at huo; obtain ⟨i, rfl⟩ := huo
      rw [mem_tmLEven_iff] at hv_ev; obtain ⟨i', hi'⟩ := hv_ev
      have ht_eq : ∀ j < m - 1,
          TauCeti.thueMorse (i' + j) = TauCeti.thueMorse (i + j + 2) := by
        intro j hj
        have hget := getElem_of_rotate_eq (r := 3) hi'.symm (j := 2 * j) (by simp; omega)
        simp only [InfiniteWord.length_infSlice,
          Nat.mod_eq_of_lt (by omega : 2 * j + 3 < 2 * m + 1), InfiniteWord.getElem_infSlice,
          show 2 * i' + 2 * j = 2 * (i' + j) by omega,
          show 2 * i + 1 + (2 * j + 3) = 2 * (i + j + 2) by omega,
          TauCeti.thueMorse_two_mul] at hget
        exact hget
      have hw01 : TauCeti.thueMorse i = TauCeti.thueMorse (i + 1) := by
        have hget1 := getElem_of_rotate_eq (r := 3) hi'.symm (j := 2 * m - 2) (by simp)
        have hget2 := getElem_of_rotate_eq (r := 3) hi'.symm (j := 2 * m - 1) (by simp)
        simp only [InfiniteWord.length_infSlice,
          show 2 * m - 2 + 3 = (2 * m + 1) + 0 by omega,
          show 2 * m - 1 + 3 = (2 * m + 1) + 1 by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : 0 < 2 * m + 1),
          Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1),
          InfiniteWord.getElem_infSlice, show 2 * i' + (2 * m - 2) = 2 * (i' + m - 1) by omega,
          show 2 * i' + (2 * m - 1) = 2 * (i' + m - 1) + 1 by omega,
          show 2 * i + 1 + 0 = 2 * i + 1 by omega,
          show 2 * i + 1 + 1 = 2 * (i + 1) by omega,
          TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul_add_one] at hget1 hget2
        rw [← hget2, hget1]
        cases TauCeti.thueMorse i <;> simp
      have hw12 : TauCeti.thueMorse (i + 1) ≠ TauCeti.thueMorse (i + 2) := fun h ↦
        not_thueMorse_three_consec i ⟨hw01, h⟩
      have hi_odd : i % 2 = 1 := by
        by_contra h
        have : i = 2 * (i / 2) := by omega
        rw [this] at hw01
        exact thueMorse_two_mul_ne_succ (i / 2) hw01
      have hlast_eq : TauCeti.thueMorse (i' + m - 1) = TauCeti.thueMorse (i' + m) := by
        have hget1 := getElem_of_rotate_eq (r := 3) hi'.symm (j := 2 * m - 2) (by simp)
        have hget2 := getElem_of_rotate_eq (r := 3) hi'.symm (j := 2 * m) (by simp)
        simp only [InfiniteWord.length_infSlice,
          show 2 * m - 2 + 3 = (2 * m + 1) + 0 by omega,
          show 2 * m + 3 = (2 * m + 1) + 2 by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : 0 < 2 * m + 1),
          Nat.mod_eq_of_lt (by omega : 2 < 2 * m + 1),
          InfiniteWord.getElem_infSlice, show 2 * i' + (2 * m - 2) = 2 * (i' + m - 1) by omega,
          show 2 * i' + 2 * m = 2 * (i' + m) by omega,
          show 2 * i + 1 + 0 = 2 * i + 1 by omega,
          show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by omega,
          TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul_add_one] at hget1 hget2
        rw [hget1, hget2, hw01]
      have hlim_odd : (i' + m - 1) % 2 = 1 := by
        by_contra h
        have h1 : i' + m - 1 = 2 * ((i' + m - 1) / 2) := by omega
        have h2 : i' + m = 2 * ((i' + m - 1) / 2) + 1 := by omega
        have htm := thueMorse_two_mul_ne_succ ((i' + m - 1) / 2)
        rw [← h2, ← h1] at htm
        exact htm hlast_eq
      rcases Nat.mod_two_eq_zero_or_one m with hm_ev | hm_od
      · have hi'_ev : i' % 2 = 0 := by omega
        rcases lt_or_ge m 6 with hm4 | hm6
        · have hm4eq : m = 4 := by omega
          subst hm4eq
          have h01 : TauCeti.thueMorse i' ≠ TauCeti.thueMorse (i' + 1) := by
            have ha : i' = 2 * (i' / 2) := by omega
            have hb : i' + 1 = 2 * (i' / 2) + 1 := by omega
            have htm := thueMorse_two_mul_ne_succ (i' / 2)
            rwa [← hb, ← ha] at htm
          have h34 : TauCeti.thueMorse (i + 3) ≠ TauCeti.thueMorse (i + 4) := by
            have ha : i + 3 = 2 * (i / 2 + 2) := by omega
            have hb : i + 4 = 2 * (i / 2 + 2) + 1 := by omega
            have htm := thueMorse_two_mul_ne_succ (i / 2 + 2)
            rwa [← hb, ← ha] at htm
          have he0 : TauCeti.thueMorse i' = TauCeti.thueMorse (i + 2) := by
            simpa using ht_eq 0 (by omega)
          have he1 : TauCeti.thueMorse (i' + 1) = TauCeti.thueMorse (i + 3) := by
            simpa [show i + 1 + 2 = i + 3 by omega] using ht_eq 1 (by omega)
          have he2 : TauCeti.thueMorse (i' + 2) = TauCeti.thueMorse (i + 4) := by
            simpa [show i + 2 + 2 = i + 4 by omega] using ht_eq 2 (by omega)
          have hip3 : TauCeti.thueMorse (i' + 3) = !(TauCeti.thueMorse i) := by
            have hget := getElem_of_rotate_eq (r := 3) hi'.symm (j := 6) (by simp)
            simp only [InfiniteWord.length_infSlice, InfiniteWord.getElem_infSlice] at hget
            rw [show (6 + 3) % (2 * 4 + 1) = 0 by decide,
              show 2 * i' + 6 = 2 * (i' + 3) by omega, Nat.add_zero,
              TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul_add_one] at hget
            exact hget
          have hw20 : TauCeti.thueMorse (i + 2) = !(TauCeti.thueMorse i) :=
            bool_eq_not_of_ne (by rw [hw01]; exact hw12.symm)
          have h23 : TauCeti.thueMorse (i' + 2) = TauCeti.thueMorse (i' + 3) := by
            have hip1 : TauCeti.thueMorse (i' + 1) = TauCeti.thueMorse i := by
              rw [he0, hw20] at h01; exact Bool.ne_not.mp h01.symm
            have hi4 : TauCeti.thueMorse (i + 4) = !(TauCeti.thueMorse i) := by
              rw [← he1, hip1] at h34; exact bool_eq_not_of_ne h34.symm
            rw [he2, hi4, hip3]
          have ha2 : i' + 2 = 2 * (i' / 2 + 1) := by omega
          have ha3 : i' + 3 = 2 * (i' / 2 + 1) + 1 := by omega
          have htm := thueMorse_two_mul_ne_succ (i' / 2 + 1)
          rw [← ha3, ← ha2] at htm
          exact absurd h23 htm
        · have hslice : InfiniteWord.infSlice TauCeti.thueMorse (2 * (i' / 2)) (m - 1) =
              InfiniteWord.infSlice TauCeti.thueMorse (2 * (i / 2 + 1) + 1) (m - 1) := by
            refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
            have hj : j < m - 1 := by simpa using hj₁
            rw [InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice,
              show 2 * (i' / 2) + j = i' + j by omega,
              show 2 * (i / 2 + 1) + 1 + j = i + j + 2 by omega]
            exact ht_eq j hj
          exact False.elim (Set.disjoint_left.mp (disjoint_tmLEven_tmLOdd (by omega : 4 ≤ m - 1))
            (mem_tmLEven_iff.mpr ⟨i' / 2, rfl⟩)
            (mem_tmLOdd_iff.mpr ⟨i / 2 + 1, hslice.symm⟩))
      · have hi'_pos : 1 ≤ i' := by omega
        have hi'_ev : (i' - 1) % 2 = 0 := by omega
        have hprev : TauCeti.thueMorse (i' - 1) = TauCeti.thueMorse i := by
          have hne : TauCeti.thueMorse (i' - 1) ≠ TauCeti.thueMorse i' := by
            have h1 : i' - 1 = 2 * ((i' - 1) / 2) := by omega
            have h2 : i' = 2 * ((i' - 1) / 2) + 1 := by omega
            have htm := thueMorse_two_mul_ne_succ ((i' - 1) / 2)
            rwa [← h2, ← h1] at htm
          have h0 := ht_eq 0 (by omega)
          rw [Nat.add_zero] at h0
          rw [h0] at hne
          have hw02 : TauCeti.thueMorse i ≠ TauCeti.thueMorse (i + 2) := by
            rw [hw01]; exact hw12
          exact bool_eq_of_ne_ne hne hw02.symm
        have hmem : InfiniteWord.infSlice TauCeti.thueMorse (i' - 1) (m + 1) =
            (InfiniteWord.infSlice TauCeti.thueMorse i (m + 1)).drop 1 ++
              [!(InfiniteWord.infSlice TauCeti.thueMorse i (m + 1)).headD false] := by
          refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
          have hj : j < m + 1 := by simpa using hj₁
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hjm | hjm
          · subst j
            have hget := getElem_of_rotate_eq (r := 3) hi'.symm (j := 2 * m) (by simp)
            simp only [InfiniteWord.length_infSlice,
              show 2 * m + 3 = (2 * m + 1) + 2 by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega : 2 < 2 * m + 1), InfiniteWord.getElem_infSlice,
              show 2 * i' + 2 * m = 2 * (i' + m) by omega,
              show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by omega,
              TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul_add_one] at hget
            rw [InfiniteWord.getElem_infSlice, List.getElem_append_right (by simp),
              List.getElem_singleton, show i' - 1 + m = i' + m - 1 by omega,
              hlast_eq, hget, ← hw01]
            simp [InfiniteWord.infSlice_eq_cons]
          · rcases eq_or_ne j 0 with rfl | hj0
            · rw [InfiniteWord.getElem_infSlice, Nat.add_zero, hprev,
                List.getElem_append_left (by simp; omega), List.getElem_drop,
                InfiniteWord.getElem_infSlice, hw01]
            · rw [InfiniteWord.getElem_infSlice,
                show i' - 1 + j = i' + (j - 1) by omega,
                ht_eq (j - 1) (by omega), List.getElem_append_left (by simp; omega),
                List.getElem_drop, InfiniteWord.getElem_infSlice,
                show 1 + j = j + 1 by omega, show i + (j - 1) + 2 = i + (j + 1) by omega]
        rw [infSlice_two_mul_add_one_odd, oddRotEdge_eq_union hm]
        exact Or.inr ⟨InfiniteWord.infSlice TauCeti.thueMorse i (m + 1),
          mem_eoSet_iff.mpr ⟨⟨i, rfl⟩, hmem ▸ ⟨i' - 1, rfl⟩⟩, rfl⟩

private lemma tmL_odd_rotate_dichotomy {m : ℕ} (hm : 4 ≤ m) {u : List Bool}
    (hu : u ∈ tmL (2 * m + 1)) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * m)
    (hrot : u.rotate k ∈ tmL (2 * m + 1)) :
    u ∈ oddRotEdge m ∨ u.rotate k ∈ oddRotEdge m := by
  by_cases hk3 : k ≤ 3
  · exact Or.inl (tmL_odd_rotate_two_three_mem_edge hm hu hk1 hk3 hrot)
  · have hge : 2 * m - 2 ≤ k := by
      by_contra hlt
      exact tmL_odd_rotate_mid_not_mem hm hu (by omega) (by omega) hrot
    have hback : (u.rotate k).rotate (2 * m + 1 - k) = u := by
      rw [List.rotate_rotate, show k + (2 * m + 1 - k) = 2 * m + 1 by omega, ← tmL_len hu,
        List.rotate_length]
    exact Or.inr (tmL_odd_rotate_two_three_mem_edge hm hrot (by omega) (by omega) (hback ▸ hu))

/-- Odd-step cyclic complexity identity
`c (2 * m + 1) = 2 * pCount (m + 1) - eoCount m - dCount m` for `m ≥ 4`. -/
theorem c_two_mul_add_one {m : ℕ} (hm : 4 ≤ m) :
    c (2 * m + 1) = 2 * pCount (m + 1) - eoCount m - dCount m := by
  have him : mkNeck (2 * m + 1) '' (tmL (2 * m + 1) \ oddRotEdge m) =
      InfiniteWord.cyclicFactorLanguage TauCeti.thueMorse (2 * m + 1) := by
    rw [cyclicFactorLanguage_eq_image_mkNeck]
    refine Set.Subset.antisymm (Set.image_mono Set.sdiff_subset) ?_
    rintro q ⟨u, hu, rfl⟩
    by_cases h0 : u ∈ oddRotEdge m
    · have hu1 : u.rotate 1 ∈ tmL (2 * m + 1) := h0.2
      by_cases h1 : u.rotate 1 ∈ oddRotEdge m
      · have hu2 : u.rotate 2 ∈ tmL (2 * m + 1) := by simpa [List.rotate_rotate] using h1.2
        by_cases h2 : u.rotate 2 ∈ oddRotEdge m
        · have hu3 : u.rotate 3 ∈ tmL (2 * m + 1) := by simpa [List.rotate_rotate] using h2.2
          by_cases h3 : u.rotate 3 ∈ oddRotEdge m
          · have hu4 : u.rotate 4 ∈ tmL (2 * m + 1) := by simpa [List.rotate_rotate] using h3.2
            exact absurd hu4 (tmL_odd_rotate_four_not_mem hm hu)
          · exact ⟨u.rotate 3, ⟨hu3, h3⟩, mkNeck_rotate (tmL_len hu) 3⟩
        · exact ⟨u.rotate 2, ⟨hu2, h2⟩, mkNeck_rotate (tmL_len hu) 2⟩
      · exact ⟨u.rotate 1, ⟨hu1, h1⟩, mkNeck_rotate (tmL_len hu) 1⟩
    · exact ⟨u, ⟨hu, h0⟩, rfl⟩
  have hinj : Set.InjOn (mkNeck (2 * m + 1)) (tmL (2 * m + 1) \ oddRotEdge m) := by
    intro u ⟨hu, hune⟩ v ⟨hv, hvne⟩ hEq
    rw [mkNeck_eq_mkNeck_iff (tmL_len hu) (tmL_len hv)] at hEq
    obtain ⟨k, hk⟩ := hEq
    rw [← List.rotate_mod, tmL_len hu] at hk
    set r := k % (2 * m + 1)
    have hr : r < 2 * m + 1 := Nat.mod_lt k (by omega)
    rcases eq_or_ne r 0 with hr0 | hrpos
    · rwa [hr0, List.rotate_zero] at hk
    · rcases tmL_odd_rotate_dichotomy hm hu (by omega) (by omega) (hk ▸ hv) with h1 | h2
      · exact absurd h1 hune
      · exact absurd (hk ▸ h2) hvne
  have hp_odd : (tmL (2 * m + 1)).ncard = 2 * pCount (m + 1) := by
    rw [← pCount_eq_ncard, pCount_eq_pRec, pRec_odd (by omega : 2 ≤ m), pCount_eq_pRec]
  have hsub : oddRotEdge m ⊆ tmL (2 * m + 1) := fun _ hu ↦ hu.1
  have hfin : (oddRotEdge m).Finite := (tmL_finite (2 * m + 1)).subset hsub
  rw [c_def, InfiniteWord.cyclicComplexity_def, ← him, hinj.ncard_image,
    Set.ncard_sdiff hsub hfin, hp_odd, oddRotEdge_ncard hm]
  omega

/-! ### Main agreement `c n = cRec n` and Lemma 2 on `c` -/

/-- Exact agreement `c n = cRec n` for all `n : ℕ`. -/
theorem c_eq_cRec (n : ℕ) : c n = cRec n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 8 with hn | hn
    · exact c_le_seven (by omega)
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 4 ≤ m := by omega
        rw [c_two_mul hm, cRec_even hm, ih m (by omega), dCount_eq_dRec]
      · have hm : 4 ≤ m := by omega
        rw [c_two_mul_add_one hm, cRec_odd hm, pCount_eq_pRec (m + 1), eoCount_eq m,
          dCount_eq_dRec m]

/-- First recurrence identity `(c (2 * i) : ℤ) = 2 * c i + a₀ i` (Lemma 2). -/
theorem c_eq0 (i : ℕ) : (c (2 * i) : ℤ) = 2 * c i + a₀ i := by
  simp only [c_eq_cRec, cRec_eq0]

/-- Second recurrence identity `(c (4 * i + 1) : ℤ) = 2 * c (i + 1) + c (2 * i + 1) + a₁ i`
(Lemma 2). -/
theorem c_eq1 (i : ℕ) : (c (4 * i + 1) : ℤ) = 2 * c (i + 1) + c (2 * i + 1) + a₁ i := by
  simp only [c_eq_cRec, cRec_eq1]

/-- Third recurrence identity
`(c (4 * i + 3) : ℚ) = (1 / 2) * c (2 * i) + c (2 * i + 3) + (1 / 2) * c (2 * i + 4) + a₃ i`
(Lemma 2). -/
theorem c_eq3 (i : ℕ) :
    (c (4 * i + 3) : ℚ) =
      (1 / 2) * c (2 * i) + c (2 * i + 3) + (1 / 2) * c (2 * i + 4) + a₃ i := by
  simp only [c_eq_cRec, cRec_eq3]

/-- **Lemma 2** (`kraw4.tex:195-215`): the sequences `a₀`, `a₁`, `a₃` are `2`-automatic, satisfy
the three recurrence identities on `c`, and satisfy the bounds `2 ≤ a₀ i ≤ 6` (`i ≥ 3`),
`0 ≤ a₁ i ≤ 10` (`i ≥ 2`), and `-1 ≤ a₃ i ≤ 3` (`i ≥ 1`). -/
theorem lemma_two :
    TauCeti.IsAutomatic 2 a₀ ∧ TauCeti.IsAutomatic 2 a₁ ∧ TauCeti.IsAutomatic 2 a₃ ∧
      (∀ i : ℕ, (c (2 * i) : ℤ) = 2 * c i + a₀ i) ∧
      (∀ i : ℕ, (c (4 * i + 1) : ℤ) = 2 * c (i + 1) + c (2 * i + 1) + a₁ i) ∧
      (∀ i : ℕ, (c (4 * i + 3) : ℚ) =
        (1 / 2) * c (2 * i) + c (2 * i + 3) + (1 / 2) * c (2 * i + 4) + a₃ i) ∧
      (∀ i : ℕ, 3 ≤ i → 2 ≤ a₀ i ∧ a₀ i ≤ 6) ∧
      (∀ i : ℕ, 2 ≤ i → 0 ≤ a₁ i ∧ a₁ i ≤ 10) ∧
      (∀ i : ℕ, 1 ≤ i → -1 ≤ a₃ i ∧ a₃ i ≤ 3) :=
  ⟨a₀_isAutomatic, a₁_isAutomatic, a₃_isAutomatic, c_eq0, c_eq1, c_eq3,
    fun _ hi ↦ ⟨a₀_ge_two hi, a₀_le_six hi⟩,
    fun _ hi ↦ ⟨a₁_nonneg hi, a₁_le_ten hi⟩,
    fun _ hi ↦ ⟨a₃_ge_neg_one hi, a₃_le_three hi⟩⟩

end Papers.arxiv_2301_11473
