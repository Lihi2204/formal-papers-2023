module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideo Bannai, Mitsuru Funakoshi, Kazuhiro
   Kurita, Yuto Nakashima, Kazuhisa Seto, Takeaki Uno, "Optimal LZ-End Parsing is Hard",
   arXiv:2302.02586, https://arxiv.org/abs/2302.02586. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import Papers.arxiv_2302_02586.Defs
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Membership of `OptLE` in `NP`

This module proves `OptLE ∈ Cslib.Complexity.NP encOptLEInstance` (the `NP` half of `Theorem 3`
in `arXiv:2302.02586`, Section 3).

A certificate for an instance `(w, k)` of length `N = w.length` has length `L + L ^ 2` where
`L = (encOptLEInstance (w, k)).length ≥ N`. Its prefix of length `N + N * N` consists of:
1. `N` phrase-start indicator bits (bit `i` is `true` iff position `i` starts a phrase), and
2. `N` unary blocks of width `N` (`Cslib.Complexity.unaryBlocks`), where block `e` encodes the
   source phrase end position `j < s` for a phrase ending at `e`.

## Main definitions

* `Papers.arxiv_2302_02586.optLEVerifier`: polynomial-time verifier for `OptLE`.

## Main results

* `Papers.arxiv_2302_02586.computableInPolyTime_optLEVerifier`: `optLEVerifier` runs in
  polynomial time.
* `Papers.arxiv_2302_02586.isVerifier_optLEVerifier`: `optLEVerifier` verifies `OptLE` with
  certificate length `Polynomial.X + Polynomial.X ^ 2`.
* `Papers.arxiv_2302_02586.OptLE_mem_NP`: `OptLE ∈ Cslib.Complexity.NP encOptLEInstance`.
-/

public section

namespace Papers.arxiv_2302_02586

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Executable Verifier -/

/-- Test whether position `e` ends a phrase under the start-bit prefix of `cert` on a word of
length `N`. -/
def isPhraseEndBool (N : ℕ) (cert : List Bool) (e : ℕ) : Bool :=
  (e + 1 == N) || cert.getD (e + 1) false

/-- Largest phrase-start position `s ≤ e` marked in `cert` (defaults to `0`). -/
def phraseStartOf (cert : List Bool) (e : ℕ) : ℕ :=
  (((List.range (e + 1)).filter fun s => cert.getD s false).reverse).headD 0

/-- Decode the source phrase end `j` for position `e` from the unary block `e` of width `N`
starting at bit offset `N` in `cert`. -/
def srcEndOf (N : ℕ) (cert : List Bool) (e : ℕ) : ℕ :=
  (List.range N).countP fun c => cert.getD (N + N * e + c) false

/-- Check whether the phrase `[s..e+1)` of `w` is a valid LZ-End phrase ending at `e` given the
start bits and source-end blocks in `cert`. -/
def validPhraseEndBool (w : List ℕ) (cert : List Bool) (e : ℕ) : Bool :=
  if !isPhraseEndBool w.length cert e then
    true
  else
    let s := phraseStartOf cert e
    let j := srcEndOf w.length cert e
    let len := e + 1 - s
    ((s == e) && !(List.range e).any fun p => decide (w.getD p 0 = w.getD e 0)) ||
      (decide (j < s) && decide (len ≤ j + 1) && cert.getD (j + 1) false &&
        (List.range len).all fun d =>
          decide (w.getD (s + d) 0 = w.getD (j + 1 - len + d) 0))

/-- Polynomial-time verifier for `OptLE` (`Problem 2`, `arXiv:2302.02586` Section 3). -/
def optLEVerifier (p : OptLEInstance × List Bool) : Bool :=
  let w := p.1.word
  let k := p.1.bound
  let cert := p.2
  if w.isEmpty then
    true
  else
    cert.getD 0 false &&
      decide (((List.range w.length).countP fun i => cert.getD i false) ≤ k) &&
      (List.range w.length).all fun e => validPhraseEndBool w cert e

/-! ### Polynomial-Time Computability -/

@[local fun_prop]
private theorem computableInPolyTime_isPhraseEndBool :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => isPhraseEndBool p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encUnary) encBool := by
  unfold isPhraseEndBool
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_phraseStartOf :
    ComputableInPolyTime (fun p : List Bool × ℕ => phraseStartOf p.1 p.2)
      (encPair encBits encUnary) encUnary := by
  unfold phraseStartOf
  have hfilt : ComputableInPolyTime
      (fun p : List Bool × ℕ => (List.range (p.2 + 1)).filter fun s => p.1.getD s false)
      (encPair encBits encUnary) (encList encUnary) := by
    refine filterWithInput (encA := encUnary) (by fun_prop) ?_
    exact bitsGetDWithInput (by fun_prop) (by fun_prop) false
  exact listHeadDWithInput ((listReverse encUnary).comp hfilt) (const 0)

@[local fun_prop]
private theorem computableInPolyTime_srcEndOf :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => srcEndOf p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encUnary) encUnary := by
  unfold srcEndOf
  refine countPWithInput (encA := encUnary) (by fun_prop) ?_
  exact bitsGetDWithInput (by fun_prop) (by fun_prop) false

@[local fun_prop]
private theorem computableInPolyTime_validPhraseEndBool :
    ComputableInPolyTime (fun p : (List ℕ × List Bool) × ℕ => validPhraseEndBool p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encBits) encUnary) encBool := by
  unfold validPhraseEndBool
  let enc := encPair (encPair (encList encNat) encBits) encUnary
  have hw : ComputableInPolyTime (fun p : (List ℕ × List Bool) × ℕ => p.1.1)
      enc (encList encNat) := by fun_prop
  have hcert : ComputableInPolyTime (fun p : (List ℕ × List Bool) × ℕ => p.1.2)
      enc encBits := by fun_prop
  have he : ComputableInPolyTime (fun p : (List ℕ × List Bool) × ℕ => p.2)
      enc encUnary := by fun_prop
  have hN : ComputableInPolyTime (fun p : (List ℕ × List Bool) × ℕ => p.1.1.length)
      enc encUnary := (length encNat).comp hw
  have hcond : ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × ℕ => !isPhraseEndBool p.1.1.length p.1.2 p.2)
      enc encBool :=
    bool_not.comp (computableInPolyTime_isPhraseEndBool.comp ((hN.prod hcert).prod he))
  have hs : ComputableInPolyTime (fun p : (List ℕ × List Bool) × ℕ => phraseStartOf p.1.2 p.2)
      enc encUnary := computableInPolyTime_phraseStartOf.comp (hcert.prod he)
  have hj : ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × ℕ => srcEndOf p.1.1.length p.1.2 p.2)
      enc encUnary := computableInPolyTime_srcEndOf.comp ((hN.prod hcert).prod he)
  have hlen : ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × ℕ => p.2 + 1 - phraseStartOf p.1.2 p.2)
      enc encUnary := unary_sub' (unary_add' he (const 1)) hs
  have hcaseA : ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × ℕ =>
        (phraseStartOf p.1.2 p.2 == p.2) &&
          !(List.range p.2).any fun q => decide (p.1.1.getD q 0 = p.1.1.getD p.2 0))
      enc encBool := by
    refine bool_and' (unary_beq hs he) (bool_not.comp ?_)
    refine anyWithInput (encA := encUnary) (range.comp he) ?_
    have hlhs : ComputableInPolyTime
        (fun q : ((List ℕ × List Bool) × ℕ) × ℕ => q.1.1.1.getD q.2 0)
        (encPair enc encUnary) encNat :=
      listGetDWithInput (hw.comp (fst _ _)) (snd _ _) 0
    have hrhs : ComputableInPolyTime
        (fun q : ((List ℕ × List Bool) × ℕ) × ℕ => q.1.1.1.getD q.1.2 0)
        (encPair enc encUnary) encNat :=
      listGetDWithInput (hw.comp (fst _ _)) (he.comp (fst _ _)) 0
    exact decide_eq' hlhs hrhs
  have hcaseB : ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × ℕ =>
        decide (srcEndOf p.1.1.length p.1.2 p.2 < phraseStartOf p.1.2 p.2) &&
          decide (p.2 + 1 - phraseStartOf p.1.2 p.2 ≤ srcEndOf p.1.1.length p.1.2 p.2 + 1) &&
          p.1.2.getD (srcEndOf p.1.1.length p.1.2 p.2 + 1) false &&
          (List.range (p.2 + 1 - phraseStartOf p.1.2 p.2)).all fun d =>
            decide (p.1.1.getD (phraseStartOf p.1.2 p.2 + d) 0 =
              p.1.1.getD (srcEndOf p.1.1.length p.1.2 p.2 + 1 -
                (p.2 + 1 - phraseStartOf p.1.2 p.2) + d) 0))
      enc encBool := by
    refine bool_and' (bool_and' (bool_and' (unary_lt' hj hs)
      (unary_le' hlen (unary_add' hj (const 1))))
      (bitsGetDWithInput hcert (unary_add' hj (const 1)) false)) ?_
    refine allWithInput (encA := encUnary) (range.comp hlen) ?_
    have hlhs : ComputableInPolyTime
        (fun q : ((List ℕ × List Bool) × ℕ) × ℕ =>
          q.1.1.1.getD (phraseStartOf q.1.1.2 q.1.2 + q.2) 0)
        (encPair enc encUnary) encNat :=
      listGetDWithInput (hw.comp (fst _ _))
        (unary_add' (hs.comp (fst _ _)) (snd _ _)) 0
    have hrhs : ComputableInPolyTime
        (fun q : ((List ℕ × List Bool) × ℕ) × ℕ =>
          q.1.1.1.getD (srcEndOf q.1.1.1.length q.1.1.2 q.1.2 + 1 -
            (q.1.2 + 1 - phraseStartOf q.1.1.2 q.1.2) + q.2) 0)
        (encPair enc encUnary) encNat :=
      listGetDWithInput (hw.comp (fst _ _))
        (unary_add' (unary_sub' (unary_add' (hj.comp (fst _ _)) (const 1))
          (hlen.comp (fst _ _))) (snd _ _)) 0
    exact decide_eq' hlhs hrhs
  exact hcond.ite' (const true) (bool_or' hcaseA hcaseB)

/-- `optLEVerifier` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_optLEVerifier :
    ComputableInPolyTime optLEVerifier (encPair encOptLEInstance encBits) encBool := by
  unfold optLEVerifier
  let enc := encPair encOptLEInstance encBits
  have hw : ComputableInPolyTime (fun p : OptLEInstance × List Bool => p.1.word)
      enc (encList encNat) := computableInPolyTime_optLEWord.comp (fst _ _)
  have hk : ComputableInPolyTime (fun p : OptLEInstance × List Bool => p.1.bound)
      enc encNat := computableInPolyTime_optLEBound.comp (fst _ _)
  have hcert : ComputableInPolyTime (fun p : OptLEInstance × List Bool => p.2)
      enc encBits := snd _ _
  have hN : ComputableInPolyTime (fun p : OptLEInstance × List Bool => p.1.word.length)
      enc encUnary := (length encNat).comp hw
  have hempty : ComputableInPolyTime (fun p : OptLEInstance × List Bool => p.1.word.isEmpty)
      enc encBool := (listIsEmpty' encNat).comp hw
  have hcnt : ComputableInPolyTime
      (fun p : OptLEInstance × List Bool =>
        (List.range p.1.word.length).countP fun i => p.2.getD i false)
      enc encUnary := by
    refine countPWithInput (encA := encUnary) (range.comp hN) ?_
    exact bitsGetDWithInput (hcert.comp (fst _ _)) (snd _ _) false
  have hcnt_le : ComputableInPolyTime
      (fun p : OptLEInstance × List Bool =>
        decide (((List.range p.1.word.length).countP fun i => p.2.getD i false) ≤ p.1.bound))
      enc encBool := binary_le' (unary_to_binary.comp hcnt) hk
  have hall : ComputableInPolyTime
      (fun p : OptLEInstance × List Bool =>
        (List.range p.1.word.length).all fun e => validPhraseEndBool p.1.word p.2 e)
      enc encBool := by
    refine allWithInput (encA := encUnary) (range.comp hN) ?_
    exact computableInPolyTime_validPhraseEndBool.comp
      (((hw.comp (fst _ _)).prod (hcert.comp (fst _ _))).prod (snd _ _))
  exact hempty.ite' (const true)
    (bool_and' (bool_and' (bitsGetDWithInput hcert (const 0) false) hcnt_le) hall)

/-! ### Soundness and Completeness of `optLEVerifier` -/

private def sliceNat (w : List ℕ) (a b : ℕ) : List ℕ :=
  (w.drop a).take (b - a)

private theorem sliceNat_append_sliceNat (w : List ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    sliceNat w a b ++ sliceNat w b c = sliceNat w a c := by
  unfold sliceNat
  have h1 : (w.drop a).take (c - a) =
      ((w.drop a).take (b - a)) ++ (((w.drop a).take (c - a)).drop (b - a)) := by
    have h := (List.take_append_drop (b - a) ((w.drop a).take (c - a))).symm
    rwa [List.take_take, Nat.min_eq_left (by omega)] at h
  rw [h1]
  congr 1
  rw [List.drop_take, List.drop_drop]
  have hsub : c - a - (b - a) = c - b := by omega
  have hadd : a + (b - a) = b := by omega
  rw [hsub, hadd]

private theorem phraseStartOf_eq {cert : List Bool} {s e : ℕ} (hse : s ≤ e)
    (hs : cert.getD s false = true)
    (hnone : ∀ u, s < u → u ≤ e → cert.getD u false = false) :
    phraseStartOf cert e = s := by
  unfold phraseStartOf
  have hfilt : (List.range (e + 1)).filter (fun u => cert.getD u false) =
      (List.range s).filter (fun u => cert.getD u false) ++ [s] := by
    have hsplit : List.range (e + 1) =
        List.range s ++ [s] ++ (List.range (e - s)).map (fun d => s + 1 + d) := by
      have h1 : List.range (e + 1) =
          List.range (s + 1) ++ (List.range (e - s)).map (fun d => s + 1 + d) := by
        conv_lhs => rw [show e + 1 = (s + 1) + (e - s) by omega, List.range_add]
      rw [h1, List.range_succ]
    have hrest : ((List.range (e - s)).map (fun d => s + 1 + d)).filter
        (fun u => cert.getD u false) = [] := by
      rw [List.filter_eq_nil_iff]
      intro u hu
      rw [List.mem_map] at hu
      obtain ⟨d, hd, rfl⟩ := hu
      rw [List.mem_range] at hd
      rw [hnone (s + 1 + d) (by omega) (by omega)]
      simp
    rw [hsplit, List.filter_append, List.filter_append, hrest, List.append_nil,
      List.filter_singleton, hs]
    simp
  rw [hfilt, List.reverse_append]
  rfl

private theorem optLEVerifier_sound {x : OptLEInstance} {cert : List Bool}
    (h : optLEVerifier (x, cert) = true) : x ∈ OptLE := by
  unfold optLEVerifier at h
  dsimp only at h
  by_cases hw : x.word = []
  · refine ⟨[], ?_, Nat.zero_le _⟩
    rw [hw]
    exact isLZEndParsing_nil
  · have hnotempty : x.word.isEmpty = false := by
      cases hval : x.word with
      | nil => exact absurd hval hw
      | cons _ _ => rfl
    rw [hnotempty] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨hc0, hcnt⟩, hall⟩ := h
    set w := x.word
    set N := w.length
    have hNpos : 0 < N := List.length_pos_iff.mpr hw
    let starts : List ℕ := (List.range N).filter fun i => cert.getD i false
    have hstarts_mem : ∀ i, i ∈ starts ↔ i < N ∧ cert.getD i false = true := by
      intro i; simp [starts]
    have hstarts_sorted : starts.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
    have hstarts_ne : starts ≠ [] := List.ne_nil_of_mem ((hstarts_mem 0).mpr ⟨hNpos, hc0⟩)
    have hstarts_0 : starts[0]'(List.length_pos_iff.mpr hstarts_ne) = 0 := by
      have h0m : 0 ∈ starts := (hstarts_mem 0).mpr ⟨hNpos, hc0⟩
      match hst : starts, hstarts_ne, h0m, hstarts_sorted with
      | [], hne, _, _ => exact absurd rfl hne
      | a :: rest, _, h0, hsort =>
        simp only [List.getElem_cons_zero]
        rcases List.mem_cons.mp h0 with rfl | hrest
        · rfl
        · have := (List.pairwise_cons.mp hsort).1 0 hrest; omega
    let bound : ℕ → ℕ := fun t => if ht : t < starts.length then starts[t]'ht else N
    have hbound_0 : bound 0 = 0 := by
      dsimp only [bound]
      have hpos : 0 < starts.length := List.length_pos_iff.mpr hstarts_ne
      simp [hpos, hstarts_0]
    have hbound_end : bound starts.length = N := by simp [bound]
    have hbound_strict : ∀ t < starts.length, bound t < bound (t + 1) := by
      intro t ht
      dsimp only [bound]
      by_cases ht1 : t + 1 < starts.length
      · simp only [ht, ht1, ↓reduceDIte]
        exact List.pairwise_iff_getElem.mp hstarts_sorted t (t + 1) ht ht1 (by omega)
      · simp only [ht, ht1, ↓reduceDIte]
        exact ((hstarts_mem starts[t]).mp (List.getElem_mem ht)).1
    have hbound_mono : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → t₂ ≤ starts.length → bound t₁ ≤ bound t₂ := by
      intro t₁ t₂ hle ht₂
      induction t₂ with
      | zero =>
        have : t₁ = 0 := by omega
        subst this
        exact le_refl _
      | succ t₂ ih =>
        by_cases heq : t₁ = t₂ + 1
        · rw [heq]
        · exact le_trans (ih (by omega) (by omega)) (hbound_strict t₂ (by omega)).le
    have hbound_le_N : ∀ t ≤ starts.length, bound t ≤ N := by
      intro t ht; rw [← hbound_end]; exact hbound_mono ht (le_refl _)
    have hbound_true : ∀ t < starts.length, cert.getD (bound t) false = true := by
      intro t ht
      dsimp only [bound]
      simp only [ht, ↓reduceDIte]
      exact ((hstarts_mem starts[t]).mp (List.getElem_mem ht)).2
    have hinterior_false : ∀ t < starts.length, ∀ u, bound t < u → u < bound (t + 1) →
        cert.getD u false = false := by
      intro t ht u hlo hhi
      by_contra hne
      have hu_true : cert.getD u false = true := by
        cases hval : cert.getD u false with
        | true => rfl
        | false => exact absurd hval hne
      have hu_lt : u < N := Nat.lt_of_lt_of_le hhi (hbound_le_N (t + 1) ht)
      obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp ((hstarts_mem u).mpr ⟨hu_lt, hu_true⟩)
      have hbr : bound r = u := by dsimp only [bound]; simp [hr, hr_eq]
      by_cases hrt : r ≤ t
      · have := hbound_mono hrt ht.le; omega
      · have := hbound_mono (show t + 1 ≤ r by omega) hr.le; omega
    let qs : List (List ℕ) :=
      (List.range starts.length).map fun t => sliceNat w (bound t) (bound (t + 1))
    have hqs_take : ∀ m ≤ starts.length, (qs.take m).flatten = w.take (bound m) := by
      intro m hm
      induction m with
      | zero => simp [hbound_0]
      | succ m ih =>
        have hmlt : m < qs.length := by simp [qs]; omega
        rw [List.take_add_one, List.getElem?_eq_getElem hmlt, Option.toList_some,
          List.flatten_append, List.flatten_singleton, ih (by omega)]
        have hqm : qs[m]'hmlt = sliceNat w (bound m) (bound (m + 1)) := by simp [qs]
        rw [hqm]
        have hpre : w.take (bound m) = sliceNat w 0 (bound m) := by simp [sliceNat]
        have hpre1 : w.take (bound (m + 1)) = sliceNat w 0 (bound (m + 1)) := by simp [sliceNat]
        rw [hpre, hpre1]
        exact sliceNat_append_sliceNat w (Nat.zero_le _) (hbound_strict m (by omega)).le
    have hqs_flatten : qs.flatten = w := by
      have h := hqs_take starts.length (le_refl _)
      have hlen : qs.length = starts.length := by simp [qs]
      rw [hbound_end, ← hlen, List.take_length] at h
      simpa [N] using h
    refine ⟨qs, ⟨hqs_flatten, ?_, ?_⟩, ?_⟩
    · intro q hq
      simp only [qs, List.mem_map, List.mem_range] at hq
      obtain ⟨t, ht, rfl⟩ := hq
      intro hnil
      have hlen0 := congrArg List.length hnil
      simp only [sliceNat, List.length_take, List.length_drop, List.length_nil] at hlen0
      have hlt := hbound_strict t ht
      have hle := hbound_le_N (t + 1) ht
      omega
    · intro t
      have ht : t.1 < starts.length := by simpa [qs] using t.2
      set s := bound t.1
      set e := bound (t.1 + 1) - 1
      have hs_lt_e1 : s < bound (t.1 + 1) := hbound_strict t.1 ht
      have he_eq : e + 1 = bound (t.1 + 1) := by omega
      have hs_le_e : s ≤ e := by omega
      have he_lt_N : e < N := by have := hbound_le_N (t.1 + 1) ht; omega
      have hs_lt_N : s < N := by omega
      have hqt_eq : qs[t] = sliceNat w s (e + 1) := by
        change qs[t.1]'t.2 = sliceNat w s (e + 1)
        simp [qs, s, he_eq]
      have hend_bool : isPhraseEndBool N cert e = true := by
        unfold isPhraseEndBool
        rw [Bool.or_eq_true, beq_iff_eq]
        by_cases hlast : t.1 + 1 = starts.length
        · left; rw [he_eq, hlast, hbound_end]
        · right; rw [he_eq]; exact hbound_true (t.1 + 1) (by omega)
      have hstart_of : phraseStartOf cert e = s :=
        phraseStartOf_eq hs_le_e (hbound_true t.1 ht)
          (fun u h1 h2 => hinterior_false t.1 ht u h1 (by omega))
      have hvalid := hall e he_lt_N
      unfold validPhraseEndBool at hvalid
      change (if !isPhraseEndBool N cert e then true else _) = true at hvalid
      rw [hend_bool] at hvalid
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstart_of, Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_false, List.mem_range,
        decide_eq_true_eq, List.all_eq_true] at hvalid
      rcases hvalid with ⟨hse_eq, hno_prev⟩ | ⟨⟨⟨hj_lt, hlen_le⟩, hj_true⟩, hmatch⟩
      · left
        refine ⟨w[s]'hs_lt_N, ?_, ?_⟩
        · rw [hqt_eq, ← hse_eq]
          simp only [sliceNat, Nat.add_sub_cancel_left]
          rw [List.drop_eq_getElem_cons hs_lt_N]
          rfl
        · rw [hqs_take t.1 ht.le]
          intro hmem
          obtain ⟨p, hp_len, hp_eq⟩ := List.mem_iff_getElem.mp hmem
          rw [List.length_take] at hp_len
          have hp_lt : p < e := by omega
          have hp_w : p < N := by omega
          have hget := hno_prev p hp_lt
          rw [List.getD_eq_getElem _ _ hp_w, List.getD_eq_getElem _ _ he_lt_N] at hget
          rw [List.getElem_take] at hp_eq
          have hws : w[s]'hs_lt_N = w[e]'he_lt_N := by congr 1
          exact hget (hp_eq.trans hws)
      · right
        set j := srcEndOf N cert e
        have hj1_lt_N : j + 1 < N := by omega
        obtain ⟨m₁, hm₁, hm₁_eq⟩ :=
          List.mem_iff_getElem.mp ((hstarts_mem (j + 1)).mpr ⟨hj1_lt_N, hj_true⟩)
        have hm₁_pos : 0 < m₁ := by
          by_contra h0
          have hm0 : m₁ = 0 := by omega
          subst hm0
          rw [hstarts_0] at hm₁_eq
          omega
        have hbm₁ : bound m₁ = j + 1 := by dsimp only [bound]; simp [hm₁, hm₁_eq]
        have hm₁_le_t : m₁ ≤ t.1 := by
          by_contra hgt
          push Not at hgt
          have hge := hbound_mono (show t.1 + 1 ≤ m₁ by omega) hm₁.le
          rw [hbm₁] at hge
          omega
        set m := m₁ - 1
        have hm_lt_t : m < t.1 := by omega
        have hbm1 : bound (m + 1) = j + 1 := by
          have : m + 1 = m₁ := by omega
          rw [this, hbm₁]
        refine ⟨⟨m, by simp [qs]; omega⟩, hm_lt_t, ?_⟩
        rw [hqs_take (m + 1) (by omega), hbm1, hqt_eq]
        refine ⟨w.take (j + 1 - (e + 1 - s)), ?_⟩
        apply List.ext_getElem
        · simp only [List.length_append, List.length_take, sliceNat, List.length_drop]; omega
        · intro idx hidx₁ hidx₂
          have hlen_pre : (w.take (j + 1 - (e + 1 - s))).length = j + 1 - (e + 1 - s) := by
            rw [List.length_take]; omega
          by_cases hleft : idx < j + 1 - (e + 1 - s)
          · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take]
          · apply Option.some.inj
            rw [← List.getElem?_eq_getElem hidx₁, ← List.getElem?_eq_getElem hidx₂,
              List.getElem?_append_right (by omega), hlen_pre]
            have hidx_lt : idx < j + 1 := by rw [List.length_take] at hidx₂; omega
            have hidx_s : idx - (j + 1 - (e + 1 - s)) < (sliceNat w s (e + 1)).length := by
              simp only [sliceNat, List.length_take, List.length_drop]; omega
            rw [List.getElem?_eq_getElem hidx_s, List.getElem?_eq_getElem hidx₂]
            congr 1
            simp only [sliceNat, List.getElem_take, List.getElem_drop]
            set d := idx - (j + 1 - (e + 1 - s))
            have hd_lt : d < e + 1 - s := by omega
            have hm_d := hmatch d hd_lt
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hm_d
            have hidx_eq : j + 1 - (e + 1 - s) + d = idx := by omega
            simpa [hidx_eq] using hm_d
    · have hlen_qs : qs.length = starts.length := by simp [qs]
      have hlen_st : starts.length = (List.range N).countP (fun i => cert.getD i false) := by
        simp [starts, List.countP_eq_length_filter]
      omega

private theorem optLEVerifier_complete {x : OptLEInstance} (hx : x ∈ OptLE) :
    ∃ u : List Bool, u.length ≤ (Polynomial.X + Polynomial.X ^ 2).eval (encOptLEInstance x).length ∧
      ∀ pad, optLEVerifier (x, u ++ List.replicate pad false) = true := by
  classical
  obtain ⟨qs, hqs, hlen_k⟩ := hx
  by_cases hw : x.word = []
  · refine ⟨[], Nat.zero_le _, fun pad => ?_⟩
    simp [optLEVerifier, hw]
  · set w := x.word
    set N := w.length
    have hNpos : 0 < N := List.length_pos_iff.mpr hw
    have hqs_ne : qs ≠ [] := by
      intro hnil
      exact hw (by simpa [hnil] using hqs.1.symm)
    let pos : ℕ → ℕ := fun t => (qs.take t).flatten.length
    have hpos_0 : pos 0 = 0 := by simp [pos]
    have hpos_end : pos qs.length = N := by dsimp only [pos]; rw [List.take_length, hqs.1]
    have hpos_succ : ∀ {t} (ht : t < qs.length), pos (t + 1) = pos t + (qs[t]'ht).length := by
      intro t ht
      simp only [pos, List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some,
        List.flatten_append, List.flatten_singleton, List.length_append]
    have hpos_strict : ∀ {t₁ t₂}, t₁ < t₂ → t₂ ≤ qs.length → pos t₁ < pos t₂ := by
      intro t₁ t₂ hlt ht₂
      induction t₂ with
      | zero => omega
      | succ t₂ ih =>
        have hstep : pos t₂ < pos (t₂ + 1) := by
          rw [hpos_succ (by omega)]
          have : 0 < qs[t₂].length := List.length_pos_iff.mpr (hqs.getElem_ne_nil (by omega))
          omega
        by_cases heq : t₁ = t₂
        · rwa [heq]
        · exact Nat.lt_trans (ih (by omega) (by omega)) hstep
    have hpos_le_N : ∀ {t}, t ≤ qs.length → pos t ≤ N := by
      intro t ht
      rw [← hpos_end]
      by_cases heq : t = qs.length
      · rw [heq]
      · exact (hpos_strict (by omega) (le_refl _)).le
    have hget_phrase : ∀ {t d : ℕ} (ht : t < qs.length) (hd : d < qs[t].length)
        (hidx : pos t + d < N), w[pos t + d]'hidx = qs[t][d] := by
      intro t d ht hd hidx
      have h1 : qs = qs.take t ++ qs[t] :: qs.drop (t + 1) := by
        rw [← List.drop_eq_getElem_cons ht, List.take_append_drop]
      have hw' : w = (qs.take t).flatten ++ (qs[t] ++ (qs.drop (t + 1)).flatten) := by
        rw [← hqs.1]
        conv_lhs => rw [h1]
        simp only [List.flatten_append, List.flatten_cons]
      have hget := congrArg (fun l => l[pos t + d]?) hw'
      rw [List.getElem?_eq_getElem hidx] at hget
      have hR : ((qs.take t).flatten ++ (qs[t] ++ (qs.drop (t + 1)).flatten))[pos t + d]? =
          some qs[t][d] := by
        rw [List.getElem?_append_right (show (qs.take t).flatten.length ≤ pos t + d by
          simp [pos])]
        have hsub : pos t + d - (qs.take t).flatten.length = d := by simp [pos]
        rw [hsub, List.getElem?_append_left hd, List.getElem?_eq_getElem hd]
      rw [hR] at hget
      exact Option.some.inj hget
    let startBits : List Bool := (List.range N).map fun i => decide (∃ t < qs.length, pos t = i)
    let srcFn : ℕ → ℕ := fun e =>
      if h : ∃ (t : ℕ) (ht : t < qs.length), pos (t + 1) = e + 1 ∧
          ∃ m : Fin qs.length, m.1 < t ∧ qs[t]'ht <:+ (qs.take (m.1 + 1)).flatten then
        pos (h.choose_spec.choose_spec.2.choose.1 + 1) - 1
      else 0
    have hsrc_le : ∀ e, srcFn e ≤ N := by
      intro e
      dsimp only [srcFn]
      split_ifs with h
      · have hm_lt : h.choose_spec.choose_spec.2.choose.1 < qs.length :=
          h.choose_spec.choose_spec.2.choose.2
        have hle := hpos_le_N
          (show h.choose_spec.choose_spec.2.choose.1 + 1 ≤ qs.length by omega)
        omega
      · exact Nat.zero_le _
    let u : List Bool := startBits ++ unaryBlocks N (N * N) srcFn
    have hu_len :
        u.length ≤ (Polynomial.X + Polynomial.X ^ 2).eval (encOptLEInstance x).length := by
      have hNle : N ≤ (encOptLEInstance x).length := OptLEInstance.length_word_le_enc x
      have hsq : N * N ≤ (encOptLEInstance x).length ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul hNle hNle
      simp only [u, startBits, List.length_append, List.length_map, List.length_range,
        length_unaryBlocks, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow]
      omega
    refine ⟨u, hu_len, fun pad => ?_⟩
    set cert := u ++ List.replicate pad false
    have hcert_start : ∀ i < N, cert.getD i false = decide (∃ t < qs.length, pos t = i) := by
      intro i hi
      have hlt : i < startBits.length := by simp [startBits, hi]
      have hlt_u : i < u.length := by simp [u, startBits]; omega
      simp only [cert, u, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_u,
        List.getElem?_append_left hlt, startBits, List.getElem?_map, List.getElem?_range hi,
        Option.map_some, Option.getD_some]
    have hcert_src : ∀ e < N, srcEndOf N cert e = srcFn e := by
      intro e he
      unfold srcEndOf
      have hcongr : (List.range N).countP (fun c => cert.getD (N + N * e + c) false) =
          (List.range N).countP
            (fun c => (unaryBlocks N (N * N) srcFn).getD (N * e + c) false) := by
        refine List.countP_congr fun c hc => ?_
        rw [List.mem_range] at hc
        have hlt_blk : N * e + c < N * N := by
          calc N * e + c < N * (e + 1) := by rw [Nat.mul_succ]; omega
            _ ≤ N * N := Nat.mul_le_mul_left N he
        have hlt_u : N + N * e + c < u.length := by
          simp only [u, startBits, List.length_append, List.length_map, List.length_range,
            length_unaryBlocks]; omega
        have hge_st : startBits.length ≤ N + N * e + c := by simp [startBits]; omega
        have hsub : N + N * e + c - startBits.length = N * e + c := by simp [startBits]; omega
        simp only [cert, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_u, u,
          List.getElem?_append_right hge_st, hsub]
      rw [hcongr]
      exact countP_unaryBlocks (hsrc_le e) (Nat.mul_le_mul_left N he)
    unfold optLEVerifier
    have hnotempty : w.isEmpty = false := by
      cases hval : w with
      | nil => exact absurd hval hw
      | cons _ _ => rfl
    change (if w.isEmpty then true else _) = true
    rw [hnotempty]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_range]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hcert_start 0 hNpos]
      exact decide_eq_true ⟨0, List.length_pos_iff.mpr hqs_ne, hpos_0⟩
    · have hcnt_eq : (List.range N).countP (fun i => cert.getD i false) = qs.length := by
        have hcongr : (List.range N).countP (fun i => cert.getD i false) =
            (List.range N).countP (fun i => decide (∃ t < qs.length, pos t = i)) :=
          List.countP_congr fun i hi => by rw [hcert_start i (List.mem_range.mp hi)]
        rw [hcongr]
        have hfinset : ((List.range N).filter
            (fun i => decide (∃ t < qs.length, pos t = i))).toFinset =
            (Finset.range qs.length).image pos := by
          ext i
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
            Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨_, t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
          · rintro ⟨t, ht, rfl⟩
            refine ⟨?_, t, ht, rfl⟩
            rw [← hpos_end]
            exact hpos_strict ht (le_refl _)
        rw [List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range), hfinset,
          Finset.card_image_of_injOn]
        · simp
        · intro t₁ ht₁ t₂ ht₂ heq
          rw [Finset.coe_range, Set.mem_Iio] at ht₁ ht₂
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact (hpos_strict hlt ht₂.le).ne heq
          · exact (hpos_strict hgt ht₁.le).ne heq.symm
      change (List.range N).countP (fun i => cert.getD i false) ≤ x.bound
      omega
    · intro e he
      change e < N at he
      unfold validPhraseEndBool
      change (if !isPhraseEndBool N cert e then true else _) = true
      by_cases hend : isPhraseEndBool N cert e = false
      · simp [hend]
      · have hend_true : isPhraseEndBool N cert e = true := by
          cases hval : isPhraseEndBool N cert e with
          | true => rfl
          | false => exact absurd hval hend
        simp only [hend_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hex_t : ∃ t < qs.length, pos (t + 1) = e + 1 := by
          unfold isPhraseEndBool at hend_true
          rw [Bool.or_eq_true, beq_iff_eq] at hend_true
          rcases hend_true with hlast | hstart1
          · refine ⟨qs.length - 1, by have := List.length_pos_iff.mpr hqs_ne; omega, ?_⟩
            have : qs.length - 1 + 1 = qs.length := by
              have := List.length_pos_iff.mpr hqs_ne; omega
            rw [this, hpos_end, hlast]
          · by_cases he1 : e + 1 < N
            · rw [hcert_start (e + 1) he1, decide_eq_true_eq] at hstart1
              obtain ⟨t₁, ht₁, ht₁_eq⟩ := hstart1
              have ht₁_pos : 0 < t₁ := by
                by_contra h0; have : t₁ = 0 := by omega
                subst this; rw [hpos_0] at ht₁_eq; omega
              refine ⟨t₁ - 1, by omega, ?_⟩
              have : t₁ - 1 + 1 = t₁ := by omega
              rwa [this]
            · have : e + 1 = N := by omega
              refine ⟨qs.length - 1, by have := List.length_pos_iff.mpr hqs_ne; omega, ?_⟩
              have hq1 : qs.length - 1 + 1 = qs.length := by
                have := List.length_pos_iff.mpr hqs_ne; omega
              rw [hq1, hpos_end, this]
        obtain ⟨t, ht, ht_end⟩ := hex_t
        have hqt_pos : 0 < qs[t].length := List.length_pos_iff.mpr (hqs.getElem_ne_nil ht)
        have hpos_t1 : pos (t + 1) = pos t + qs[t].length := hpos_succ ht
        have hs_le_e : pos t ≤ e := by omega
        have hstart_of : phraseStartOf cert e = pos t := by
          apply phraseStartOf_eq hs_le_e
          · rw [hcert_start (pos t) (by omega)]
            exact decide_eq_true ⟨t, ht, rfl⟩
          · intro u hlo hhi
            rw [hcert_start u (by omega), decide_eq_false_iff_not]
            rintro ⟨t', ht', ht'_eq⟩
            by_cases hle : t' ≤ t
            · by_cases heq : t' = t
              · subst heq; omega
              · have := hpos_strict (show t' < t by omega) ht.le; omega
            · by_cases heq : t + 1 = t'
              · subst heq; omega
              · have := hpos_strict (show t + 1 < t' by omega) ht'.le; omega
        rw [hstart_of, hcert_src e he]
        rw [Bool.or_eq_true]
        rcases hqs.2.2 ⟨t, ht⟩ with ⟨c, hc, hc_notmem⟩ | ⟨m, hm_lt, hm_suf⟩
        · left
          change qs[t] = [c] at hc
          have hse : pos t = e := by rw [hc, List.length_singleton] at hpos_t1; omega
          simp only [hse, beq_self_eq_true, Bool.true_and, Bool.not_eq_true', List.any_eq_false,
            List.mem_range]
          intro p hp
          have hp_lt_N : p < N := by omega
          rw [List.getD_eq_getElem _ _ hp_lt_N, List.getD_eq_getElem _ _ he]
          intro hpeq
          rw [decide_eq_true_eq] at hpeq
          have hwe_eq_c : w[e]'he = c := by
            have h1 := hget_phrase ht (by rw [hc]; simp : 0 < qs[t].length) (by omega)
            have h2 : qs[t][0]'(by rw [hc]; simp) = c := by simp [hc]
            simpa [hse] using h1.trans h2
          have htake_eq : (qs.take t).flatten = w.take e := by
            have hpre : (qs.take t).flatten <+: w := by
              rw [← hqs.1]; exact List.IsPrefix.flatten (List.take_prefix t qs)
            rw [isPrefix_eq_take hpre]; change w.take (pos t) = w.take e; rw [hse]
          rw [htake_eq] at hc_notmem
          apply hc_notmem
          rw [List.mem_iff_getElem]
          refine ⟨p, by rw [List.length_take]; omega, ?_⟩
          rw [List.getElem_take, hpeq, hwe_eq_c]
        · right
          have hcond_src : ∃ (t' : ℕ) (ht' : t' < qs.length), pos (t' + 1) = e + 1 ∧
              ∃ m' : Fin qs.length, m'.1 < t' ∧ qs[t']'ht' <:+ (qs.take (m'.1 + 1)).flatten :=
            ⟨t, ht, ht_end, m, hm_lt, hm_suf⟩
          have hsrc_val : srcFn e = pos (hcond_src.choose_spec.choose_spec.2.choose.1 + 1) - 1 := by
            dsimp only [srcFn]
            simp only [hcond_src, ↓reduceDIte]
          have ht'_eq_t : hcond_src.choose = t := by
            by_contra hne
            have ht'_lt := hcond_src.choose_spec.choose
            have ht'_end := hcond_src.choose_spec.choose_spec.1
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · exact (hpos_strict (show hcond_src.choose + 1 < t + 1 by omega) ht).ne
                (ht'_end.trans ht_end.symm)
            · exact (hpos_strict (show t + 1 < hcond_src.choose + 1 by omega) ht'_lt).ne
                (ht_end.trans ht'_end.symm)
          set m' := hcond_src.choose_spec.choose_spec.2.choose
          have hm'_lt : m'.1 < t := ht'_eq_t ▸ hcond_src.choose_spec.choose_spec.2.choose_spec.1
          have hm'_suf : qs[t] <:+ (qs.take (m'.1 + 1)).flatten := by
            have h := hcond_src.choose_spec.choose_spec.2.choose_spec.2
            convert h using 2
            exact ht'_eq_t.symm
          have hm'_pos : 0 < pos (m'.1 + 1) := by
            have := hm'_suf.length_le; change qs[t].length ≤ pos (m'.1 + 1) at this; omega
          have hm'_le_t : pos (m'.1 + 1) ≤ pos t := by
            by_cases heq : m'.1 + 1 = t
            · rw [heq]
            · exact (hpos_strict (by omega) ht.le).le
          have hlen_suf : e + 1 - pos t ≤ pos (m'.1 + 1) := by
            have := hm'_suf.length_le; change qs[t].length ≤ pos (m'.1 + 1) at this; omega
          rw [hsrc_val]
          have hj_add1 : pos (m'.1 + 1) - 1 + 1 = pos (m'.1 + 1) := by omega
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
            hj_add1]
          refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
          · rw [hcert_start (pos (m'.1 + 1)) (by omega)]
            exact decide_eq_true ⟨m'.1 + 1, by omega, rfl⟩
          · intro d hd
            have hd_qt : d < qs[t].length := by omega
            have hidx1 : pos t + d < N := by omega
            have hidx2 : pos (m'.1 + 1) - (e + 1 - pos t) + d < N := by omega
            rw [List.getD_eq_getElem _ _ hidx1, List.getD_eq_getElem _ _ hidx2]
            have hleft : w[pos t + d]'hidx1 = qs[t][d] := hget_phrase ht hd_qt hidx1
            obtain ⟨pre, hpre⟩ := hm'_suf
            have hpre_len : pre.length = pos (m'.1 + 1) - (e + 1 - pos t) := by
              have := congrArg List.length hpre
              simp only [List.length_append] at this
              change pre.length + qs[t].length = pos (m'.1 + 1) at this
              omega
            have hpref_w : (qs.take (m'.1 + 1)).flatten <+: w := by
              rw [← hqs.1]
              exact List.IsPrefix.flatten (List.take_prefix (m'.1 + 1) qs)
            have hin : pos (m'.1 + 1) - (e + 1 - pos t) + d < (qs.take (m'.1 + 1)).flatten.length :=
              by change pos (m'.1 + 1) - (e + 1 - pos t) + d < pos (m'.1 + 1); omega
            have hw1 : w[pos (m'.1 + 1) - (e + 1 - pos t) + d]'hidx2 =
                (qs.take (m'.1 + 1)).flatten[pos (m'.1 + 1) - (e + 1 - pos t) + d]'hin := by
              obtain ⟨rest, hrest⟩ := hpref_w
              have hget := congrArg (fun l => l[pos (m'.1 + 1) - (e + 1 - pos t) + d]?) hrest
              rw [List.getElem?_append_left hin, List.getElem?_eq_getElem hin,
                List.getElem?_eq_getElem hidx2] at hget
              exact (Option.some.inj hget).symm
            have hw2 : (qs.take (m'.1 + 1)).flatten[pos (m'.1 + 1) - (e + 1 - pos t) + d]'hin =
                qs[t][d] := by
              have hget := congrArg (fun l => l[pos (m'.1 + 1) - (e + 1 - pos t) + d]?) hpre
              have hge : pre.length ≤ pos (m'.1 + 1) - (e + 1 - pos t) + d := by omega
              have hsub : pos (m'.1 + 1) - (e + 1 - pos t) + d - pre.length = d := by omega
              rw [List.getElem?_eq_getElem hin, List.getElem?_append_right hge, hsub,
                List.getElem?_eq_getElem hd_qt] at hget
              exact (Option.some.inj hget).symm
            exact hleft.trans (hw2.symm.trans hw1.symm)

/-- `optLEVerifier` is a verifier for `OptLE` with certificate length
`Polynomial.X + Polynomial.X ^ 2`. -/
theorem isVerifier_optLEVerifier :
    IsVerifier encOptLEInstance (Polynomial.X + Polynomial.X ^ 2) optLEVerifier OptLE :=
  IsVerifier.of_padding (fun _ _ _ h => optLEVerifier_sound h)
    (fun _ hx => optLEVerifier_complete hx)

/-- `OptLE` belongs to `NP` (`arXiv:2302.02586`, `Theorem 3`). -/
theorem OptLE_mem_NP : OptLE ∈ Cslib.Complexity.NP encOptLEInstance :=
  ⟨Polynomial.X + Polynomial.X ^ 2, optLEVerifier,
    computableInPolyTime_optLEVerifier, isVerifier_optLEVerifier⟩

end Papers.arxiv_2302_02586
