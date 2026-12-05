module

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import Papers.arxiv_2306_15202.GadgetModel
public import Papers.arxiv_2306_15202.PolyTimePos
public import Papers.arxiv_2306_15202.PolyTimeStar

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.NormNum

/-!
# Single-Variable Positive Embeddings for $\mathbf{FS}$ and $\mathbf{MIPC}$

Main integration module for Mikhail Rybakov and Dmitry Shkatov,
*On algorithmic expressivity of finite-variable fragments of intuitionistic modal logics*
(`main.tex`, `arXiv:2306.15202v1`, CC0 1.0), uniting the syntactic
hierarchy (`GridOrder`, `Hierarchy`), prefix-free binary encoding (`Encoding`), positive-fragment
embeddings (`PositiveEmbedding`), gadget equiconsistency (`GadgetModel`), and polynomial-time
multi-stack Turing machine reductions (`PolyTimePos`, `PolyTimeStar`) to establish the paper's
main theorems unconditionally in Lean 4 under standard
Lean axioms.

## Main declarations

- **Positive one-variable fragments, syntactic recognizer & embedding maps**:
  - `fsPosOneVarFragment`, `mipcPosOneVarFragment`, `fsPosOneVarSet`, `mipcPosOneVarSet`
  - `isPosOneVarStream`, `isPosOneVarStream_encodeIntModalFormula`,
    `computableInPolyTime_isPosOneVarStream`
  - `embedToPosOneVarFS`, `embedToPosOneVarMIPC`
  - `computableInPolyTime_embedToPosOneVarFS`, `computableInPolyTime_embedToPosOneVarMIPC`
- **Paper lemma & theorem correspondence**:
  - `lem_positive_mipc` (`\label{lem:positive}` for $\mathbf{MIPC}$)
  - `lem_positive_fs_repaired` (repaired `\label{lem:positive}` for $\mathbf{FS}$)
  - `lem_inequ_2`, `lem_inequ_2_l0`
  - `lem_inequ_1`
  - `lem_main_lemma_2`
  - `lem_main_lemma_fs`, `lem_main_lemma_mipc`
  - `thr_main_fs`, `thr_main_mipc`, `thr_main_fs_set`, `thr_main_mipc_set`
  - `cor_int_main_fs`, `cor_int_main_mipc`, `cor_int_main_fs_set`, `cor_int_main_mipc_set`
- **Non-vacuity & small-formula / $\mathbf{FS}$ counterexamples**:
  - `lem_positive_fs_counterexample`, `not_lem_positive_fs`
  - `lem_main_lemma_2_small_formula_counterexample`
  - `exists_mem_and_notMem_fsLogic`, `exists_mem_and_notMem_mipcLogic`,
    `exists_mem_and_notMem_fsPosOneVarFragment`, `exists_mem_and_notMem_mipcPosOneVarFragment`.

## Source correspondence

- `main.tex`:
  - `\label{lem:positive}`: `lem_positive_mipc`, `lem_positive_fs_counterexample`,
    `not_lem_positive_fs`, `lem_positive_fs_repaired`.
  - `\label{lem:inequ-2}`: `lem_inequ_2`, `lem_inequ_2_l0`.
  - `\label{lem:inequ-1}`: `lem_inequ_1`.
  - `\label{lem:main-lemma-2}`: `lem_main_lemma_2`,
    `lem_main_lemma_2_small_formula_counterexample`.
  - `\label{lem:main-lemma}`: `lem_main_lemma_fs`, `lem_main_lemma_mipc`.
  - `\label{thr:main}`: `thr_main_fs`, `thr_main_mipc`, `thr_main_fs_set`, `thr_main_mipc_set`.
  - `\label{cor:int-main}`: `cor_int_main_fs`, `cor_int_main_mipc`, `cor_int_main_fs_set`,
    `cor_int_main_mipc_set`.

## Formalization Notes

- `\label{lem:positive}` (`main.tex`, lines 260–271) fails in the forward direction for
  $\mathbf{FS}$ on dead-end frames (`lem_positive_fs_counterexample`); conjoining `posEmbedF4`
  repairs `\label{lem:positive}` simultaneously for $\mathbf{FS}$ and $\mathbf{MIPC}$
  (`lem_positive_fs_repaired`), preserving `\label{thr:main}` and `\label{cor:int-main}`.
- In the proof of `\label{lem:main-lemma-2}` (`main.tex`, lines 706–711), the intermediate
  inequality $l_0 \cdot 5^{k_\varphi - 1} \le |\varphi|$ assumes $k_\varphi \ge 1$
  ($l_0 \le |\varphi|$) and fails when $5|\varphi| < l_0$
  (`lem_main_lemma_2_small_formula_counterexample`), while the lemma statement itself holds
  unconditionally (`lem_main_lemma_2`).
-/

@[expose] public section

namespace Papers.arxiv_2306_15202

open Computability PaperLib.IntuitionisticModal

/-! ### Positive One-Variable Fragments and Polynomial-Time Embeddings -/

/-- The positive one-variable fragment of $\mathbf{FS}$, realized on `PosOneVarFormula`. -/
def fsPosOneVarFragment : Set PosOneVarFormula :=
  {ψ : PosOneVarFormula | ψ.1 ∈ fsLogic ℕ}

/-- Definitional unfolding lemma for `fsPosOneVarFragment`. -/
lemma fsPosOneVarFragment_def :
    fsPosOneVarFragment = {ψ : PosOneVarFormula | ψ.1 ∈ fsLogic ℕ} := rfl

/-- Membership characterization for `fsPosOneVarFragment`. -/
@[simp, grind =] lemma mem_fsPosOneVarFragment_iff {ψ : PosOneVarFormula} :
    ψ ∈ fsPosOneVarFragment ↔ ψ.1 ∈ fsLogic ℕ := Iff.rfl

/-- The positive one-variable fragment of $\mathbf{MIPC}$, realized on `PosOneVarFormula`. -/
def mipcPosOneVarFragment : Set PosOneVarFormula :=
  {ψ : PosOneVarFormula | ψ.1 ∈ mipcLogic ℕ}

/-- Definitional unfolding lemma for `mipcPosOneVarFragment`. -/
lemma mipcPosOneVarFragment_def :
    mipcPosOneVarFragment = {ψ : PosOneVarFormula | ψ.1 ∈ mipcLogic ℕ} := rfl

/-- Membership characterization for `mipcPosOneVarFragment`. -/
@[simp, grind =] lemma mem_mipcPosOneVarFragment_iff {ψ : PosOneVarFormula} :
    ψ ∈ mipcPosOneVarFragment ↔ ψ.1 ∈ mipcLogic ℕ := Iff.rfl

/-- The positive one-variable fragment of $\mathbf{FS}$, realized as a subset of
`IntModalFormula ℕ`. -/
def fsPosOneVarSet : Set (IntModalFormula ℕ) :=
  {ψ : IntModalFormula ℕ | ψ.IsPositive ∧ ψ.vars ⊆ {0} ∧ ψ ∈ fsLogic ℕ}

/-- Definitional unfolding lemma for `fsPosOneVarSet`. -/
lemma fsPosOneVarSet_def :
    fsPosOneVarSet = {ψ : IntModalFormula ℕ | ψ.IsPositive ∧ ψ.vars ⊆ {0} ∧ ψ ∈ fsLogic ℕ} :=
  rfl

/-- Membership characterization for `fsPosOneVarSet`. -/
@[simp, grind =] lemma mem_fsPosOneVarSet_iff {ψ : IntModalFormula ℕ} :
    ψ ∈ fsPosOneVarSet ↔ ψ.IsPositive ∧ ψ.vars ⊆ {0} ∧ ψ ∈ fsLogic ℕ :=
  Iff.rfl

/-- The positive one-variable fragment of $\mathbf{MIPC}$, realized as a subset of
`IntModalFormula ℕ`. -/
def mipcPosOneVarSet : Set (IntModalFormula ℕ) :=
  {ψ : IntModalFormula ℕ | ψ.IsPositive ∧ ψ.vars ⊆ {0} ∧ ψ ∈ mipcLogic ℕ}

/-- Definitional unfolding lemma for `mipcPosOneVarSet`. -/
lemma mipcPosOneVarSet_def :
    mipcPosOneVarSet = {ψ : IntModalFormula ℕ | ψ.IsPositive ∧ ψ.vars ⊆ {0} ∧ ψ ∈ mipcLogic ℕ} :=
  rfl

/-- Membership characterization for `mipcPosOneVarSet`. -/
@[simp, grind =] lemma mem_mipcPosOneVarSet_iff {ψ : IntModalFormula ℕ} :
    ψ ∈ mipcPosOneVarSet ↔ ψ.IsPositive ∧ ψ.vars ⊆ {0} ∧ ψ ∈ mipcLogic ℕ :=
  Iff.rfl

/-- Polynomial-time syntactic recognizer on 4-bit block streams `List Bool`: checks that no block
equals `botCode` and every `varHeadCode` block at index `i` is followed immediately by `bit0Code`
at `i + 1` and `varEndCode` at `i + 2` (encoding `.var 0`). -/
def isPosOneVarStream (L : List Bool) : Bool :=
  !(List.range (numBlocks L)).any (fun i ↦ blockEqCode L i botCode) &&
    (List.range (numBlocks L)).all (fun i ↦
      !(blockEqCode L i varHeadCode) ||
        (blockEqCode L (i + 1) bit0Code && blockEqCode L (i + 2) varEndCode))

/-- Definitional unfolding lemma for `isPosOneVarStream`. -/
lemma isPosOneVarStream_def (L : List Bool) :
    isPosOneVarStream L =
      (!(List.range (numBlocks L)).any (fun i ↦ blockEqCode L i botCode) &&
        (List.range (numBlocks L)).all (fun i ↦
          !(blockEqCode L i varHeadCode) ||
            (blockEqCode L (i + 1) bit0Code && blockEqCode L (i + 2) varEndCode))) :=
  rfl

private lemma numBlocks_append_of_length_eq {A B : List Bool} {m : ℕ} (hA : A.length = 4 * m) :
    numBlocks (A ++ B) = m + numBlocks B := by
  rw [numBlocks_def, numBlocks_def, List.length_append, hA]
  omega

private lemma blockEqCode_append_left_of_lt {A B c : List Bool} {m i : ℕ}
    (hA : A.length = 4 * m) (hc : c.length = 4) (hi : i < m) :
    blockEqCode (A ++ B) i c = blockEqCode A i c := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [blockEqCode_eq_true_iff hc, blockEqCode_eq_true_iff hc]
  have hlen : 4 * i + 4 ≤ A.length := by omega
  have hlenAB : 4 * i + 4 ≤ (A ++ B).length := by simp only [List.length_append]; omega
  have hblk : blockAt (A ++ B) i = blockAt A i := by
    refine List.ext_getElem (by simp) fun t ht _ ↦ ?_
    simp only [blockAt_def, List.getElem_map, List.getElem_range]
    have ht4 : t < 4 := by simpa using ht
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
      List.getElem_append_left (by omega)]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hlen, hblk ▸ h⟩, fun ⟨_, h⟩ ↦ ⟨hlenAB, hblk.symm ▸ h⟩⟩

private lemma blockAt_append_right {A B : List Bool} {m j : ℕ} (hA : A.length = 4 * m) :
    blockAt (A ++ B) (m + j) = blockAt B j := by
  refine List.ext_getElem (by simp) fun t ht _ ↦ ?_
  simp only [blockAt_def, List.getElem_map, List.getElem_range]
  by_cases hlt : 4 * j + t < B.length
  · have hlt' : 4 * (m + j) + t < (A ++ B).length := by simp [hA]; omega
    have hidx : 4 * (m + j) + t = A.length + (4 * j + t) := by omega
    rw [List.getD_eq_getElem _ _ hlt', List.getD_eq_getElem _ _ hlt]
    simp only [hidx, List.getElem_append_right (Nat.le_add_right A.length _),
      Nat.add_sub_cancel_left]
  · rw [List.getD_eq_default _ _ (by simp [hA]; omega), List.getD_eq_default _ _ (by omega)]

private lemma blockEqCode_append_right_of_length_eq {A B c : List Bool} {m j : ℕ}
    (hA : A.length = 4 * m) (hc : c.length = 4) :
    blockEqCode (A ++ B) (m + j) c = blockEqCode B j c := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [blockEqCode_eq_true_iff hc, blockEqCode_eq_true_iff hc, blockAt_append_right hA]
  simp only [List.length_append, hA, Nat.mul_add, Nat.add_assoc (4 * m), Nat.add_le_add_iff_left]

private lemma blockEqCode_single_zero {c d : List Bool} (hc : c.length = 4) (hd : d.length = 4) :
    blockEqCode c 0 d = decide (c = d) := by
  simpa using blockEqCode_append_eq (A := []) (B := c) (C := []) rfl hc hd

private lemma encodeVarBits_block_ne_of_ne_bits {p : ℕ} {d : List Bool}
    (hd0 : bit0Code ≠ d) (hd1 : bit1Code ≠ d) :
    ∀ (A B C : List Bool), A.length % 4 = 0 → C.length = 4 →
      encodeVarBits p = A ++ C ++ B → C ≠ d := by
  by_cases hp : p = 0
  · subst hp
    intro A B C hA hC heq
    rw [encodeVarBits_zero] at heq
    have hlen : (A ++ C ++ B).length = 4 := by rw [← heq, length_bit0Code]
    simp only [List.length_append, hC] at hlen
    obtain rfl : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain rfl : B = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [List.nil_append, List.append_nil] at heq
    rw [← heq]
    exact hd0
  · rw [encodeVarBits_of_ne_zero hp]
    intro A B C hA hC heq
    generalize p.bits = bs at heq
    induction bs generalizing A with
    | nil =>
      simp only [List.flatMap_nil] at heq
      have hlen : (A ++ C ++ B).length = 0 := by rw [← heq, List.length_nil]
      simp [hC] at hlen
    | cons b tl ih =>
      rw [List.flatMap_cons] at heq
      cases A with
      | nil =>
        simp only [List.nil_append] at heq
        have hlen_if : (if b then bit1Code else bit0Code).length = 4 := by cases b <;> rfl
        have hhd : (if b then bit1Code else bit0Code) = C := by
          have h1 := congrArg (List.take 4) heq
          rwa [List.take_left' hlen_if, List.take_left' hC] at h1
        rw [← hhd]
        cases b
        · exact hd0
        · exact hd1
      | cons x xs =>
        have hlen4 : 4 ≤ (x :: xs).length := by
          have hpos : 0 < (x :: xs).length := Nat.succ_pos _
          omega
        have hlen_if : (if b then bit1Code else bit0Code).length = 4 := by cases b <;> rfl
        have hpre : (if b then bit1Code else bit0Code) ++ (tl.flatMap fun b ↦
            if b then bit1Code else bit0Code) =
            (x :: xs).take 4 ++ ((x :: xs).drop 4 ++ C ++ B) := by
          rw [heq, List.append_assoc, List.append_assoc, ← List.append_assoc ((x :: xs).take 4),
            List.take_append_drop]
        have htake : (if b then bit1Code else bit0Code) = (x :: xs).take 4 := by
          have h1 := congrArg (List.take 4) hpre
          rwa [List.take_left' hlen_if, List.take_left' (by rw [List.length_take]; omega)] at h1
        rw [htake] at hpre
        have hdrop := List.append_cancel_left hpre
        refine ih ((x :: xs).drop 4) ?_ hdrop
        simp only [List.length_drop]; omega

private lemma blockEqCode_encodeVar_inner_eq_false {p t : ℕ} (ht : t < (Nat.size p).max 1)
    {d : List Bool} (hd : d.length = 4) (hd0 : bit0Code ≠ d) (hd1 : bit1Code ≠ d) :
    blockEqCode (encodeVar p) (1 + t) d = false := by
  have hbitsLen : (encodeVarBits p).length = 4 * (Nat.size p).max 1 := length_encodeVarBits p
  let pre := (encodeVarBits p).take (4 * t)
  let mid := ((encodeVarBits p).drop (4 * t)).take 4
  let suf := (encodeVarBits p).drop (4 * t + 4)
  have hpre_len : pre.length = 4 * t := by
    rw [List.length_take, hbitsLen]; exact Nat.min_eq_left (by omega)
  have hmid_len : mid.length = 4 := by
    rw [List.length_take, List.length_drop, hbitsLen]
    exact Nat.min_eq_left (by omega)
  have hsplit : encodeVarBits p = pre ++ mid ++ suf := by
    have h1 : pre ++ (mid ++ suf) = encodeVarBits p := by
      simp only [pre, mid, suf]
      have hdrop : (encodeVarBits p).drop (4 * t) =
          ((encodeVarBits p).drop (4 * t)).take 4 ++
            ((encodeVarBits p).drop (4 * t)).drop 4 := (List.take_append_drop 4 _).symm
      rw [List.drop_drop] at hdrop
      rw [← hdrop, List.take_append_drop]
    rw [List.append_assoc, h1]
  have hne : mid ≠ d :=
    encodeVarBits_block_ne_of_ne_bits hd0 hd1 pre suf mid (by rw [hpre_len]; omega) hmid_len hsplit
  have hLm : encodeVar p = (varHeadCode ++ pre) ++ mid ++ (suf ++ varEndCode) := by
    rw [encodeVar_def, hsplit]
    simp only [List.append_assoc]
  rw [hLm, blockEqCode_append_eq]
  · exact decide_eq_false hne
  · simp only [List.length_append, length_varHeadCode, hpre_len]; omega
  · exact hmid_len
  · exact hd

private lemma blockCode_ne_of_ne {i j : Fin 10} (hij : i ≠ j) : blockCode i ≠ blockCode j :=
  fun h ↦ hij (blockCode_injective h)

private lemma varHead_add_two_lt_numBlocks :
    ∀ (φ : IntModalFormula ℕ) (i : ℕ),
      blockEqCode (encodeIntModalFormula φ) i varHeadCode = true →
      i + 2 < numBlocks (encodeIntModalFormula φ)
  | .var p, i, h => by
    rw [encodeIntModalFormula_var] at h ⊢
    have hlen : 4 * i + 4 ≤ (encodeVar p).length :=
      ((blockEqCode_eq_true_iff length_varHeadCode).mp h).1
    rw [length_encodeVar] at hlen
    have hnum : numBlocks (encodeVar p) = (Nat.size p).max 1 + 2 := by
      rw [numBlocks_def, length_encodeVar]; omega
    rw [hnum]
    have hge1 : 1 ≤ (Nat.size p).max 1 := Nat.le_max_right _ _
    by_cases hi0 : i = 0
    · subst hi0; omega
    · by_cases hin : i ≤ (Nat.size p).max 1
      · have hfalse := blockEqCode_encodeVar_inner_eq_false (p := p) (t := i - 1) (by omega)
          length_varHeadCode (blockCode_ne_of_ne (by decide : (8 : Fin 10) ≠ 6))
          (blockCode_ne_of_ne (by decide : (9 : Fin 10) ≠ 6))
        rw [show 1 + (i - 1) = i by omega, h] at hfalse
        cases hfalse
      · have hieq : i = (Nat.size p).max 1 + 1 := by omega
        have hL : encodeVar p = (varHeadCode ++ encodeVarBits p) ++ varEndCode ++ [] := by
          simp only [encodeVar_def, List.append_nil]
        have hfalse : blockEqCode (encodeVar p) i varHeadCode = false := by
          rw [hL, blockEqCode_append_eq]
          · exact decide_eq_false (blockCode_ne_of_ne (by decide : (7 : Fin 10) ≠ 6))
          · simp only [List.length_append, length_varHeadCode, length_encodeVarBits]; omega
          · exact length_varEndCode
          · exact length_varHeadCode
        rw [h] at hfalse
        cases hfalse
  | .bot, i, h => by
    rw [encodeIntModalFormula_bot] at h
    have hlen : 4 * i + 4 ≤ botCode.length :=
      ((blockEqCode_eq_true_iff length_varHeadCode).mp h).1
    rw [length_botCode] at hlen
    obtain rfl : i = 0 := by omega
    rw [blockEqCode_single_zero length_botCode length_varHeadCode] at h
    exact absurd (of_decide_eq_true h) (blockCode_ne_of_ne (by decide : (0 : Fin 10) ≠ 6))
  | .and a b, i, h => by
    rw [encodeIntModalFormula_and, List.append_assoc] at h ⊢
    rw [numBlocks_append_of_length_eq (m := 1) length_andCode]
    cases i with
    | zero =>
      rw [blockEqCode_append_left_of_lt (m := 1) length_andCode length_varHeadCode (by omega),
        blockEqCode_single_zero length_andCode length_varHeadCode] at h
      exact absurd (of_decide_eq_true h) (blockCode_ne_of_ne (by decide : (1 : Fin 10) ≠ 6))
    | succ j =>
      rw [Nat.add_comm j 1,
        blockEqCode_append_right_of_length_eq (m := 1) length_andCode length_varHeadCode] at h
      set m := numBlocks (encodeIntModalFormula a)
      have hm : (encodeIntModalFormula a).length = 4 * m :=
        (four_mul_numBlocks_encodeIntModalFormula a).symm
      rw [numBlocks_append_of_length_eq hm]
      by_cases hjm : j < m
      · rw [blockEqCode_append_left_of_lt hm length_varHeadCode hjm] at h
        have ih := varHead_add_two_lt_numBlocks a j h
        omega
      · obtain ⟨k, rfl⟩ : ∃ k, j = m + k := ⟨j - m, by omega⟩
        rw [blockEqCode_append_right_of_length_eq hm length_varHeadCode] at h
        have ih := varHead_add_two_lt_numBlocks b k h
        omega
  | .or a b, i, h => by
    rw [encodeIntModalFormula_or, List.append_assoc] at h ⊢
    rw [numBlocks_append_of_length_eq (m := 1) length_orCode]
    cases i with
    | zero =>
      rw [blockEqCode_append_left_of_lt (m := 1) length_orCode length_varHeadCode (by omega),
        blockEqCode_single_zero length_orCode length_varHeadCode] at h
      exact absurd (of_decide_eq_true h) (blockCode_ne_of_ne (by decide : (2 : Fin 10) ≠ 6))
    | succ j =>
      rw [Nat.add_comm j 1,
        blockEqCode_append_right_of_length_eq (m := 1) length_orCode length_varHeadCode] at h
      set m := numBlocks (encodeIntModalFormula a)
      have hm : (encodeIntModalFormula a).length = 4 * m :=
        (four_mul_numBlocks_encodeIntModalFormula a).symm
      rw [numBlocks_append_of_length_eq hm]
      by_cases hjm : j < m
      · rw [blockEqCode_append_left_of_lt hm length_varHeadCode hjm] at h
        have ih := varHead_add_two_lt_numBlocks a j h
        omega
      · obtain ⟨k, rfl⟩ : ∃ k, j = m + k := ⟨j - m, by omega⟩
        rw [blockEqCode_append_right_of_length_eq hm length_varHeadCode] at h
        have ih := varHead_add_two_lt_numBlocks b k h
        omega
  | .imp a b, i, h => by
    rw [encodeIntModalFormula_imp, List.append_assoc] at h ⊢
    rw [numBlocks_append_of_length_eq (m := 1) length_impCode]
    cases i with
    | zero =>
      rw [blockEqCode_append_left_of_lt (m := 1) length_impCode length_varHeadCode (by omega),
        blockEqCode_single_zero length_impCode length_varHeadCode] at h
      exact absurd (of_decide_eq_true h) (blockCode_ne_of_ne (by decide : (3 : Fin 10) ≠ 6))
    | succ j =>
      rw [Nat.add_comm j 1,
        blockEqCode_append_right_of_length_eq (m := 1) length_impCode length_varHeadCode] at h
      set m := numBlocks (encodeIntModalFormula a)
      have hm : (encodeIntModalFormula a).length = 4 * m :=
        (four_mul_numBlocks_encodeIntModalFormula a).symm
      rw [numBlocks_append_of_length_eq hm]
      by_cases hjm : j < m
      · rw [blockEqCode_append_left_of_lt hm length_varHeadCode hjm] at h
        have ih := varHead_add_two_lt_numBlocks a j h
        omega
      · obtain ⟨k, rfl⟩ : ∃ k, j = m + k := ⟨j - m, by omega⟩
        rw [blockEqCode_append_right_of_length_eq hm length_varHeadCode] at h
        have ih := varHead_add_two_lt_numBlocks b k h
        omega
  | .dia a, i, h => by
    rw [encodeIntModalFormula_dia] at h ⊢
    rw [numBlocks_append_of_length_eq (m := 1) length_diaCode]
    cases i with
    | zero =>
      rw [blockEqCode_append_left_of_lt (m := 1) length_diaCode length_varHeadCode (by omega),
        blockEqCode_single_zero length_diaCode length_varHeadCode] at h
      exact absurd (of_decide_eq_true h) (blockCode_ne_of_ne (by decide : (4 : Fin 10) ≠ 6))
    | succ j =>
      rw [Nat.add_comm j 1,
        blockEqCode_append_right_of_length_eq (m := 1) length_diaCode length_varHeadCode] at h
      have ih := varHead_add_two_lt_numBlocks a j h
      omega
  | .box a, i, h => by
    rw [encodeIntModalFormula_box] at h ⊢
    rw [numBlocks_append_of_length_eq (m := 1) length_boxCode]
    cases i with
    | zero =>
      rw [blockEqCode_append_left_of_lt (m := 1) length_boxCode length_varHeadCode (by omega),
        blockEqCode_single_zero length_boxCode length_varHeadCode] at h
      exact absurd (of_decide_eq_true h) (blockCode_ne_of_ne (by decide : (5 : Fin 10) ≠ 6))
    | succ j =>
      rw [Nat.add_comm j 1,
        blockEqCode_append_right_of_length_eq (m := 1) length_boxCode length_varHeadCode] at h
      have ih := varHead_add_two_lt_numBlocks a j h
      omega

private def noBotBlocks (L : List Bool) : Prop :=
  ∀ i < numBlocks L, blockEqCode L i botCode = false

private def onlyVarZeroBlocks (L : List Bool) : Prop :=
  ∀ i < numBlocks L, blockEqCode L i varHeadCode = true →
    blockEqCode L (i + 1) bit0Code = true ∧ blockEqCode L (i + 2) varEndCode = true

private lemma isPosOneVarStream_eq_true_iff (L : List Bool) :
    isPosOneVarStream L = true ↔ noBotBlocks L ∧ onlyVarZeroBlocks L := by
  simp only [isPosOneVarStream_def, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, noBotBlocks, onlyVarZeroBlocks]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi ↦ ?_, fun i hi hhead ↦ ?_⟩
    · have hnot := h1 i hi
      cases hb : blockEqCode L i botCode
      · rfl
      · exact (hnot hb).elim
    · rcases h2 i hi with hnot | hand
      · rw [hhead] at hnot; cases hnot
      · exact hand
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi hbot ↦ ?_, fun i hi ↦ ?_⟩
    · have hfalse := h1 i hi
      rw [hfalse] at hbot
      cases hbot
    · cases hhead : blockEqCode L i varHeadCode
      · exact Or.inl rfl
      · exact Or.inr (h2 i hi hhead)

private lemma noBotBlocks_cons_op {c L : List Bool} (hc : c.length = 4) (hbot : c ≠ botCode) :
    noBotBlocks (c ++ L) ↔ noBotBlocks L := by
  simp only [noBotBlocks, numBlocks_append_of_length_eq (m := 1) hc]
  constructor
  · intro h j hj
    have h1 := h (1 + j) (by omega)
    rwa [blockEqCode_append_right_of_length_eq (m := 1) hc length_botCode] at h1
  · intro h i hi
    cases i with
    | zero =>
      rw [blockEqCode_append_left_of_lt (m := 1) hc length_botCode (by omega),
        blockEqCode_single_zero hc length_botCode]
      exact decide_eq_false hbot
    | succ j =>
      rw [Nat.add_comm j 1,
        blockEqCode_append_right_of_length_eq (m := 1) hc length_botCode]
      exact h j (by omega)

private lemma noBotBlocks_append {A B : List Bool} {m : ℕ} (hA : A.length = 4 * m)
    (hm : numBlocks A = m) :
    noBotBlocks (A ++ B) ↔ noBotBlocks A ∧ noBotBlocks B := by
  simp only [noBotBlocks, numBlocks_append_of_length_eq hA, hm]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · have h1 := h i (by omega)
      rwa [blockEqCode_append_left_of_lt hA length_botCode hi] at h1
    · have h1 := h (m + j) (by omega)
      rwa [blockEqCode_append_right_of_length_eq hA length_botCode] at h1
  · rintro ⟨h1, h2⟩ i hi
    by_cases him : i < m
    · rw [blockEqCode_append_left_of_lt hA length_botCode him]
      exact h1 i him
    · obtain ⟨j, rfl⟩ : ∃ j, i = m + j := ⟨i - m, by omega⟩
      rw [blockEqCode_append_right_of_length_eq hA length_botCode]
      exact h2 j (by omega)

private lemma noBotBlocks_encodeIntModalFormula (φ : IntModalFormula ℕ) :
    noBotBlocks (encodeIntModalFormula φ) ↔ φ.IsPositive := by
  induction φ with
  | var p =>
    simp only [encodeIntModalFormula_var, IntModalFormula.isPositive_var, iff_true, noBotBlocks]
    have hnum : numBlocks (encodeVar p) = (Nat.size p).max 1 + 2 := by
      rw [numBlocks_def, length_encodeVar]; omega
    intro i hi
    rw [hnum] at hi
    by_cases hi0 : i = 0
    · subst hi0
      have h0 : encodeVar p = [] ++ varHeadCode ++ (encodeVarBits p ++ varEndCode) := by
        simp [encodeVar_def]
      rw [h0, blockEqCode_append_eq rfl length_varHeadCode length_botCode]
      exact decide_eq_false (blockCode_ne_of_ne (by decide : (6 : Fin 10) ≠ 0))
    · by_cases hin : i ≤ (Nat.size p).max 1
      · rw [show i = 1 + (i - 1) by omega]
        exact blockEqCode_encodeVar_inner_eq_false (by omega) length_botCode
          (blockCode_ne_of_ne (by decide : (8 : Fin 10) ≠ 0))
          (blockCode_ne_of_ne (by decide : (9 : Fin 10) ≠ 0))
      · obtain rfl : i = (Nat.size p).max 1 + 1 := by omega
        have hend : encodeVar p = (varHeadCode ++ encodeVarBits p) ++ varEndCode ++ [] := by
          simp [encodeVar_def]
        rw [hend, blockEqCode_append_eq]
        · exact decide_eq_false (blockCode_ne_of_ne (by decide : (7 : Fin 10) ≠ 0))
        · simp only [List.length_append, length_varHeadCode, length_encodeVarBits]; omega
        · exact length_varEndCode
        · exact length_botCode
  | bot =>
    simp only [encodeIntModalFormula_bot, IntModalFormula.isPositive_bot, iff_false, noBotBlocks]
    intro h
    have h0 := h 0 (by rw [numBlocks_def, length_botCode]; decide)
    rw [blockEqCode_single_zero length_botCode length_botCode] at h0
    simp at h0
  | and a b iha ihb =>
    rw [encodeIntModalFormula_and, List.append_assoc,
      noBotBlocks_cons_op length_andCode (blockCode_ne_of_ne (by decide : (1 : Fin 10) ≠ 0)),
      noBotBlocks_append (four_mul_numBlocks_encodeIntModalFormula a).symm rfl, iha, ihb,
      IntModalFormula.isPositive_and]
  | or a b iha ihb =>
    rw [encodeIntModalFormula_or, List.append_assoc,
      noBotBlocks_cons_op length_orCode (blockCode_ne_of_ne (by decide : (2 : Fin 10) ≠ 0)),
      noBotBlocks_append (four_mul_numBlocks_encodeIntModalFormula a).symm rfl, iha, ihb,
      IntModalFormula.isPositive_or]
  | imp a b iha ihb =>
    rw [encodeIntModalFormula_imp, List.append_assoc,
      noBotBlocks_cons_op length_impCode (blockCode_ne_of_ne (by decide : (3 : Fin 10) ≠ 0)),
      noBotBlocks_append (four_mul_numBlocks_encodeIntModalFormula a).symm rfl, iha, ihb,
      IntModalFormula.isPositive_imp]
  | dia a ih =>
    rw [encodeIntModalFormula_dia,
      noBotBlocks_cons_op length_diaCode (blockCode_ne_of_ne (by decide : (4 : Fin 10) ≠ 0)),
      ih, IntModalFormula.isPositive_dia]
  | box a ih =>
    rw [encodeIntModalFormula_box,
      noBotBlocks_cons_op length_boxCode (blockCode_ne_of_ne (by decide : (5 : Fin 10) ≠ 0)),
      ih, IntModalFormula.isPositive_box]

private lemma onlyVarZeroBlocks_cons_op {c L : List Bool} (hc : c.length = 4)
    (hhead : c ≠ varHeadCode) :
    onlyVarZeroBlocks (c ++ L) ↔ onlyVarZeroBlocks L := by
  simp only [onlyVarZeroBlocks, numBlocks_append_of_length_eq (m := 1) hc]
  constructor
  · intro h j hj hjh
    have h1 := h (1 + j) (by omega)
      (by rwa [blockEqCode_append_right_of_length_eq (m := 1) hc length_varHeadCode])
    rw [show 1 + j + 1 = 1 + (j + 1) by omega, show 1 + j + 2 = 1 + (j + 2) by omega,
      blockEqCode_append_right_of_length_eq (m := 1) hc length_bit0Code,
      blockEqCode_append_right_of_length_eq (m := 1) hc length_varEndCode] at h1
    exact h1
  · intro h i hi hih
    cases i with
    | zero =>
      rw [blockEqCode_append_left_of_lt (m := 1) hc length_varHeadCode (by omega),
        blockEqCode_single_zero hc length_varHeadCode] at hih
      exact absurd (of_decide_eq_true hih) hhead
    | succ j =>
      rw [Nat.add_comm j 1,
        blockEqCode_append_right_of_length_eq (m := 1) hc length_varHeadCode] at hih
      rw [Nat.add_comm j 1,
        show 1 + j + 1 = 1 + (j + 1) by omega, show 1 + j + 2 = 1 + (j + 2) by omega,
        blockEqCode_append_right_of_length_eq (m := 1) hc length_bit0Code,
        blockEqCode_append_right_of_length_eq (m := 1) hc length_varEndCode]
      exact h j (by omega) hih

private lemma onlyVarZeroBlocks_append_formula (a b : IntModalFormula ℕ) :
    onlyVarZeroBlocks (encodeIntModalFormula a ++ encodeIntModalFormula b) ↔
      onlyVarZeroBlocks (encodeIntModalFormula a) ∧
        onlyVarZeroBlocks (encodeIntModalFormula b) := by
  set m := numBlocks (encodeIntModalFormula a)
  have hm : (encodeIntModalFormula a).length = 4 * m :=
    (four_mul_numBlocks_encodeIntModalFormula a).symm
  simp only [onlyVarZeroBlocks]
  rw [numBlocks_append_of_length_eq hm]
  constructor
  · intro h
    refine ⟨fun i hi hih ↦ ?_, fun j hj hjh ↦ ?_⟩
    · have hlt2 : i + 2 < m := varHead_add_two_lt_numBlocks a i hih
      have h1 := h i (by omega)
        (by rwa [blockEqCode_append_left_of_lt hm length_varHeadCode hi])
      rw [blockEqCode_append_left_of_lt hm length_bit0Code (by omega),
        blockEqCode_append_left_of_lt hm length_varEndCode (by omega)] at h1
      exact h1
    · have h1 := h (m + j) (by omega)
        (by rwa [blockEqCode_append_right_of_length_eq hm length_varHeadCode])
      rw [show m + j + 1 = m + (j + 1) by omega, show m + j + 2 = m + (j + 2) by omega,
        blockEqCode_append_right_of_length_eq hm length_bit0Code,
        blockEqCode_append_right_of_length_eq hm length_varEndCode] at h1
      exact h1
  · rintro ⟨ha, hb⟩ i hi hih
    by_cases him : i < m
    · rw [blockEqCode_append_left_of_lt hm length_varHeadCode him] at hih
      have hlt2 : i + 2 < m := varHead_add_two_lt_numBlocks a i hih
      rw [blockEqCode_append_left_of_lt hm length_bit0Code (by omega),
        blockEqCode_append_left_of_lt hm length_varEndCode (by omega)]
      exact ha i him hih
    · obtain ⟨j, rfl⟩ : ∃ j, i = m + j := ⟨i - m, by omega⟩
      rw [blockEqCode_append_right_of_length_eq hm length_varHeadCode] at hih
      rw [show m + j + 1 = m + (j + 1) by omega, show m + j + 2 = m + (j + 2) by omega,
        blockEqCode_append_right_of_length_eq hm length_bit0Code,
        blockEqCode_append_right_of_length_eq hm length_varEndCode]
      exact hb j (by omega) hih

private lemma onlyVarZeroBlocks_encodeIntModalFormula (φ : IntModalFormula ℕ) :
    onlyVarZeroBlocks (encodeIntModalFormula φ) ↔ φ.vars ⊆ {0} := by
  induction φ with
  | var p =>
    simp only [encodeIntModalFormula_var, IntModalFormula.vars_var, Finset.singleton_subset_iff,
      Finset.mem_singleton, onlyVarZeroBlocks]
    have hnum : numBlocks (encodeVar p) = (Nat.size p).max 1 + 2 := by
      rw [numBlocks_def, length_encodeVar]; omega
    constructor
    · intro h
      have h0 : blockEqCode (encodeVar p) 0 varHeadCode = true := by
        have heq : encodeVar p = [] ++ varHeadCode ++ (encodeVarBits p ++ varEndCode) := by
          simp [encodeVar_def]
        rw [heq, blockEqCode_append_eq rfl length_varHeadCode length_varHeadCode]
        simp
      obtain ⟨hb1, hb2⟩ := h 0 (by omega) h0
      have hnotend1 : blockEqCode (encodeVar p) 1 varEndCode = false := by
        have hblk1 := ((blockEqCode_eq_true_iff length_bit0Code).mp hb1).2
        by_contra htrue
        have h1 : blockEqCode (encodeVar p) 1 varEndCode = true := by
          cases h2 : blockEqCode (encodeVar p) 1 varEndCode <;> simp_all
        have hblk1' := ((blockEqCode_eq_true_iff length_varEndCode).mp h1).2
        rw [hblk1] at hblk1'
        exact blockCode_ne_of_ne (by decide : (8 : Fin 10) ≠ 7) hblk1'
      have hge1 : 1 ≤ (Nat.size p).max 1 := Nat.le_max_right _ _
      have hle_max : Nat.size p ≤ (Nat.size p).max 1 := Nat.le_max_left _ _
      have hendpos : varEndPos (encodeVar p) 0 = 2 := by
        refine varEndPos_eq_of_first (by omega) (by rw [hnum]; omega) hb2 fun m hm1 hm2 ↦ ?_
        obtain rfl : m = 1 := by omega
        exact hnotend1
      have hendpos' := varEndPos_encodeVar (A := []) (B := []) (i := 0) (p := p) rfl
      simp only [List.nil_append, List.append_nil, Nat.zero_add] at hendpos'
      rw [hendpos] at hendpos'
      have hsize : Nat.size p ≤ 1 := by omega
      have hp_lt : p < 2 := by
        have hlt : p < 2 ^ Nat.size p := Nat.lt_size_self p
        have hpow : 2 ^ Nat.size p ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hsize
        omega
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
      · rfl
      · exfalso
        have heq1 : encodeVar 1 = varHeadCode ++ bit1Code ++ varEndCode := by
          simp [encodeVar_def, encodeVarBits_of_ne_zero (by decide : 1 ≠ 0)]
        rw [heq1, blockEqCode_append_eq length_varHeadCode length_bit1Code length_bit0Code] at hb1
        exact absurd (of_decide_eq_true hb1) (blockCode_ne_of_ne (by decide : (9 : Fin 10) ≠ 8))
    · rintro rfl i hi hhead
      have heq0 : encodeVar 0 = varHeadCode ++ bit0Code ++ varEndCode := by
        simp [encodeVar_def]
      rw [hnum] at hi
      cases i with
      | zero =>
        refine ⟨?_, ?_⟩
        · rw [heq0, blockEqCode_append_eq length_varHeadCode length_bit0Code length_bit0Code]
          simp
        · have heq0' : encodeVar 0 = (varHeadCode ++ bit0Code) ++ varEndCode ++ [] := by
            simp [heq0]
          rw [heq0', blockEqCode_append_eq]
          · simp
          · simp
          · exact length_varEndCode
          · exact length_varEndCode
      | succ j =>
        cases j with
        | zero =>
          rw [heq0, blockEqCode_append_eq length_varHeadCode length_bit0Code
            length_varHeadCode] at hhead
          exact absurd (of_decide_eq_true hhead) (blockCode_ne_of_ne (by decide : (8 : Fin 10) ≠ 6))
        | succ k =>
          obtain rfl : k = 0 := by simp at hi; omega
          have heq0' : encodeVar 0 = (varHeadCode ++ bit0Code) ++ varEndCode ++ [] := by
            simp [heq0]
          rw [heq0', blockEqCode_append_eq] at hhead
          · exact absurd (of_decide_eq_true hhead) (blockCode_ne_of_ne (by decide : (7 : Fin 10) ≠
            6))
          · simp
          · exact length_varEndCode
          · exact length_varHeadCode
  | bot =>
    simp only [encodeIntModalFormula_bot, IntModalFormula.vars_bot, Finset.empty_subset, iff_true,
      onlyVarZeroBlocks]
    intro i hi hhead
    rw [numBlocks_def, length_botCode] at hi
    obtain rfl : i = 0 := by omega
    rw [blockEqCode_single_zero length_botCode length_varHeadCode] at hhead
    exact absurd (of_decide_eq_true hhead) (blockCode_ne_of_ne (by decide : (0 : Fin 10) ≠ 6))
  | and a b iha ihb =>
    rw [encodeIntModalFormula_and, List.append_assoc,
      onlyVarZeroBlocks_cons_op length_andCode (blockCode_ne_of_ne (by decide : (1 : Fin 10) ≠ 6)),
      onlyVarZeroBlocks_append_formula, iha, ihb, IntModalFormula.vars_and,
      Finset.union_subset_iff]
  | or a b iha ihb =>
    rw [encodeIntModalFormula_or, List.append_assoc,
      onlyVarZeroBlocks_cons_op length_orCode (blockCode_ne_of_ne (by decide : (2 : Fin 10) ≠ 6)),
      onlyVarZeroBlocks_append_formula, iha, ihb, IntModalFormula.vars_or,
      Finset.union_subset_iff]
  | imp a b iha ihb =>
    rw [encodeIntModalFormula_imp, List.append_assoc,
      onlyVarZeroBlocks_cons_op length_impCode (blockCode_ne_of_ne (by decide : (3 : Fin 10) ≠ 6)),
      onlyVarZeroBlocks_append_formula, iha, ihb, IntModalFormula.vars_imp,
      Finset.union_subset_iff]
  | dia a ih =>
    rw [encodeIntModalFormula_dia,
      onlyVarZeroBlocks_cons_op length_diaCode (blockCode_ne_of_ne (by decide : (4 : Fin 10) ≠ 6)),
      ih, IntModalFormula.vars_dia]
  | box a ih =>
    rw [encodeIntModalFormula_box,
      onlyVarZeroBlocks_cons_op length_boxCode (blockCode_ne_of_ne (by decide : (5 : Fin 10) ≠ 6)),
      ih, IntModalFormula.vars_box]

/-- Exact correctness of `isPosOneVarStream` on `encodeIntModalFormula φ`: it accepts
`encodeIntModalFormula φ` if and only if `φ` is positive and uses at most variable `0`. -/
theorem isPosOneVarStream_encodeIntModalFormula (φ : IntModalFormula ℕ) :
    isPosOneVarStream (encodeIntModalFormula φ) = true ↔ φ.IsPositive ∧ φ.vars ⊆ {0} := by
  rw [isPosOneVarStream_eq_true_iff, noBotBlocks_encodeIntModalFormula,
    onlyVarZeroBlocks_encodeIntModalFormula]

/-- The syntactic recognizer `isPosOneVarStream` is computable in polynomial time. -/
theorem computableInPolyTime_isPosOneVarStream :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool isPosOneVarStream := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hL : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : List Bool × ℕ ↦ p.1) :=
    computableInPolyTime_fst (id : List Bool → List Bool) unaryUnit
  have hi : ComputableInPolyTime enc unaryUnit (fun p : List Bool × ℕ ↦ p.2) :=
    computableInPolyTime_snd (id : List Bool → List Bool) unaryUnit
  have hi1 : ComputableInPolyTime enc unaryUnit (fun p : List Bool × ℕ ↦ p.2 + 1) :=
    hi.comp computableInPolyTime_succ_unary
  have hi2 : ComputableInPolyTime enc unaryUnit (fun p : List Bool × ℕ ↦ p.2 + 2) :=
    hi1.comp computableInPolyTime_succ_unary
  have hany : ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun L ↦ !(List.range (numBlocks L)).any (fun i ↦ blockEqCode L i botCode)) :=
    (computableInPolyTime_numBlocks.exists_lt (computableInPolyTime_blockEqCode botCode)).not
  have hhead : ComputableInPolyTime enc encodeBool
      (fun p : List Bool × ℕ ↦ !(blockEqCode p.1 p.2 varHeadCode)) :=
    (computableInPolyTime_blockEqCode varHeadCode).not
  have hbit0 : ComputableInPolyTime enc encodeBool
      (fun p : List Bool × ℕ ↦ blockEqCode p.1 (p.2 + 1) bit0Code) :=
    (hL.prodMk hi1).comp (computableInPolyTime_blockEqCode bit0Code)
  have hvend : ComputableInPolyTime enc encodeBool
      (fun p : List Bool × ℕ ↦ blockEqCode p.1 (p.2 + 2) varEndCode) :=
    (hL.prodMk hi2).comp (computableInPolyTime_blockEqCode varEndCode)
  have hall : ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun L ↦ (List.range (numBlocks L)).all (fun i ↦
        !(blockEqCode L i varHeadCode) ||
          (blockEqCode L (i + 1) bit0Code && blockEqCode L (i + 2) varEndCode))) :=
    computableInPolyTime_numBlocks.forall_lt (hhead.or (hbit0.and hvend))
  exact hany.and hall

/-- Full embedding `φ ↦ (posEmbedMapFS φ)*` from `IntModalFormula ℕ` into `PosOneVarFormula`,
valid for both $\mathbf{FS}$ and $\mathbf{MIPC}$. -/
def embedToPosOneVarFS (φ : IntModalFormula ℕ) : PosOneVarFormula :=
  ⟨starFormula (posEmbedMapFS φ),
    isPositive_starFormula (isPositive_posEmbedMapFS φ),
    vars_starFormula_subset (posEmbedMapFS φ)⟩

/-- Definitional unfolding lemma for `embedToPosOneVarFS`. -/
lemma embedToPosOneVarFS_def (φ : IntModalFormula ℕ) :
    (embedToPosOneVarFS φ).1 = starFormula (posEmbedMapFS φ) := rfl

/-- Full embedding `φ ↦ (posEmbedMapMIPC φ)*` from `IntModalFormula ℕ` into `PosOneVarFormula`
for $\mathbf{MIPC}$. -/
def embedToPosOneVarMIPC (φ : IntModalFormula ℕ) : PosOneVarFormula :=
  ⟨starFormula (posEmbedMapMIPC φ),
    isPositive_starFormula (isPositive_posEmbedMapMIPC φ),
    vars_starFormula_subset (posEmbedMapMIPC φ)⟩

/-- Definitional unfolding lemma for `embedToPosOneVarMIPC`. -/
lemma embedToPosOneVarMIPC_def (φ : IntModalFormula ℕ) :
    (embedToPosOneVarMIPC φ).1 = starFormula (posEmbedMapMIPC φ) := rfl

/-- `embedToPosOneVarFS` is computable in polynomial time under `encodeIntModalFormula` and
`encodePosOneVarFormula`. -/
theorem computableInPolyTime_embedToPosOneVarFS :
    ComputableInPolyTime encodeIntModalFormula encodePosOneVarFormula embedToPosOneVarFS := by
  have hcomp : ComputableInPolyTime encodeIntModalFormula encodeIntModalFormula
      (starFormula ∘ posEmbedMapFS) :=
    computableInPolyTime_posEmbedMapFS.comp computableInPolyTime_starFormula
  rcases computableInPolyTime_iff.mp hcomp with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun φ ↦ ?_ }⟩
  simpa [encodePosOneVarFormula_apply, embedToPosOneVarFS_def] using M.outputsFun φ

/-- `embedToPosOneVarMIPC` is computable in polynomial time under `encodeIntModalFormula` and
`encodePosOneVarFormula`. -/
theorem computableInPolyTime_embedToPosOneVarMIPC :
    ComputableInPolyTime encodeIntModalFormula encodePosOneVarFormula embedToPosOneVarMIPC := by
  have hcomp : ComputableInPolyTime encodeIntModalFormula encodeIntModalFormula
      (starFormula ∘ posEmbedMapMIPC) :=
    computableInPolyTime_posEmbedMapMIPC.comp computableInPolyTime_starFormula
  rcases computableInPolyTime_iff.mp hcomp with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun φ ↦ ?_ }⟩
  simpa [encodePosOneVarFormula_apply, embedToPosOneVarMIPC_def] using M.outputsFun φ

/-- The canonical inclusion `Subtype.val : PosOneVarFormula → IntModalFormula ℕ` is computable in
polynomial time. -/
theorem computableInPolyTime_val_posOneVarFormula :
    ComputableInPolyTime encodePosOneVarFormula encodeIntModalFormula
      (Subtype.val : PosOneVarFormula → IntModalFormula ℕ) :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-! ### Source Lemmas, Theorem, and Corollary -/

/-- Positive-fragment embedding for $\mathbf{MIPC}$: for every formula `φ` and fresh variable
`f ∉ φ.varSet`, `φ ∈ mipcLogic ℕ ↔ posEmbedMIPC φ f ∈ mipcLogic ℕ`. -/
theorem lem_positive_mipc {φ : IntModalFormula ℕ} {f : ℕ} (hf : f ∉ φ.varSet) :
    φ ∈ mipcLogic ℕ ↔ posEmbedMIPC φ f ∈ mipcLogic ℕ :=
  mem_mipcLogic_iff_posEmbedMIPC hf

/-- Repaired positive-fragment embedding for $\mathbf{FS}$: conjoining
`posEmbedF4 φ f = □^{≤ md φ}(f → ◇f)` gives `φ ∈ fsLogic ℕ ↔ posEmbedFS φ f ∈ fsLogic ℕ` for
all `f ∉ φ.varSet`. -/
theorem lem_positive_fs_repaired {φ : IntModalFormula ℕ} {f : ℕ} (hf : f ∉ φ.varSet) :
    φ ∈ fsLogic ℕ ↔ posEmbedFS φ f ∈ fsLogic ℕ :=
  mem_fsLogic_iff_posEmbedFS hf

/-- Repaired positive-fragment embedding also holds for $\mathbf{MIPC}$. -/
theorem lem_positive_mipc_repaired {φ : IntModalFormula ℕ} {f : ℕ} (hf : f ∉ φ.varSet) :
    φ ∈ mipcLogic ℕ ↔ posEmbedFS φ f ∈ mipcLogic ℕ :=
  mem_mipcLogic_iff_posEmbedFS hf

/-- Exponential domination of `levelCount` over `l₀ * 5 ^ k`: for every `l₀ : ℕ`, there exists
`k₀ : ℕ` such that `l₀ * 5 ^ k < levelCount k` for all `k ≥ k₀`. -/
theorem lem_inequ_2 (l₀ : ℕ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, l₀ * 5 ^ k < levelCount k :=
  exists_levelCount_gt_mul_five_pow l₀

/-- Exact paper form of `\label{lem:inequ-2}` for the base constant `l0`: there exists `k₀ : ℕ`
such that `l0 * 5 ^ k < levelCount k` for all `k ≥ k₀`. -/
theorem lem_inequ_2_l0 : ∃ k₀ : ℕ, ∀ k ≥ k₀, l0 * 5 ^ k < levelCount k :=
  ⟨k0, fun _ hk ↦ l0_mul_five_pow_lt_levelCount hk⟩

/-- Level-wise symbol-length bound: for every `k` and `1 ≤ i ≤ levelCount k`, both
`(formulaA k i).symbolLength < l0 * 5 ^ k` and `(formulaB k i).symbolLength < l0 * 5 ^ k`. -/
theorem lem_inequ_1 (k i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ levelCount k) :
    (formulaA k i).symbolLength < l0 * 5 ^ k ∧ (formulaB k i).symbolLength < l0 * 5 ^ k :=
  ⟨formulaA_symbolLength_lt hi1 hi2, formulaB_symbolLength_lt hi1 hi2⟩

/-- Polynomial-time computability and quadratic symbol-length bounds for `starFormula` under
`encodeIntModalFormula`: `(starFormula φ).symbolLength < 2 * l0 * 5 ^ (k0 + 1) * φ.symbolLength ^ 2`
unconditionally, and `(starFormula φ).symbolLength < 2 * 5 ^ (k0 + 1) * φ.symbolLength ^ 2`
whenever `l0 ≤ φ.symbolLength`. -/
theorem lem_main_lemma_2 :
    ComputableInPolyTime encodeIntModalFormula encodeIntModalFormula starFormula ∧
      (∀ φ : IntModalFormula ℕ,
        (starFormula φ).symbolLength < 2 * l0 * 5 ^ (k0 + 1) * φ.symbolLength ^ 2) ∧
      (∀ φ : IntModalFormula ℕ, l0 ≤ φ.symbolLength →
        (starFormula φ).symbolLength < 2 * 5 ^ (k0 + 1) * φ.symbolLength ^ 2) :=
  ⟨computableInPolyTime_starFormula,
    symbolLength_starFormula_lt,
    fun _ hl0 ↦ symbolLength_starFormula_lt_of_le hl0⟩

/-- Counterexample witnessing that the intermediate inequalities
$l_0 \cdot 5^{k_\varphi - 1} \le |\varphi|$ and
$l_0 \cdot 5^{k_\varphi + k_0} \le 5^{k_0 + 1} |\varphi|$ fail on the positive atomic formula
$\varphi = p_0$ ($|\varphi| = 2 < l_0 = 122$, $k_\varphi = 0$). -/
theorem lem_main_lemma_2_small_formula_counterexample :
    let φ : IntModalFormula ℕ := .var 0
    φ.IsPositive ∧ minLevel φ.symbolLength = 0 ∧
      5 ^ (k0 + 1) * φ.symbolLength < l0 * 5 ^ targetLevel φ ∧
      (φ.symbolLength : ℚ) < (l0 : ℚ) * (5 : ℚ) ^ ((minLevel φ.symbolLength : ℤ) - 1) := by
  intro φ
  have hlen : φ.symbolLength = 2 := rfl
  have hmin : minLevel φ.symbolLength = 0 := by
    rw [hlen]
    exact minLevel_eq_zero_of_lt (by rw [l0_eq]; decide)
  have htgt : targetLevel φ = k0 := by rw [targetLevel_def, hmin, Nat.zero_add]
  refine ⟨trivial, hmin, ?_, ?_⟩
  · rw [hlen, htgt, l0_eq, k0_eq]
    decide
  · rw [hmin, hlen, l0_eq]
    norm_num

/-- Equiconsistency of `starFormula` in $\mathbf{FS}$: for every positive formula `φ`,
`φ ∈ fsLogic ℕ ↔ starFormula φ ∈ fsLogic ℕ`. -/
theorem lem_main_lemma_fs {φ : IntModalFormula ℕ} (hφ : φ.IsPositive) :
    φ ∈ fsLogic ℕ ↔ starFormula φ ∈ fsLogic ℕ :=
  starFormula_mem_fsLogic_iff hφ

/-- Equiconsistency of `starFormula` in $\mathbf{MIPC}$: for every positive formula `φ`,
`φ ∈ mipcLogic ℕ ↔ starFormula φ ∈ mipcLogic ℕ`. -/
theorem lem_main_lemma_mipc {φ : IntModalFormula ℕ} (hφ : φ.IsPositive) :
    φ ∈ mipcLogic ℕ ↔ starFormula φ ∈ mipcLogic ℕ :=
  starFormula_mem_mipcLogic_iff hφ

/-- Main embedding theorem for $\mathbf{FS}$: there exists a polynomial-time computable function
(`embedToPosOneVarFS`) embedding `fsLogic ℕ` into its positive one-variable fragment
`fsPosOneVarFragment`. -/
theorem thr_main_fs :
    PolyTimeManyOneReducible encodeIntModalFormula encodePosOneVarFormula
      (fsLogic ℕ) fsPosOneVarFragment := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨embedToPosOneVarFS, computableInPolyTime_embedToPosOneVarFS, fun φ ↦ ?_⟩
  rw [mem_fsPosOneVarFragment_iff, embedToPosOneVarFS_def]
  exact (mem_fsLogic_iff_posEmbedMapFS φ).trans
    (starFormula_mem_fsLogic_iff (isPositive_posEmbedMapFS φ))

/-- Main embedding theorem for $\mathbf{MIPC}$: there exists a polynomial-time computable function
(`embedToPosOneVarMIPC`) embedding `mipcLogic ℕ` into its positive one-variable fragment
`mipcPosOneVarFragment`. -/
theorem thr_main_mipc :
    PolyTimeManyOneReducible encodeIntModalFormula encodePosOneVarFormula
      (mipcLogic ℕ) mipcPosOneVarFragment := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨embedToPosOneVarMIPC, computableInPolyTime_embedToPosOneVarMIPC, fun φ ↦ ?_⟩
  rw [mem_mipcPosOneVarFragment_iff, embedToPosOneVarMIPC_def]
  exact (mem_mipcLogic_iff_posEmbedMapMIPC φ).trans
    (starFormula_mem_mipcLogic_iff (isPositive_posEmbedMapMIPC φ))

/-- Main embedding theorem for $\mathbf{FS}$ on the full formula carrier `IntModalFormula ℕ`,
embedding `fsLogic ℕ` into `fsPosOneVarSet`. -/
theorem thr_main_fs_set :
    PolyTimeManyOneReducible encodeIntModalFormula encodeIntModalFormula
      (fsLogic ℕ) fsPosOneVarSet := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨fun φ ↦ (embedToPosOneVarFS φ).1,
      computableInPolyTime_posEmbedMapFS.comp computableInPolyTime_starFormula, fun φ ↦ ?_⟩
  dsimp only
  rw [mem_fsPosOneVarSet_iff, embedToPosOneVarFS_def]
  refine ⟨fun h ↦ ⟨isPositive_starFormula (isPositive_posEmbedMapFS φ),
      vars_starFormula_subset (posEmbedMapFS φ), ?_⟩, fun ⟨_, _, h⟩ ↦ ?_⟩
  · exact ((mem_fsLogic_iff_posEmbedMapFS φ).trans
      (starFormula_mem_fsLogic_iff (isPositive_posEmbedMapFS φ))).mp h
  · exact ((mem_fsLogic_iff_posEmbedMapFS φ).trans
      (starFormula_mem_fsLogic_iff (isPositive_posEmbedMapFS φ))).mpr h

/-- Main embedding theorem for $\mathbf{MIPC}$ on the full formula carrier `IntModalFormula ℕ`,
embedding `mipcLogic ℕ` into `mipcPosOneVarSet`. -/
theorem thr_main_mipc_set :
    PolyTimeManyOneReducible encodeIntModalFormula encodeIntModalFormula
      (mipcLogic ℕ) mipcPosOneVarSet := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨fun φ ↦ (embedToPosOneVarMIPC φ).1,
      computableInPolyTime_posEmbedMapMIPC.comp computableInPolyTime_starFormula, fun φ ↦ ?_⟩
  dsimp only
  rw [mem_mipcPosOneVarSet_iff, embedToPosOneVarMIPC_def]
  refine ⟨fun h ↦ ⟨isPositive_starFormula (isPositive_posEmbedMapMIPC φ),
      vars_starFormula_subset (posEmbedMapMIPC φ), ?_⟩, fun ⟨_, _, h⟩ ↦ ?_⟩
  · exact ((mem_mipcLogic_iff_posEmbedMapMIPC φ).trans
      (starFormula_mem_mipcLogic_iff (isPositive_posEmbedMapMIPC φ))).mp h
  · exact ((mem_mipcLogic_iff_posEmbedMapMIPC φ).trans
      (starFormula_mem_mipcLogic_iff (isPositive_posEmbedMapMIPC φ))).mpr h

private lemma computableInPolyTime_filterPosOneVar :
    ComputableInPolyTime encodeIntModalFormula encodeIntModalFormula
      (fun ψ ↦ if isPosOneVarStream (encodeIntModalFormula ψ) then ψ else .bot) := by
  have henc : ComputableInPolyTime encodeIntModalFormula (id : List Bool → List Bool)
      encodeIntModalFormula :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  exact (henc.comp computableInPolyTime_isPosOneVarStream).ite
    (computableInPolyTime_id encodeIntModalFormula)
    (computableInPolyTime_const encodeIntModalFormula encodeIntModalFormula .bot)

/-- Polynomial-time many-one equivalence between `fsLogic ℕ` and its positive one-variable
fragment `fsPosOneVarFragment`. -/
theorem cor_int_main_fs :
    PolyTimeManyOneReducible encodeIntModalFormula encodePosOneVarFormula
        (fsLogic ℕ) fsPosOneVarFragment ∧
      PolyTimeManyOneReducible encodePosOneVarFormula encodeIntModalFormula
        fsPosOneVarFragment (fsLogic ℕ) :=
  ⟨thr_main_fs, polyTimeManyOneReducible_iff.mpr
    ⟨Subtype.val, computableInPolyTime_val_posOneVarFormula, fun _ ↦ Iff.rfl⟩⟩

/-- Polynomial-time many-one equivalence between `mipcLogic ℕ` and its positive one-variable
fragment `mipcPosOneVarFragment`. -/
theorem cor_int_main_mipc :
    PolyTimeManyOneReducible encodeIntModalFormula encodePosOneVarFormula
        (mipcLogic ℕ) mipcPosOneVarFragment ∧
      PolyTimeManyOneReducible encodePosOneVarFormula encodeIntModalFormula
        mipcPosOneVarFragment (mipcLogic ℕ) :=
  ⟨thr_main_mipc, polyTimeManyOneReducible_iff.mpr
    ⟨Subtype.val, computableInPolyTime_val_posOneVarFormula, fun _ ↦ Iff.rfl⟩⟩

/-- Polynomial-time many-one equivalence between `fsLogic ℕ` and its positive one-variable
fragment `fsPosOneVarSet` on `IntModalFormula ℕ`. -/
theorem cor_int_main_fs_set :
    PolyTimeManyOneReducible encodeIntModalFormula encodeIntModalFormula
        (fsLogic ℕ) fsPosOneVarSet ∧
      PolyTimeManyOneReducible encodeIntModalFormula encodeIntModalFormula
        fsPosOneVarSet (fsLogic ℕ) := by
  refine ⟨thr_main_fs_set, polyTimeManyOneReducible_iff.mpr
    ⟨fun ψ ↦ if isPosOneVarStream (encodeIntModalFormula ψ) then ψ else .bot,
      computableInPolyTime_filterPosOneVar, fun ψ ↦ ?_⟩⟩
  dsimp only
  rw [mem_fsPosOneVarSet_iff]
  have hrec := isPosOneVarStream_encodeIntModalFormula ψ
  cases hb : isPosOneVarStream (encodeIntModalFormula ψ)
  · rw [hb] at hrec
    simp only [Bool.false_eq_true, false_iff, not_and] at hrec
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun ⟨hp, hv, _⟩ ↦ (hrec hp hv).elim, fun hbot ↦ ?_⟩
    exact (bot_not_mem_mipcLogic (fsLogic_subset_mipcLogic hbot)).elim
  · rw [hb] at hrec
    obtain ⟨hp, hv⟩ := hrec.mp rfl
    simp [hp, hv]

/-- Polynomial-time many-one equivalence between `mipcLogic ℕ` and its positive one-variable
fragment `mipcPosOneVarSet` on `IntModalFormula ℕ`. -/
theorem cor_int_main_mipc_set :
    PolyTimeManyOneReducible encodeIntModalFormula encodeIntModalFormula
        (mipcLogic ℕ) mipcPosOneVarSet ∧
      PolyTimeManyOneReducible encodeIntModalFormula encodeIntModalFormula
        mipcPosOneVarSet (mipcLogic ℕ) := by
  refine ⟨thr_main_mipc_set, polyTimeManyOneReducible_iff.mpr
    ⟨fun ψ ↦ if isPosOneVarStream (encodeIntModalFormula ψ) then ψ else .bot,
      computableInPolyTime_filterPosOneVar, fun ψ ↦ ?_⟩⟩
  dsimp only
  rw [mem_mipcPosOneVarSet_iff]
  have hrec := isPosOneVarStream_encodeIntModalFormula ψ
  cases hb : isPosOneVarStream (encodeIntModalFormula ψ)
  · rw [hb] at hrec
    simp only [Bool.false_eq_true, false_iff, not_and] at hrec
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun ⟨hp, hv, _⟩ ↦ (hrec hp hv).elim, fun hbot ↦ ?_⟩
    exact (bot_not_mem_mipcLogic hbot).elim
  · rw [hb] at hrec
    obtain ⟨hp, hv⟩ := hrec.mp rfl
    simp [hp, hv]

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `fsLogic ℕ`: `⊥ → p₀ ∈ fsLogic ℕ` and `⊥ ∉ fsLogic ℕ`. -/
theorem exists_mem_and_notMem_fsLogic :
    ∃ φ₁ φ₂ : IntModalFormula ℕ, φ₁ ∈ fsLogic ℕ ∧ φ₂ ∉ fsLogic ℕ :=
  ⟨IntModalFormula.bot.imp (.var 0), .bot, bot_imp_mem_fsLogic _,
    fun h ↦ bot_not_mem_mipcLogic (fsLogic_subset_mipcLogic h)⟩

/-- Non-vacuity witness for `mipcLogic ℕ`: `◇⊤ ∈ mipcLogic ℕ` and `⊥ ∉ mipcLogic ℕ`. -/
theorem exists_mem_and_notMem_mipcLogic :
    ∃ φ₁ φ₂ : IntModalFormula ℕ, φ₁ ∈ mipcLogic ℕ ∧ φ₂ ∉ mipcLogic ℕ :=
  ⟨(IntModalFormula.top).dia, .bot, dia_top_mem_mipcLogic, bot_not_mem_mipcLogic⟩

/-- Non-vacuity witness for `fsPosOneVarFragment`: `p₀ → p₀ ∈ fsPosOneVarFragment` and
`p₀ ∉ fsPosOneVarFragment`. -/
theorem exists_mem_and_notMem_fsPosOneVarFragment :
    ∃ ψ₁ ψ₂ : PosOneVarFormula, ψ₁ ∈ fsPosOneVarFragment ∧ ψ₂ ∉ fsPosOneVarFragment := by
  let ψ₁ : PosOneVarFormula := ⟨(IntModalFormula.var 0).imp (.var 0), by simp, by simp⟩
  let ψ₂ : PosOneVarFormula := ⟨.var 0, by simp, by simp⟩
  refine ⟨ψ₁, ψ₂, ?_, ?_⟩
  · rw [mem_fsPosOneVarFragment_iff, mem_fsLogic_iff]
    intro W Δ _ F V w x hx v hwv hv
    exact hv
  · rw [mem_fsPosOneVarFragment_iff]
    intro h
    have hnot : ¬ (IntModalFormula.var 0 ∈ mipcLogic ℕ) := fun hm ↦
      (mem_mipcLogic_iff.mp hm) Unit Unit (FSFrame.ofTotalMIPC Unit Unit)
        (FSFrame.isMIPC_ofTotalMIPC Unit Unit)
        (FSValuation.empty (FSFrame.ofTotalMIPC Unit Unit) ℕ) () () trivial
    exact hnot (fsLogic_subset_mipcLogic h)

/-- Non-vacuity witness for `mipcPosOneVarFragment`: `p₀ → p₀ ∈ mipcPosOneVarFragment` and
`p₀ ∉ mipcPosOneVarFragment`. -/
theorem exists_mem_and_notMem_mipcPosOneVarFragment :
    ∃ ψ₁ ψ₂ : PosOneVarFormula, ψ₁ ∈ mipcPosOneVarFragment ∧ ψ₂ ∉ mipcPosOneVarFragment := by
  let ψ₁ : PosOneVarFormula := ⟨(IntModalFormula.var 0).imp (.var 0), by simp, by simp⟩
  let ψ₂ : PosOneVarFormula := ⟨.var 0, by simp, by simp⟩
  refine ⟨ψ₁, ψ₂, ?_, ?_⟩
  · rw [mem_mipcPosOneVarFragment_iff, mem_mipcLogic_iff]
    intro W Δ _ F _ V w x hx v hwv hv
    exact hv
  · rw [mem_mipcPosOneVarFragment_iff, mem_mipcLogic_iff]
    intro h
    exact h Unit Unit (FSFrame.ofTotalMIPC Unit Unit) (FSFrame.isMIPC_ofTotalMIPC Unit Unit)
      (FSValuation.empty (FSFrame.ofTotalMIPC Unit Unit) ℕ) () () trivial

end Papers.arxiv_2306_15202
