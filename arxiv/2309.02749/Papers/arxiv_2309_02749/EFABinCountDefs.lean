module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mitrana, Mihaela Păun, "On the
   Degree of Extension of Some Models Defining Non-Regular Languages", arXiv:2309.02749,
   https://arxiv.org/abs/2309.02749, DOI: https://doi.org/10.4204/EPTCS.386.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2309_02749.Prelims
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Shared Binary-Counting Complement Language (`O(log n)` witness for Sections 3 and 4)

LSB-first binary counting language `langBinCount`, its non-regularity proof, format-violation
DFA `formatFailDFA6`, and adjacent-block mismatch characterization `binSucc_ne_iff_cases`,
shared between the `O(log n)` EFA theorems (Section 4, `main.tex:474-485`) and the `DNREG(log n)`
CFG theorem (Section 3, `main.tex:300-303`).

## Main definitions

* `Papers.arxiv_2309_02749.binRev`, `binSucc`, `binVal`: LSB-first binary representation.
* `Papers.arxiv_2309_02749.encBits`, `binBlockWord`, `goodBinWord`, `langBinCount`:
  the binary-counting complement language over `Fin 3` (`0`, `1`, `#`).
* `Papers.arxiv_2309_02749.IsValidBlockFormat`, `formatFailDFA6`: block-format predicate
  and 6-state DFA for format violations.

## Main results

* `binRev_succ`, `binVal_binRev`, `binRev_injective`, `binRev_length`.
* `not_isRegular_langBinCount`: `langBinCount` is not regular.
* `formatFailDFA6_accepts`: `formatFailDFA6` accepts exactly `{ w | ¬ IsValidBlockFormat w }`.
* `binSucc_ne_iff_cases`: 6-case characterization of `binSucc u ≠ v`.
-/

public section

namespace Papers.arxiv_2309_02749

/-- LSB-first binary expansion of `n` (`binRev 0 = []`, no trailing zeros). -/
def binRev : ℕ → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: binRev ((n + 1) / 2)
termination_by n => n

/-- LSB-first binary successor on bitstrings. -/
def binSucc : List Bool → List Bool
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: binSucc bs

/-- `binRev 1 = [true]`. -/
theorem binRev_one : binRev 1 = [true] := by
  simp [binRev]

/-- `binRev (n + 1) = binSucc (binRev n)` for all `n`. -/
theorem binRev_succ (n : ℕ) : binRev (n + 1) = binSucc (binRev n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [binRev, binSucc]
    | succ m =>
      rw [binRev, binRev]
      by_cases hpar : (m + 1) % 2 = 0
      · have h1 : ((m + 1 + 1) % 2 == 1) = true := by simp; omega
        have h2 : ((m + 1) % 2 == 1) = false := by simp; omega
        have hdiv : (m + 1 + 1) / 2 = (m + 1) / 2 := by omega
        rw [h1, h2, hdiv, binSucc]
      · have h1 : ((m + 1 + 1) % 2 == 1) = false := by simp; omega
        have h2 : ((m + 1) % 2 == 1) = true := by simp; omega
        have hdiv : (m + 1 + 1) / 2 = (m + 1) / 2 + 1 := by omega
        rw [h1, h2, hdiv, binSucc, ih ((m + 1) / 2) (by omega)]

/-- Decode an LSB-first bitstring back to `ℕ`. -/
def binVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * binVal bs

/-- `binVal (binRev n) = n` for all `n`. -/
theorem binVal_binRev (n : ℕ) : binVal (binRev n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [binRev, binVal]
    | succ m =>
      rw [binRev, binVal, ih ((m + 1) / 2) (by omega)]
      by_cases h : (m + 1) % 2 = 1 <;> simp [h] <;> omega

/-- `binRev` is injective. -/
theorem binRev_injective : Function.Injective binRev := by
  intro a b h
  have := congrArg binVal h
  rwa [binVal_binRev, binVal_binRev] at this

/-- Length of `binRev n` for `n ≥ 1` equals `Nat.log 2 n + 1`. -/
theorem binRev_length (n : ℕ) (hn : 1 ≤ n) : (binRev n).length = Nat.log 2 n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | m
    · omega
    · rw [binRev, List.length_cons]
      by_cases hm : m = 0
      · subst hm; simp [binRev]
      · have hdiv_pos : 1 ≤ (m + 1) / 2 := by omega
        rw [ih ((m + 1) / 2) (by omega) hdiv_pos]
        have hlog : Nat.log 2 (m + 1) = Nat.log 2 ((m + 1) / 2) + 1 := by
          rw [Nat.log_eq_iff (by omega)]
          have h1 := Nat.pow_log_le_self 2 (show (m + 1) / 2 ≠ 0 by omega)
          have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((m + 1) / 2)
          constructor <;> simp only [pow_succ] <;> omega
        omega

/-- Encode a bitstring over `Fin 3` (`0 = false`, `1 = true`, `2 = #`). -/
def encBits (bs : List Bool) : List (Fin 3) :=
  bs.map fun b ↦ if b then 1 else 0

/-- `encBits` on empty list. -/
theorem encBits_nil : encBits [] = [] := by simp [encBits]

/-- `encBits` on cons. -/
theorem encBits_cons (b : Bool) (bs : List Bool) :
    encBits (b :: bs) = (if b then 1 else 0) :: encBits bs := by simp [encBits]

/-- `encBits` on append. -/
theorem encBits_append (u v : List Bool) : encBits (u ++ v) = encBits u ++ encBits v := by
  simp [encBits]

/-- Encode a list of bit-blocks as `# b₁ # b₂ # ... # b_p #`. -/
def binBlockWord (blocks : List (List Bool)) : List (Fin 3) :=
  2 :: (blocks.map fun bs ↦ encBits bs ++ [2]).flatten

/-- Unfolding equation for `binBlockWord`. -/
theorem binBlockWord_eq (blocks : List (List Bool)) :
    binBlockWord blocks = 2 :: (blocks.map fun bs ↦ encBits bs ++ [2]).flatten := by
  simp [binBlockWord]

private lemma encBits_cons_sep_inj {u₁ u₂ : List Bool} {t₁ t₂ : List (Fin 3)}
    (h : encBits u₁ ++ 2 :: t₁ = encBits u₂ ++ 2 :: t₂) : u₁ = u₂ ∧ t₁ = t₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | cons b bs =>
      simp only [encBits, List.map_nil, List.nil_append, List.map_cons, List.cons_append,
        List.cons.injEq] at h
      cases b <;> simp at h
  | cons a as ih =>
    cases u₂ with
    | nil =>
      simp only [encBits, List.map_nil, List.nil_append, List.map_cons, List.cons_append,
        List.cons.injEq] at h
      cases a <;> simp at h
    | cons b bs =>
      simp only [encBits, List.map_cons, List.cons_append, List.cons.injEq] at h
      have hab : a = b := by cases a <;> cases b <;> simp at h ⊢
      rcases ih h.2 with ⟨rfl, rfl⟩
      exact ⟨congrArg (· :: as) hab, rfl⟩

/-- `binBlockWord` is injective on `List (List Bool)`. -/
theorem binBlockWord_injective : Function.Injective binBlockWord := by
  intro bs₁ bs₂ h
  have h' : (bs₁.map fun bs ↦ encBits bs ++ [2]).flatten =
      (bs₂.map fun bs ↦ encBits bs ++ [2]).flatten := (List.cons.inj h).2
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil => rfl
    | cons b bs₂' =>
      simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons] at h'
      have := congrArg List.length h'; simp at this
  | cons b₁ bs₁' ih =>
    cases bs₂ with
    | nil =>
      simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons] at h'
      have := congrArg List.length h'; simp at this
    | cons b₂ bs₂' =>
      simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.singleton_append] at h'
      rcases encBits_cons_sep_inj h' with ⟨rfl, htail⟩
      rw [ih (congrArg (2 :: ·) htail) htail]

/-- The valid `m`-block binary counting word `# binRev(1) # ... # binRev(m) #`. -/
def goodBinWord (m : ℕ) : List (Fin 3) :=
  binBlockWord ((List.range' 1 m).map binRev)

/-- Unfolding equation for `goodBinWord`. -/
theorem goodBinWord_eq (m : ℕ) :
    goodBinWord m = binBlockWord ((List.range' 1 m).map binRev) := by
  simp [goodBinWord]

/-- The binary-counting complement language `L_{log} = {0, 1, #}^* \ { goodBinWord m | m ≥ 1 }`. -/
def langBinCount : Language (Fin 3) :=
  { w | ∀ m ≥ 1, w ≠ goodBinWord m }

/-- Characterization of `langBinCount`. -/
theorem mem_langBinCount_iff (w : List (Fin 3)) :
    w ∈ langBinCount ↔ ∀ m ≥ 1, w ≠ goodBinWord m :=
  Iff.rfl

/-- `langBinCount` is not regular. -/
theorem not_isRegular_langBinCount : ¬ langBinCount.IsRegular := by
  rintro ⟨σ, hfin, D, hL⟩
  let u : ℕ → List (Fin 3) := fun m ↦ goodBinWord (m + 1)
  have hcard : Fintype.card σ < Fintype.card (Fin (Fintype.card σ + 1)) := by
    simp only [Fintype.card_fin]; omega
  rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card σ + 1) ↦ D.eval (u i.val))
    hcard with ⟨i, j, hij, heq⟩
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm heq.symm
      (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hij.symm))
  let suf : List (Fin 3) := encBits (binRev (i.val + 2)) ++ [2]
  have heval_suf : D.eval (u i.val ++ suf) = D.eval (u j.val ++ suf) := by
    simp only [DFA.eval, DFA.evalFrom_of_append]
    exact congrArg (D.evalFrom · suf) heq
  have happ : ∀ m bs, binBlockWord bs ++ (encBits (binRev m) ++ [2]) =
      binBlockWord (bs ++ [binRev m]) := by
    intro m bs; simp [binBlockWord, List.flatten_append]
  have hnot_mem : u i.val ++ suf ∉ langBinCount := by
    rw [mem_langBinCount_iff]; push Not
    refine ⟨i.val + 2, by omega, ?_⟩
    simp only [u, suf, goodBinWord, happ]
    congr 1
    have hcat : List.range' 1 (i.val + 2) = List.range' 1 (i.val + 1) ++ [i.val + 2] := by
      have := List.range'_concat (s := 1) (n := i.val + 1) (step := 1)
      simpa [show 1 + (i.val + 1) = i.val + 2 by omega] using this
    rw [hcat, List.map_append]; rfl
  have hmem : u j.val ++ suf ∈ langBinCount := by
    rw [mem_langBinCount_iff]
    intro m hm heq_w
    simp only [u, suf, goodBinWord, happ] at heq_w
    have hblocks := binBlockWord_injective heq_w
    have hlen := congrArg List.length hblocks
    simp only [List.length_append, List.length_map, List.length_range',
      List.length_singleton] at hlen
    have hm_eq : m = j.val + 2 := by omega
    subst hm_eq
    have hlast := congrArg (fun l : List (List Bool) ↦ l[j.val + 1]?) hblocks
    have hL_val : ((List.range' 1 (j.val + 1)).map binRev ++ [binRev (i.val + 2)])[j.val + 1]? =
        some (binRev (i.val + 2)) := by
      rw [List.getElem?_append_right (by simp)]; simp
    have hR_val : ((List.range' 1 (j.val + 2)).map binRev)[j.val + 1]? =
        some (binRev (j.val + 2)) := by
      rw [List.getElem?_eq_getElem (by simp)]
      simp only [List.getElem_map, List.getElem_range', Option.some.injEq]
      congr 1; omega
    rw [hL_val, hR_val, Option.some.injEq] at hlast
    have := binRev_injective hlast; omega
  have hiff : u i.val ++ suf ∈ D.accepts ↔ u j.val ++ suf ∈ D.accepts := by
    simp only [DFA.mem_accepts, heval_suf]
  rw [hL] at hiff
  exact hnot_mem (hiff.mpr hmem)

/-- Valid block format: starts with `# 1 #` and ends with `#`. -/
def IsValidBlockFormat (w : List (Fin 3)) : Prop :=
  ∃ blocks : List (List Bool), blocks.length ≥ 1 ∧ blocks[0]? = some [true] ∧
    w = binBlockWord blocks

/-- Characterization of `IsValidBlockFormat`. -/
theorem isValidBlockFormat_iff (w : List (Fin 3)) :
    IsValidBlockFormat w ↔
      ∃ blocks : List (List Bool), blocks.length ≥ 1 ∧ blocks[0]? = some [true] ∧
        w = binBlockWord blocks := Iff.rfl

/-- 6-state DFA accepting `{ w | ¬ IsValidBlockFormat w }`. -/
def formatFailDFA6 : DFA (Fin 3) (Fin 6) where
  start := 0
  accept := { s | s ≠ 3 }
  step s a :=
    match s.val, a.val with
    | 0, 2 => 1
    | 0, _ => 5
    | 1, 1 => 2
    | 1, _ => 5
    | 2, 2 => 3
    | 2, _ => 5
    | 3, 2 => 3
    | 3, _ => 4
    | 4, 2 => 3
    | 4, _ => 4
    | _, _ => 5

private lemma formatFailDFA6_dead (w : List (Fin 3)) : formatFailDFA6.evalFrom 5 w = 5 := by
  induction w with
  | nil => rfl
  | cons a ws ih =>
    rw [DFA.evalFrom_cons]
    have hs : formatFailDFA6.step 5 a = 5 := by fin_cases a <;> rfl
    rw [hs, ih]

private lemma formatFailDFA6_from3 (w : List (Fin 3)) :
    formatFailDFA6.evalFrom 3 w = 3 ↔ ∃ blocks : List (List Bool),
      w = (blocks.map fun bs ↦ encBits bs ++ [2]).flatten := by
  have hboth : ∀ (w : List (Fin 3)),
      (formatFailDFA6.evalFrom 3 w = 3 ↔
        ∃ blocks : List (List Bool), w = (blocks.map fun bs ↦ encBits bs ++ [2]).flatten) ∧
      (formatFailDFA6.evalFrom 4 w = 3 ↔
        ∃ (b₀ : List Bool) (blocks : List (List Bool)),
          w = encBits b₀ ++ 2 :: (blocks.map fun bs ↦ encBits bs ++ [2]).flatten) := by
    intro w
    induction w with
    | nil =>
      refine ⟨⟨fun _ ↦ ⟨[], rfl⟩, fun _ ↦ rfl⟩, ⟨(fun h ↦ by cases h), ?_⟩⟩
      rintro ⟨b₀, blocks, h⟩; have := congrArg List.length h; simp at this
    | cons a ws ih =>
      constructor
      · rw [DFA.evalFrom_cons]; fin_cases a
        · change formatFailDFA6.evalFrom 4 ws = 3 ↔ _; rw [ih.2]
          constructor
          · rintro ⟨b₀, blocks, rfl⟩; exact ⟨(false :: b₀) :: blocks, by simp [encBits]⟩
          · rintro ⟨blocks, hw⟩
            cases blocks with
            | nil => cases hw
            | cons b bs' =>
              cases b with
              | nil => simp [encBits] at hw
              | cons bit bs =>
                simp only [List.map_cons, List.flatten_cons, encBits, List.append_assoc,
                  List.cons_append, List.cons.injEq] at hw
                exact ⟨bs, bs', hw.2⟩
        · change formatFailDFA6.evalFrom 4 ws = 3 ↔ _; rw [ih.2]
          constructor
          · rintro ⟨b₀, blocks, rfl⟩; exact ⟨(true :: b₀) :: blocks, by simp [encBits]⟩
          · rintro ⟨blocks, hw⟩
            cases blocks with
            | nil => cases hw
            | cons b bs' =>
              cases b with
              | nil => simp [encBits] at hw
              | cons bit bs =>
                simp only [List.map_cons, List.flatten_cons, encBits, List.append_assoc,
                  List.cons_append, List.cons.injEq] at hw
                exact ⟨bs, bs', hw.2⟩
        · change formatFailDFA6.evalFrom 3 ws = 3 ↔ _; rw [ih.1]
          constructor
          · rintro ⟨blocks, rfl⟩; exact ⟨[] :: blocks, by simp [encBits]⟩
          · rintro ⟨blocks, hw⟩
            cases blocks with
            | nil => cases hw
            | cons b bs' =>
              cases b with
              | nil =>
                simp only [List.map_cons, List.flatten_cons, encBits, List.map_nil,
                  List.nil_append, List.singleton_append, List.cons.injEq] at hw
                exact ⟨bs', hw.2⟩
              | cons bit bs =>
                simp only [List.map_cons, List.flatten_cons, encBits, List.map_cons,
                  List.cons_append, List.cons.injEq] at hw
                cases bit <;> simp at hw
      · rw [DFA.evalFrom_cons]; fin_cases a
        · change formatFailDFA6.evalFrom 4 ws = 3 ↔ _; rw [ih.2]
          constructor
          · rintro ⟨b₀, blocks, rfl⟩; exact ⟨false :: b₀, blocks, by simp [encBits]⟩
          · rintro ⟨b₀, blocks, hw⟩
            cases b₀ with
            | nil => simp [encBits] at hw
            | cons bit bs =>
              simp only [encBits, List.map_cons, List.cons_append, List.cons.injEq] at hw
              exact ⟨bs, blocks, hw.2⟩
        · change formatFailDFA6.evalFrom 4 ws = 3 ↔ _; rw [ih.2]
          constructor
          · rintro ⟨b₀, blocks, rfl⟩; exact ⟨true :: b₀, blocks, by simp [encBits]⟩
          · rintro ⟨b₀, blocks, hw⟩
            cases b₀ with
            | nil => simp [encBits] at hw
            | cons bit bs =>
              simp only [encBits, List.map_cons, List.cons_append, List.cons.injEq] at hw
              exact ⟨bs, blocks, hw.2⟩
        · change formatFailDFA6.evalFrom 3 ws = 3 ↔ _; rw [ih.1]
          constructor
          · rintro ⟨blocks, rfl⟩; exact ⟨[], blocks, rfl⟩
          · rintro ⟨b₀, blocks, hw⟩
            cases b₀ with
            | nil => exact ⟨blocks, (List.cons.inj hw).2⟩
            | cons bit bs =>
              simp only [encBits, List.map_cons, List.cons_append, List.cons.injEq] at hw
              cases bit <;> simp at hw
  exact (hboth w).1

/-- `formatFailDFA6` accepts exactly the words failing `IsValidBlockFormat`. -/
theorem formatFailDFA6_accepts : formatFailDFA6.accepts = { w | ¬ IsValidBlockFormat w } := by
  ext w
  rw [DFA.mem_accepts, DFA.eval]
  change formatFailDFA6.evalFrom 0 w ≠ 3 ↔ ¬ IsValidBlockFormat w
  rw [not_iff_not]
  constructor
  · intro h
    cases w with
    | nil => cases h
    | cons a₁ w₁ =>
      rw [DFA.evalFrom_cons] at h
      fin_cases a₁ <;> dsimp only at h ⊢
      · change formatFailDFA6.evalFrom 5 w₁ = 3 at h; rw [formatFailDFA6_dead] at h; cases h
      · change formatFailDFA6.evalFrom 5 w₁ = 3 at h; rw [formatFailDFA6_dead] at h; cases h
      · change formatFailDFA6.evalFrom 1 w₁ = 3 at h
        cases w₁ with
        | nil => cases h
        | cons a₂ w₂ =>
          rw [DFA.evalFrom_cons] at h
          fin_cases a₂ <;> dsimp only at h ⊢
          · change formatFailDFA6.evalFrom 5 w₂ = 3 at h; rw [formatFailDFA6_dead] at h; cases h
          · change formatFailDFA6.evalFrom 2 w₂ = 3 at h
            cases w₂ with
            | nil => cases h
            | cons a₃ w₃ =>
              rw [DFA.evalFrom_cons] at h
              fin_cases a₃ <;> dsimp only at h ⊢
              · change formatFailDFA6.evalFrom 5 w₃ = 3 at h
                rw [formatFailDFA6_dead] at h; cases h
              · change formatFailDFA6.evalFrom 5 w₃ = 3 at h
                rw [formatFailDFA6_dead] at h; cases h
              · change formatFailDFA6.evalFrom 3 w₃ = 3 at h
                rcases (formatFailDFA6_from3 w₃).mp h with ⟨blocks, rfl⟩
                exact ⟨[true] :: blocks, by simp, rfl, by simp [binBlockWord, encBits]⟩
          · change formatFailDFA6.evalFrom 5 w₂ = 3 at h; rw [formatFailDFA6_dead] at h; cases h
  · rintro ⟨blocks, hlen, h0, rfl⟩
    cases blocks with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
      subst h0
      simp only [binBlockWord, List.map_cons, List.flatten_cons, encBits, List.map_nil,
        List.cons_append, List.nil_append, ↓reduceIte]
      rw [DFA.evalFrom_cons, show formatFailDFA6.step 0 2 = 1 from rfl,
        DFA.evalFrom_cons, show formatFailDFA6.step 1 1 = 2 from rfl,
        DFA.evalFrom_cons, show formatFailDFA6.step 2 2 = 3 from rfl]
      exact (formatFailDFA6_from3 _).mpr ⟨bs, rfl⟩

/-- Characterize `binSucc u ≠ v` in terms of index/carry witnesses suitable for 1-counter EFAs
and linear-stack CFGs. -/
theorem binSucc_ne_iff_cases (u v : List Bool) :
    binSucc u ≠ v ↔
      (∃ (p u_rem v_rem : List Bool) (bu bv : Bool),
        u = p ++ bu :: u_rem ∧ v.length > p.length ∧
        v.drop p.length = bv :: v_rem ∧ bv ≠ xor bu (p.all id)) ∨
      v.length < u.length ∨
      (u.all id = true ∧ v.length = u.length) ∨
      (u.all id = false ∧ u.length < v.length) ∨
      (u.all id = true ∧ (∃ v_rem, v.drop u.length = false :: v_rem)) ∨
      (u.all id = true ∧ u.length + 1 < v.length) := by
  have hlen_succ : ∀ xs : List Bool,
      (binSucc xs).length = if xs.all id then xs.length + 1 else xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons b bs ih =>
      cases b with
      | false => simp [binSucc]
      | true => simp [binSucc, ih]; split_ifs <;> omega
  have hget_succ : ∀ (xs : List Bool) (t : ℕ) (ht : t < xs.length),
      (binSucc xs)[t]'(by rw [hlen_succ]; split_ifs <;> omega) =
        xor xs[t] ((xs.take t).all id) := by
    intro xs; induction xs with
    | nil => intro t ht; cases ht
    | cons b bs ih =>
      intro t ht
      cases t with
      | zero => cases b <;> simp [binSucc]
      | succ t' =>
        cases b with
        | false => simp [binSucc]
        | true =>
          simp only [binSucc, List.getElem_cons_succ, List.take_succ_cons, List.all_cons, id_eq,
            Bool.true_and]
          exact ih t' (by simp at ht; omega)
  have hlast_succ : ∀ (xs : List Bool), xs.all id = true →
      binSucc xs = List.replicate xs.length false ++ [true] := by
    intro xs hall; induction xs with
    | nil => rfl
    | cons b bs ih =>
      cases b with
      | false => simp at hall
      | true =>
        simp only [List.all_cons, id_eq, Bool.true_and] at hall
        simp [binSucc, ih hall, List.replicate_succ]
  constructor
  · intro hne
    by_cases hlt : v.length < u.length
    · exact Or.inr (Or.inl hlt)
    · by_cases hall : u.all id = true
      · by_cases heq_len : v.length = u.length
        · exact Or.inr (Or.inr (Or.inl ⟨hall, heq_len⟩))
        · by_cases hgt1 : u.length + 1 < v.length
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hall, hgt1⟩))))
          · have hv_len : v.length = u.length + 1 := by omega
            have hsucc_eq := hlast_succ u hall
            have hsucc_len : (binSucc u).length = v.length := by rw [hsucc_eq]; simp [hv_len]
            have hex_diff : ∃ t : ℕ, ∃ ht : t < v.length,
                (binSucc u)[t]'(hsucc_len ▸ ht) ≠ v[t] := by
              by_contra hall_eq; push Not at hall_eq
              exact hne (List.ext_getElem hsucc_len fun t _ ht2 ↦ hall_eq t ht2)
            rcases hex_diff with ⟨t, ht, hdiff⟩
            by_cases htu : t < u.length
            · left
              refine ⟨u.take t, u.drop (t + 1), v.drop (t + 1), u[t], v[t], ?_, ?_, ?_, ?_⟩
              · rw [← List.drop_eq_getElem_cons htu, List.take_append_drop]
              · simp [Nat.min_eq_left (le_of_lt htu)]; omega
              · rw [List.length_take_of_le (le_of_lt htu), List.drop_eq_getElem_cons ht]
              · rw [← hget_succ u t htu]; exact Ne.symm hdiff
            · have hteq : t = u.length := by omega
              subst hteq
              have hb_true : (binSucc u)[u.length]'(by rw [hsucc_eq]; simp) = true := by
                simp [hsucc_eq]
              have hv_false : v[u.length] = false := by
                cases hvb : v[u.length]
                · rfl
                · rw [hb_true, hvb] at hdiff; exact absurd rfl hdiff
              refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hall, v.drop (u.length + 1), ?_⟩))))
              rw [List.drop_eq_getElem_cons ht, hv_false]
      · have hfalse : u.all id = false := Bool.eq_false_iff.mpr hall
        by_cases hgt : u.length < v.length
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hfalse, hgt⟩)))
        · have hv_len : v.length = u.length := by omega
          have hsucc_len : (binSucc u).length = v.length := by
            rw [hlen_succ, hfalse]; simp [hv_len]
          have hex_diff : ∃ t : ℕ, ∃ ht : t < v.length,
              (binSucc u)[t]'(hsucc_len ▸ ht) ≠ v[t] := by
            by_contra hall_eq; push Not at hall_eq
            exact hne (List.ext_getElem hsucc_len fun t _ ht2 ↦ hall_eq t ht2)
          rcases hex_diff with ⟨t, ht, hdiff⟩
          have htu : t < u.length := by omega
          left
          refine ⟨u.take t, u.drop (t + 1), v.drop (t + 1), u[t], v[t], ?_, ?_, ?_, ?_⟩
          · rw [← List.drop_eq_getElem_cons htu, List.take_append_drop]
          · simp [Nat.min_eq_left (le_of_lt htu)]; omega
          · rw [List.length_take_of_le (le_of_lt htu), List.drop_eq_getElem_cons ht]
          · rw [← hget_succ u t htu]; exact Ne.symm hdiff
  · intro hcases heq
    subst heq
    rcases hcases with
      ⟨p, u_rem, v_rem, bu, bv, hu, _, hdrop, hne⟩ | hlt | ⟨hall, hlen⟩ | ⟨hfalse, hgt⟩ |
        ⟨hall, v_rem, hdrop⟩ | ⟨hall, hgt⟩
    · have htu : p.length < u.length := by rw [hu]; simp
      have htake : u.take p.length = p := by rw [hu, List.take_left]
      have hu_get : u[p.length] = bu := by simp [hu]
      have hdrop_eq : (binSucc u).drop p.length =
          (binSucc u)[p.length]'(by rw [hlen_succ]; split_ifs <;> omega) ::
            (binSucc u).drop (p.length + 1) := List.drop_eq_getElem_cons _
      rw [hdrop_eq, List.cons.injEq] at hdrop
      have hbv := hdrop.1.symm
      rw [hget_succ u p.length htu, hu_get, htake] at hbv
      exact hne hbv
    · rw [hlen_succ] at hlt; split_ifs at hlt <;> omega
    · rw [hlen_succ, hall] at hlen; simp at hlen
    · rw [hlen_succ, hfalse] at hgt; simp at hgt
    · rw [hlast_succ u hall] at hdrop; simp at hdrop
    · rw [hlen_succ, hall] at hgt; simp at hgt

end Papers.arxiv_2309_02749
