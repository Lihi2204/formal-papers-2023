module

public import Papers.arxiv_2306_15202.Hierarchy
public import Papers.arxiv_2306_15202.PolyTimePos

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Computability of the Single-Variable Translation `starFormula`

Polynomial-time computability of `starFormula` on `encodeIntModalFormula` via `ArrayMachine`
combinators (`streamSymbolLen`, unary `minLevel`/`targetLevelStream`, `streamVarRank`,
`formulaA`/`formulaB` expansion, `starStreamRewrite`). Formalizes `\label{lem:main-lemma-2}`
(`main.tex`, lines 698–721, `arXiv:2306.15202v1`, CC0 1.0).

## Main declarations
- `nthUnaryToken_flatMap`, `computableInPolyTime_nthUnaryToken`, `streamSymbolLen`,
  `targetLevelStream`, `lastVarPos`, `streamVarRank`, `starStreamStep`, `starStreamRewrite`,
  `computableInPolyTime_minLevel`, `computableInPolyTime_gridDecode`,
  `computableInPolyTime_levelFormulaBits`, `computableInPolyTime_starStreamRewrite`,
  `computableInPolyTime_starFormula`.

## Source correspondence
- `main.tex` (`\label{lem:main-lemma-2}`, lines 698–721):
  `computableInPolyTime_starFormula`.

## Formalization Notes
- The statement of `\label{lem:main-lemma-2}` (polynomial-time computability of
  `starFormula`) holds unconditionally (`computableInPolyTime_starFormula`); as documented in
  `Hierarchy` and `README.md#formalization-notes`, the intermediate proof inequality
  $l_0 \cdot 5^{k_\varphi - 1} \le |\varphi|$ in `main.tex` (lines 706–711) requires
  $l_0 \le |\varphi|$ (while `symbolLength_starFormula_lt` gives the unconditional quadratic bound).
-/

@[expose] public section
namespace Papers.arxiv_2306_15202
open Computability PaperLib.IntuitionisticModal

/-! ### Local `ArrayMachine` helpers and unary token encoding -/
private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma pconstB {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (b : List Bool) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun _ ↦ b) :=
  computableInPolyTime_const ea (id : List Bool → List Bool) b
private lemma pconstN {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (n : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun _ ↦ n) := computableInPolyTime_const ea unaryUnit n
private lemma pappend {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f) (hg : ComputableInPolyTime ea
      (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma computableInPolyTime_min_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ min p.1 p.2) :=
  (ComputableInPolyTime.ite computableInPolyTime_le_unary pfst psnd).of_eq fun ⟨a, b⟩ ↦ by
    dsimp only; by_cases h : a ≤ b
    · simp [decide_eq_true h, Nat.min_eq_left h]
    · simp [decide_eq_false h, Nat.min_eq_right (Nat.le_of_not_ge h)]
private lemma list_getD_append_left {α : Type*} (A B : List α) (d : α) {i : ℕ}
    (hi : i < A.length) : (A ++ B).getD i d = A.getD i d := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi,
    List.getElem_append_left hi]
private lemma list_getD_append_right {α : Type*} (A B : List α) (d : α) (k : ℕ) :
    (A ++ B).getD (A.length + k) d = B.getD k d := by
  by_cases hk : k < B.length
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hk,
      List.getElem_append_right (Nat.le_add_right _ _)]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
private lemma list_all_congr {α : Type*} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.all p = l.all q := by
  induction l with | nil => rfl | cons x _ ih =>
    simp [List.all_cons, h x List.mem_cons_self, ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)]
private lemma list_range_add (m n : ℕ) :
    List.range (m + n) = List.range m ++ (List.range n).map (m + ·) := by
  induction n with | zero => simp | succ n ih =>
    rw [Nat.add_succ, List.range_succ, List.range_succ, ih, List.map_append, List.map_singleton,
      List.append_assoc]
private lemma length_filter_range_lt {N k : ℕ} (hk : k ≤ N) :
    ((List.range N).filter fun t ↦ decide (t < k)).length = k := by
  induction N with | zero => simp [show k = 0 by omega] | succ N ih =>
    by_cases h : k ≤ N
    · simp [List.range_succ, List.filter_append, show decide (N < k) = false by simp; omega, ih h]
    · obtain rfl : k = N + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]
private lemma blockCode_ne_of_ne {i j : Fin 10} (h : i ≠ j) : blockCode i ≠ blockCode j :=
  fun heq ↦ h (blockCode_injective heq)
private lemma blockCode_ne_of_le_five {k j : Fin 10} (hk : k.val ≤ 5) (hj : 6 ≤ j.val) :
    blockCode k ≠ blockCode j := blockCode_ne_of_ne fun h ↦ by subst h; omega
private lemma encodeUnaryNat_getD_lt {a t : ℕ} {B : List Bool} (ht : t < a) :
    (encodeUnaryNat a ++ B).getD t false = true := by
  rw [list_getD_append_left _ _ _ (by simp; omega), encodeUnaryNat_def,
    list_getD_append_left _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_replicate]
private lemma encodeUnaryNat_getD_eq (a : ℕ) (B : List Bool) :
    (encodeUnaryNat a ++ B).getD a false = false := by
  rw [list_getD_append_left _ _ _ (by simp), encodeUnaryNat_def]
  conv_lhs => arg 2; rw [← Nat.add_zero a, ← List.length_replicate (n := a) (a := true)]
  rw [list_getD_append_right]; rfl
private lemma falseCount_encodeUnaryNat_le (a : ℕ) (B : List Bool) {t : ℕ} (ht : t ≤ a) :
    ((List.range t).filter fun s ↦ !((encodeUnaryNat a ++ B).getD s false)).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  exact fun s hs ↦ by rw [List.mem_range] at hs; rw [encodeUnaryNat_getD_lt (by omega)]; decide
private lemma falseCount_encodeUnaryNat_add (a : ℕ) (B : List Bool) (t' : ℕ) :
    ((List.range ((encodeUnaryNat a).length + t')).filter fun s ↦
        !((encodeUnaryNat a ++ B).getD s false)).length =
      1 + ((List.range t').filter fun s ↦ !(B.getD s false)).length := by
  rw [list_range_add, List.filter_append, List.length_append, List.filter_map, List.length_map,
    show ((List.range (encodeUnaryNat a).length).filter fun s ↦ !((encodeUnaryNat a ++ B).getD s
      false)).length = 1 by rw [length_encodeUnaryNat, List.range_succ, List.filter_append,
        List.length_append, falseCount_encodeUnaryNat_le a B le_rfl, Nat.zero_add, List.filter_cons,
        encodeUnaryNat_getD_eq, Bool.not_false, ite_eq_left rfl, List.filter_nil,
        List.length_singleton], show (List.range t').filter ((fun s ↦ !((encodeUnaryNat a ++
          B).getD s false)) ∘ fun x ↦ (encodeUnaryNat a).length + x) = (List.range t').filter
          fun s ↦ !(B.getD s false) from List.filter_congr fun s _ ↦ by
            simp only [Function.comp_apply, list_getD_append_right]]
private lemma falseCount_encodeUnaryNat_total (xs : List ℕ) :
    ((List.range (xs.flatMap encodeUnaryNat).length).filter fun s ↦
      !((xs.flatMap encodeUnaryNat).getD s false)).length = xs.length := by
  induction xs with | nil => simp | cons _ _ ih =>
    rw [List.flatMap_cons, List.length_append, falseCount_encodeUnaryNat_add, ih, List.length_cons]
    omega
private lemma nthUnaryToken_cons (a r : ℕ) (B : List Bool) :
    nthUnaryToken (encodeUnaryNat a ++ B) r = if r = 0 then a else nthUnaryToken B (r - 1) := by
  cases r with
  | zero => simp [nthUnaryToken_encodeUnaryNat_zero]
  | succ r => simp [nthUnaryToken_encodeUnaryNat_succ]
/-- Reading token `r` from `xs.flatMap encodeUnaryNat` recovers `xs.getD r 0`. -/
theorem nthUnaryToken_flatMap (xs : List ℕ) (r : ℕ) :
    nthUnaryToken (xs.flatMap encodeUnaryNat) r = xs.getD r 0 := by
  induction xs generalizing r with
  | nil => simp [nthUnaryToken_def]
  | cons a tl ih =>
    rw [List.flatMap_cons, nthUnaryToken_cons]; cases r with | zero => rfl | succ r => exact ih r
/-- Reading `nthUnaryToken L r` is polynomial-time computable. -/
theorem computableInPolyTime_nthUnaryToken :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ nthUnaryToken p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  let encT := encodeProdList enc unaryUnit
  have hbound : ComputableInPolyTime enc unaryUnit (fun p : List Bool × ℕ ↦ p.1.length) :=
    pfst.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hL : ComputableInPolyTime encT (id : List Bool → List Bool)
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  exact (hbound.count_lt ((((hL.prodMk psnd).comp computableInPolyTime_falseBefore).prodMk
    (pfst.comp psnd)).comp computableInPolyTime_eq_unary |>.and
      (computableInPolyTime_list_getD hL psnd))).of_eq fun ⟨_, _⟩ ↦ rfl

/-! ### Step 1: Streaming symbol length `streamSymbolLen` -/
/-- Number of non-`varEndCode` 4-bit blocks in `L : List Bool`, matching `φ.symbolLength` on
encoded formulas `encodeIntModalFormula φ`. -/
def streamSymbolLen (L : List Bool) : ℕ :=
  ((List.range (numBlocks L)).filter fun i ↦ !(blockEqCode L i varEndCode)).length
lemma streamSymbolLen_def (L : List Bool) : streamSymbolLen L =
    ((List.range (numBlocks L)).filter fun i ↦ !(blockEqCode L i varEndCode)).length := rfl
private lemma blockEqCode_append_left {A B c : List Bool} {i : ℕ} (hi : 4 * i + 4 ≤ A.length) :
    blockEqCode (A ++ B) i c = blockEqCode A i c := by
  simp only [blockEqCode_def, List.length_append, hi, show 4 * i + 4 ≤ A.length + B.length by omega,
    decide_true, Bool.true_and]; cases decide (c.length = 4)
  · simp
  · simp only [Bool.true_and]; exact list_all_congr fun t ht ↦ by
      rw [List.mem_range] at ht; rw [list_getD_append_left A B false (by omega)]
private lemma blockEqCode_append_right {A B c : List Bool} {m j : ℕ} (hA : A.length = 4 * m) :
    blockEqCode (A ++ B) (m + j) c = blockEqCode B j c := by
  simp only [blockEqCode_def, List.length_append, hA, show decide (4 * (m + j) + 4 ≤ 4 * m +
    B.length) = decide (4 * j + 4 ≤ B.length) by simp only [decide_eq_decide]; omega]
  cases decide (4 * j + 4 ≤ B.length) && decide (c.length = 4)
  · simp
  · simp only [Bool.true_and]; exact list_all_congr fun t _ ↦ by
      rw [show 4 * (m + j) + t = A.length + (4 * j + t) by omega, list_getD_append_right]
private lemma streamSymbolLen_append {A B : List Bool} (hA : A.length % 4 = 0)
    (hB : B.length % 4 = 0) : streamSymbolLen (A ++ B) = streamSymbolLen A + streamSymbolLen B := by
  have hm : A.length = 4 * numBlocks A := by rw [numBlocks_def]; omega
  rw [streamSymbolLen_def, show numBlocks (A ++ B) = numBlocks A + numBlocks B by
    rw [numBlocks_def, numBlocks_def, numBlocks_def, List.length_append]; omega, list_range_add,
    List.filter_append, List.length_append, List.filter_map, List.length_map, streamSymbolLen_def,
    streamSymbolLen_def]; congr 1
  · congr 1; exact List.filter_congr fun i hi ↦ by
      rw [List.mem_range, numBlocks_def] at hi; rw [blockEqCode_append_left (by omega)]
  · congr 1; exact List.filter_congr fun j _ ↦ by
      simp only [Function.comp_apply, blockEqCode_append_right hm]
private lemma streamSymbolLen_blockCode (k : Fin 10) :
    streamSymbolLen (blockCode k) = if k = 7 then 0 else 1 := by
  have hblk : blockEqCode (blockCode k) 0 varEndCode = decide (k = 7) := by
    rw [← blockCode_seven]
    have heq := blockEqCode_append_eq (A := []) (B := blockCode k) (C := []) (c := blockCode 7)
      (i := 0) rfl (length_blockCode k) (length_blockCode 7)
    simpa only [List.nil_append, List.append_nil, blockCode_inj] using heq
  rw [streamSymbolLen_def, show numBlocks (blockCode k) = 1 by rw [numBlocks_def, length_blockCode],
    List.range_one, List.filter_cons, List.filter_nil, hblk]; by_cases h : k = 7 <;> simp [h]
private lemma streamSymbolLen_encodeVarBits (p : ℕ) :
    streamSymbolLen (encodeVarBits p) = (Nat.size p).max 1 := by
  by_cases hp : p = 0
  · subst hp; rw [encodeVarBits_zero, Nat.size_zero, ← blockCode_eight, streamSymbolLen_blockCode]
    decide
  · rw [encodeVarBits_of_ne_zero hp, show p.size.max 1 = p.size from Nat.max_eq_left
      (Nat.size_pos.mpr (Nat.pos_of_ne_zero hp)), ← Nat.size_eq_bits_len]; generalize p.bits = bs
    induction bs with
    | nil => simp [streamSymbolLen_def, numBlocks_def]
    | cons b tl ih =>
      have htl : (tl.flatMap (fun b ↦ if b then bit1Code else bit0Code)).length % 4 = 0 := by
        clear ih; induction tl with | nil => simp | cons b' _ _ =>
          rw [List.flatMap_cons, List.length_append]
          have : (if b' then bit1Code else bit0Code).length = 4 := by cases b' <;> rfl
          omega
      have : (if b then bit1Code else bit0Code).length = 4 := by cases b <;> rfl
      have hsym : streamSymbolLen (if b then bit1Code else bit0Code) = 1 := by
        cases b <;> [simp [← blockCode_eight, streamSymbolLen_blockCode];
          simp [← blockCode_nine, streamSymbolLen_blockCode]]
      rw [List.flatMap_cons, streamSymbolLen_append (by omega) htl, hsym, ih, List.length_cons]
      omega
private lemma streamSymbolLen_binary {k : Fin 10} (hk : k ≠ 7) {a b : IntModalFormula ℕ}
    (iha : streamSymbolLen (encodeIntModalFormula a) = a.symbolLength)
    (ihb : streamSymbolLen (encodeIntModalFormula b) = b.symbolLength) :
    streamSymbolLen (blockCode k ++ encodeIntModalFormula a ++ encodeIntModalFormula b) =
      a.symbolLength + b.symbolLength + 1 := by
  rw [streamSymbolLen_append (by rw [List.length_append, length_blockCode]; have :=
      length_encodeIntModalFormula_mod_four a; omega) (length_encodeIntModalFormula_mod_four b),
    streamSymbolLen_append (by rw [length_blockCode]) (length_encodeIntModalFormula_mod_four a),
    streamSymbolLen_blockCode, ite_eq_right hk, iha, ihb]; omega
private lemma streamSymbolLen_unary {k : Fin 10} (hk : k ≠ 7) {a : IntModalFormula ℕ}
    (iha : streamSymbolLen (encodeIntModalFormula a) = a.symbolLength) :
    streamSymbolLen (blockCode k ++ encodeIntModalFormula a) = a.symbolLength + 1 := by
  rw [streamSymbolLen_append (by rw [length_blockCode]) (length_encodeIntModalFormula_mod_four a),
    streamSymbolLen_blockCode, ite_eq_right hk, iha]; omega
/-- On any encoded formula `encodeIntModalFormula φ`, `streamSymbolLen` computes
`φ.symbolLength`. -/
@[simp, grind =] theorem streamSymbolLen_encodeIntModalFormula (φ : IntModalFormula ℕ) :
    streamSymbolLen (encodeIntModalFormula φ) = φ.symbolLength := by
  induction φ with
  | var p =>
    rw [encodeIntModalFormula_var, encodeVar_def, ← blockCode_six, ← blockCode_seven,
      streamSymbolLen_append (by rw [List.length_append, length_blockCode]; have :=
        length_encodeVarBits_mod_four p; omega) (by rw [length_blockCode]),
      streamSymbolLen_append (by rw [length_blockCode]) (length_encodeVarBits_mod_four p),
      streamSymbolLen_blockCode, streamSymbolLen_blockCode, streamSymbolLen_encodeVarBits,
      IntModalFormula.symbolLength_var]; simp
  | bot => rw [encodeIntModalFormula_bot, ← blockCode_zero, streamSymbolLen_blockCode]; rfl
  | and _ _ iha ihb =>
    rw [encodeIntModalFormula_and, ← blockCode_one, IntModalFormula.symbolLength_and]
    exact streamSymbolLen_binary (by decide) iha ihb
  | or _ _ iha ihb =>
    rw [encodeIntModalFormula_or, ← blockCode_two, IntModalFormula.symbolLength_or]
    exact streamSymbolLen_binary (by decide) iha ihb
  | imp _ _ iha ihb =>
    rw [encodeIntModalFormula_imp, ← blockCode_three, IntModalFormula.symbolLength_imp]
    exact streamSymbolLen_binary (by decide) iha ihb
  | dia _ iha =>
    rw [encodeIntModalFormula_dia, ← blockCode_four, IntModalFormula.symbolLength_dia]
    exact streamSymbolLen_unary (by decide) iha
  | box _ iha =>
    rw [encodeIntModalFormula_box, ← blockCode_five, IntModalFormula.symbolLength_box]
    exact streamSymbolLen_unary (by decide) iha
/-- Computing `streamSymbolLen L` in unary is polynomial-time computable. -/
theorem computableInPolyTime_streamSymbolLen :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit streamSymbolLen :=
  (computableInPolyTime_numBlocks.count_lt
    (computableInPolyTime_blockEqCode varEndCode).not).of_eq fun _ ↦ rfl

/-! ### Step 2: Unary computation of `minLevel` and `targetLevelStream` -/
private def minLevelInit (n : ℕ) : List Bool := encodeUnaryNat 0 ++ encodeUnaryNat (min l0 (n + 1))
private def minLevelStep (p : (ℕ × ℕ) × List Bool) : List Bool :=
  let n := p.1.1; let s := p.2
  if decide (nthUnaryToken s 1 ≤ n) then
    encodeUnaryNat (nthUnaryToken s 0 + 1) ++ encodeUnaryNat (min (5 * nthUnaryToken s 1) (n + 1))
  else s
private lemma minLevel_iter_eq (n j : ℕ) : iterUnary minLevelStep minLevelInit n j =
    encodeUnaryNat (min j (minLevel n)) ++
      encodeUnaryNat (min (l0 * 5 ^ min j (minLevel n)) (n + 1)) := by
  induction j with
  | zero => simp [iterUnary_zero, minLevelInit]
  | succ j ih =>
    rw [iterUnary_succ]; dsimp only [minLevelStep]; rw [ih]
    have h0 : nthUnaryToken (encodeUnaryNat (min j (minLevel n)) ++ encodeUnaryNat
        (min (l0 * 5 ^ min j (minLevel n)) (n + 1))) 0 = min j (minLevel n) := by
      rw [nthUnaryToken_cons]; rfl
    have h1 : nthUnaryToken (encodeUnaryNat (min j (minLevel n)) ++ encodeUnaryNat
        (min (l0 * 5 ^ min j (minLevel n)) (n + 1))) 1 =
        min (l0 * 5 ^ min j (minLevel n)) (n + 1) := by
      rw [nthUnaryToken_cons, ite_eq_right (by decide), show (1 - 1 : ℕ) = 0 from rfl,
        ← List.append_nil (encodeUnaryNat _), nthUnaryToken_cons]; rfl
    rw [h0, h1]; by_cases hj : j < minLevel n
    · rw [Nat.min_eq_left hj.le, Nat.min_eq_left hj, Nat.min_eq_left ((minLevel_least n j hj).trans
        (Nat.le_succ n)), decide_eq_true (minLevel_least n j hj), ite_eq_left rfl,
        show 5 * (l0 * 5 ^ j) = l0 * 5 ^ (j + 1) by rw [pow_succ']; ring]
    · have hm : minLevel n ≤ j := Nat.le_of_not_lt hj
      have hmin1 : min j (minLevel n) = minLevel n := Nat.min_eq_right hm
      have hmin2 : min (j + 1) (minLevel n) = minLevel n := Nat.min_eq_right (by omega)
      have hcur : min (l0 * 5 ^ minLevel n) (n + 1) = n + 1 := Nat.min_eq_right (minLevel_spec n)
      rw [hmin1, hmin2, hcur, decide_eq_false (by omega), ite_eq_right (by decide)]
/-- Computing `minLevel : ℕ → ℕ` in unary is polynomial-time computable. -/
theorem computableInPolyTime_minLevel : ComputableInPolyTime unaryUnit unaryUnit minLevel := by
  have hinit : ComputableInPolyTime unaryUnit (id : List Bool → List Bool) minLevelInit :=
    pappend (pconstB (encodeUnaryNat 0)) (((pconstN l0).prodMk
      computableInPolyTime_succ_unary).comp computableInPolyTime_min_unary |>.comp
        computableInPolyTime_encodeUnaryNat)
  let encS := encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
  have hn : ComputableInPolyTime encS unaryUnit (fun p : (ℕ × ℕ) × List Bool ↦ p.1.1) :=
    pfst.comp pfst
  have hcur := (psnd.prodMk (pconstN 1) : ComputableInPolyTime encS _ _).comp
    computableInPolyTime_nthUnaryToken
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) minLevelStep :=
    (ComputableInPolyTime.ite ((hcur.prodMk hn).comp computableInPolyTime_le_unary) (pappend
      (((psnd.prodMk (pconstN 0) : ComputableInPolyTime encS _ _).comp
        computableInPolyTime_nthUnaryToken |>.comp computableInPolyTime_succ_unary).comp
        computableInPolyTime_encodeUnaryNat) ((((((pconstN 5).prodMk hcur).comp
          computableInPolyTime_mul_unary).prodMk (hn.comp computableInPolyTime_succ_unary)).comp
            computableInPolyTime_min_unary).comp computableInPolyTime_encodeUnaryNat)) psnd).of_eq
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary hinit hstep
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 3) fun n j _ ↦ by
      rw [minLevel_iter_eq n j, List.length_append, length_encodeUnaryNat, length_encodeUnaryNat,
        length_unaryUnit]
      have := (Nat.min_le_right j (minLevel n)).trans (minLevel_le n)
      have := Nat.min_le_right (l0 * 5 ^ min j (minLevel n)) (n + 1)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
  refine ((hiter.prodMk (pconstN 0)).comp computableInPolyTime_nthUnaryToken).of_eq fun n ↦ ?_
  simp only [Function.comp_apply, id_eq]
  rw [minLevel_iter_eq n n, nthUnaryToken_cons, Nat.min_eq_right (minLevel_le n)]; rfl
/-- Target hierarchy level computed directly from a binary formula stream `L`. -/
def targetLevelStream (L : List Bool) : ℕ := minLevel (streamSymbolLen L) + k0
lemma targetLevelStream_def (L : List Bool) :
    targetLevelStream L = minLevel (streamSymbolLen L) + k0 := rfl
/-- On `encodeIntModalFormula φ`, `targetLevelStream` agrees with `targetLevel φ`. -/
@[simp, grind =] theorem targetLevelStream_encodeIntModalFormula (φ : IntModalFormula ℕ) :
    targetLevelStream (encodeIntModalFormula φ) = targetLevel φ := by
  rw [targetLevelStream_def, streamSymbolLen_encodeIntModalFormula, targetLevel_def]
/-- Computing `targetLevelStream` from a formula bit-stream is polynomial-time computable. -/
theorem computableInPolyTime_targetLevelStream :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit targetLevelStream :=
  (((computableInPolyTime_streamSymbolLen.comp computableInPolyTime_minLevel).prodMk
    (pconstN k0)).comp computableInPolyTime_add_unary).of_eq fun _ ↦ rfl

/-! ### Step 3: Streaming 1-based variable ranking `streamVarRank` -/
/-- Block index of the rightmost occurrence in `L` of the variable at block `i`. -/
def lastVarPos (L : List Bool) (i : ℕ) : ℕ :=
  ((List.range (numBlocks L)).filter fun t ↦ !((List.range (t + 1)).any fun j ↦
    decide (i ≤ j) && isLastVarOcc L j && sameVarBlock L i j)).length
lemma lastVarPos_def (L : List Bool) (i : ℕ) : lastVarPos L i =
    ((List.range (numBlocks L)).filter fun t ↦ !((List.range (t + 1)).any fun j ↦
      decide (i ≤ j) && isLastVarOcc L j && sameVarBlock L i j)).length := rfl
/-- `1`-based rank in `L` of the variable starting at `varHeadCode` block `i` (matching
`List.dedup` ordering). -/
def streamVarRank (L : List Bool) (i : ℕ) : ℕ :=
  ((List.range (lastVarPos L i)).filter fun j ↦ isLastVarOcc L j).length + 1
lemma streamVarRank_def (L : List Bool) (i : ℕ) : streamVarRank L i =
    ((List.range (lastVarPos L i)).filter fun j ↦ isLastVarOcc L j).length + 1 := rfl
private def varOccPairs : IntModalFormula ℕ → ℕ → List (ℕ × ℕ)
  | .var p, base => [(base, p)] | .bot, _ => []
  | .and a b, base | .or a b, base | .imp a b, base =>
    varOccPairs a (base + 1) ++ varOccPairs b (base + 1 + numBlocks (encodeIntModalFormula a))
  | .dia a, base | .box a, base => varOccPairs a (base + 1)
private lemma varOccPairs_map_snd (φ : IntModalFormula ℕ) (base : ℕ) :
    (varOccPairs φ base).map Prod.snd = φ.varList := by
  induction φ generalizing base with | var _ | bot => rfl | _ => simp [varOccPairs, *]
private lemma numBlocks_var (p : ℕ) :
    numBlocks (encodeIntModalFormula (.var p)) = 1 + (Nat.size p).max 1 + 1 := by
  rw [numBlocks_def, encodeIntModalFormula_var, length_encodeVar, Nat.mul_div_right _ (by decide)]
  omega
private lemma numBlocks_bot : numBlocks (encodeIntModalFormula .bot) = 1 := by
  rw [numBlocks_def, encodeIntModalFormula_bot, length_botCode]
private lemma numBlocks_binary {c : List Bool} {a b φ : IntModalFormula ℕ} (hc : c.length = 4)
    (h : encodeIntModalFormula φ = c ++ encodeIntModalFormula a ++ encodeIntModalFormula b) :
    numBlocks (encodeIntModalFormula φ) =
      1 + numBlocks (encodeIntModalFormula a) + numBlocks (encodeIntModalFormula b) := by
  have ht := four_mul_numBlocks_encodeIntModalFormula φ
  have := four_mul_numBlocks_encodeIntModalFormula a
  have := four_mul_numBlocks_encodeIntModalFormula b
  conv_rhs at ht => rw [h, List.length_append, List.length_append, hc]
  omega
private lemma numBlocks_unary {c : List Bool} {a φ : IntModalFormula ℕ} (hc : c.length = 4)
    (h : encodeIntModalFormula φ = c ++ encodeIntModalFormula a) :
    numBlocks (encodeIntModalFormula φ) = 1 + numBlocks (encodeIntModalFormula a) := by
  have ht := four_mul_numBlocks_encodeIntModalFormula φ
  have := four_mul_numBlocks_encodeIntModalFormula a
  conv_rhs at ht => rw [h, List.length_append, hc]
  omega
private lemma varOccPairs_bounds {φ : IntModalFormula ℕ} {base j q : ℕ}
    (h : (j, q) ∈ varOccPairs φ base) :
    base ≤ j ∧ j < base + numBlocks (encodeIntModalFormula φ) := by
  induction φ generalizing base with
  | var _ =>
    simp only [varOccPairs, List.mem_singleton, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    rw [numBlocks_var]; omega
  | bot => simp [varOccPairs] at h
  | and a b iha ihb =>
    have := numBlocks_binary length_andCode (encodeIntModalFormula_and a b)
    rcases List.mem_append.mp h with h | h <;> [have := iha h; have := ihb h] <;> omega
  | or a b iha ihb =>
    have := numBlocks_binary length_orCode (encodeIntModalFormula_or a b)
    rcases List.mem_append.mp h with h | h <;> [have := iha h; have := ihb h] <;> omega
  | imp a b iha ihb =>
    have := numBlocks_binary length_impCode (encodeIntModalFormula_imp a b)
    rcases List.mem_append.mp h with h | h <;> [have := iha h; have := ihb h] <;> omega
  | dia a iha =>
    have := numBlocks_unary length_diaCode (encodeIntModalFormula_dia a); have := iha h; omega
  | box a iha =>
    have := numBlocks_unary length_boxCode (encodeIntModalFormula_box a); have := iha h; omega
private lemma varOccPairs_pairwise (φ : IntModalFormula ℕ) (base : ℕ) :
    (varOccPairs φ base).Pairwise (fun x y ↦ x.1 < y.1) := by
  induction φ generalizing base with
  | var _ | bot => simp [varOccPairs]
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
    simp only [varOccPairs, List.pairwise_append]; refine ⟨iha _, ihb _, fun x hx y hy ↦ ?_⟩
    have := varOccPairs_bounds hx; have := varOccPairs_bounds hy; omega
  | dia _ iha | box _ iha => exact iha _
private lemma encodeVarBits_block_split : ∀ {p t : ℕ}, t < (Nat.size p).max 1 →
    ∃ A B C : List Bool,
      encodeVarBits p = A ++ B ++ C ∧ A.length = 4 * t ∧ (B = bit0Code ∨ B = bit1Code) := by
  intro p t ht; by_cases hp : p = 0
  · subst hp; have : (Nat.size 0).max 1 = 1 := by decide
    obtain rfl : t = 0 := by omega
    exact ⟨[], bit0Code, [], by simp [encodeVarBits_zero], rfl, Or.inl rfl⟩
  · rw [show p.size.max 1 = p.size from Nat.max_eq_left
      (Nat.size_pos.mpr (Nat.pos_of_ne_zero hp)), ← Nat.size_eq_bits_len] at ht
    rw [encodeVarBits_of_ne_zero hp]; generalize p.bits = bs at ht
    induction bs generalizing t with
    | nil => simp at ht
    | cons b tl ih =>
      cases t with
      | zero =>
        refine ⟨[], (if b then bit1Code else bit0Code), tl.flatMap (fun b ↦ if b then bit1Code
          else bit0Code), by simp [List.flatMap_cons], rfl, ?_⟩; cases b <;> simp
      | succ t' =>
        rw [List.length_cons] at ht; rcases ih (t := t') (by omega) with ⟨A, B, C, heq, hlen, hB⟩
        have hb4 : (if b then bit1Code else bit0Code).length = 4 := by cases b <;> rfl
        exact ⟨(if b then bit1Code else bit0Code) ++ A, B, C, by rw [List.flatMap_cons, heq]; simp
          only [List.append_assoc], by rw [List.length_append, hb4, hlen]; omega, hB⟩
private abbrev VarOccSplitProp (φ : IntModalFormula ℕ) (L : List Bool) : Prop :=
  ∀ (base : ℕ) (pre suf : List Bool), pre.length = 4 * base →
    pre ++ encodeIntModalFormula φ ++ suf = L →
    (∀ {j q : ℕ}, (j, q) ∈ varOccPairs φ base →
      ∃ A B : List Bool, L = A ++ encodeVar q ++ B ∧ A.length = 4 * j) ∧
    (∀ {j : ℕ}, base ≤ j → j < base + numBlocks (encodeIntModalFormula φ) →
      blockEqCode L j varHeadCode = true → ∃ q : ℕ, (j, q) ∈ varOccPairs φ base)
private lemma varOccPairs_split_binary {φ a b : IntModalFormula ℕ} {L : List Bool} {k : Fin 10}
    (hk : k ≠ 6) (hnum : numBlocks (encodeIntModalFormula φ) =
      1 + numBlocks (encodeIntModalFormula a) + numBlocks (encodeIntModalFormula b))
    (henc : encodeIntModalFormula φ =
      blockCode k ++ encodeIntModalFormula a ++ encodeIntModalFormula b)
    (hvar : ∀ base, varOccPairs φ base =
      varOccPairs a (base + 1) ++ varOccPairs b (base + 1 + numBlocks (encodeIntModalFormula a)))
    (iha : VarOccSplitProp a L) (ihb : VarOccSplitProp b L) : VarOccSplitProp φ L := by
  intro base pre suf hpre hL; have := four_mul_numBlocks_encodeIntModalFormula a
  have hpa := iha (base + 1) (pre ++ blockCode k) (encodeIntModalFormula b ++ suf)
    (by simp [hpre, length_blockCode]; omega) (by rw [← hL, henc]; simp only [List.append_assoc])
  have hpb := ihb (base + 1 + numBlocks (encodeIntModalFormula a))
    (pre ++ blockCode k ++ encodeIntModalFormula a) suf
    (by simp [hpre, length_blockCode]; omega) (by rw [← hL, henc]; simp only [List.append_assoc])
  refine ⟨fun {j q} hj ↦ ?_, fun {j} hj1 hj2 hhead ↦ ?_⟩
  · rw [hvar] at hj; rcases List.mem_append.mp hj with hj | hj; exacts [hpa.1 hj, hpb.1 hj]
  · rw [hnum] at hj2; by_cases hjb : j = base
    · subst hjb; rw [← hL, henc] at hhead
      have heq := blockEqCode_append_eq (A := pre) (B := blockCode k)
        (C := encodeIntModalFormula a ++ encodeIntModalFormula b ++ suf) (c := varHeadCode)
        (i := j) hpre (length_blockCode k) length_varHeadCode
      simp only [List.append_assoc] at hhead heq; rw [heq] at hhead
      exact absurd (of_decide_eq_true hhead) (blockCode_ne_of_ne hk)
    · rw [hvar]; by_cases hja : j < base + 1 + numBlocks (encodeIntModalFormula a)
      · rcases hpa.2 (by omega) hja hhead with ⟨q, hq⟩; exact ⟨q, List.mem_append.mpr (Or.inl hq)⟩
      · rcases hpb.2 (by omega) (by omega) hhead with ⟨q, hq⟩
        exact ⟨q, List.mem_append.mpr (Or.inr hq)⟩
private lemma varOccPairs_split_unary {φ a : IntModalFormula ℕ} {L : List Bool} {k : Fin 10}
    (hk : k ≠ 6)
    (hnum : numBlocks (encodeIntModalFormula φ) = 1 + numBlocks (encodeIntModalFormula a))
    (henc : encodeIntModalFormula φ = blockCode k ++ encodeIntModalFormula a)
    (hvar : ∀ base, varOccPairs φ base = varOccPairs a (base + 1))
    (iha : VarOccSplitProp a L) : VarOccSplitProp φ L := by
  intro base pre suf hpre hL
  have hpa := iha (base + 1) (pre ++ blockCode k) suf
    (by simp [hpre, length_blockCode]; omega) (by rw [← hL, henc]; simp only [List.append_assoc])
  refine ⟨fun {j q} hj ↦ by rw [hvar] at hj; exact hpa.1 hj, fun {j} hj1 hj2 hhead ↦ ?_⟩
  rw [hnum] at hj2; rw [hvar]; by_cases hjb : j = base
  · subst hjb; rw [← hL, henc] at hhead
    have heq := blockEqCode_append_eq (A := pre) (B := blockCode k)
      (C := encodeIntModalFormula a ++ suf) (c := varHeadCode) (i := j) hpre (length_blockCode k)
      length_varHeadCode
    simp only [List.append_assoc] at hhead heq; rw [heq] at hhead
    exact absurd (of_decide_eq_true hhead) (blockCode_ne_of_ne hk)
  · exact hpa.2 (by omega) (by omega) hhead
private lemma varOccPairs_split_prop (φ : IntModalFormula ℕ) (L : List Bool) :
    VarOccSplitProp φ L := by
  induction φ with
  | var p =>
    intro base pre suf hpre hL; have := numBlocks_var p
    refine ⟨fun {j q} hj ↦ ?_, fun {j} hj1 hj2 hhead ↦ ?_⟩
    · simp only [varOccPairs, List.mem_singleton, Prod.mk.injEq] at hj; rcases hj with ⟨rfl, rfl⟩
      exact ⟨pre, suf, by simpa [encodeIntModalFormula_var] using hL.symm, hpre⟩
    · by_cases hjb : j = base
      · subst hjb; exact ⟨p, by simp [varOccPairs]⟩
      · rw [← hL, encodeIntModalFormula_var, encodeVar_def] at hhead
        by_cases hjend : j = base + 1 + (Nat.size p).max 1
        · subst hjend
          have heq := blockEqCode_append_eq (A := pre ++ varHeadCode ++ encodeVarBits p)
            (B := varEndCode) (C := suf) (c := varHeadCode) (i := base + 1 + (Nat.size p).max 1)
            (by simp [hpre, length_encodeVarBits]; omega) length_varEndCode length_varHeadCode
          simp only [List.append_assoc] at hhead heq; rw [heq] at hhead
          exact absurd (of_decide_eq_true hhead) (blockCode_ne_of_ne (i := 7) (j := 6) (by decide))
        · rcases encodeVarBits_block_split (p := p) (t := j - (base + 1)) (by omega) with
            ⟨A', B', C', hbits, hA', hB'⟩
          have heq := blockEqCode_append_eq (A := pre ++ varHeadCode ++ A') (B := B')
            (C := C' ++ varEndCode ++ suf) (c := varHeadCode) (i := j)
            (by simp [hpre, hA']; omega) (by rcases hB' with rfl | rfl <;> rfl) length_varHeadCode
          rw [hbits] at hhead; simp only [List.append_assoc] at hhead heq; rw [heq] at hhead
          rcases hB' with rfl | rfl
          · exact absurd (of_decide_eq_true hhead)
              (blockCode_ne_of_ne (i := 8) (j := 6) (by decide))
          · exact absurd (of_decide_eq_true hhead)
              (blockCode_ne_of_ne (i := 9) (j := 6) (by decide))
  | bot =>
    intro base pre suf hpre hL; have := numBlocks_bot
    refine ⟨fun hj ↦ by simp [varOccPairs] at hj, fun {j} hj1 hj2 hhead ↦ ?_⟩
    obtain rfl : j = base := by omega
    rw [← hL, encodeIntModalFormula_bot] at hhead
    rw [blockEqCode_append_eq (i := j) hpre length_botCode length_varHeadCode] at hhead
    exact absurd (of_decide_eq_true hhead) (blockCode_ne_of_ne (i := 0) (j := 6) (by decide))
  | and a b iha ihb =>
    exact varOccPairs_split_binary (k := 1) (by decide) (numBlocks_binary length_andCode
      (encodeIntModalFormula_and a b)) (by simp [encodeIntModalFormula_and]) (fun _ ↦ rfl) iha ihb
  | or a b iha ihb =>
    exact varOccPairs_split_binary (k := 2) (by decide) (numBlocks_binary length_orCode
      (encodeIntModalFormula_or a b)) (by simp [encodeIntModalFormula_or]) (fun _ ↦ rfl) iha ihb
  | imp a b iha ihb =>
    exact varOccPairs_split_binary (k := 3) (by decide) (numBlocks_binary length_impCode
      (encodeIntModalFormula_imp a b)) (by simp [encodeIntModalFormula_imp]) (fun _ ↦ rfl) iha ihb
  | dia a iha =>
    exact varOccPairs_split_unary (k := 4) (by decide) (numBlocks_unary length_diaCode
      (encodeIntModalFormula_dia a)) (by simp [encodeIntModalFormula_dia]) (fun _ ↦ rfl) iha
  | box a iha =>
    exact varOccPairs_split_unary (k := 5) (by decide) (numBlocks_unary length_boxCode
      (encodeIntModalFormula_box a)) (by simp [encodeIntModalFormula_box]) (fun _ ↦ rfl) iha
private lemma blockEqCode_head_iff_varOcc (φ : IntModalFormula ℕ) (j : ℕ) :
    blockEqCode (encodeIntModalFormula φ) j varHeadCode = true ↔
      ∃ q : ℕ, (j, q) ∈ varOccPairs φ 0 := by
  have hp := varOccPairs_split_prop φ (encodeIntModalFormula φ) 0 [] [] rfl (by simp)
  constructor
  · intro hh; have := ((blockEqCode_eq_true_iff length_varHeadCode).mp hh).1
    have := four_mul_numBlocks_encodeIntModalFormula φ; exact hp.2 (Nat.zero_le j) (by omega) hh
  · rintro ⟨q, hq⟩; rcases hp.1 hq with ⟨A, B, hL, hA⟩; rw [hL, encodeVar_def]
    have heq := blockEqCode_append_eq (A := A) (B := varHeadCode)
      (C := encodeVarBits q ++ varEndCode ++ B) (c := varHeadCode) (i := j) hA length_varHeadCode
      length_varHeadCode
    simp only [List.append_assoc] at heq ⊢; rw [heq]; decide
private lemma varOcc_of_split {φ : IntModalFormula ℕ} {A B : List Bool} {i p : ℕ}
    (hL : encodeIntModalFormula φ = A ++ encodeVar p ++ B) (hA : A.length = 4 * i) :
    (i, p) ∈ varOccPairs φ 0 := by
  have hh : blockEqCode (encodeIntModalFormula φ) i varHeadCode = true := by
    rw [hL, encodeVar_def]
    have heq := blockEqCode_append_eq (A := A) (B := varHeadCode)
      (C := encodeVarBits p ++ varEndCode ++ B) (c := varHeadCode) (i := i) hA length_varHeadCode
      length_varHeadCode
    simp only [List.append_assoc] at heq ⊢; rw [heq]; decide
  rcases (blockEqCode_head_iff_varOcc φ i).mp hh with ⟨q, hq⟩
  rcases (varOccPairs_split_prop φ (encodeIntModalFormula φ) 0 [] [] rfl (by simp)).1 hq with
    ⟨A', B', hL', hA'⟩
  have hcat : A ++ (encodeVar p ++ B) = A' ++ (encodeVar q ++ B') := by
    simp only [← List.append_assoc, ← hL, ← hL']
  have hAeq : A = A' := List.append_inj_left hcat (by omega); subst hAeq
  have hpf := encodeIntModalFormula_prefix_free (φ := .var p) (ψ := .var q) (r₁ := B) (r₂ := B')
    (by simpa only [encodeIntModalFormula_var] using List.append_cancel_left hcat)
  obtain rfl : p = q := IntModalFormula.var.inj hpf.1; exact hq
private lemma varBlock_info_of_split {L A B : List Bool} {i p : ℕ}
    (hL : L = A ++ encodeVar p ++ B) (hA : A.length = 4 * i) :
    varBlockLen L i = (Nat.size p).max 1 ∧ 4 * (i + 1 + (Nat.size p).max 1) ≤ L.length ∧
      blockSlice L (i + 1) (varBlockLen L i) = encodeVarBits p := by
  have hvbl : varBlockLen L i = (Nat.size p).max 1 := by
    rw [varBlockLen_def, hL, varEndPos_encodeVar hA]; omega
  refine ⟨hvbl, by rw [hL, List.length_append, List.length_append, hA, length_encodeVar]; omega, ?_⟩
  rw [hvbl, hL, encodeVar_def]; simpa [List.append_assoc] using blockSlice_append_eq
    (A := A ++ varHeadCode) (B := encodeVarBits p) (C := varEndCode ++ B) (i := i + 1)
    (len := (Nat.size p).max 1) (by simp [hA]; omega) (length_encodeVarBits p)
private lemma sameVarBlock_iff_of_mem {φ : IntModalFormula ℕ} {i p j q : ℕ}
    (hi : (i, p) ∈ varOccPairs φ 0) (hj : (j, q) ∈ varOccPairs φ 0) :
    sameVarBlock (encodeIntModalFormula φ) i j = true ↔ p = q := by
  set L := encodeIntModalFormula φ
  have hp := varOccPairs_split_prop φ L 0 [] [] rfl (by simp [L])
  rcases hp.1 hi with ⟨Ai, Bi, hLi, hAi⟩; rcases hp.1 hj with ⟨Aj, Bj, hLj, hAj⟩
  obtain ⟨hvbl_i, hbi, hsi⟩ := varBlock_info_of_split hLi hAi
  obtain ⟨hvbl_j, hbj, hsj⟩ := varBlock_info_of_split hLj hAj
  have hhi : blockEqCode L i varHeadCode = true := (blockEqCode_head_iff_varOcc φ i).mpr ⟨p, hi⟩
  have hhj : blockEqCode L j varHeadCode = true := (blockEqCode_head_iff_varOcc φ j).mpr ⟨q, hj⟩
  simp only [sameVarBlock_def, hhi, hhj, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hlen, heq⟩
    have hsj' : blockSlice L (j + 1) (varBlockLen L i) = encodeVarBits q := by rwa [← hlen] at hsj
    rw [blockSliceEq_iff_blockSlice (L := L) (i := i + 1) (j := j + 1) (len := varBlockLen L i)
      (by omega) (by omega), hsi, hsj'] at heq; exact encodeVarBits_injective heq
  · rintro rfl; have hlen : varBlockLen L i = varBlockLen L j := by rw [hvbl_i, hvbl_j]
    refine ⟨hlen, ?_⟩; rw [← hlen] at hsj
    rw [blockSliceEq_iff_blockSlice (L := L) (i := i + 1) (j := j + 1) (len := varBlockLen L i)
      (by omega) (by omega), hsi, hsj]
private def isLastIn (l : List (ℕ × ℕ)) (x : ℕ × ℕ) : Bool :=
  !(l.any fun y ↦ decide (x.1 < y.1) && decide (x.2 = y.2))
private lemma isLastIn_filter_map_snd : ∀ l : List (ℕ × ℕ), l.Pairwise (fun x y ↦ x.1 < y.1) →
    (l.filter fun x ↦ isLastIn l x).map Prod.snd = (l.map Prod.snd).dedup
  | [], _ => rfl
  | a :: tl, hpw => by
    rw [List.pairwise_cons] at hpw
    have ha : isLastIn (a :: tl) a = !(decide (a.2 ∈ tl.map Prod.snd)) := by
      simp only [isLastIn, List.any_cons, Nat.lt_irrefl, decide_false, Bool.false_and,
        Bool.false_or]; congr 1
      by_cases hm : a.2 ∈ tl.map Prod.snd
      · simp only [hm, decide_true, List.any_eq_true]; rcases List.mem_map.mp hm with ⟨y, hy, hy2⟩
        exact ⟨y, hy, Bool.and_eq_true_iff.mpr
          ⟨decide_eq_true (hpw.1 y hy), decide_eq_true hy2.symm⟩⟩
      · simp only [hm, decide_false, List.any_eq_false]; intro y hy hc
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
        exact hm (List.mem_map.mpr ⟨y, hy, hc.2.symm⟩)
    have htl : tl.filter (fun x ↦ isLastIn (a :: tl) x) = tl.filter (fun x ↦ isLastIn tl x) :=
      List.filter_congr fun y hy ↦ by have := hpw.1 y hy; simp [isLastIn, show ¬y.1 < a.1 by omega]
    rw [List.filter_cons, ha, List.map_cons]; by_cases hm : a.2 ∈ tl.map Prod.snd
    · simp only [hm, decide_true, Bool.not_true, htl]; rw [ite_eq_right (by decide),
        List.dedup_cons_of_mem hm]; exact isLastIn_filter_map_snd tl hpw.2
    · simp only [hm, decide_false, Bool.not_false, htl, ↓reduceIte, List.map_cons]
      rw [List.dedup_cons_of_notMem hm, isLastIn_filter_map_snd tl hpw.2]
private lemma idxOf_eq_length_filter_lt {f : List (ℕ × ℕ)} (hpw : f.Pairwise (fun x y ↦ x.1 < y.1))
    (hnodup : (f.map Prod.snd).Nodup) {jLast p : ℕ} (hmem : (jLast, p) ∈ f) :
    (f.filter fun x ↦ decide (x.1 < jLast)).length = (f.map Prod.snd).idxOf p := by
  induction f with | nil => cases hmem | cons x xs ih =>
    rw [List.pairwise_cons] at hpw; rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | hxs
    · have hnil : xs.filter (fun y ↦ decide (y.1 < jLast)) = [] := by
        rw [List.filter_eq_nil_iff]; intro y hy; have := hpw.1 y hy; simp; omega
      simp [hnil]
    · have := hpw.1 (jLast, p) hxs
      have hne : x.2 ≠ p := fun heq ↦ hnodup.1 (heq ▸ List.mem_map.mpr ⟨(jLast, p), hxs, rfl⟩)
      simp only [List.filter_cons, decide_eq_true this, ↓reduceIte, List.length_cons, List.map_cons]
      rw [List.idxOf_cons_ne _ hne]; have := ih hpw.2 hnodup.2 hxs; omega
private lemma isLastVarOcc_iff_mem_isLastIn (φ : IntModalFormula ℕ) (j : ℕ) :
    isLastVarOcc (encodeIntModalFormula φ) j = true ↔
      ∃ q : ℕ, (j, q) ∈ varOccPairs φ 0 ∧ isLastIn (varOccPairs φ 0) (j, q) = true := by
  set L := encodeIntModalFormula φ; constructor
  · intro hl; simp only [isLastVarOcc_def, Bool.and_eq_true, Bool.not_eq_true'] at hl
    rcases (blockEqCode_head_iff_varOcc φ j).mp hl.1 with ⟨q, hq⟩; refine ⟨q, hq, ?_⟩
    simp only [isLastIn, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq]
    exact fun y hy hc ↦ (List.any_eq_false.mp hl.2) y.1 (List.mem_range.mpr (by
      simpa using (varOccPairs_bounds hy).2)) (Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true hc.1, (sameVarBlock_iff_of_mem hq hy).mpr hc.2⟩)
  · rintro ⟨q, hq, hli⟩; simp only [isLastVarOcc_def, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨(blockEqCode_head_iff_varOcc φ j).mpr ⟨q, hq⟩, ?_⟩
    rw [List.any_eq_false]; intro j' _ hc; rw [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases (blockEqCode_head_iff_varOcc φ j').mp (by
      have := hc.2; simp only [sameVarBlock_def, Bool.and_eq_true] at this; exact this.1.1.2)
      with ⟨q', hq'⟩
    have hqq' : q = q' := (sameVarBlock_iff_of_mem hq hq').mp hc.2
    simp only [isLastIn, Bool.not_eq_true', List.any_eq_false] at hli
    have := hli (j', q') hq'; simp [hc.1, hqq'] at this
private lemma exists_last_varOcc_in {l : List (ℕ × ℕ)} (hpw : l.Pairwise (fun x y ↦ x.1 < y.1))
    {i p : ℕ} (hi : (i, p) ∈ l) :
    ∃ jLast : ℕ, (jLast, p) ∈ l ∧ i ≤ jLast ∧ isLastIn l (jLast, p) = true := by
  induction l generalizing i with | nil => cases hi | cons x xs ih =>
    rw [List.pairwise_cons] at hpw; by_cases hex : ∃ y ∈ xs, y.2 = p
    · rcases hex with ⟨y, hy, hy2⟩
      obtain ⟨jLast, hj_mem, hj_le, hj_last⟩ := ih hpw.2 (by rw [← hy2]; exact hy)
      refine ⟨jLast, List.mem_cons_of_mem x hj_mem, ?_, by
        simp only [isLastIn, List.any_cons, Bool.not_eq_true'] at hj_last ⊢
        have := hpw.1 (jLast, p) hj_mem; simp [show ¬ jLast < x.1 by omega, hj_last]⟩
      rcases List.mem_cons.mp hi with rfl | hixs
      · exact (Nat.le_of_lt (hpw.1 y hy)).trans hj_le
      · simp only [isLastIn, Bool.not_eq_true', List.any_eq_false] at hj_last
        by_contra hlt; have := hj_last (i, p) hixs; simp [show jLast < i by omega] at this
    · obtain rfl : x = (i, p) :=
        ((List.mem_cons.mp hi).resolve_right fun h ↦ hex ⟨(i, p), h, rfl⟩).symm
      exact ⟨i, List.mem_cons_self, le_rfl, by
        simp only [isLastIn, List.any_cons, Nat.lt_irrefl, decide_false, Bool.false_and,
          Bool.false_or, Bool.not_eq_true', List.any_eq_false]
        exact fun y hy ↦ by have hne : y.2 ≠ p := fun h ↦ hex ⟨y, hy, h⟩; simp [hne.symm]⟩
/-- For `encodeIntModalFormula φ = A ++ encodeVar p ++ B` with `A.length = 4 * i`,
`streamVarRank (encodeIntModalFormula φ) i = varRank φ p`. -/
theorem streamVarRank_encodeIntModalFormula {φ : IntModalFormula ℕ} {A B : List Bool} {i p : ℕ}
    (hL : encodeIntModalFormula φ = A ++ encodeVar p ++ B) (hA : A.length = 4 * i) :
    streamVarRank (encodeIntModalFormula φ) i = varRank φ p := by
  set L := encodeIntModalFormula φ; set occ := varOccPairs φ 0
  have hpw := varOccPairs_pairwise φ 0; have hi_mem : (i, p) ∈ occ := varOcc_of_split hL hA
  obtain ⟨jLast, hj_mem, hij, hj_lastIn⟩ := exists_last_varOcc_in hpw hi_mem
  have hj_lt : jLast < numBlocks L := by simpa using (varOccPairs_bounds hj_mem).2
  have hj_last : isLastVarOcc L jLast = true :=
    (isLastVarOcc_iff_mem_isLastIn φ jLast).mpr ⟨p, hj_mem, hj_lastIn⟩
  have hsame_ij : sameVarBlock L i jLast = true := (sameVarBlock_iff_of_mem hi_mem hj_mem).mpr rfl
  have huniq : ∀ j, i ≤ j → isLastVarOcc L j = true → sameVarBlock L i j = true → j = jLast := by
    intro j _ hj1 hj2; rcases (isLastVarOcc_iff_mem_isLastIn φ j).mp hj1 with ⟨q, hqj, hqlast⟩
    have hpq : p = q := (sameVarBlock_iff_of_mem hi_mem hqj).mp hj2
    subst hpq; simp only [isLastIn, Bool.not_eq_true', List.any_eq_false] at hj_lastIn hqlast
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hqlast (jLast, p) hj_mem; simp [hlt] at this
    · have := hj_lastIn (j, p) hqj; simp [hgt] at this
  have hlastPos : lastVarPos L i = jLast := by
    rw [lastVarPos_def, show (fun t ↦ !((List.range (t + 1)).any fun j ↦
        decide (i ≤ j) && isLastVarOcc L j && sameVarBlock L i j)) = fun t ↦ decide (t < jLast) by
      funext t; by_cases htj : t < jLast
      · rw [decide_eq_true htj, Bool.not_eq_true', List.any_eq_false]; intro j hj hcond
        rw [List.mem_range] at hj; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have := huniq j hcond.1.1 hcond.1.2 hcond.2; omega
      · rw [decide_eq_false htj, Bool.not_eq_false', List.any_eq_true]
        exact ⟨jLast, List.mem_range.mpr (by omega), by simp [hij, hj_last, hsame_ij]⟩]
    exact length_filter_range_lt hj_lt.le
  rw [streamVarRank_def, hlastPos, varRank_def]; congr 1
  let lastOccs := occ.filter fun x ↦ isLastIn occ x
  have hlast_pw : lastOccs.Pairwise (fun x y ↦ x.1 < y.1) := hpw.sublist List.filter_sublist
  have hlast_snd : lastOccs.map Prod.snd = φ.varList.dedup := by
    rw [← varOccPairs_map_snd φ 0]; exact isLastIn_filter_map_snd occ hpw
  have hidx := idxOf_eq_length_filter_lt hlast_pw (hlast_snd ▸ List.nodup_dedup _)
    (List.mem_filter.mpr ⟨hj_mem, hj_lastIn⟩)
  rw [hlast_snd] at hidx; rw [← hidx]
  let l₁ := (List.range jLast).filter fun j ↦ isLastVarOcc L j
  let l₂ := (lastOccs.filter fun x ↦ decide (x.1 < jLast)).map Prod.fst
  have hl₂_nd : l₂.Nodup :=
    ((hlast_pw.sublist List.filter_sublist).map Prod.fst fun _ _ h ↦ h).imp fun h ↦ Nat.ne_of_lt h
  simpa [l₁, l₂, List.length_map] using Nat.le_antisymm
    ((List.nodup_range.filter _).length_le_of_subset fun j hj ↦ by
      dsimp only [l₁, l₂] at hj ⊢; rw [List.mem_filter, List.mem_range] at hj
      rcases (isLastVarOcc_iff_mem_isLastIn φ j).mp hj.2 with ⟨q, hq, hqin⟩
      exact List.mem_map.mpr ⟨(j, q), List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨hq, hqin⟩, decide_eq_true hj.1⟩, rfl⟩)
    (hl₂_nd.length_le_of_subset fun j hj ↦ by
      dsimp only [l₁, l₂] at hj ⊢; rcases List.mem_map.mp hj with ⟨⟨a, b⟩, hab, rfl⟩
      rw [List.mem_filter, decide_eq_true_eq] at hab
      rcases List.mem_filter.mp hab.1 with ⟨hab', hab_in⟩
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hab.2,
        (isLastVarOcc_iff_mem_isLastIn φ a).mpr ⟨b, hab', hab_in⟩⟩)
private lemma computableInPolyTime_lastVarPos :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ lastVarPos p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  let encT := encodeProdList enc unaryUnit; let encJ := encodeProdList encT unaryUnit
  have hL : ComputableInPolyTime encJ (id : List Bool → List Bool) (fun r ↦ r.1.1.1) :=
    pfst.comp (pfst.comp pfst)
  have hi : ComputableInPolyTime encJ unaryUnit (fun r : ((List Bool × ℕ) × ℕ) × ℕ ↦ r.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  exact ((pfst.comp computableInPolyTime_numBlocks : ComputableInPolyTime enc _ _).count_lt
    ((psnd.comp computableInPolyTime_succ_unary : ComputableInPolyTime encT _ _).exists_lt
      ((((hi.prodMk psnd).comp computableInPolyTime_le_unary).and ((hL.prodMk psnd).comp
        computableInPolyTime_isLastVarOcc)).and ((hL.prodMk (hi.prodMk psnd)).comp
          computableInPolyTime_sameVarBlock))).not).of_eq fun ⟨_, _⟩ ↦ rfl
/-- Computing `streamVarRank L i` in unary is polynomial-time computable. -/
theorem computableInPolyTime_streamVarRank :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ streamVarRank p.1 p.2) := by
  let encJ := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
  exact ((computableInPolyTime_lastVarPos.count_lt (((pfst.comp pfst : ComputableInPolyTime encJ _
    _).prodMk psnd).comp computableInPolyTime_isLastVarOcc)).comp
      computableInPolyTime_succ_unary).of_eq fun ⟨_, _⟩ ↦ rfl

/-! ### Step 4: `gridDecode` and expanding `formulaA`/`formulaB` in polynomial time -/
/-- Computing `gridDecode : ℕ → ℕ × ℕ` in unary is polynomial-time computable. -/
theorem computableInPolyTime_gridDecode :
    ComputableInPolyTime unaryUnit (encodeProdList unaryUnit unaryUnit) gridDecode := by
  have hs := (((computableInPolyTime_id unaryUnit).prodMk (pconstN 1)).comp
    computableInPolyTime_sub_unary).comp computableInPolyTime_isqrt_unary
  have hm := (hs.prodMk (pconstN 2)).comp computableInPolyTime_add_unary
  have hrem := ((computableInPolyTime_id unaryUnit).prodMk
    ((hs.prodMk hs).comp computableInPolyTime_mul_unary)).comp computableInPolyTime_sub_unary
  have h2m1rem := ((((((pconstN 2).prodMk hm).comp computableInPolyTime_mul_unary).prodMk
    (pconstN 1)).comp computableInPolyTime_sub_unary).prodMk hrem).comp
    computableInPolyTime_sub_unary
  have hcRem := (hrem.prodMk ((hm.prodMk (pconstN 1)).comp computableInPolyTime_sub_unary)).comp
    computableInPolyTime_le_unary
  refine (ComputableInPolyTime.ite (((computableInPolyTime_id unaryUnit).prodMk (pconstN 0)).comp
    computableInPolyTime_eq_unary) (pconst (2, 2)) (ComputableInPolyTime.ite
      ((((hm.prodMk (pconstN 2)).comp computableInPolyTime_mod_unary).prodMk (pconstN 1)).comp
        computableInPolyTime_eq_unary)
      (ComputableInPolyTime.ite hcRem (hm.prodMk (hrem.comp computableInPolyTime_succ_unary))
        (h2m1rem.prodMk hm))
      (ComputableInPolyTime.ite hcRem ((hrem.comp computableInPolyTime_succ_unary).prodMk hm)
        (hm.prodMk h2m1rem)))).of_eq fun _ ↦ by
          rw [gridDecode_def]; simp only [Function.comp_apply, id_eq, decide_eq_true_eq]
private def formulaToToks : IntModalFormula ℕ → List (ℕ × ℕ × ℕ)
  | .bot => [(0, 0, 0)] | .var _ => [(6, 0, 0)]
  | .and a b => [(1, 0, 0)] ++ formulaToToks a ++ formulaToToks b
  | .or a b => [(2, 0, 0)] ++ formulaToToks a ++ formulaToToks b
  | .imp a b => [(3, 0, 0)] ++ formulaToToks a ++ formulaToToks b
  | .dia a => [(4, 0, 0)] ++ formulaToToks a | .box a => [(5, 0, 0)] ++ formulaToToks a
private def lvl1Toks (t1 i1 t2 i2 t3 i3 t4 i4 : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(3, 0, 0), (1, 0, 0), (t1, 0, i1), (t2, 0, i2), (2, 0, 0), (t3, 0, i3), (t4, 0, i4)]
private def lvl0Pair : Bool → ℕ → List (ℕ × ℕ × ℕ)
  | false, idx => if idx = 2 then formulaToToks a0Two else formulaToToks a0One
  | true, idx => if idx = 2 then formulaToToks b0Two else formulaToToks b0One
private def lvl1Pair : Bool → ℕ → List (ℕ × ℕ × ℕ)
  | false, idx => if idx = 2 then lvl1Toks 7 1 8 1 7 2 8 2
    else if idx = 3 then lvl1Toks 7 1 8 2 7 2 8 1 else lvl1Toks 7 1 7 2 8 1 8 2
  | true, idx => if idx = 2 then lvl1Toks 7 2 8 2 7 1 8 1
    else if idx = 3 then lvl1Toks 8 1 8 2 7 1 7 2 else lvl1Toks 7 2 8 1 7 1 8 2
private def recToks (t1 t2 lvl idx : ℕ) : List (ℕ × ℕ × ℕ) :=
  let p := gridDecode idx
  [(3, 0, 0), (t1, lvl - 1, 1), (2, 0, 0), (t2, lvl - 1, 1), (2, 0, 0),
    (7, lvl - 1, p.1), (8, lvl - 1, p.2)]
private def expandBranch (isB : Bool) (lvl idx : ℕ) : List (ℕ × ℕ × ℕ) :=
  if lvl = 0 then lvl0Pair isB idx else if lvl = 1 then lvl1Pair isB idx
  else match isB with | false => recToks 7 8 lvl idx | true => recToks 8 7 lvl idx
private def encodeTokList (ts : List (ℕ × ℕ × ℕ)) : List Bool :=
  (ts.flatMap fun t ↦ [t.1, t.2.1, t.2.2]).flatMap encodeUnaryNat
private def numTok (s : List Bool) : ℕ :=
  ((List.range s.length).filter fun t ↦ !(s.getD t false)).length / 3
private lemma numTok_encodeTokList (ts : List (ℕ × ℕ × ℕ)) :
    numTok (encodeTokList ts) = ts.length := by
  rw [numTok, encodeTokList, falseCount_encodeUnaryNat_total, show (ts.flatMap fun t : ℕ × ℕ × ℕ ↦
    [t.1, t.2.1, t.2.2]).length = 3 * ts.length by induction ts with | nil => rfl | cons _ _ ih =>
      simp [List.flatMap_cons, ih]; omega]; omega
private lemma nthUnaryToken_encodeTokList (ts : List (ℕ × ℕ × ℕ)) {m : ℕ} (hm : m < ts.length) :
    nthUnaryToken (encodeTokList ts) (3 * m) = ts[m].1 ∧
      nthUnaryToken (encodeTokList ts) (3 * m + 1) = ts[m].2.1 ∧
      nthUnaryToken (encodeTokList ts) (3 * m + 2) = ts[m].2.2 := by
  rw [encodeTokList, nthUnaryToken_flatMap, nthUnaryToken_flatMap, nthUnaryToken_flatMap]
  induction ts generalizing m with | nil => cases hm | cons a tl ih =>
    rw [List.flatMap_cons]; cases m with | zero => exact ⟨rfl, rfl, rfl⟩ | succ m' =>
      have hm' : m' < tl.length := by simpa using hm
      rw [show 3 * (m' + 1) + 2 = ([a.1, a.2.1, a.2.2] : List ℕ).length + (3 * m' + 2) by
          simp; omega,
        show 3 * (m' + 1) + 1 = ([a.1, a.2.1, a.2.2] : List ℕ).length + (3 * m' + 1) by
          simp; omega,
        show 3 * (m' + 1) = ([a.1, a.2.1, a.2.2] : List ℕ).length + 3 * m' by simp; omega,
        list_getD_append_right, list_getD_append_right, list_getD_append_right]; simpa using ih hm'
private def expandOneTok (t : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
  if t.1 ≤ 6 then [(t.1, 0, 0)] else if t.1 = 7 then expandBranch false t.2.1 t.2.2
  else if t.1 = 8 then expandBranch true t.2.1 t.2.2 else [(0, 0, 0)]
private def expandRecTokBits (t1 t2 lvl idx : ℕ) : List Bool :=
  let p := gridDecode idx; let e1 := encodeUnaryNat (lvl - 1)
  (encodeUnaryNat 3 ++ encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ encodeUnaryNat t1) ++ e1 ++
    (encodeUnaryNat 1 ++ encodeUnaryNat 2 ++ encodeUnaryNat 0 ++ encodeUnaryNat 0 ++
      encodeUnaryNat t2) ++ e1 ++ (encodeUnaryNat 1 ++ encodeUnaryNat 2 ++ encodeUnaryNat 0 ++
        encodeUnaryNat 0 ++ encodeUnaryNat 7) ++ e1 ++ encodeUnaryNat p.1 ++ encodeUnaryNat 8 ++
    e1 ++ encodeUnaryNat p.2
private def expandOneTokBits (tag lvl idx : ℕ) : List Bool :=
  if tag ≤ 6 then encodeUnaryNat tag ++ encodeUnaryNat 0 ++ encodeUnaryNat 0
  else if tag = 7 then if lvl = 0 then encodeTokList (lvl0Pair false idx)
    else if lvl = 1 then encodeTokList (lvl1Pair false idx) else expandRecTokBits 7 8 lvl idx
  else if tag = 8 then if lvl = 0 then encodeTokList (lvl0Pair true idx)
    else if lvl = 1 then encodeTokList (lvl1Pair true idx) else expandRecTokBits 8 7 lvl idx
  else encodeTokList [(0, 0, 0)]
private def expandTokList (s : List Bool) : List Bool :=
  (List.range (numTok s)).flatMap fun m ↦ expandOneTokBits (nthUnaryToken s (3 * m))
    (nthUnaryToken s (3 * m + 1)) (nthUnaryToken s (3 * m + 2))
private lemma encodeTokList_flatMap {α : Type*} (l : List α) (f : α → List (ℕ × ℕ × ℕ)) :
    encodeTokList (l.flatMap f) = l.flatMap (fun x ↦ encodeTokList (f x)) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    rw [List.flatMap_cons, encodeTokList, List.flatMap_append, List.flatMap_append]
    simpa [encodeTokList] using ih
private lemma expandOneTokBits_eq (tag lvl idx : ℕ) :
    expandOneTokBits tag lvl idx = encodeTokList (expandOneTok (tag, lvl, idx)) := by
  dsimp only [expandOneTokBits, expandOneTok, expandBranch]; split_ifs
  · simp [encodeTokList, List.append_assoc]
  all_goals first | rfl | simp [expandRecTokBits, recToks, encodeTokList, List.append_assoc]
private lemma expandTokList_encodeTokList (ts : List (ℕ × ℕ × ℕ)) :
    expandTokList (encodeTokList ts) = encodeTokList (ts.flatMap expandOneTok) := by
  rw [expandTokList, numTok_encodeTokList, encodeTokList_flatMap, List.flatMap_def,
    List.flatMap_def]; congr 1; refine List.ext_getElem (by simp) fun m hm _ ↦ ?_
  simp only [List.length_map, List.length_range] at hm; simp only [List.getElem_map,
    List.getElem_range]
  obtain ⟨h1, h2, h3⟩ := nthUnaryToken_encodeTokList ts hm; rw [h1, h2, h3, expandOneTokBits_eq]
private lemma computableInPolyTime_expandRecTokBits (t1 t2 : ℕ) :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ expandRecTokBits t1 t2 p.1 p.2) := by
  let enc := encodeProdList unaryUnit unaryUnit
  have he1 := ((pfst.prodMk (pconstN 1) : ComputableInPolyTime enc _ _).comp
    computableInPolyTime_sub_unary).comp computableInPolyTime_encodeUnaryNat
  have hdec : ComputableInPolyTime enc (encodeProdList unaryUnit unaryUnit)
      (fun p : ℕ × ℕ ↦ gridDecode p.2) := psnd.comp computableInPolyTime_gridDecode
  exact pappend (pappend (pappend (pappend (pappend (pappend (pappend (pappend (pappend
    (pconstB (encodeUnaryNat 3 ++ encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ encodeUnaryNat t1)) he1)
    (pconstB (encodeUnaryNat 1 ++ encodeUnaryNat 2 ++ encodeUnaryNat 0 ++ encodeUnaryNat 0 ++
      encodeUnaryNat t2))) he1) (pconstB (encodeUnaryNat 1 ++ encodeUnaryNat 2 ++
        encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ encodeUnaryNat 7))) he1) ((hdec.comp pfst).comp
    computableInPolyTime_encodeUnaryNat)) (pconstB (encodeUnaryNat 8))) he1) ((hdec.comp psnd).comp
      computableInPolyTime_encodeUnaryNat) |>.of_eq fun ⟨_, _⟩ ↦ by
        simp only [Function.comp_apply]; rfl
private lemma computableInPolyTime_expandOneTokBits :
    ComputableInPolyTime (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit))
      (id : List Bool → List Bool) (fun p ↦ expandOneTokBits p.1 p.2.1 p.2.2) := by
  let enc := encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit)
  have htag : ComputableInPolyTime enc unaryUnit (fun p : ℕ × (ℕ × ℕ) ↦ p.1) := pfst
  have hl0 := ((psnd.comp pfst : ComputableInPolyTime enc _ _).prodMk (pconstN 0)).comp
    computableInPolyTime_eq_unary
  have hl1 := ((psnd.comp pfst : ComputableInPolyTime enc _ _).prodMk (pconstN 1)).comp
    computableInPolyTime_eq_unary
  have hi2 := ((psnd.comp psnd : ComputableInPolyTime enc _ _).prodMk (pconstN 2)).comp
    computableInPolyTime_eq_unary
  have hi3 := ((psnd.comp psnd : ComputableInPolyTime enc _ _).prodMk (pconstN 3)).comp
    computableInPolyTime_eq_unary
  have mk (x2 x1 y2 y3 y1 : List (ℕ × ℕ × ℕ)) {f : ℕ × ℕ → List Bool} (hf : ComputableInPolyTime
      (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool) f) :=
    ComputableInPolyTime.ite hl0 (ComputableInPolyTime.ite hi2 (pconstB (encodeTokList x2))
      (pconstB (encodeTokList x1))) (ComputableInPolyTime.ite hl1 (ComputableInPolyTime.ite hi2
        (pconstB (encodeTokList y2)) (ComputableInPolyTime.ite hi3 (pconstB (encodeTokList y3))
          (pconstB (encodeTokList y1)))) (psnd.comp hf))
  exact (ComputableInPolyTime.ite ((htag.prodMk (pconstN 6)).comp computableInPolyTime_le_unary)
    (pappend (pappend (htag.comp computableInPolyTime_encodeUnaryNat) (pconstB (encodeUnaryNat 0)))
      (pconstB (encodeUnaryNat 0))) (ComputableInPolyTime.ite ((htag.prodMk (pconstN 7)).comp
        computableInPolyTime_eq_unary) (mk (formulaToToks a0Two) (formulaToToks a0One)
          (lvl1Toks 7 1 8 1 7 2 8 2) (lvl1Toks 7 1 8 2 7 2 8 1) (lvl1Toks 7 1 7 2 8 1 8 2)
          (computableInPolyTime_expandRecTokBits 7 8)) (ComputableInPolyTime.ite ((htag.prodMk
            (pconstN 8)).comp computableInPolyTime_eq_unary) (mk (formulaToToks b0Two)
              (formulaToToks b0One) (lvl1Toks 7 2 8 2 7 1 8 1) (lvl1Toks 8 1 8 2 7 1 7 2)
              (lvl1Toks 7 2 8 1 7 1 8 2) (computableInPolyTime_expandRecTokBits 8 7))
            (pconstB (encodeTokList [(0, 0, 0)]))))).of_eq fun ⟨_, _, _⟩ ↦ by
              simp only [Function.comp_apply, decide_eq_true_eq]
              dsimp only [expandOneTokBits, lvl0Pair, lvl1Pair]; split_ifs <;> rfl
private lemma computableInPolyTime_numTok :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit numTok :=
  ((((computableInPolyTime_length (id : List Bool → List Bool)).count_lt
    ((computableInPolyTime_list_getD pfst psnd).not)).prodMk (pconstN 3)).comp
    computableInPolyTime_div_unary).of_eq fun _ ↦ rfl
private lemma computableInPolyTime_expandTokList :
    ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) expandTokList := by
  have h0 := (pfst.prodMk (((pconstN 3).prodMk psnd).comp computableInPolyTime_mul_unary)).comp
    computableInPolyTime_nthUnaryToken
  have h1 := (pfst.prodMk (((((pconstN 3).prodMk psnd).comp computableInPolyTime_mul_unary).prodMk
    (pconstN 1)).comp computableInPolyTime_add_unary)).comp computableInPolyTime_nthUnaryToken
  have h2 := (pfst.prodMk (((((pconstN 3).prodMk psnd).comp computableInPolyTime_mul_unary).prodMk
    (pconstN 2)).comp computableInPolyTime_add_unary)).comp computableInPolyTime_nthUnaryToken
  exact (computableInPolyTime_numTok.build_flatMap_bool ((h0.prodMk (h1.prodMk h2)).comp
    computableInPolyTime_expandOneTokBits)).of_eq fun _ ↦ by simp only [Function.comp_apply]; rfl
private def tokCode : ℕ × ℕ × ℕ → List Bool
  | (0, _, _) => botCode | (1, _, _) => andCode | (2, _, _) => orCode | (3, _, _) => impCode
  | (4, _, _) => diaCode | (5, _, _) => boxCode | (6, _, _) => encodeVar 0
  | (7, lvl, idx) => encodeIntModalFormula (formulaA lvl idx)
  | (8, lvl, idx) => encodeIntModalFormula (formulaB lvl idx) | (_, _, _) => botCode
private def tokWeight : ℕ × ℕ × ℕ → ℕ
  | (7, lvl, idx) => (formulaA lvl idx).astSize
  | (8, lvl, idx) => (formulaB lvl idx).astSize | _ => 1
private def tokLevel (t : ℕ × ℕ × ℕ) : ℕ := if t.1 = 7 ∨ t.1 = 8 then t.2.1 + 1 else 0
private lemma formulaToToks_flatMap_tokCode {φ : IntModalFormula ℕ} (hvars : φ.vars ⊆ {0}) :
    (formulaToToks φ).flatMap tokCode = encodeIntModalFormula φ := by
  induction φ with
  | var p => have : p = 0 := by simpa using hvars
             subst this; rfl
  | bot => rfl
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
    simp only [IntModalFormula.vars_and, IntModalFormula.vars_or, IntModalFormula.vars_imp,
      Finset.union_subset_iff] at hvars
    simp [formulaToToks, List.flatMap_append, iha hvars.1, ihb hvars.2, tokCode, List.append_assoc]
  | dia _ iha | box _ iha => simp [formulaToToks, iha hvars, tokCode]
private lemma formulaToToks_spec (φ : IntModalFormula ℕ) :
    ∀ t ∈ formulaToToks φ, t.1 ≤ 6 ∧ t.2.1 = 0 ∧ t.2.2 = 0 := by
  induction φ with
  | var _ | bot => simp [formulaToToks]
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
    intro t ht; simp only [formulaToToks, List.mem_append, List.mem_singleton] at ht
    rcases ht with (rfl | ht) | ht <;> [decide; exact iha t ht; exact ihb t ht]
  | dia _ iha | box _ iha =>
    intro t ht; simp only [formulaToToks, List.mem_append, List.mem_singleton] at ht
    rcases ht with rfl | ht <;> [decide; exact iha t ht]
private lemma formulaToToks_sum_tokWeight (φ : IntModalFormula ℕ) :
    ((formulaToToks φ).map tokWeight).sum = φ.astSize := by
  induction φ with
  | var _ | bot => rfl
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
    simp [formulaToToks, List.map_append, List.sum_append, tokWeight, iha, ihb]; omega
  | dia _ iha | box _ iha => simp [formulaToToks, tokWeight, iha]; omega
private lemma lvl0Pair_eq (isB : Bool) (idx : ℕ) :
    lvl0Pair isB idx = formulaToToks (if isB then formulaB 0 idx else formulaA 0 idx) := by
  cases isB <;> by_cases h2 : idx = 2 <;>
    simp [lvl0Pair, formulaA_def, formulaB_def, levelFormulaPair_def, h2]
private lemma lvl1Pair_code_and_weight (isB : Bool) (idx : ℕ) :
    (lvl1Pair isB idx).flatMap tokCode =
      encodeIntModalFormula (if isB then formulaB 1 idx else formulaA 1 idx) ∧
    ((lvl1Pair isB idx).map tokWeight).sum =
      (if isB then formulaB 1 idx else formulaA 1 idx).astSize := by
  cases isB <;> by_cases h2 : idx = 2 <;> by_cases h3 : idx = 3 <;>
    simp [lvl1Pair, lvl1Toks, tokCode, tokWeight, formulaA_def, formulaB_def, levelFormulaPair_def,
      a1One_def, a1Two_def, a1Three_def, b1One_def, b1Two_def, b1Three_def, h2, h3,
      List.append_assoc] <;> omega
private lemma gridDecode_le_max_three (u : ℕ) :
    (gridDecode u).1 ≤ max u 3 ∧ (gridDecode u).2 ≤ max u 3 := by
  have hs := gridDecode_le_sqrt_add_two u; rcases u with _ | _ | _ | _ | k
  · decide
  · rw [gridDecode_one]; decide
  · rw [gridDecode_two]; decide
  · exact ⟨by rw [gridDecode_three]; decide, by rw [gridDecode_three]; decide⟩
  · rw [show k + 1 + 1 + 1 + 1 = k + 4 by omega] at hs ⊢
    have : 3 * (k + 3) ≤ (k + 3) * (k + 3) := Nat.mul_le_mul (by omega) le_rfl
    have : Nat.sqrt (k + 4) < k + 3 := Nat.sqrt_lt'.mpr (by rw [Nat.pow_two]; omega)
    omega
private lemma expandBranch_code_weight (isB : Bool) (lvl idx : ℕ) :
    (expandBranch isB lvl idx).flatMap tokCode =
      encodeIntModalFormula (if isB then formulaB lvl idx else formulaA lvl idx) ∧
    ((expandBranch isB lvl idx).map tokWeight).sum =
      (if isB then formulaB lvl idx else formulaA lvl idx).astSize := by
  by_cases h0 : lvl = 0
  · subst h0; cases isB <;> simp only [expandBranch, ↓reduceIte, Bool.false_eq_true, lvl0Pair_eq]
    · exact ⟨formulaToToks_flatMap_tokCode (vars_formulaA_subset 0 idx),
        formulaToToks_sum_tokWeight _⟩
    · exact ⟨formulaToToks_flatMap_tokCode (vars_formulaB_subset 0 idx),
        formulaToToks_sum_tokWeight _⟩
  · by_cases h1 : lvl = 1
    · subst h1; cases isB <;> simp only [expandBranch, h0, ↓reduceIte, Bool.false_eq_true] <;>
        exact lvl1Pair_code_and_weight _ idx
    · obtain ⟨k, rfl⟩ : ∃ k, lvl = k + 2 := ⟨lvl - 2, by omega⟩
      cases isB <;> refine ⟨by simp only [expandBranch, h0, h1, ↓reduceIte, Bool.false_eq_true,
        recToks, show k + 2 - 1 = k + 1 from rfl, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, tokCode, formulaA_add_two, formulaB_add_two, encodeIntModalFormula_imp,
        encodeIntModalFormula_or, List.append_assoc], by simp only [expandBranch, h0, h1,
          ↓reduceIte, Bool.false_eq_true, recToks, show k + 2 - 1 = k + 1 from rfl, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, tokWeight, formulaA_add_two,
          formulaB_add_two, IntModalFormula.astSize_imp, IntModalFormula.astSize_or]; omega⟩
private lemma expandBranch_tokLevel_bounds (isB : Bool) {lvl idx K R : ℕ} (hlvl : lvl ≤ K)
    (hidx : idx ≤ max R 3) {t' : ℕ × ℕ × ℕ} (ht' : t' ∈ expandBranch isB lvl idx) :
    tokLevel t' ≤ lvl ∧ t'.1 ≤ 8 ∧ t'.2.1 ≤ K ∧ t'.2.2 ≤ max R 3 := by
  by_cases h0 : lvl = 0
  · simp only [expandBranch, h0, ↓reduceIte, lvl0Pair_eq] at ht'
    have h := formulaToToks_spec _ t' ht'; rcases t' with ⟨a, l, i⟩; dsimp only at h
    simp [tokLevel, show ¬(a = 7 ∨ a = 8) by omega]; omega
  · by_cases h1 : lvl = 1
    · subst h1; simp only [expandBranch, h0, ↓reduceIte, lvl1Pair] at ht'
      cases isB <;> dsimp only at ht' <;> split_ifs at ht' <;> simp only [lvl1Toks, List.mem_cons,
        List.mem_nil_iff, or_false] at ht' <;> rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> simp [tokLevel]
    · simp only [expandBranch, h0, h1, ↓reduceIte] at ht'; have := gridDecode_le_max_three idx
      cases isB <;> dsimp only [recToks] at ht' <;> simp only [List.mem_cons, List.mem_nil_iff,
        or_false] at ht' <;> rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [tokLevel] <;> omega
private lemma expandOneTok_code_weight (t : ℕ × ℕ × ℕ) :
    (expandOneTok t).flatMap tokCode = tokCode t ∧
    ((expandOneTok t).map tokWeight).sum = tokWeight t := by
  rcases t with ⟨tag, lvl, idx⟩; dsimp only [expandOneTok]; split_ifs with h6 h7 h8
  · rcases tag with _ | _ | _ | _ | _ | _ | _ | _ <;> first | omega | simp [tokCode, tokWeight]
  · subst h7; exact expandBranch_code_weight false lvl idx
  · subst h8; exact expandBranch_code_weight true lvl idx
  · rcases tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      first | omega | simp [tokCode, tokWeight]
private lemma astSize_formulaAB_lt :
    ∀ k idx : ℕ, (formulaA k idx).astSize < l0 * 5 ^ k ∧ (formulaB k idx).astSize < l0 * 5 ^ k
  | 0, _ | 1, _ => by
    rw [formulaA_def, formulaB_def, levelFormulaPair_def, l0_eq]; dsimp only; split_ifs <;> decide
  | k + 2, idx => by
    have := astSize_formulaAB_lt (k + 1) 1; have := astSize_formulaAB_lt (k + 1) (gridDecode idx).1
    have := astSize_formulaAB_lt (k + 1) (gridDecode idx).2
    have hpow : l0 * 5 ^ (k + 2) = 5 * (l0 * 5 ^ (k + 1)) := by rw [pow_succ']; ring
    have : 1 ≤ l0 * 5 ^ (k + 1) := Nat.mul_pos l0_pos (Nat.pow_pos (by decide))
    rw [formulaA_add_two, formulaB_add_two, hpow]
    simp only [IntModalFormula.astSize_imp, IntModalFormula.astSize_or]; omega
private def tokListIter (isB : Bool) (K r : ℕ) : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => [(if isB then 8 else 7, K, r)] | j + 1 => (tokListIter isB K r j).flatMap expandOneTok
private lemma tokListIter_invariants (isB : Bool) (K r j : ℕ) :
    ∀ t ∈ tokListIter isB K r j,
      tokLevel t ≤ K + 1 - j ∧ t.1 ≤ 8 ∧ t.2.1 ≤ K ∧ t.2.2 ≤ max r 3 := by
  induction j with
  | zero => intro t ht; simp only [tokListIter, List.mem_singleton] at ht; subst ht
            cases isB <;> simp [tokLevel]
  | succ j ih =>
    intro t ht; rw [tokListIter, List.mem_flatMap] at ht
    rcases ht with ⟨⟨tag, lvl, idx⟩, ht₀, hm⟩
    have h0 := ih _ ht₀; dsimp only [expandOneTok] at hm; dsimp only at h0
    split_ifs at hm with h6 h7 h8
    · simp only [List.mem_singleton] at hm; subst hm
      simp [tokLevel, show ¬(tag = 7 ∨ tag = 8) by omega]; omega
    · have := expandBranch_tokLevel_bounds false h0.2.2.1 h0.2.2.2 hm
      have : tokLevel (tag, lvl, idx) = lvl + 1 := by simp [tokLevel, h7]
      omega
    · have := expandBranch_tokLevel_bounds true h0.2.2.1 h0.2.2.2 hm
      have : tokLevel (tag, lvl, idx) = lvl + 1 := by simp [tokLevel, h8]
      omega
    · simp only [List.mem_singleton] at hm; subst hm; simp [tokLevel]
private lemma tokListIter_length_le (isB : Bool) (K r j : ℕ) :
    (tokListIter isB K r j).length ≤ l0 * 5 ^ K := by
  have hle (ts : List (ℕ × ℕ × ℕ)) : ts.length ≤ (ts.map tokWeight).sum := by
    induction ts with
    | nil => simp
    | cons t _ ih =>
      have h1 : 1 ≤ tokWeight t := by
        rcases t with ⟨tag, lvl, idx⟩; rcases tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _
        all_goals first | exact Nat.le_refl 1 | exact (formulaA lvl idx).astSize_pos |
          exact (formulaB lvl idx).astSize_pos
      simp [List.length_cons, List.sum_cons]; omega
  have hflat (ts : List (ℕ × ℕ × ℕ)) :
      ((ts.flatMap expandOneTok).map tokWeight).sum = (ts.map tokWeight).sum := by
    induction ts with | nil => rfl | cons t _ ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, (expandOneTok_code_weight t).2,
        List.map_cons, List.sum_cons, ih]
  have hsum : ((tokListIter isB K r j).map tokWeight).sum =
      tokWeight (if isB then 8 else 7, K, r) := by
    induction j with | zero => simp [tokListIter] | succ j ih => rw [tokListIter, hflat, ih]
  have hlen := (hle (tokListIter isB K r j)).trans_eq hsum
  have := astSize_formulaAB_lt K r; cases isB
  · simp only [Bool.false_eq_true, ↓reduceIte, tokWeight] at hlen; omega
  · simp only [↓reduceIte, tokWeight] at hlen; omega
private lemma length_encodeTokList_le {ts : List (ℕ × ℕ × ℕ)} {B : ℕ}
    (hB : ∀ t ∈ ts, t.1 + t.2.1 + t.2.2 + 3 ≤ B) : (encodeTokList ts).length ≤ ts.length * B := by
  induction ts with | nil => simp [encodeTokList] | cons t ts ih =>
    have := hB t List.mem_cons_self; have := ih fun x hx ↦ hB x (List.mem_cons_of_mem _ hx)
    rw [show t :: ts = [t] ++ ts from rfl, show encodeTokList ([t] ++ ts) =
      encodeTokList [t] ++ encodeTokList ts by simp [encodeTokList],
      List.length_append, show (encodeTokList [t]).length = t.1 + t.2.1 + t.2.2 + 3 by
        simp [encodeTokList, encodeUnaryNat_def]; omega,
      List.length_append, List.length_singleton, Nat.add_comm 1 ts.length, Nat.add_one_mul]; omega
private def tokTagToCode (tag : ℕ) : List Bool :=
  if tag = 0 then botCode else if tag = 1 then andCode else if tag = 2 then orCode
  else if tag = 3 then impCode else if tag = 4 then diaCode else if tag = 5 then boxCode
  else encodeVar 0
private def decodeTokListToFormulaBits (s : List Bool) : List Bool :=
  (List.range (numTok s)).flatMap fun m ↦ tokTagToCode (nthUnaryToken s (3 * m))
private lemma decodeTokListToFormulaBits_encodeTokList (ts : List (ℕ × ℕ × ℕ))
    (h : ∀ t ∈ ts, t.1 ≤ 6) :
    decodeTokListToFormulaBits (encodeTokList ts) = ts.flatMap tokCode := by
  rw [decodeTokListToFormulaBits, numTok_encodeTokList, List.flatMap_def,
    show (List.range ts.length).map (fun m ↦ tokTagToCode (nthUnaryToken (encodeTokList ts)
      (3 * m))) = ts.map tokCode from List.ext_getElem (by simp) fun m hm _ ↦ by
      have hm' : m < ts.length := by simpa using hm
      simp only [List.getElem_map, List.getElem_range, (nthUnaryToken_encodeTokList ts hm').1]
      have htag : ts[m].1 ≤ 6 := h ts[m] (List.getElem_mem hm')
      rcases htok : ts[m] with ⟨tag, lvl, idx⟩; rw [htok] at htag
      rcases tag with _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega, List.flatMap_def]
private lemma levelFormulaBits_bound (L : List Bool) (isB : Bool) (r j : ℕ) :
    (encodeTokList (tokListIter isB (targetLevelStream L) r j)).length ≤
      (Polynomial.C (l0 * 5 ^ (k0 + 1)) * Polynomial.X *
        (Polynomial.X + Polynomial.C (k0 + 14))).eval (L.length + r + 1) := by
  let K := targetLevelStream L
  have hn_le : streamSymbolLen L ≤ L.length := by
    rw [streamSymbolLen_def]; exact (List.length_filter_le _ _).trans (by
      rw [List.length_range, numBlocks_def]; exact Nat.div_le_self _ _)
  have hl0_pow : l0 * 5 ^ K ≤ l0 * 5 ^ (k0 + 1) * (L.length + 1) := by
    dsimp only [K]; rw [targetLevelStream_def]; rcases lt_or_ge (streamSymbolLen L) l0 with h | h
    · rw [minLevel_eq_zero_of_lt h, zero_add]
      exact (Nat.mul_le_mul_left l0 (Nat.pow_le_pow_right (by decide) (Nat.le_succ k0))).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    · have := one_le_minLevel_of_le h
      have hleast := minLevel_least (streamSymbolLen L) (minLevel (streamSymbolLen L) - 1)
        (by omega)
      rw [show minLevel (streamSymbolLen L) + k0 =
        (minLevel (streamSymbolLen L) - 1) + (k0 + 1) by omega, pow_add, ← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (hleast.trans hn_le)).trans (Nat.le_trans
        (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_mul_of_pos_left _ l0_pos)) (Nat.mul_comm _ _).le)
  have hK_le : K ≤ L.length + k0 := by
    dsimp only [K]; rw [targetLevelStream_def]
    exact Nat.add_le_add_right ((minLevel_le _).trans hn_le) k0
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  exact (length_encodeTokList_le (ts := tokListIter isB K r j) (B := K + r + 14) fun t ht ↦ by
    have htb := (tokListIter_invariants isB K r j t ht).2; omega).trans ((Nat.mul_le_mul
      ((tokListIter_length_le isB K r j).trans hl0_pow)
      (show K + r + 14 ≤ L.length + r + 1 + (k0 + 14) by omega)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))))
/-- Computing the 4-bit encoding of `formulaA (targetLevelStream L) r` or
`formulaB (targetLevelStream L) r` from `(L, (isB, r))` is polynomial-time computable. -/
theorem computableInPolyTime_levelFormulaBits :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (encodeProdList encodeBool unaryUnit))
      (id : List Bool → List Bool) (fun p ↦ encodeIntModalFormula (if p.2.1 then
        formulaB (targetLevelStream p.1) p.2.2 else formulaA (targetLevelStream p.1) p.2.2)) := by
  let enc := encodeProdList (id : List Bool → List Bool) (encodeProdList encodeBool unaryUnit)
  have hK := (pfst : ComputableInPolyTime enc (id : List Bool → List Bool) _).comp
    computableInPolyTime_targetLevelStream
  let init : List Bool × (Bool × ℕ) → List Bool := fun p ↦
    encodeTokList [(if p.2.1 then 8 else 7, targetLevelStream p.1, p.2.2)]
  have hinit : ComputableInPolyTime enc (id : List Bool → List Bool) init :=
    (pappend (pappend ((ComputableInPolyTime.ite (psnd.comp pfst) (pconstN 8) (pconstN 7)).comp
      computableInPolyTime_encodeUnaryNat) (hK.comp computableInPolyTime_encodeUnaryNat))
      ((psnd.comp psnd).comp computableInPolyTime_encodeUnaryNat)).of_eq fun ⟨_, _, _⟩ ↦ by
        simp [init, encodeTokList, List.append_assoc]
  let step : ((List Bool × (Bool × ℕ)) × ℕ) × List Bool → List Bool := fun q ↦ expandTokList q.2
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step := psnd.comp computableInPolyTime_expandTokList
  have hinv : ∀ (p : List Bool × (Bool × ℕ)) (j : ℕ),
      iterUnary step init p j = encodeTokList (tokListIter p.2.1 (targetLevelStream p.1) p.2.2 j) :=
    fun ⟨_, _, _⟩ j ↦ by induction j with | zero => rw [iterUnary_zero]; rfl | succ j ih =>
      rw [iterUnary_succ]; dsimp only [step]; rw [ih, expandTokList_encodeTokList]; rfl
  have hiter := (hK.comp computableInPolyTime_succ_unary).iterate_unary hinit hstep
    (Polynomial.C (l0 * 5 ^ (k0 + 1)) * Polynomial.X * (Polynomial.X + Polynomial.C (k0 + 14)))
    fun ⟨L, isB, r⟩ j _ ↦ by
      rw [hinv, show (enc (L, (isB, r))).length = L.length + r + 1 by simp [enc, encodeBool]; omega]
      exact levelFormulaBits_bound L isB r j
  have heq (k : ℕ) := ((computableInPolyTime_id unaryUnit).prodMk (pconstN k)).comp
    computableInPolyTime_eq_unary
  have hdec : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      decodeTokListToFormulaBits :=
    (computableInPolyTime_numTok.build_flatMap_bool (((pfst.prodMk (((pconstN 3).prodMk psnd).comp
      computableInPolyTime_mul_unary)).comp computableInPolyTime_nthUnaryToken).comp
      ((ComputableInPolyTime.ite (heq 0) (pconstB botCode) (ComputableInPolyTime.ite (heq 1)
        (pconstB andCode) (ComputableInPolyTime.ite (heq 2) (pconstB orCode)
          (ComputableInPolyTime.ite (heq 3) (pconstB impCode) (ComputableInPolyTime.ite (heq 4)
            (pconstB diaCode) (ComputableInPolyTime.ite (heq 5) (pconstB boxCode)
              (pconstB (encodeVar 0)))))))).of_eq fun _ ↦ by
                simp only [Function.comp_apply, id_eq, decide_eq_true_eq]; rfl))).of_eq
      fun _ ↦ by simp only [Function.comp_apply]; rfl
  refine (hiter.comp hdec).of_eq fun ⟨L, isB, r⟩ ↦ ?_; dsimp only [Function.comp_apply]
  change decodeTokListToFormulaBits (iterUnary step init (L, isB, r) (targetLevelStream L + 1)) = _
  rw [hinv (L, (isB, r)) (targetLevelStream L + 1), decodeTokListToFormulaBits_encodeTokList]
  · induction (targetLevelStream L + 1) with
    | zero => cases isB <;> simp [tokListIter, tokCode]
    | succ j ih =>
      rw [tokListIter, List.flatMap_assoc, ← ih, show (fun t ↦ (expandOneTok t).flatMap tokCode) =
        tokCode from funext fun t ↦ (expandOneTok_code_weight t).1]
  · intro t ht; have := tokListIter_invariants isB (targetLevelStream L) r
      (targetLevelStream L + 1) t ht
    rcases t with ⟨tag, _, _⟩; dsimp only [tokLevel] at this
    by_cases h78 : tag = 7 ∨ tag = 8
    · simp [h78] at this
    · omega

/-! ### Step 5: Final Polish stream substitution `starStreamRewrite` -/
/-- Single 4-bit block rewrite step at index `i` of formula stream `L`. -/
def starStreamStep (L : List Bool) (i : ℕ) : List Bool :=
  if blockEqCode L i varHeadCode then
    let K := targetLevelStream L; let r := streamVarRank L i
    orCode ++ encodeIntModalFormula (formulaA K r) ++ encodeIntModalFormula (formulaB K r)
  else if blockEqCode L i bit0Code || blockEqCode L i bit1Code ||
      blockEqCode L i varEndCode then []
  else blockAt L i
lemma starStreamStep_def (L : List Bool) (i : ℕ) : starStreamStep L i =
    if blockEqCode L i varHeadCode then
      let K := targetLevelStream L; let r := streamVarRank L i
      orCode ++ encodeIntModalFormula (formulaA K r) ++ encodeIntModalFormula (formulaB K r)
    else if blockEqCode L i bit0Code || blockEqCode L i bit1Code ||
        blockEqCode L i varEndCode then []
    else blockAt L i := rfl
/-- Single-pass Polish-stream rewrite computing `encodeIntModalFormula (starFormula φ)` directly
on `encodeIntModalFormula φ`. -/
def starStreamRewrite (L : List Bool) : List Bool :=
  (List.range (numBlocks L)).flatMap (starStreamStep L)
lemma starStreamRewrite_def (L : List Bool) :
    starStreamRewrite L = (List.range (numBlocks L)).flatMap (starStreamStep L) := rfl
private lemma starStreamStep_blockCode {L A C : List Bool} {i : ℕ} {k : Fin 10} (hk : k.val ≤ 5)
    (hL : L = A ++ blockCode k ++ C) (hA : A.length = 4 * i) :
    starStreamStep L i = blockCode k := by
  have hb {j : Fin 10} (hj : 6 ≤ j.val) (hl : (blockCode j).length = 4) :
      blockEqCode L i (blockCode j) = false := by
    rw [hL, blockEqCode_append_eq (i := i) hA (length_blockCode k) hl,
      decide_eq_false (blockCode_ne_of_le_five hk hj)]
  have h1 := hb (j := 6) (by decide) length_varHeadCode; rw [blockCode_six] at h1
  have h2 := hb (j := 8) (by decide) length_bit0Code; rw [blockCode_eight] at h2
  have h3 := hb (j := 9) (by decide) length_bit1Code; rw [blockCode_nine] at h3
  have h4 := hb (j := 7) (by decide) length_varEndCode; rw [blockCode_seven] at h4
  simp only [starStreamStep_def, h1, h2, h3, h4, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    show blockAt L i = blockCode k by rw [hL]; exact blockAt_append_eq hA (length_blockCode k)]
private abbrev StarAuxProp (φ₀ ψ : IntModalFormula ℕ) : Prop :=
  ∀ (offset : ℕ) (pre suf : List Bool), pre.length = 4 * offset →
    encodeIntModalFormula φ₀ = pre ++ encodeIntModalFormula ψ ++ suf →
    ((List.range (numBlocks (encodeIntModalFormula ψ))).flatMap fun j ↦
      starStreamStep (encodeIntModalFormula φ₀) (offset + j)) =
      encodeIntModalFormula (ψ.bind (starSubst φ₀))
private lemma starStreamRewrite_binary {φ₀ φ a b : IntModalFormula ℕ} {k : Fin 10} (hk : k.val ≤ 5)
    (hnum : numBlocks (encodeIntModalFormula φ) =
      1 + numBlocks (encodeIntModalFormula a) + numBlocks (encodeIntModalFormula b))
    (henc : encodeIntModalFormula φ =
      blockCode k ++ encodeIntModalFormula a ++ encodeIntModalFormula b)
    (hbind : encodeIntModalFormula (φ.bind (starSubst φ₀)) =
      blockCode k ++ encodeIntModalFormula (a.bind (starSubst φ₀)) ++
        encodeIntModalFormula (b.bind (starSubst φ₀)))
    (iha : StarAuxProp φ₀ a) (ihb : StarAuxProp φ₀ b) : StarAuxProp φ₀ φ := by
  intro offset pre suf hpre hL; have := four_mul_numBlocks_encodeIntModalFormula a
  rw [henc] at hL; rw [hnum, hbind, list_range_add, list_range_add, List.flatMap_append,
    List.flatMap_append]
  have ha := iha (offset + 1) (pre ++ blockCode k) (encodeIntModalFormula b ++ suf)
    (by simp [hpre, length_blockCode]; omega) (by rw [hL]; simp only [List.append_assoc])
  have hb := ihb (offset + 1 + numBlocks (encodeIntModalFormula a))
    (pre ++ blockCode k ++ encodeIntModalFormula a) suf
    (by simp [hpre, length_blockCode]; omega) (by rw [hL]; simp only [List.append_assoc])
  simp only [List.range_one, List.flatMap_singleton, Nat.add_zero, List.flatMap_map,
    starStreamStep_blockCode hk (by simpa [List.append_assoc] using hL) hpre]
  rw [show (fun x ↦ starStreamStep (encodeIntModalFormula φ₀) (offset + (1 + x))) = fun x ↦
    starStreamStep (encodeIntModalFormula φ₀) (offset + 1 + x) from funext fun _ ↦ by
      rw [Nat.add_assoc], ha, show (fun x ↦ starStreamStep (encodeIntModalFormula φ₀) (offset +
    (1 + numBlocks (encodeIntModalFormula a) + x))) = fun x ↦ starStreamStep
      (encodeIntModalFormula φ₀) (offset + 1 + numBlocks (encodeIntModalFormula a) + x) from
    funext fun _ ↦ by congr 1; omega, hb, List.append_assoc]
private lemma starStreamRewrite_unary {φ₀ φ a : IntModalFormula ℕ} {k : Fin 10} (hk : k.val ≤ 5)
    (hnum : numBlocks (encodeIntModalFormula φ) = 1 + numBlocks (encodeIntModalFormula a))
    (henc : encodeIntModalFormula φ = blockCode k ++ encodeIntModalFormula a)
    (hbind : encodeIntModalFormula (φ.bind (starSubst φ₀)) =
      blockCode k ++ encodeIntModalFormula (a.bind (starSubst φ₀)))
    (iha : StarAuxProp φ₀ a) : StarAuxProp φ₀ φ := by
  intro offset pre suf hpre hL; rw [henc] at hL; rw [hnum, hbind, list_range_add,
    List.flatMap_append]
  have ha := iha (offset + 1) (pre ++ blockCode k) suf (by simp [hpre, length_blockCode]; omega)
    (by rw [hL]; simp only [List.append_assoc])
  simp only [List.range_one, List.flatMap_singleton, Nat.add_zero, List.flatMap_map,
    starStreamStep_blockCode hk (by simpa [List.append_assoc] using hL) hpre]
  rw [show (fun x ↦ starStreamStep (encodeIntModalFormula φ₀) (offset + (1 + x))) = fun x ↦
    starStreamStep (encodeIntModalFormula φ₀) (offset + 1 + x) from funext fun _ ↦ by
      rw [Nat.add_assoc], ha]
private lemma starStreamRewrite_var {φ₀ : IntModalFormula ℕ} {p : ℕ} : StarAuxProp φ₀ (.var p) := by
  intro offset pre suf hpre hL
  rw [numBlocks_var, list_range_add, list_range_add, List.flatMap_append, List.flatMap_append]
  have hhead : blockEqCode (encodeIntModalFormula φ₀) offset varHeadCode = true := by
    rw [hL, encodeIntModalFormula_var, encodeVar_def]
    have heq := blockEqCode_append_eq (A := pre) (B := varHeadCode)
      (C := encodeVarBits p ++ varEndCode ++ suf) (c := varHeadCode) (i := offset) hpre
      length_varHeadCode length_varHeadCode
    simp only [List.append_assoc] at heq ⊢; rw [heq]; decide
  have hrank := streamVarRank_encodeIntModalFormula (by simpa [encodeIntModalFormula_var] using hL)
    hpre
  have hhead_part : ((List.range 1).flatMap fun j ↦
      starStreamStep (encodeIntModalFormula φ₀) (offset + j)) =
      encodeIntModalFormula ((IntModalFormula.var p).bind (starSubst φ₀)) := by
    simp only [List.range_one, List.flatMap_singleton, Nat.add_zero, starStreamStep_def, hhead,
      ↓reduceIte, targetLevelStream_encodeIntModalFormula, hrank, IntModalFormula.bind_var,
      starSubst_def, encodeIntModalFormula_or]
  have hbits : ((List.range ((Nat.size p).max 1)).map (1 + ·) |>.flatMap fun j ↦
      starStreamStep (encodeIntModalFormula φ₀) (offset + j)) = [] := by
    rw [List.flatMap_eq_nil_iff]; intro j hj; rcases List.mem_map.mp hj with ⟨t, ht, rfl⟩
    rw [List.mem_range] at ht; rcases encodeVarBits_block_split ht with ⟨A', B', C', hb, hA', hB'⟩
    have hLs : encodeIntModalFormula φ₀ = (pre ++ varHeadCode ++ A') ++ B' ++
        (C' ++ varEndCode ++ suf) := by
      rw [hL, encodeIntModalFormula_var, encodeVar_def, hb]; simp only [List.append_assoc]
    have hAl : (pre ++ varHeadCode ++ A').length = 4 * (offset + (1 + t)) := by
      simp only [List.length_append, hpre, length_varHeadCode, hA']; omega
    have hBl : B'.length = 4 := by rcases hB' with rfl | rfl <;> rfl
    simp only [starStreamStep_def, show blockEqCode (encodeIntModalFormula φ₀) (offset + (1 + t))
        varHeadCode = false by
      rw [hLs, blockEqCode_append_eq (i := offset + (1 + t)) hAl hBl length_varHeadCode]
      rcases hB' with rfl | rfl
      · exact decide_eq_false (blockCode_ne_of_ne (i := 8) (j := 6) (by decide))
      · exact decide_eq_false (blockCode_ne_of_ne (i := 9) (j := 6) (by decide)),
      show (blockEqCode (encodeIntModalFormula φ₀) (offset + (1 + t)) bit0Code ||
          blockEqCode (encodeIntModalFormula φ₀) (offset + (1 + t)) bit1Code ||
          blockEqCode (encodeIntModalFormula φ₀) (offset + (1 + t)) varEndCode) = true by
        rcases hB' with rfl | rfl
        · simp [show blockEqCode (encodeIntModalFormula φ₀) (offset + (1 + t)) bit0Code = true by
            rw [hLs, blockEqCode_append_eq (i := offset + (1 + t)) hAl hBl length_bit0Code]; decide]
        · simp [show blockEqCode (encodeIntModalFormula φ₀) (offset + (1 + t)) bit1Code = true by
            rw [hLs, blockEqCode_append_eq (i := offset + (1 + t)) hAl hBl length_bit1Code]
            decide], Bool.false_eq_true, ↓reduceIte]
  have hend : ((List.range 1).map (1 + (Nat.size p).max 1 + ·) |>.flatMap fun j ↦
      starStreamStep (encodeIntModalFormula φ₀) (offset + j)) = [] := by
    have hLs : encodeIntModalFormula φ₀ = (pre ++ varHeadCode ++ encodeVarBits p) ++ varEndCode ++
        suf := by rw [hL, encodeIntModalFormula_var, encodeVar_def]; simp only [List.append_assoc]
    have hAl : (pre ++ varHeadCode ++ encodeVarBits p).length =
        4 * (offset + (1 + (Nat.size p).max 1)) := by
      simp only [List.length_append, hpre, length_varHeadCode, length_encodeVarBits]; omega
    simp only [List.range_one, List.map_singleton, Nat.add_zero, List.flatMap_singleton,
      starStreamStep_def, show blockEqCode (encodeIntModalFormula φ₀)
        (offset + (1 + (Nat.size p).max 1)) varHeadCode = false by
      rw [hLs, blockEqCode_append_eq (i := offset + (1 + (Nat.size p).max 1)) hAl
        length_varEndCode length_varHeadCode]
      exact decide_eq_false (blockCode_ne_of_ne (i := 7) (j := 6) (by decide)),
      show blockEqCode (encodeIntModalFormula φ₀) (offset + (1 + (Nat.size p).max 1)) varEndCode =
        true by rw [hLs, blockEqCode_append_eq (i := offset + (1 + (Nat.size p).max 1)) hAl
          length_varEndCode length_varEndCode]; decide,
      Bool.or_true, Bool.false_eq_true, ↓reduceIte]
  rw [hhead_part, hbits, hend, List.append_nil, List.append_nil]
private lemma starStreamRewrite_aux (φ₀ ψ : IntModalFormula ℕ) : StarAuxProp φ₀ ψ := by
  induction ψ with
  | var _ => exact starStreamRewrite_var
  | bot =>
    intro offset pre suf hpre hL; rw [numBlocks_bot, List.range_one, List.flatMap_singleton,
      Nat.add_zero, IntModalFormula.bind_bot, encodeIntModalFormula_bot, ← blockCode_zero]
    rw [encodeIntModalFormula_bot, ← blockCode_zero] at hL
    exact starStreamStep_blockCode (k := 0) (by decide) hL hpre
  | and a b iha ihb =>
    exact starStreamRewrite_binary (k := 1) (by decide) (numBlocks_binary length_andCode
      (encodeIntModalFormula_and a b)) (by simp [encodeIntModalFormula_and])
      (by simp [encodeIntModalFormula_and]) iha ihb
  | or a b iha ihb =>
    exact starStreamRewrite_binary (k := 2) (by decide) (numBlocks_binary length_orCode
      (encodeIntModalFormula_or a b)) (by simp [encodeIntModalFormula_or])
      (by simp [encodeIntModalFormula_or]) iha ihb
  | imp a b iha ihb =>
    exact starStreamRewrite_binary (k := 3) (by decide) (numBlocks_binary length_impCode
      (encodeIntModalFormula_imp a b)) (by simp [encodeIntModalFormula_imp])
      (by simp [encodeIntModalFormula_imp]) iha ihb
  | dia a iha =>
    exact starStreamRewrite_unary (k := 4) (by decide) (numBlocks_unary length_diaCode
      (encodeIntModalFormula_dia a)) (by simp [encodeIntModalFormula_dia])
      (by simp [encodeIntModalFormula_dia]) iha
  | box a iha =>
    exact starStreamRewrite_unary (k := 5) (by decide) (numBlocks_unary length_boxCode
      (encodeIntModalFormula_box a)) (by simp [encodeIntModalFormula_box])
      (by simp [encodeIntModalFormula_box]) iha
/-- On `encodeIntModalFormula φ`, `starStreamRewrite` produces
`encodeIntModalFormula (starFormula φ)`. -/
@[simp, grind =] theorem starStreamRewrite_encodeIntModalFormula (φ : IntModalFormula ℕ) :
    starStreamRewrite (encodeIntModalFormula φ) = encodeIntModalFormula (starFormula φ) := by
  rw [starStreamRewrite_def, starFormula_def]
  simpa only [Nat.zero_add] using starStreamRewrite_aux φ φ 0 [] [] rfl (by simp)
/-- Computing `starStreamRewrite` on `List Bool` is polynomial-time computable. -/
theorem computableInPolyTime_starStreamRewrite :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      starStreamRewrite := by
  have mkF (b : Bool) : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun q : List Bool × ℕ ↦ encodeIntModalFormula (if b then
        formulaB (targetLevelStream q.1) (streamVarRank q.1 q.2) else
        formulaA (targetLevelStream q.1) (streamVarRank q.1 q.2))) :=
    ((pfst.prodMk ((pconst b).prodMk computableInPolyTime_streamVarRank)).comp
      computableInPolyTime_levelFormulaBits).of_eq fun ⟨_, _⟩ ↦ rfl
  exact (computableInPolyTime_numBlocks.build_flatMap_bool ((ComputableInPolyTime.ite
    (computableInPolyTime_blockEqCode varHeadCode) (pappend (pappend (pconstB orCode) (mkF false))
      (mkF true)) (ComputableInPolyTime.ite (((computableInPolyTime_blockEqCode bit0Code).or
        (computableInPolyTime_blockEqCode bit1Code)).or (computableInPolyTime_blockEqCode
          varEndCode)) (pconstB ([] : List Bool)) computableInPolyTime_blockAt)).of_eq
    fun ⟨_, _⟩ ↦ rfl : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      _ (fun q : List Bool × ℕ ↦ starStreamStep q.1 q.2))).of_eq fun _ ↦ by dsimp only; rfl
/-- `starFormula` (`φ ↦ φ*`) is computable in polynomial time under `encodeIntModalFormula`. -/
theorem computableInPolyTime_starFormula :
    ComputableInPolyTime encodeIntModalFormula encodeIntModalFormula starFormula :=
  computableInPolyTime_starStreamRewrite.reencode fun φ ↦
    (starStreamRewrite_encodeIntModalFormula φ).symm

end Papers.arxiv_2306_15202
