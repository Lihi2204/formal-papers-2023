module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Keiser, Daniel Lemire, "On-Demand
   JSON: A Better Way to Parse Documents?", arXiv:2312.17149, https://arxiv.org/abs/2312.17149,
   DOI: https://doi.org/10.1002/spe.3313. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Convert
import Mathlib.Tactic.SplitIfs

/-!
# JSON Syntax, DOM Trees, and Stage-1 Pseudo-Structural Indexing

Formalizes the JSON document model and Stage-1 pseudo-structural indexing semantics described in
Sections 1–2 of Keiser and Lemire, *"On-Demand JSON: A Better Way to Parse Documents?"*
(`arXiv:2312.17149`, `main.tex:230-236, 431-441, 481-488`).

## Main definitions

- `isStructuralChar`, `isJsonWhitespace`, `isScalarChar`, `isValueStartChar`: character classes
  governing JSON tokenization outside quoted strings.
- `isWellFormedNumber`: RFC 8259 JSON number lexeme validator.
- `escapeChars`, `unescapeChars`: JSON string escaping and unescaping operations.
- `JsonValue`: inductive JSON DOM tree covering the four primitive types (null, Boolean, number,
  string) and two composed types (arrays and objects).
- `WellFormedJson`, `UniqueKeys`, `domNodes`, `serialize`: structural well-formedness,
  object-key uniqueness, DOM tree node count, and canonical character serialization.
- `stage1Scan`, `stage1Index`: character-level Stage-1 pseudo-structural indexer tracking
  quoted-string, backslash-escape, and scalar-run state.

## Main results

- `unescapeChars_escapeChars`: exact round-trip invertibility of string escaping.
- `stage1Index_strictlyIncreasing`, `stage1Index_lt_length`, `stage1Index_length_le`:
  monotonicity, bounds, and length invariant of the Stage-1 structural index.
- `stage1Scan_inString_escapeChars`, `stage1Scan_scalar_run`: compositional behavior of Stage-1
  scanning over escaped strings and unquoted scalar tokens.
-/

public section

namespace Papers.arxiv_2312_17149

/-- The six JSON structural characters (`[`, `{`, `]`, `}`, `:`, `,`), per `main.tex:230, 433`. -/
@[expose] def isStructuralChar (c : Char) : Bool :=
  c == '[' || c == '{' || c == ']' || c == '}' || c == ':' || c == ','

/-- The four RFC 8259 JSON whitespace characters outside strings (space, horizontal tab, line feed,
carriage return), per `main.tex:438`. -/
@[expose] def isJsonWhitespace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- ASCII decimal digit predicate (`'0'` through `'9'`). -/
@[expose] def isDigitChar (c : Char) : Bool :=
  '0'.toNat ≤ c.toNat && c.toNat ≤ '9'.toNat

/-- Nonzero ASCII decimal digit predicate (`'1'` through `'9'`). -/
@[expose] def isNonZeroDigit (c : Char) : Bool :=
  '1'.toNat ≤ c.toNat && c.toNat ≤ '9'.toNat

/-- Characters belonging to an unquoted scalar token outside strings (neither structural,
whitespace, nor a quote). -/
@[expose] def isScalarChar (c : Char) : Bool :=
  !isStructuralChar c && !isJsonWhitespace c && c != '"'

/-- Value-start characters recognized outside strings: `"` for strings/keys, `-` or `0..9` for
numbers, and `n`, `t`, `f` for `null`, `true`, `false` (`main.tex:484-488`). -/
@[expose] def isValueStartChar (c : Char) : Bool :=
  c == '"' || c == '-' || isDigitChar c || c == 'n' || c == 't' || c == 'f'

/-- Drops a maximal leading prefix of ASCII digits. -/
@[expose] def skipDigits : List Char → List Char
  | c :: cs => if isDigitChar c then skipDigits cs else c :: cs
  | [] => []

/-- Consumes an optional RFC 8259 fractional component (`.` followed by at least one digit). -/
@[expose] def consumeFrac : List Char → Option (List Char)
  | c :: rest =>
    if c == '.' then
      match rest with
      | d :: cs => if isDigitChar d then some (skipDigits cs) else none
      | [] => none
    else some (c :: rest)
  | [] => some []

/-- Drops an optional leading `'+'` or `'-'` sign in an exponent. -/
@[expose] def stripExpSign : List Char → List Char
  | '+' :: r => r
  | '-' :: r => r
  | r => r

/-- Consumes the digit tail of an RFC 8259 exponent (at least one ASCII digit). -/
@[expose] def consumeExpDigits : List Char → Option (List Char)
  | d :: cs => if isDigitChar d then some (skipDigits cs) else none
  | [] => none

/-- Consumes an optional RFC 8259 exponent component (`e`/`E`, optional `+`/`-`, and at least one
digit). -/
@[expose] def consumeExp : List Char → Option (List Char)
  | c :: rest =>
    if c == 'e' || c == 'E' then
      consumeExpDigits (stripExpSign rest)
    else some (c :: rest)
  | [] => some []

/-- Drops an optional leading `'-'` sign from a JSON number lexeme. -/
@[expose] def stripLeadingMinus : List Char → List Char
  | '-' :: rest => rest
  | other => other

/-- Consumes the unsigned integer part of an RFC 8259 JSON number (`0` or `[1-9][0-9]*`). -/
@[expose] def consumeIntPart : List Char → Option (List Char)
  | c :: cs =>
    if c == '0' then some cs
    else if isNonZeroDigit c then some (skipDigits cs)
    else none
  | [] => none

/-- RFC 8259 JSON number lexeme validator. Accepts integers, decimals, and scientific notation
without leading zeros or trailing garbage (e.g., accepts `"800"`, `"2.0"`, `"-42"` and rejects
`"1b"` as in `main.tex:495-497`). -/
@[expose] def isWellFormedNumber (cs : List Char) : Bool :=
  match consumeIntPart (stripLeadingMinus cs) with
  | none => false
  | some afterInt =>
    match consumeFrac afterInt with
    | none => false
    | some afterFrac =>
      match consumeExp afterFrac with
      | some [] => true
      | _ => false

/-- Escapes a single character for placement inside JSON double quotes. -/
@[expose] def escapeChar (c : Char) : List Char :=
  if c == '"' then ['\\', '"']
  else if c == '\\' then ['\\', '\\']
  else if c == '\n' then ['\\', 'n']
  else if c == '\r' then ['\\', 'r']
  else if c == '\t' then ['\\', 't']
  else [c]

/-- Escapes a character sequence for placement inside JSON double quotes. -/
@[expose] def escapeChars : List Char → List Char
  | [] => []
  | c :: cs => escapeChar c ++ escapeChars cs

/-- Unescapes the interior character sequence of a JSON string literal. -/
@[expose] def unescapeChars : List Char → Option (List Char)
  | [] => some []
  | '\\' :: '"' :: cs => (unescapeChars cs).map ('"' :: ·)
  | '\\' :: '\\' :: cs => (unescapeChars cs).map ('\\' :: ·)
  | '\\' :: 'n' :: cs => (unescapeChars cs).map ('\n' :: ·)
  | '\\' :: 'r' :: cs => (unescapeChars cs).map ('\r' :: ·)
  | '\\' :: 't' :: cs => (unescapeChars cs).map ('\t' :: ·)
  | '\\' :: _ => none
  | c :: cs => if c == '"' then none else (unescapeChars cs).map (c :: ·)

/-- Unescaping the escaped representation of any character list recovers the original list. -/
@[simp] theorem unescapeChars_escapeChars (cs : List Char) :
    unescapeChars (escapeChars cs) = some cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [escapeChars, escapeChar]
    split_ifs with hq hb hn hr ht
    · have : c = '"' := by simpa using hq
      subst this; simp [unescapeChars, ih]
    · have : c = '\\' := by simpa using hb
      subst this; simp [unescapeChars, ih]
    · have : c = '\n' := by simpa using hn
      subst this; simp [unescapeChars, ih]
    · have : c = '\r' := by simpa using hr
      subst this; simp [unescapeChars, ih]
    · have : c = '\t' := by simpa using ht
      subst this; simp [unescapeChars, ih]
    · have hq' : c ≠ '"' := by simpa using hq
      have hb' : c ≠ '\\' := by simpa using hb
      simp [unescapeChars, hq', hb', ih]

/-- Escaping distributes over list concatenation. -/
@[simp] theorem escapeChars_append (xs ys : List Char) :
    escapeChars (xs ++ ys) = escapeChars xs ++ escapeChars ys := by
  induction xs with
  | nil => rfl
  | cons c rest ih => simp [escapeChars, ih, List.append_assoc]

private theorem isScalarChar_of_digit {c : Char} (h : isDigitChar c = true) :
    isScalarChar c = true := by
  have h1 : isStructuralChar c = false := by
    simp only [isStructuralChar, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> intro hc <;> subst hc <;> exact absurd h (by decide)
  have h2 : isJsonWhitespace c = false := by
    simp only [isJsonWhitespace, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> intro hc <;> subst hc <;> exact absurd h (by decide)
  have h3 : c ≠ '"' := fun hc ↦ absurd (hc ▸ h) (by decide)
  simp [isScalarChar, h1, h2, h3]

private theorem isDigitChar_of_nonZero {c : Char} (h : isNonZeroDigit c = true) :
    isDigitChar c = true := by
  simp only [isNonZeroDigit, isDigitChar, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have h01 : '0'.toNat ≤ '1'.toNat := by decide
  exact ⟨Nat.le_trans h01 h.1, h.2⟩

private theorem forall_scalar_of_skipDigits {cs rem : List Char}
    (hrem : ∀ c ∈ rem, isScalarChar c = true) (h : skipDigits cs = rem) :
    ∀ c ∈ cs, isScalarChar c = true := by
  induction cs with
  | nil => intro c hc; cases hc
  | cons a rest ih =>
    simp only [skipDigits] at h
    split at h
    · rename_i hd
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact isScalarChar_of_digit hd
      · exact ih h c hmem
    · subst h
      exact hrem

private theorem forall_scalar_of_expBody {cs : List Char}
    (h : consumeExpDigits cs = some []) :
    ∀ c ∈ cs, isScalarChar c = true := by
  cases cs with
  | nil => simp [consumeExpDigits] at h
  | cons d rest =>
    simp only [consumeExpDigits] at h
    split at h
    · rename_i hd
      have hnil : skipDigits rest = [] := Option.some.inj h
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact isScalarChar_of_digit hd
      · exact forall_scalar_of_skipDigits (by simp) hnil c hc
    · cases h

private theorem forall_scalar_of_consumeExp {cs : List Char}
    (h : consumeExp cs = some []) : ∀ c ∈ cs, isScalarChar c = true := by
  cases cs with
  | nil => intro c hc; cases hc
  | cons a rest =>
    simp only [consumeExp] at h
    split_ifs at h with he
    · have ha : isScalarChar a = true := by
        simp only [Bool.or_eq_true, beq_iff_eq] at he
        rcases he with rfl | rfl <;> decide
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ha
      · cases rest with
        | nil => cases hc
        | cons b rest2 =>
          by_cases hp : b = '+'
          · subst hp
            have hb : ∀ x ∈ rest2, isScalarChar x = true := forall_scalar_of_expBody h
            rcases List.mem_cons.mp hc with rfl | hc2
            · decide
            · exact hb c hc2
          · by_cases hm : b = '-'
            · subst hm
              have hb : ∀ x ∈ rest2, isScalarChar x = true := forall_scalar_of_expBody h
              rcases List.mem_cons.mp hc with rfl | hc2
              · decide
              · exact hb c hc2
            · have hmatch : stripExpSign (b :: rest2) = b :: rest2 := by
                simp [stripExpSign, hp, hm]
              rw [hmatch] at h
              exact forall_scalar_of_expBody h c hc
    · cases h

private theorem forall_scalar_of_consumeFrac {cs rem : List Char}
    (hrem : ∀ c ∈ rem, isScalarChar c = true) (h : consumeFrac cs = some rem) :
    ∀ c ∈ cs, isScalarChar c = true := by
  cases cs with
  | nil => intro c hc; cases hc
  | cons a rest =>
    simp only [consumeFrac] at h
    split_ifs at h with hdot
    · have ha : a = '.' := by simpa using hdot
      subst ha
      cases rest with
      | nil => cases h
      | cons d rest2 =>
        simp only at h
        split at h
        · rename_i hd
          have hskip : skipDigits rest2 = rem := Option.some.inj h
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · decide
          · rcases List.mem_cons.mp hc with rfl | hc
            · exact isScalarChar_of_digit hd
            · exact forall_scalar_of_skipDigits hrem hskip c hc
        · cases h
    · have heq : a :: rest = rem := Option.some.inj h
      rw [heq]
      exact hrem

private theorem forall_scalar_of_consumeIntPart {cs rem : List Char}
    (hrem : ∀ c ∈ rem, isScalarChar c = true) (h : consumeIntPart cs = some rem) :
    ∀ c ∈ cs, isScalarChar c = true := by
  cases cs with
  | nil => cases h
  | cons a rest =>
    simp only [consumeIntPart] at h
    split_ifs at h with hz hnz
    · have ha : a = '0' := by simpa using hz
      subst ha
      have heq : rest = rem := Option.some.inj h
      subst heq
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · decide
      · exact hrem c hc
    · have hskip : skipDigits rest = rem := Option.some.inj h
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact isScalarChar_of_digit (isDigitChar_of_nonZero hnz)
      · exact forall_scalar_of_skipDigits hrem hskip c hc

/-- Every well-formed JSON number lexeme is nonempty. -/
theorem isWellFormedNumber_nonempty {cs : List Char} (h : isWellFormedNumber cs = true) :
    cs ≠ [] := by
  intro hnil
  subst hnil
  simp [isWellFormedNumber, stripLeadingMinus, consumeIntPart] at h

/-- Every character of a well-formed JSON number lexeme is an unquoted scalar character. -/
theorem isWellFormedNumber_forall_scalar {cs : List Char} (h : isWellFormedNumber cs = true) :
    ∀ c ∈ cs, isScalarChar c = true := by
  unfold isWellFormedNumber at h
  cases hInt : consumeIntPart (stripLeadingMinus cs) with
  | none => rw [hInt] at h; cases h
  | some afterInt =>
    rw [hInt] at h; dsimp only at h
    cases hFrac : consumeFrac afterInt with
    | none => rw [hFrac] at h; cases h
    | some afterFrac =>
      rw [hFrac] at h; dsimp only at h
      cases hExp : consumeExp afterFrac with
      | none => rw [hExp] at h; cases h
      | some rem =>
        rw [hExp] at h
        cases rem with
        | cons _ _ => cases h
        | nil =>
          have h1 := forall_scalar_of_consumeExp hExp
          have h2 := forall_scalar_of_consumeFrac h1 hFrac
          have h3 := forall_scalar_of_consumeIntPart h2 hInt
          cases cs with
          | nil => intro c hc; cases hc
          | cons a rest =>
            by_cases hm : a = '-'
            · subst hm
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hc
              · decide
              · exact h3 c hc
            · have hstrip : stripLeadingMinus (a :: rest) = a :: rest := by
                unfold stripLeadingMinus; split <;> simp_all
              rw [hstrip] at h3
              exact h3

/-- The first character of a well-formed JSON number lexeme is a valid value-start character
(`'-'` or `'0'..'9'`). -/
theorem isWellFormedNumber_head_valueStart {c : Char} {rest : List Char}
    (h : isWellFormedNumber (c :: rest) = true) :
    isValueStartChar c = true := by
  by_cases hm : c = '-'
  · subst hm; decide
  · unfold isWellFormedNumber at h
    have hstrip : stripLeadingMinus (c :: rest) = c :: rest := by
      unfold stripLeadingMinus; split <;> simp_all
    rw [hstrip] at h
    cases hInt : consumeIntPart (c :: rest) with
    | none => rw [hInt] at h; cases h
    | some _ =>
      simp only [consumeIntPart] at hInt
      split_ifs at hInt with hz hnz
      · have hc : c = '0' := by simpa using hz
        subst hc; decide
      · have hdig := isDigitChar_of_nonZero hnz
        simp [isValueStartChar, hdig]

/-- JSON Document Object Model (DOM) tree (`main.tex:230, 235-236`, Fig. 1 `main.tex:246-306`).
Supports the four primitive types (`null`, `bool`, `num`, `str`) and two composed types (`arr`,
`obj`). -/
inductive JsonValue where
  /-- JSON `null` literal. -/
  | null
  /-- JSON Boolean literal (`true` or `false`). -/
  | bool (b : Bool)
  /-- JSON number storing its raw RFC 8259 numeric lexeme (allowing lazy casting to integer,
  floating-point, or raw string per `main.tex:372`). -/
  | num (lexeme : String)
  /-- JSON string storing its decoded character content. -/
  | str (val : String)
  /-- JSON array: an ordered list of child JSON values. -/
  | arr (elems : List JsonValue)
  /-- JSON object: an ordered list of key-value pairs with string keys. -/
  | obj (fields : List (String × JsonValue))
  deriving Repr

mutual
  /-- Structural equality decision procedure for `JsonValue`. -/
  @[expose] def JsonValue.beq : JsonValue → JsonValue → Bool
    | .null, .null => true
    | .bool a, .bool b => a == b
    | .num a, .num b => a == b
    | .str a, .str b => a == b
    | .arr xs, .arr ys => JsonValue.beqList xs ys
    | .obj xs, .obj ys => JsonValue.beqFields xs ys
    | _, _ => false

  /-- Structural equality on lists of JSON values. -/
  @[expose] def JsonValue.beqList : List JsonValue → List JsonValue → Bool
    | [], [] => true
    | x :: xs, y :: ys => JsonValue.beq x y && JsonValue.beqList xs ys
    | _, _ => false

  /-- Structural equality on object key-value pair lists. -/
  @[expose] def JsonValue.beqFields :
      List (String × JsonValue) → List (String × JsonValue) → Bool
    | [], [] => true
    | (k₁, v₁) :: xs, (k₂, v₂) :: ys =>
      k₁ == k₂ && JsonValue.beq v₁ v₂ && JsonValue.beqFields xs ys
    | _, _ => false
end

mutual
  /-- `JsonValue.beq` decides propositional equality on `JsonValue`. -/
  theorem JsonValue.beq_iff_eq : ∀ (x y : JsonValue), JsonValue.beq x y = true ↔ x = y
    | .null, .null => by simp [JsonValue.beq]
    | .bool a, .bool b => by simp [JsonValue.beq]
    | .num a, .num b => by simp [JsonValue.beq]
    | .str a, .str b => by simp [JsonValue.beq]
    | .arr xs, .arr ys => by simp [JsonValue.beq, JsonValue.beqList_iff_eq]
    | .obj xs, .obj ys => by simp [JsonValue.beq, JsonValue.beqFields_iff_eq]
    | .null, .bool _ | .null, .num _ | .null, .str _ | .null, .arr _ | .null, .obj _
    | .bool _, .null | .bool _, .num _ | .bool _, .str _ | .bool _, .arr _ | .bool _, .obj _
    | .num _, .null | .num _, .bool _ | .num _, .str _ | .num _, .arr _ | .num _, .obj _
    | .str _, .null | .str _, .bool _ | .str _, .num _ | .str _, .arr _ | .str _, .obj _
    | .arr _, .null | .arr _, .bool _ | .arr _, .num _ | .arr _, .str _ | .arr _, .obj _
    | .obj _, .null | .obj _, .bool _ | .obj _, .num _ | .obj _, .str _ | .obj _, .arr _ => by
      simp [JsonValue.beq]

  /-- `JsonValue.beqList` decides propositional equality on `List JsonValue`. -/
  theorem JsonValue.beqList_iff_eq :
      ∀ (xs ys : List JsonValue), JsonValue.beqList xs ys = true ↔ xs = ys
    | [], [] => by simp [JsonValue.beqList]
    | x :: xs, y :: ys => by
      simp [JsonValue.beqList, JsonValue.beq_iff_eq, JsonValue.beqList_iff_eq]
    | [], _ :: _ | _ :: _, [] => by simp [JsonValue.beqList]

  /-- `JsonValue.beqFields` decides propositional equality on `List (String × JsonValue)`. -/
  theorem JsonValue.beqFields_iff_eq :
      ∀ (xs ys : List (String × JsonValue)), JsonValue.beqFields xs ys = true ↔ xs = ys
    | [], [] => by simp [JsonValue.beqFields]
    | (k₁, v₁) :: xs, (k₂, v₂) :: ys => by
      simp [JsonValue.beqFields, JsonValue.beq_iff_eq, JsonValue.beqFields_iff_eq]
    | [], _ :: _ | _ :: _, [] => by simp [JsonValue.beqFields]
end

instance instDecidableEqJsonValue : DecidableEq JsonValue := fun x y ↦
  if h : JsonValue.beq x y = true then
    isTrue ((JsonValue.beq_iff_eq x y).mp h)
  else
    isFalse (fun heq ↦ h ((JsonValue.beq_iff_eq x y).mpr heq))

mutual
  /-- Well-formedness predicate for JSON DOM trees: every numeric leaf satisfies RFC 8259 syntax
  recursively across arrays and objects. -/
  @[expose] def WellFormedJson : JsonValue → Prop
    | .null => True
    | .bool _ => True
    | .num s => isWellFormedNumber s.toList = true
    | .str _ => True
    | .arr xs => WellFormedJsonList xs
    | .obj fs => WellFormedJsonFields fs

  /-- Elementwise well-formedness on a list of JSON values. -/
  @[expose] def WellFormedJsonList : List JsonValue → Prop
    | [] => True
    | x :: xs => WellFormedJson x ∧ WellFormedJsonList xs

  /-- Fieldwise well-formedness on a list of object key-value pairs. -/
  @[expose] def WellFormedJsonFields : List (String × JsonValue) → Prop
    | [] => True
    | (_, v) :: fs => WellFormedJson v ∧ WellFormedJsonFields fs
end

/-- `WellFormedJsonList` holds iff every element in the list satisfies `WellFormedJson`. -/
theorem wellFormedJsonList_iff {xs : List JsonValue} :
    WellFormedJsonList xs ↔ ∀ x ∈ xs, WellFormedJson x := by
  induction xs with
  | nil => simp [WellFormedJsonList]
  | cons x rest ih => simp [WellFormedJsonList, ih]

/-- `WellFormedJsonFields` holds iff every field value in the list satisfies `WellFormedJson`. -/
theorem wellFormedJsonFields_iff {fs : List (String × JsonValue)} :
    WellFormedJsonFields fs ↔ ∀ kv ∈ fs, WellFormedJson kv.2 := by
  induction fs with
  | nil => simp [WellFormedJsonFields]
  | cons kv rest ih =>
    cases kv with
    | mk k v => simp [WellFormedJsonFields, ih]

mutual
  /-- Recursive unique-keys predicate on JSON objects (no duplicate keys within any object). -/
  @[expose] def UniqueKeys : JsonValue → Prop
    | .null | .bool _ | .num _ | .str _ => True
    | .arr xs => UniqueKeysList xs
    | .obj fs => (fs.map Prod.fst).Nodup ∧ UniqueKeysFields fs

  /-- Elementwise unique-keys predicate for JSON arrays. -/
  @[expose] def UniqueKeysList : List JsonValue → Prop
    | [] => True
    | x :: xs => UniqueKeys x ∧ UniqueKeysList xs

  /-- Fieldwise unique-keys predicate for JSON object entries. -/
  @[expose] def UniqueKeysFields : List (String × JsonValue) → Prop
    | [] => True
    | (_, v) :: fs => UniqueKeys v ∧ UniqueKeysFields fs
end

/-- `UniqueKeysList` holds iff every element satisfies `UniqueKeys`. -/
theorem uniqueKeysList_iff {xs : List JsonValue} :
    UniqueKeysList xs ↔ ∀ x ∈ xs, UniqueKeys x := by
  induction xs with
  | nil => simp [UniqueKeysList]
  | cons x rest ih => simp [UniqueKeysList, ih]

/-- `UniqueKeysFields` holds iff every field value satisfies `UniqueKeys`. -/
theorem uniqueKeysFields_iff {fs : List (String × JsonValue)} :
    UniqueKeysFields fs ↔ ∀ kv ∈ fs, UniqueKeys kv.2 := by
  induction fs with
  | nil => simp [UniqueKeysFields]
  | cons kv rest ih =>
    cases kv with
    | mk k v => simp [UniqueKeysFields, ih]

mutual
  /-- Total number of materialized tree nodes in a DOM representation of a `JsonValue`
  (`main.tex:235-236, 628`). -/
  @[expose] def domNodes : JsonValue → ℕ
    | .null | .bool _ | .num _ | .str _ => 1
    | .arr xs => 1 + domNodesList xs
    | .obj fs => 1 + domNodesFields fs

  /-- Sum of DOM tree nodes across a list of array elements. -/
  @[expose] def domNodesList : List JsonValue → ℕ
    | [] => 0
    | x :: xs => domNodes x + domNodesList xs

  /-- Sum of DOM tree nodes across a list of object key-value pairs. -/
  @[expose] def domNodesFields : List (String × JsonValue) → ℕ
    | [] => 0
    | (_, v) :: fs => domNodes v + domNodesFields fs
end

/-- Every JSON value materializes at least one DOM node. -/
theorem domNodes_pos (v : JsonValue) : 1 ≤ domNodes v := by
  cases v <;> simp [domNodes]

/-- The DOM node count of a list of values is at least its length. -/
theorem length_le_domNodesList (xs : List JsonValue) : xs.length ≤ domNodesList xs := by
  induction xs with
  | nil => simp [domNodesList]
  | cons x rest ih =>
    have hx := domNodes_pos x
    simp [domNodesList]
    omega

/-- The DOM node count of an object's field list is at least its field count. -/
theorem length_le_domNodesFields (fs : List (String × JsonValue)) :
    fs.length ≤ domNodesFields fs := by
  induction fs with
  | nil => simp [domNodesFields]
  | cons kv rest ih =>
    cases kv with
    | mk k v =>
      have hv := domNodes_pos v
      simp [domNodesFields]
      omega

/-- Serializes a quoted JSON string literal from its decoded character content. -/
@[expose] def serializeString (s : String) : List Char :=
  '"' :: escapeChars s.toList ++ ['"']

mutual
  /-- Canonical compact JSON character serialization of a `JsonValue`. -/
  @[expose] def serialize : JsonValue → List Char
    | .null => ['n', 'u', 'l', 'l']
    | .bool true => ['t', 'r', 'u', 'e']
    | .bool false => ['f', 'a', 'l', 's', 'e']
    | .num s => s.toList
    | .str s => serializeString s
    | .arr xs => '[' :: serializeArrayElems xs ++ [']']
    | .obj fs => '{' :: serializeObjectFields fs ++ ['}']

  /-- Comma-separated serialization of JSON array elements. -/
  @[expose] def serializeArrayElems : List JsonValue → List Char
    | [] => []
    | [x] => serialize x
    | x :: y :: rest => serialize x ++ ',' :: serializeArrayElems (y :: rest)

  /-- Comma-separated serialization of JSON object key-value entries. -/
  @[expose] def serializeObjectFields : List (String × JsonValue) → List Char
    | [] => []
    | [(k, v)] => serializeString k ++ ':' :: serialize v
    | (k, v) :: f :: rest =>
      serializeString k ++ ':' :: serialize v ++ ',' :: serializeObjectFields (f :: rest)
end

/-- Character-level Stage-1 pseudo-structural scanner (`main.tex:431-441`): scans `cs` starting at
byte/character offset `k` with string-mode flag `inString`, backslash-escape flag `escaped`, and
scalar-run flag `inScalar`, emitting the offset of every structural character (`[`, `{`, `]`, `}`,
`:`, `,`), opening quote `"`, and start of each unquoted scalar token outside strings. -/
@[expose] def stage1Scan (inString escaped inScalar : Bool) (k : ℕ) : List Char → List ℕ
  | [] => []
  | c :: cs =>
    if inString then
      if escaped then
        stage1Scan true false false (k + 1) cs
      else if c == '\\' then
        stage1Scan true true false (k + 1) cs
      else if c == '"' then
        stage1Scan false false false (k + 1) cs
      else
        stage1Scan true false false (k + 1) cs
    else if c == '"' then
      k :: stage1Scan true false false (k + 1) cs
    else if isStructuralChar c then
      k :: stage1Scan false false false (k + 1) cs
    else if isJsonWhitespace c then
      stage1Scan false false false (k + 1) cs
    else if inScalar then
      stage1Scan false false true (k + 1) cs
    else
      k :: stage1Scan false false true (k + 1) cs

/-- Stage-1 pseudo-structural index of a JSON character sequence (`main.tex:431-441`). -/
@[expose] def stage1Index (cs : List Char) : List ℕ :=
  stage1Scan false false false 0 cs

/-- Every index emitted by `stage1Scan` lies in `[k, k + cs.length)`. -/
theorem stage1Scan_bounds (inS esc inSc : Bool) (k : ℕ) (cs : List Char) :
    ∀ p ∈ stage1Scan inS esc inSc k cs, k ≤ p ∧ p < k + cs.length := by
  induction cs generalizing inS esc inSc k with
  | nil => intro p hp; simp [stage1Scan] at hp
  | cons c rest ih =>
    intro p hp
    simp only [stage1Scan] at hp
    split at hp
    · split at hp
      · have ⟨h1, h2⟩ := ih true false false (k + 1) p hp; exact ⟨by omega, by simp; omega⟩
      · split at hp
        · have ⟨h1, h2⟩ := ih true true false (k + 1) p hp; exact ⟨by omega, by simp; omega⟩
        · split at hp
          · have ⟨h1, h2⟩ := ih false false false (k + 1) p hp; exact ⟨by omega, by simp; omega⟩
          · have ⟨h1, h2⟩ := ih true false false (k + 1) p hp; exact ⟨by omega, by simp; omega⟩
    · split at hp
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨Nat.le_refl _, by simp⟩
        · have ⟨h1, h2⟩ := ih true false false (k + 1) p hp'; exact ⟨by omega, by simp; omega⟩
      · split at hp
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨Nat.le_refl _, by simp⟩
          · have ⟨h1, h2⟩ := ih false false false (k + 1) p hp'; exact ⟨by omega, by simp; omega⟩
        · split at hp
          · have ⟨h1, h2⟩ := ih false false false (k + 1) p hp; exact ⟨by omega, by simp; omega⟩
          · split at hp
            · have ⟨h1, h2⟩ := ih false false true (k + 1) p hp; exact ⟨by omega, by simp; omega⟩
            · rcases List.mem_cons.mp hp with rfl | hp'
              · exact ⟨Nat.le_refl _, by simp⟩
              · have ⟨h1, h2⟩ := ih false false true (k + 1) p hp'
                exact ⟨by omega, by simp; omega⟩

/-- The indices emitted by `stage1Scan` are strictly increasing. -/
theorem stage1Scan_strictlyIncreasing (inS esc inSc : Bool) (k : ℕ) (cs : List Char) :
    (stage1Scan inS esc inSc k cs).Pairwise (· < ·) := by
  induction cs generalizing inS esc inSc k with
  | nil => simp [stage1Scan]
  | cons c rest ih =>
    simp only [stage1Scan]
    split
    · split
      · exact ih true false false (k + 1)
      · split
        · exact ih true true false (k + 1)
        · split
          · exact ih false false false (k + 1)
          · exact ih true false false (k + 1)
    · split
      · refine List.pairwise_cons.mpr ⟨?_, ih true false false (k + 1)⟩
        intro p hp
        have := (stage1Scan_bounds true false false (k + 1) rest p hp).1
        omega
      · split
        · refine List.pairwise_cons.mpr ⟨?_, ih false false false (k + 1)⟩
          intro p hp
          have := (stage1Scan_bounds false false false (k + 1) rest p hp).1
          omega
        · split
          · exact ih false false false (k + 1)
          · split
            · exact ih false false true (k + 1)
            · refine List.pairwise_cons.mpr ⟨?_, ih false false true (k + 1)⟩
              intro p hp
              have := (stage1Scan_bounds false false true (k + 1) rest p hp).1
              omega

/-- The number of indices emitted by `stage1Scan` never exceeds the input length. -/
theorem stage1Scan_length_le (inS esc inSc : Bool) (k : ℕ) (cs : List Char) :
    (stage1Scan inS esc inSc k cs).length ≤ cs.length := by
  induction cs generalizing inS esc inSc k with
  | nil => simp [stage1Scan]
  | cons c rest ih =>
    simp only [stage1Scan, List.length_cons]
    split
    · split
      · exact Nat.le_trans (ih true false false (k + 1)) (Nat.le_succ _)
      · split
        · exact Nat.le_trans (ih true true false (k + 1)) (Nat.le_succ _)
        · split
          · exact Nat.le_trans (ih false false false (k + 1)) (Nat.le_succ _)
          · exact Nat.le_trans (ih true false false (k + 1)) (Nat.le_succ _)
    · split
      · exact Nat.succ_le_succ (ih true false false (k + 1))
      · split
        · exact Nat.succ_le_succ (ih false false false (k + 1))
        · split
          · exact Nat.le_trans (ih false false false (k + 1)) (Nat.le_succ _)
          · split
            · exact Nat.le_trans (ih false false true (k + 1)) (Nat.le_succ _)
            · exact Nat.succ_le_succ (ih false false true (k + 1))

/-- Every Stage-1 index is strictly smaller than the input character length. -/
theorem stage1Index_lt_length (cs : List Char) : ∀ p ∈ stage1Index cs, p < cs.length := by
  intro p hp
  have := (stage1Scan_bounds false false false 0 cs p hp).2
  simpa using this

/-- The Stage-1 structural index is strictly increasing. -/
theorem stage1Index_strictlyIncreasing (cs : List Char) :
    (stage1Index cs).Pairwise (· < ·) :=
  stage1Scan_strictlyIncreasing false false false 0 cs

/-- The Stage-1 structural index contains at most as many entries as input bytes/characters. -/
theorem stage1Index_length_le (cs : List Char) : (stage1Index cs).length ≤ cs.length :=
  stage1Scan_length_le false false false 0 cs

/-- Shifting the starting offset of `stage1Scan` shifts every emitted index by the same amount. -/
theorem stage1Scan_shift (inS esc inSc : Bool) (k δ : ℕ) (cs : List Char) :
    stage1Scan inS esc inSc (k + δ) cs = (stage1Scan inS esc inSc k cs).map (· + δ) := by
  induction cs generalizing inS esc inSc k with
  | nil => rfl
  | cons c rest ih =>
    have hadd : k + δ + 1 = (k + 1) + δ := by omega
    simp only [stage1Scan]
    split
    · split
      · rw [hadd]; exact ih true false false (k + 1)
      · split
        · rw [hadd]; exact ih true true false (k + 1)
        · split
          · rw [hadd]; exact ih false false false (k + 1)
          · rw [hadd]; exact ih true false false (k + 1)
    · split
      · simp [hadd, ih true false false (k + 1)]
      · split
        · simp [hadd, ih false false false (k + 1)]
        · split
          · rw [hadd]; exact ih false false false (k + 1)
          · split
            · rw [hadd]; exact ih false false true (k + 1)
            · simp [hadd, ih false false true (k + 1)]

/-- Scanning an escaped string body inside quotes emits no indices and exits string mode at the
closing quote. -/
theorem stage1Scan_inString_escapeChars (cs rest : List Char) (k : ℕ) :
    stage1Scan true false false k (escapeChars cs ++ '"' :: rest) =
      stage1Scan false false false (k + (escapeChars cs).length + 1) rest := by
  induction cs generalizing k with
  | nil => simp [escapeChars, stage1Scan]
  | cons c tl ih =>
    simp only [escapeChars, escapeChar, List.append_assoc, List.length_append]
    split_ifs with hq hb hn hr ht
    · simp only [List.cons_append, List.nil_append, stage1Scan, ↓reduceIte, beq_self_eq_true,
        Bool.false_eq_true, List.length_cons, List.length_nil]
      convert ih (k + 1 + 1) using 2
      omega
    · simp only [List.cons_append, List.nil_append, stage1Scan, ↓reduceIte, beq_self_eq_true,
        Bool.false_eq_true, List.length_cons, List.length_nil]
      convert ih (k + 1 + 1) using 2
      omega
    · simp only [List.cons_append, List.nil_append, stage1Scan, ↓reduceIte, beq_self_eq_true,
        Bool.false_eq_true, List.length_cons, List.length_nil]
      convert ih (k + 1 + 1) using 2
      omega
    · simp only [List.cons_append, List.nil_append, stage1Scan, ↓reduceIte, beq_self_eq_true,
        Bool.false_eq_true, List.length_cons, List.length_nil]
      convert ih (k + 1 + 1) using 2
      omega
    · simp only [List.cons_append, List.nil_append, stage1Scan, ↓reduceIte, beq_self_eq_true,
        Bool.false_eq_true, List.length_cons, List.length_nil]
      convert ih (k + 1 + 1) using 2
      omega
    · have hq' : (c == '"') = false := Bool.eq_false_iff.mpr hq
      have hb' : (c == '\\') = false := Bool.eq_false_iff.mpr hb
      simp only [List.cons_append, List.nil_append, stage1Scan, ↓reduceIte, Bool.false_eq_true,
        hb', hq', List.length_cons, List.length_nil]
      convert ih (k + 1) using 2
      omega

/-- Scanning a serialized string literal emits solely the offset of its opening quote. -/
theorem stage1Scan_serializeString (s : String) (rest : List Char) (inSc : Bool) (k : ℕ) :
    stage1Scan false false inSc k (serializeString s ++ rest) =
      k :: stage1Scan false false false (k + (serializeString s).length) rest := by
  simp only [serializeString, List.cons_append, List.append_assoc, List.nil_append,
    stage1Scan, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, List.length_cons,
    List.length_append, List.length_nil]
  rw [stage1Scan_inString_escapeChars s.toList rest (k + 1)]
  congr 2
  omega

/-- Scanning an already-active scalar run emits no further indices while characters satisfy
`isScalarChar`. -/
theorem stage1Scan_inScalar_run (cs rest : List Char)
    (hcs : ∀ c ∈ cs, isScalarChar c = true) (k : ℕ) :
    stage1Scan false false true k (cs ++ rest) =
      stage1Scan false false true (k + cs.length) rest := by
  induction cs generalizing k with
  | nil => simp
  | cons c tl ih =>
    have hc : isScalarChar c = true := hcs c (List.mem_cons_self ..)
    simp only [isScalarChar, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hc
    have htl : ∀ x ∈ tl, isScalarChar x = true := fun x hx ↦ hcs x (List.mem_cons_of_mem _ hx)
    simp only [List.cons_append, stage1Scan, hc.1.1, hc.1.2, beq_eq_false_iff_ne.mpr hc.2,
      Bool.false_eq_true, ↓reduceIte, List.length_cons]
    have h := ih htl (k + 1)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- Scanning a nonempty scalar token from outside a scalar run emits solely its starting offset. -/
theorem stage1Scan_scalar_run {c : Char} {tl rest : List Char}
    (hcs : ∀ x ∈ c :: tl, isScalarChar x = true) (k : ℕ) :
    stage1Scan false false false k ((c :: tl) ++ rest) =
      k :: stage1Scan false false true (k + (c :: tl).length) rest := by
  have hc : isScalarChar c = true := hcs c (List.mem_cons_self ..)
  simp only [isScalarChar, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hc
  have htl : ∀ x ∈ tl, isScalarChar x = true := fun x hx ↦ hcs x (List.mem_cons_of_mem _ hx)
  simp only [List.cons_append, stage1Scan, hc.1.1, hc.1.2, beq_eq_false_iff_ne.mpr hc.2,
    Bool.false_eq_true, ↓reduceIte, List.length_cons]
  rw [stage1Scan_inScalar_run tl rest htl (k + 1)]
  congr 2
  omega

/-- A structural character resets the scalar-run flag and emits its own offset regardless of the
prior `inScalar` state. -/
theorem stage1Scan_structural {c : Char} (hc : isStructuralChar c = true) (rest : List Char)
    (inSc : Bool) (k : ℕ) :
    stage1Scan false false inSc k (c :: rest) =
      k :: stage1Scan false false false (k + 1) rest := by
  have hq : c ≠ '"' := by
    intro h; subst h; simp [isStructuralChar] at hc
  simp [stage1Scan, hc, hq]

/-- A 64-byte block of nested array openers (`[`) generates 64 Stage-1 structural indices,
witnessing sharpness of `stage1Index_length_le` (cf. the informal 0–32 remark in `main.tex:441`). -/
theorem stage1Index_replicate_lbrack (n : ℕ) :
    stage1Index (List.replicate n '[') = List.range n := by
  suffices h : ∀ k, stage1Scan false false false k (List.replicate n '[') =
      (List.range n).map (· + k) by
    simpa [stage1Index] using h 0
  induction n with
  | zero => intro k; simp [stage1Scan]
  | succ m ih =>
    intro k
    rw [List.replicate_succ, stage1Scan_structural (by decide), ih (k + 1), List.range_succ_eq_map]
    simp [Nat.add_comm, Nat.add_left_comm]

/-- Character classification equivalence for `isScalarChar`. -/
theorem isScalarChar_eq_true_iff (c : Char) :
    isScalarChar c = true ↔
      isStructuralChar c = false ∧ isJsonWhitespace c = false ∧ c ≠ '"' := by
  simp [isScalarChar, and_assoc]

/-- Structural characters are never scalar characters. -/
theorem isScalarChar_eq_false_of_structural {c : Char} (hc : isStructuralChar c = true) :
    isScalarChar c = false := by
  simp [isScalarChar, hc]

/-- A non-structural character is distinct from all six JSON structural characters. -/
theorem ne_structural_of_isStructuralChar_eq_false {c : Char} (hc : isStructuralChar c = false) :
    c ≠ '{' ∧ c ≠ '}' ∧ c ≠ '[' ∧ c ≠ ']' ∧ c ≠ ':' ∧ c ≠ ',' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp [isStructuralChar] at hc)

/-- Case characterization of single-character JSON escaping. -/
theorem escapeChar_cases (c : Char) :
    escapeChar c = ['\\', '"'] ∨ escapeChar c = ['\\', '\\'] ∨ escapeChar c = ['\\', 'n'] ∨
    escapeChar c = ['\\', 'r'] ∨ escapeChar c = ['\\', 't'] ∨
    (escapeChar c = [c] ∧ c ≠ '"' ∧ c ≠ '\\') := by
  unfold escapeChar
  split_ifs with h1 h2 h3 h4 h5
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by simpa using h1, by simpa using h2⟩))))

/-- Escaping an empty character list produces the empty list. -/
theorem escapeChars_nil : escapeChars [] = [] := rfl

/-- Escaping a cons cell prepends `escapeChar c` to `escapeChars cs`. -/
theorem escapeChars_cons (c : Char) (cs : List Char) :
    escapeChars (c :: cs) = escapeChar c ++ escapeChars cs := rfl

/-- Canonical quoted form of `serializeString`. -/
theorem serializeString_eq_quotes (s : String) :
    serializeString s = '"' :: (escapeChars s.toList ++ ['"']) := rfl

/-- Characterization of `stage1Index` as an initial `stage1Scan`. -/
theorem stage1Index_eq_scan (doc : List Char) :
    stage1Index doc = stage1Scan false false false 0 doc := rfl

/-- Scanning an empty character stream emits no Stage-1 indices. -/
theorem stage1Scan_nil (inStr esc inSc : Bool) (k : ℕ) :
    stage1Scan inStr esc inSc k [] = [] := rfl

/-- Outside strings, `stage1Scan` on a non-scalar character is independent of the prior `inScalar`
flag. -/
theorem stage1Scan_nonScalar_indep_cons {c : Char} (hc : isScalarChar c = false) (inSc : Bool)
    (k : ℕ) (rest : List Char) :
    stage1Scan false false inSc k (c :: rest) = stage1Scan false false false k (c :: rest) := by
  simp only [isScalarChar, Bool.and_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq] at hc
  simp only [stage1Scan, Bool.false_eq_true, ↓reduceIte]
  rcases hc with (hst | hws) | hq
  · by_cases hq : c = '"'
    · simp [hq]
    · simp [hq, hst]
  · by_cases hq : c = '"'
    · simp [hq]
    · by_cases hst : isStructuralChar c = true
      · simp [hq, hst]
      · simp [hq, hst, hws]
  · simp [hq]

end Papers.arxiv_2312_17149
