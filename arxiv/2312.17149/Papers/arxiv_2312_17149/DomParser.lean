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

public import Papers.arxiv_2312_17149.IndexStream

/-!
# Eager DOM Parser, Validation, and Path Queries

Formalizes the conventional Document Object Model (DOM) parsing strategy contrasted against
On-Demand in Sections 1 and 3 of Keiser and Lemire, *"On-Demand JSON: A Better Way to Parse
Documents?"* (`arXiv:2312.17149`, `main.tex:235-236, 493-498, 573-586, 626-628`).

## Main definitions

- `JsonError`: error codes returned via `Except JsonError α` (modeling `simdjson_result` error
  conditions, `main.tex:573-580`).
- `parseScalar`, `parseStringToken`: RFC 8259 scalar and escaped-string validators.
- `parseDomValue`, `parseDomArrayElems`, `parseDomObjectFields`, `parseDom`, `parseDomDoc`:
  eager recursive-descent DOM parser materializing and validating the entire JSON tree upfront.
- `parseValueAt`: single-value parser starting at a given token index (used when materializing
  only a queried leaf).
- `PathStep`, `JsonPath`, `evalDomPath`, `parseAndQueryDom`: tree-navigation queries on a
  materialized DOM tree.

## Main results

- `parseDomValue_encodeTokens`, `parseDom_encodeTokens`, `parseDom_serialize`: complete
  round-trip soundness of Stage-1 indexing followed by eager DOM parsing on all well-formed JSON
  documents.
- `parseValueAt_encodeTokens`: local value materialization at any embedded token position recovers
  the exact sub-value.
- `parseAndQueryDom_serialize`: parsing and querying a serialized JSON document agrees identically
  with `evalDomPath`.
- `parseDom_rejects_invalid_second_elem`: eager DOM parsing rejects any document containing an
  invalid unqueried scalar element (such as `[1,1b]`, `main.tex:495-497`).
-/

public section

namespace Papers.arxiv_2312_17149

/-- Error codes returned by JSON parsing and navigation operations (modeling `simdjson_result`
error handling, `main.tex:573-580, 652`). -/
inductive JsonError where
  /-- Document contained no JSON value or ended unexpectedly. -/
  | emptyInput
  /-- Extra tokens remained after the root JSON value. -/
  | trailingContent
  /-- Unexpected structural or syntax token. -/
  | unexpectedToken
  /-- Malformed unquoted scalar (neither `null`, `true`, `false`, nor an RFC 8259 number). -/
  | invalidScalar
  /-- Invalid backslash escape sequence or unterminated string literal. -/
  | invalidStringEscape
  /-- Value did not match the queried JSON type (e.g., indexing a non-array). -/
  | incorrectType
  /-- Queried object key was not found in the object. -/
  | noSuchField
  /-- Queried array index exceeded the array length. -/
  | indexOutOfBounds
  /-- Structural tape/index corruption encountered while skipping or advancing. -/
  | tapeError
  deriving DecidableEq, Repr

/-- Validates and parses an unquoted scalar token slice into `null`, `bool`, or `num`. -/
@[expose] def parseScalar (raw : List Char) : Except JsonError JsonValue :=
  if raw == ['n', 'u', 'l', 'l'] then .ok .null
  else if raw == ['t', 'r', 'u', 'e'] then .ok (.bool true)
  else if raw == ['f', 'a', 'l', 's', 'e'] then .ok (.bool false)
  else if isWellFormedNumber raw then .ok (.num (String.ofList raw))
  else .error .invalidScalar

/-- Validates and unescapes the interior characters of a JSON string token. -/
@[expose] def parseStringToken (inner : List Char) : Except JsonError String :=
  match unescapeChars inner with
  | some cs => .ok (String.ofList cs)
  | none => .error .invalidStringEscape

/-- Unescaping the escaped characters of any string recovers that string. -/
@[simp] theorem parseStringToken_escapeChars (s : String) :
    parseStringToken (escapeChars s.toList) = .ok s := by
  simp [parseStringToken]

/-- Parsing any well-formed numeric lexeme with `parseScalar` recovers `JsonValue.num s`. -/
theorem parseScalar_num {s : String} (hs : isWellFormedNumber s.toList = true) :
    parseScalar s.toList = .ok (.num s) := by
  have h1 : s.toList ≠ ['n', 'u', 'l', 'l'] := fun h ↦ by
    rw [h] at hs; exact absurd hs (by decide)
  have h2 : s.toList ≠ ['t', 'r', 'u', 'e'] := fun h ↦ by
    rw [h] at hs; exact absurd hs (by decide)
  have h3 : s.toList ≠ ['f', 'a', 'l', 's', 'e'] := fun h ↦ by
    rw [h] at hs; exact absurd hs (by decide)
  simp [parseScalar, h1, h2, h3, hs]

mutual
  /-- Fuel-bounded recursive-descent DOM value parser operating on a Stage-1 token stream. -/
  @[expose] def parseDomValue :
      ℕ → List IndexedToken → Except JsonError (JsonValue × List IndexedToken)
    | 0, _ => .error .tapeError
    | _, [] => .error .emptyInput
    | fuel + 1, t :: ts =>
      match t.kind with
      | .scalar raw =>
        match parseScalar raw with
        | .ok v => .ok (v, ts)
        | .error e => .error e
      | .str inner =>
        match parseStringToken inner with
        | .ok s => .ok (.str s, ts)
        | .error e => .error e
      | .lbrack =>
        match ts with
        | tClose :: rest =>
          if tClose.kind == .rbrack then .ok (.arr [], rest)
          else
            match parseDomArrayElems fuel (tClose :: rest) with
            | .ok (xs, after) => .ok (.arr xs, after)
            | .error e => .error e
        | [] => .error .unexpectedToken
      | .lbrace =>
        match ts with
        | tClose :: rest =>
          if tClose.kind == .rbrace then .ok (.obj [], rest)
          else
            match parseDomObjectFields fuel (tClose :: rest) with
            | .ok (fs, after) => .ok (.obj fs, after)
            | .error e => .error e
        | [] => .error .unexpectedToken
      | _ => .error .unexpectedToken

  /-- Parses a nonempty comma-separated sequence of array elements terminated by `]`. -/
  @[expose] def parseDomArrayElems :
      ℕ → List IndexedToken → Except JsonError (List JsonValue × List IndexedToken)
    | 0, _ => .error .tapeError
    | fuel + 1, ts =>
      match parseDomValue fuel ts with
      | .error e => .error e
      | .ok (v, afterV) =>
        match afterV with
        | tSep :: rest =>
          if tSep.kind == .rbrack then .ok ([v], rest)
          else if tSep.kind == .comma then
            match parseDomArrayElems fuel rest with
            | .ok (vs, afterRest) => .ok (v :: vs, afterRest)
            | .error e => .error e
          else .error .unexpectedToken
        | [] => .error .unexpectedToken

  /-- Parses a nonempty comma-separated sequence of object key-value pairs terminated by `}`. -/
  @[expose] def parseDomObjectFields :
      ℕ → List IndexedToken →
        Except JsonError (List (String × JsonValue) × List IndexedToken)
    | 0, _ => .error .tapeError
    | fuel + 1, tKey :: tCol :: afterCol =>
      match tKey.kind, tCol.kind with
      | .str inner, .colon =>
        match parseStringToken inner with
        | .error e => .error e
        | .ok key =>
          match parseDomValue fuel afterCol with
          | .error e => .error e
          | .ok (val, afterVal) =>
            match afterVal with
            | tSep :: rest =>
              if tSep.kind == .rbrace then .ok ([(key, val)], rest)
              else if tSep.kind == .comma then
                match parseDomObjectFields fuel rest with
                | .ok (fs, afterRest) => .ok ((key, val) :: fs, afterRest)
                | .error e => .error e
              else .error .unexpectedToken
            | [] => .error .unexpectedToken
      | _, _ => .error .unexpectedToken
    | _ + 1, _ => .error .unexpectedToken
end

/-- Eager DOM parser over a Stage-1 token stream: parses the entire document into a `JsonValue`
tree and verifies no trailing tokens remain. -/
@[expose] def parseDom (toks : List IndexedToken) : Except JsonError JsonValue :=
  match parseDomValue (2 * toks.length + 1) toks with
  | .error e => .error e
  | .ok (v, []) => .ok v
  | .ok (_, _ :: _) => .error .trailingContent

/-- End-to-end eager DOM parser from raw JSON characters: runs Stage-1 indexing then materializes
and validates the entire DOM tree. -/
@[expose] def parseDomDoc (doc : List Char) : Except JsonError JsonValue :=
  match tokenizeIndexed doc with
  | none => .error .invalidStringEscape
  | some toks => parseDom toks

/-- Materializes and validates the single JSON value starting at token index `pos` in `toks`,
ignoring tokens outside that sub-value. -/
@[expose] def parseValueAt (toks : List IndexedToken) (pos : ℕ) : Except JsonError JsonValue :=
  match parseDomValue (2 * toks.length + 1) (toks.drop pos) with
  | .ok (v, _) => .ok v
  | .error e => .error e

/-- Single navigation step in a JSON query path (field lookup on an object or positional indexing
into an array). -/
inductive PathStep where
  /-- Select the field with key `key` from a JSON object. -/
  | field (key : String)
  /-- Select element `idx` from a JSON array. -/
  | index (idx : ℕ)
  deriving DecidableEq, Repr

/-- Sequence of object-key and array-index navigation steps from the document root. -/
abbrev JsonPath := List PathStep

/-- Evaluates a `JsonPath` against an already materialized DOM tree `JsonValue`. -/
@[expose] def evalDomPath : JsonPath → JsonValue → Except JsonError JsonValue
  | [], v => .ok v
  | .field key :: rest, .obj fs =>
    match fs.lookup key with
    | some val => evalDomPath rest val
    | none => .error .noSuchField
  | .field _ :: _, _ => .error .incorrectType
  | .index idx :: rest, .arr xs =>
    match xs[idx]? with
    | some val => evalDomPath rest val
    | none => .error .indexOutOfBounds
  | .index _ :: _, _ => .error .incorrectType

/-- Conventional DOM query pipeline: eagerly parses and validates the entire JSON document into
an in-memory tree, then evaluates `path`. -/
@[expose] def parseAndQueryDom (path : JsonPath) (doc : List Char) :
    Except JsonError JsonValue :=
  match parseDomDoc doc with
  | .ok v => evalDomPath path v
  | .error e => .error e

private theorem encodeTokensAt_head_ne_rbrack (k : ℕ) (v : JsonValue) :
    ∀ t rest, encodeTokensAt k v = t :: rest → t.kind ≠ .rbrack := by
  cases v with
  | null => intro t rest h; simp only [encodeTokensAt, List.cons.injEq] at h; rw [← h.1]; simp
  | bool b =>
    cases b <;> (intro t rest h; simp only [encodeTokensAt, List.cons.injEq] at h; rw [← h.1]; simp)
  | num s => intro t rest h; simp only [encodeTokensAt, List.cons.injEq] at h; rw [← h.1]; simp
  | str s => intro t rest h; simp only [encodeTokensAt, List.cons.injEq] at h; rw [← h.1]; simp
  | arr xs =>
    intro t rest h
    simp only [encodeTokensAt, List.cons_append, List.cons.injEq] at h
    rw [← h.1]; simp
  | obj fs =>
    intro t rest h
    simp only [encodeTokensAt, List.cons_append, List.cons.injEq] at h
    rw [← h.1]; simp

mutual
  /-- Eager DOM value parsing inverts `encodeTokensAt` for every well-formed `JsonValue`,
  consuming the exact encoded token span and leaving any suffix `rest` untouched. -/
  theorem parseDomValue_encodeTokens (v : JsonValue) (hv : WellFormedJson v) (k : ℕ)
      (rest : List IndexedToken) {fuel : ℕ} (hf : 2 * (encodeTokensAt k v).length + 1 ≤ fuel) :
      parseDomValue fuel (encodeTokensAt k v ++ rest) = .ok (v, rest) := by
    cases fuel with
    | zero => omega
    | succ fuel' =>
      match v with
      | .null => simp [encodeTokensAt, parseDomValue, parseScalar]
      | .bool true => simp [encodeTokensAt, parseDomValue, parseScalar]
      | .bool false => simp [encodeTokensAt, parseDomValue, parseScalar]
      | .num s =>
        simp only [encodeTokensAt, List.singleton_append, parseDomValue, parseScalar_num hv]
      | .str s =>
        simp only [encodeTokensAt, List.singleton_append, parseDomValue,
          parseStringToken_escapeChars]
      | .arr xs =>
        match xs with
        | [] =>
          simp [encodeTokensAt, encodeArrayTokensAt, parseDomValue]
        | x :: tl =>
          have hpos := encodeTokensAt_pos_length (k + 1) x
          have hhd : ∃ t0 ts0, encodeArrayTokensAt (k + 1) (x :: tl) = t0 :: ts0 ∧
              t0.kind ≠ .rbrack := by
            cases tl with
            | nil =>
              cases hx : encodeTokensAt (k + 1) x with
              | nil => simp [hx] at hpos
              | cons t0 ts0 =>
                exact ⟨t0, ts0, by simp [encodeArrayTokensAt, hx],
                  encodeTokensAt_head_ne_rbrack (k + 1) x t0 ts0 hx⟩
            | cons y tl' =>
              cases hx : encodeTokensAt (k + 1) x with
              | nil => simp [hx] at hpos
              | cons t0 ts0 =>
                exact ⟨t0,
                  ts0 ++ ⟨k + 1 + (serialize x).length, k + 1 + (serialize x).length + 1, .comma⟩ ::
                    encodeArrayTokensAt (k + 1 + (serialize x).length + 1) (y :: tl'),
                  by simp [encodeArrayTokensAt, hx],
                  encodeTokensAt_head_ne_rbrack (k + 1) x t0 ts0 hx⟩
          obtain ⟨t0, ts0, hcons, hne⟩ := hhd
          have hlen : (encodeTokensAt k (.arr (x :: tl))).length =
              (encodeArrayTokensAt (k + 1) (x :: tl)).length + 2 := by
            simp only [encodeTokensAt, List.length_append, List.length_cons, List.length_nil]
          have hf' : 2 * (encodeArrayTokensAt (k + 1) (x :: tl)).length + 2 ≤ fuel' := by omega
          simp only [encodeTokensAt, List.cons_append, List.append_assoc, List.nil_append,
            parseDomValue]
          have hrec := parseDomArrayElems_encodeArray (x :: tl) (by simp) hv (k + 1)
            (⟨k + 1 + (serializeArrayElems (x :: tl)).length,
              k + 2 + (serializeArrayElems (x :: tl)).length, .rbrack⟩) rfl rest hf'
          rw [hcons] at hrec ⊢
          simp only [List.cons_append] at hrec ⊢
          simp only [beq_iff_eq, hne, ↓reduceIte, hrec]
      | .obj fs =>
        match fs with
        | [] =>
          simp [encodeTokensAt, encodeObjectTokensAt, parseDomValue]
        | (key, val) :: tl =>
          have hlen : (encodeTokensAt k (.obj ((key, val) :: tl))).length =
              (encodeObjectTokensAt (k + 1) ((key, val) :: tl)).length + 2 := by
            simp only [encodeTokensAt, List.length_append, List.length_cons, List.length_nil]
          have hf' : 2 * (encodeObjectTokensAt (k + 1) ((key, val) :: tl)).length + 1 ≤ fuel' := by
            omega
          have hrec := parseDomObjectFields_encodeObject ((key, val) :: tl) (by simp) hv (k + 1)
            (⟨k + 1 + (serializeObjectFields ((key, val) :: tl)).length,
              k + 2 + (serializeObjectFields ((key, val) :: tl)).length, .rbrace⟩) rfl rest hf'
          simp only [encodeTokensAt, List.cons_append, List.append_assoc, List.nil_append,
            parseDomValue]
          cases tl with
          | nil =>
            simp only [encodeObjectTokensAt, List.cons_append] at hrec ⊢
            simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, hrec]
          | cons f tl' =>
            simp only [encodeObjectTokensAt, List.cons_append, List.append_assoc] at hrec ⊢
            simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, hrec]

  /-- Eager DOM array-element parsing inverts `encodeArrayTokensAt` for every nonempty list of
  well-formed JSON values followed by a closing `]` token. -/
  theorem parseDomArrayElems_encodeArray (xs : List JsonValue) (hne : xs ≠ [])
      (hxs : WellFormedJsonList xs) (k : ℕ) (tClose : IndexedToken)
      (hClose : tClose.kind = .rbrack) (rest : List IndexedToken) {fuel : ℕ}
      (hf : 2 * (encodeArrayTokensAt k xs).length + 2 ≤ fuel) :
      parseDomArrayElems fuel (encodeArrayTokensAt k xs ++ tClose :: rest) = .ok (xs, rest) := by
    cases fuel with
    | zero => omega
    | succ fuel' =>
      match xs with
      | [] => exact absurd rfl hne
      | [x] =>
        simp only [encodeArrayTokensAt] at hf ⊢
        have hv : parseDomValue fuel' (encodeTokensAt k x ++ tClose :: rest) =
            .ok (x, tClose :: rest) :=
          parseDomValue_encodeTokens x hxs.1 k (tClose :: rest) (by omega)
        simp only [parseDomArrayElems, hv, hClose, beq_self_eq_true, ↓reduceIte]
      | x :: y :: tl =>
        simp only [encodeArrayTokensAt, List.length_append, List.length_cons] at hf
        simp only [encodeArrayTokensAt, List.append_assoc, List.cons_append, parseDomArrayElems]
        have hposX := encodeTokensAt_pos_length k x
        have hposY := encodeTokensAt_pos_length (k + (serialize x).length + 1) y
        have hlenRest :
            1 ≤ (encodeArrayTokensAt (k + (serialize x).length + 1) (y :: tl)).length := by
          cases tl <;> simp [encodeArrayTokensAt] <;> omega
        have hv : parseDomValue fuel'
            (encodeTokensAt k x ++
              ⟨k + (serialize x).length, k + (serialize x).length + 1, .comma⟩ ::
                (encodeArrayTokensAt (k + (serialize x).length + 1) (y :: tl) ++ tClose :: rest)) =
            .ok (x, ⟨k + (serialize x).length, k + (serialize x).length + 1, .comma⟩ ::
              (encodeArrayTokensAt (k + (serialize x).length + 1) (y :: tl) ++ tClose :: rest)) :=
          parseDomValue_encodeTokens x hxs.1 k _ (by omega)
        rw [hv]
        have htl := parseDomArrayElems_encodeArray (y :: tl) (by simp) hxs.2
          (k + (serialize x).length + 1) tClose hClose rest (fuel := fuel') (by omega)
        have hneR : (TokenKind.comma == TokenKind.rbrack) = false := by simp
        have heqC : (TokenKind.comma == TokenKind.comma) = true := by simp
        simp only [hneR, heqC, Bool.false_eq_true, ↓reduceIte, htl]

  /-- Eager DOM object-field parsing inverts `encodeObjectTokensAt` for every nonempty list of
  well-formed object entries followed by a closing `}` token. -/
  theorem parseDomObjectFields_encodeObject (fs : List (String × JsonValue)) (hne : fs ≠ [])
      (hfs : WellFormedJsonFields fs) (k : ℕ) (tClose : IndexedToken)
      (hClose : tClose.kind = .rbrace) (rest : List IndexedToken) {fuel : ℕ}
      (hf : 2 * (encodeObjectTokensAt k fs).length + 1 ≤ fuel) :
      parseDomObjectFields fuel (encodeObjectTokensAt k fs ++ tClose :: rest) = .ok (fs, rest) := by
    cases fuel with
    | zero => omega
    | succ fuel' =>
      match fs with
      | [] => exact absurd rfl hne
      | [(key, val)] =>
        simp only [encodeObjectTokensAt, List.length_cons] at hf
        simp only [encodeObjectTokensAt, List.cons_append, parseDomObjectFields,
          parseStringToken_escapeChars]
        have hv : parseDomValue fuel'
            (encodeTokensAt (k + (serializeString key).length + 1) val ++ tClose :: rest) =
            .ok (val, tClose :: rest) :=
          parseDomValue_encodeTokens val hfs.1 (k + (serializeString key).length + 1)
            (tClose :: rest) (by omega)
        simp only [hv, hClose, beq_self_eq_true, ↓reduceIte]
      | (key, val) :: f :: tl =>
        simp only [encodeObjectTokensAt, List.length_append, List.length_cons] at hf
        simp only [encodeObjectTokensAt, List.cons_append, List.append_assoc, parseDomObjectFields,
          parseStringToken_escapeChars]
        have hposV := encodeTokensAt_pos_length (k + (serializeString key).length + 1) val
        have hlenRest : 2 ≤ (encodeObjectTokensAt
            (k + (serializeString key).length + 1 + (serialize val).length + 1)
            (f :: tl)).length := by
          cases tl with
          | nil => cases f; simp [encodeObjectTokensAt]
          | cons f2 tl' => cases f; simp [encodeObjectTokensAt]
        have hv : parseDomValue fuel'
            (encodeTokensAt (k + (serializeString key).length + 1) val ++
              ⟨k + (serializeString key).length + 1 + (serialize val).length,
                k + (serializeString key).length + 1 + (serialize val).length + 1, .comma⟩ ::
                (encodeObjectTokensAt
                  (k + (serializeString key).length + 1 + (serialize val).length + 1) (f :: tl) ++
                  tClose :: rest)) =
            .ok (val,
              ⟨k + (serializeString key).length + 1 + (serialize val).length,
                k + (serializeString key).length + 1 + (serialize val).length + 1, .comma⟩ ::
                (encodeObjectTokensAt
                  (k + (serializeString key).length + 1 + (serialize val).length + 1) (f :: tl) ++
                  tClose :: rest)) :=
          parseDomValue_encodeTokens val hfs.1 (k + (serializeString key).length + 1) _ (by omega)
        rw [hv]
        have htl := parseDomObjectFields_encodeObject (f :: tl) (by simp) hfs.2
          (k + (serializeString key).length + 1 + (serialize val).length + 1)
          tClose hClose rest (fuel := fuel') (by omega)
        have hneR : (TokenKind.comma == TokenKind.rbrace) = false := by simp
        have heqC : (TokenKind.comma == TokenKind.comma) = true := by simp
        simp only [hneR, heqC, Bool.false_eq_true, ↓reduceIte, htl]
end

/-- Eager DOM parsing recovers every well-formed `JsonValue` from its encoded token stream. -/
theorem parseDom_encodeTokens (v : JsonValue) (hv : WellFormedJson v) (k : ℕ) :
    parseDom (encodeTokensAt k v) = .ok v := by
  unfold parseDom
  have h := parseDomValue_encodeTokens v hv k [] (Nat.le_refl _)
  simp only [List.append_nil] at h
  rw [h]

/-- Complete character-level round-trip soundness of eager DOM parsing on well-formed JSON. -/
theorem parseDomDoc_serialize (v : JsonValue) (hv : WellFormedJson v) :
    parseDomDoc (serialize v) = .ok v := by
  unfold parseDomDoc
  rw [tokenizeIndexed_serialize v hv]
  exact parseDom_encodeTokens v hv 0

/-- Local value materialization (`parseValueAt`) recovers any embedded well-formed sub-value at
its starting token position without inspecting surrounding sibling tokens. -/
theorem parseValueAt_encodeTokens (v : JsonValue) (hv : WellFormedJson v) (k : ℕ)
    (pre rest : List IndexedToken) :
    parseValueAt (pre ++ encodeTokensAt k v ++ rest) pre.length = .ok v := by
  unfold parseValueAt
  rw [List.append_assoc, List.drop_left]
  have hf : 2 * (encodeTokensAt k v).length + 1 ≤
      2 * (pre ++ (encodeTokensAt k v ++ rest)).length + 1 := by
    simp only [List.length_append]
    omega
  rw [parseDomValue_encodeTokens v hv k rest hf]

/-- End-to-end eager DOM query evaluation on any serialized well-formed JSON document agrees with
direct `evalDomPath`. -/
theorem parseAndQueryDom_serialize (v : JsonValue) (hv : WellFormedJson v) (path : JsonPath) :
    parseAndQueryDom path (serialize v) = evalDomPath path v := by
  unfold parseAndQueryDom
  rw [parseDomDoc_serialize v hv]

/-- Eager DOM rejection of invalid unqueried array elements (`main.tex:495-497`): if a two-element
array `[v₀, bad]` has a malformed scalar token `bad` (so `parseScalar bad = .error e`), eager
`parseDom` rejects the entire document even when only element `0` is desired. -/
theorem parseDom_rejects_invalid_second_elem (v₀ : JsonValue) (hv₀ : WellFormedJson v₀)
    (k : ℕ) (tOpen tComma tBad tClose : IndexedToken)
    (hOpen : tOpen.kind = .lbrack) (hComma : tComma.kind = .comma)
    (badRaw : List Char) (hBad : tBad.kind = .scalar badRaw)
    (e : JsonError) (he : parseScalar badRaw = .error e) :
    parseDom (tOpen :: (encodeTokensAt k v₀ ++ [tComma, tBad, tClose])) = .error e := by
  unfold parseDom
  set toks := tOpen :: (encodeTokensAt k v₀ ++ [tComma, tBad, tClose])
  have hpos := encodeTokensAt_pos_length k v₀
  have hhd : ∃ t0 ts0, encodeTokensAt k v₀ = t0 :: ts0 ∧ t0.kind ≠ .rbrack := by
    cases hx : encodeTokensAt k v₀ with
    | nil => simp [hx] at hpos
    | cons t0 ts0 => exact ⟨t0, ts0, rfl, encodeTokensAt_head_ne_rbrack k v₀ t0 ts0 hx⟩
  obtain ⟨t0, ts0, hcons, hne⟩ := hhd
  have hlen : toks.length = (encodeTokensAt k v₀).length + 4 := by
    simp only [toks, List.length_cons, List.length_append, List.length_nil]
  have h2 : 2 * toks.length + 1 = (2 * toks.length - 1) + 2 := by omega
  have hv : parseDomValue (2 * toks.length - 1)
      (encodeTokensAt k v₀ ++ [tComma, tBad, tClose]) =
      .ok (v₀, [tComma, tBad, tClose]) :=
    parseDomValue_encodeTokens v₀ hv₀ k [tComma, tBad, tClose] (by omega)
  have hbadStep : parseDomArrayElems (2 * toks.length - 1) [tBad, tClose] = .error e := by
    have hgt : 2 * toks.length - 1 = (2 * toks.length - 2) + 1 := by omega
    have hgt2 : 2 * toks.length - 2 = (2 * toks.length - 3) + 1 := by omega
    rw [hgt]
    simp only [parseDomArrayElems]
    rw [hgt2]
    simp only [parseDomValue, hBad, he]
  rw [h2]
  have hne' : (t0.kind == .rbrack) = false := Bool.eq_false_iff.mpr (by simpa using hne)
  have hcr : (tComma.kind == .rbrack) = false := by rw [hComma]; simp
  have hcc : (tComma.kind == .comma) = true := by rw [hComma]; simp
  have hstep : parseDomValue (2 * toks.length - 1 + 2) toks =
      match parseDomArrayElems (2 * toks.length - 1 + 1)
          (encodeTokensAt k v₀ ++ [tComma, tBad, tClose]) with
      | .ok (xs, after) => .ok (.arr xs, after)
      | .error err => .error err := by
    change parseDomValue ((2 * toks.length - 1 + 1) + 1)
      (tOpen :: (encodeTokensAt k v₀ ++ [tComma, tBad, tClose])) = _
    rw [hcons, List.cons_append]
    simp only [parseDomValue, hOpen, hne', Bool.false_eq_true, ↓reduceIte]
  rw [hstep]
  have harr : parseDomArrayElems (2 * toks.length - 1 + 1)
      (encodeTokensAt k v₀ ++ [tComma, tBad, tClose]) = .error e := by
    simp only [parseDomArrayElems, hv, hcr, hcc, Bool.false_eq_true, ↓reduceIte, hbadStep]
  rw [harr]

/-- When Stage-1 tokenization succeeds, `parseDomDoc` reduces to `parseDom` on the token stream. -/
theorem parseDomDoc_of_tokenize_some {doc : List Char} {toks : List IndexedToken}
    (h : tokenizeIndexed doc = some toks) :
    parseDomDoc doc = parseDom toks := by
  simp [parseDomDoc, h]

/-- If `toks.drop pos` begins with a malformed scalar token, `parseValueAt` returns its error. -/
theorem parseValueAt_scalar_error {toks : List IndexedToken} {pos : ℕ}
    {t : IndexedToken} {rest : List IndexedToken} {raw : List Char} {e : JsonError}
    (hdrop : toks.drop pos = t :: rest) (ht : t.kind = .scalar raw)
    (he : parseScalar raw = .error e) :
    parseValueAt toks pos = .error e := by
  unfold parseValueAt
  rw [hdrop]
  simp only [parseDomValue, ht, he]

/-- Evaluating the empty path on any DOM value returns the value itself. -/
theorem evalDomPath_nil (v : JsonValue) : evalDomPath [] v = .ok v := rfl

/-- Evaluating a field step on a JSON object performs `List.lookup` and recurses on the child. -/
theorem evalDomPath_field_obj (key : String) (rest : JsonPath) (fs : List (String × JsonValue)) :
    evalDomPath (.field key :: rest) (.obj fs) =
      match fs.lookup key with
      | some val => evalDomPath rest val
      | none => .error .noSuchField := rfl

/-- Evaluating a field step on `null` fails with `.incorrectType`. -/
theorem evalDomPath_field_null (key : String) (rest : JsonPath) :
    evalDomPath (.field key :: rest) .null = .error .incorrectType := rfl

/-- Evaluating a field step on a Boolean fails with `.incorrectType`. -/
theorem evalDomPath_field_bool (key : String) (rest : JsonPath) (b : Bool) :
    evalDomPath (.field key :: rest) (.bool b) = .error .incorrectType := rfl

/-- Evaluating a field step on a number fails with `.incorrectType`. -/
theorem evalDomPath_field_num (key : String) (rest : JsonPath) (s : String) :
    evalDomPath (.field key :: rest) (.num s) = .error .incorrectType := rfl

/-- Evaluating a field step on a string fails with `.incorrectType`. -/
theorem evalDomPath_field_str (key : String) (rest : JsonPath) (s : String) :
    evalDomPath (.field key :: rest) (.str s) = .error .incorrectType := rfl

/-- Evaluating a field step on an array fails with `.incorrectType`. -/
theorem evalDomPath_field_arr (key : String) (rest : JsonPath) (xs : List JsonValue) :
    evalDomPath (.field key :: rest) (.arr xs) = .error .incorrectType := rfl

/-- Evaluating an index step on a JSON array indexes `xs` and recurses on the element. -/
theorem evalDomPath_index_arr (idx : ℕ) (rest : JsonPath) (xs : List JsonValue) :
    evalDomPath (.index idx :: rest) (.arr xs) =
      match xs[idx]? with
      | some val => evalDomPath rest val
      | none => .error .indexOutOfBounds := rfl

/-- Evaluating an index step on `null` fails with `.incorrectType`. -/
theorem evalDomPath_index_null (idx : ℕ) (rest : JsonPath) :
    evalDomPath (.index idx :: rest) .null = .error .incorrectType := rfl

/-- Evaluating an index step on a Boolean fails with `.incorrectType`. -/
theorem evalDomPath_index_bool (idx : ℕ) (rest : JsonPath) (b : Bool) :
    evalDomPath (.index idx :: rest) (.bool b) = .error .incorrectType := rfl

/-- Evaluating an index step on a number fails with `.incorrectType`. -/
theorem evalDomPath_index_num (idx : ℕ) (rest : JsonPath) (s : String) :
    evalDomPath (.index idx :: rest) (.num s) = .error .incorrectType := rfl

/-- Evaluating an index step on a string fails with `.incorrectType`. -/
theorem evalDomPath_index_str (idx : ℕ) (rest : JsonPath) (s : String) :
    evalDomPath (.index idx :: rest) (.str s) = .error .incorrectType := rfl

/-- Evaluating an index step on an object fails with `.incorrectType`. -/
theorem evalDomPath_index_obj (idx : ℕ) (rest : JsonPath) (fs : List (String × JsonValue)) :
    evalDomPath (.index idx :: rest) (.obj fs) = .error .incorrectType := rfl

end Papers.arxiv_2312_17149
