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

public import Mathlib.Data.List.Forall2
public import Papers.arxiv_2312_17149.Syntax
import Mathlib.Tactic.SplitIfs

/-!
# Indexed Token Stream, Depth-Counter Skipping, and `raw_json` Slices

Formalizes the Stage-1 pseudo-structural token stream, the depth-tracked cursor model (`Table 2`,
`main.tex:499-512, 540-568`), lazy subtree skipping (`main.tex:493-498`), and zero-copy
`raw_json` / `raw_json_token` byte-slice extraction (`main.tex:529-537`) from Keiser and Lemire,
*"On-Demand JSON: A Better Way to Parse Documents?"* (`arXiv:2312.17149`).

## Main definitions

- `TokenKind`, `IndexedToken`: Stage-1 pseudo-structural token categories carrying exact
  source-document spans `[offset, endOffset)` without validating primitive payloads.
- `extractTokenAt`, `tokenizeIndexed`: builds the indexed token stream directly from `stage1Index`.
- `encodeTokensAt`: exact inductive token-span encoding of a serialized `JsonValue`.
- `JsonCursor`, `depthStep`, `depthTrace`: depth-tracked iterator cursor and document depth trace.
- `skipBalanced`, `skipValue`: depth-counter subtree skipper inspecting only structural delimiters.
- `rawJsonSlice`: zero-copy sub-document slice extractor (`raw_json` / `raw_json_token`).

## Main results

- `tokenizeIndexed_offsets_eq_stage1`: token offsets match `stage1Index` identically.
- `tokenizeIndexed_serialize`: for every well-formed `JsonValue`, `tokenizeIndexed (serialize v)`
  yields `encodeTokensAt 0 v`.
- `skipValue_encodeTokens`: skipping any serialized JSON value advances the cursor by its exact
  token count and preserves nesting depth.
- `skipValue_sameShape`: `skipValue` depends solely on structural token shape, never on primitive
  string or scalar payloads.
- `rawJsonSlice_encodeTokens`: slicing the original input using the opening and closing token spans
  recovers the exact serialized sub-document `serialize v`.
-/

public section

namespace Papers.arxiv_2312_17149

/-- Categories of Stage-1 pseudo-structural tokens (`main.tex:481-488`). String and scalar tokens
retain their raw unvalidated character slices so validation can be deferred on demand. -/
inductive TokenKind where
  /-- Left brace `{` opening a JSON object. -/
  | lbrace
  /-- Right brace `}` closing a JSON object. -/
  | rbrace
  /-- Left bracket `[` opening a JSON array. -/
  | lbrack
  /-- Right bracket `]` closing a JSON array. -/
  | rbrack
  /-- Colon `:` separating an object key from its value. -/
  | colon
  /-- Comma `,` separating elements or object fields. -/
  | comma
  /-- Quoted string literal storing its raw escaped interior characters. -/
  | str (inner : List Char)
  /-- Unquoted scalar slice (number, `true`, `false`, `null`, or malformed scalar such as `1b`). -/
  | scalar (raw : List Char)
  deriving DecidableEq, Repr

/-- Structural-shape equivalence ignoring string/scalar payloads (used to formalize lazy
payload-oblivious skipping). -/
@[expose] def TokenKind.sameShape : TokenKind → TokenKind → Bool
  | .lbrace, .lbrace => true
  | .rbrace, .rbrace => true
  | .lbrack, .lbrack => true
  | .rbrack, .rbrack => true
  | .colon, .colon => true
  | .comma, .comma => true
  | .str _, .str _ => true
  | .scalar _, .scalar _ => true
  | _, _ => false

/-- A Stage-1 indexed token recording its half-open character span `[offset, endOffset)` in the
original JSON document together with its unvalidated `TokenKind`. -/
@[ext] structure IndexedToken where
  /-- Starting byte/character offset in the source document (from `stage1Index`). -/
  offset : ℕ
  /-- Exclusive ending byte/character offset in the source document. -/
  endOffset : ℕ
  /-- Pseudo-structural token kind and raw slice. -/
  kind : TokenKind
  deriving DecidableEq, Repr

/-- Scans characters after an opening quote `"` until the matching unescaped closing `"`, returning
the raw interior characters and the total number of characters consumed (including the closing
quote). -/
@[expose] def scanStringBody (escaped : Bool) : List Char → Option (List Char × ℕ)
  | [] => none
  | c :: rest =>
    if escaped then
      (scanStringBody false rest).map (fun p ↦ (c :: p.1, p.2 + 1))
    else if c == '\\' then
      (scanStringBody true rest).map (fun p ↦ (c :: p.1, p.2 + 1))
    else if c == '"' then
      some ([], 1)
    else
      (scanStringBody false rest).map (fun p ↦ (c :: p.1, p.2 + 1))

/-- Takes the maximal leading prefix of unquoted scalar characters. -/
@[expose] def takeScalarChars : List Char → List Char
  | [] => []
  | c :: rest => if isScalarChar c then c :: takeScalarChars rest else []

/-- Extracts the `IndexedToken` beginning at character offset `p` in `doc`. -/
@[expose] def extractTokenAt (doc : List Char) (p : ℕ) : Option IndexedToken :=
  match doc.drop p with
  | [] => none
  | c :: rest =>
    if c == '{' then some ⟨p, p + 1, .lbrace⟩
    else if c == '}' then some ⟨p, p + 1, .rbrace⟩
    else if c == '[' then some ⟨p, p + 1, .lbrack⟩
    else if c == ']' then some ⟨p, p + 1, .rbrack⟩
    else if c == ':' then some ⟨p, p + 1, .colon⟩
    else if c == ',' then some ⟨p, p + 1, .comma⟩
    else if c == '"' then
      match scanStringBody false rest with
      | some (inner, consumed) => some ⟨p, p + 1 + consumed, .str inner⟩
      | none => none
    else if isScalarChar c then
      let raw := c :: takeScalarChars rest
      some ⟨p, p + raw.length, .scalar raw⟩
    else none

/-- Converts a JSON character stream into its Stage-1 indexed token list by indexing via
`stage1Index` and extracting each token span. -/
@[expose] def tokenizeIndexed (doc : List Char) : Option (List IndexedToken) :=
  (stage1Index doc).mapM (extractTokenAt doc)

/-- Predicate stating that `cs` is empty or begins with a non-scalar character (structural,
whitespace, or quote). -/
@[expose] def NonScalarHead : List Char → Prop
  | [] => True
  | c :: _ => isScalarChar c = false

/-- `extractTokenAt` preserves the requested starting offset whenever it succeeds. -/
theorem extractTokenAt_offset {doc : List Char} {p : ℕ} {tok : IndexedToken}
    (h : extractTokenAt doc p = some tok) : tok.offset = p := by
  unfold extractTokenAt at h
  cases hdrop : doc.drop p with
  | nil => rw [hdrop] at h; cases h
  | cons c rest =>
    rw [hdrop] at h
    dsimp only at h
    split_ifs at h
    · cases h; rfl
    · cases h; rfl
    · cases h; rfl
    · cases h; rfl
    · cases h; rfl
    · cases h; rfl
    · cases hscan : scanStringBody false rest with
      | none => rw [hscan] at h; cases h
      | some pr => rw [hscan] at h; cases h; rfl
    · cases h; rfl

private theorem mapM_extractTokenAt_offsets {doc : List Char} {idxs : List ℕ}
    {toks : List IndexedToken} (h : idxs.mapM (extractTokenAt doc) = some toks) :
    toks.map IndexedToken.offset = idxs := by
  induction idxs generalizing toks with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | cons p ps ih =>
    simp only [List.mapM_cons] at h
    cases hp : extractTokenAt doc p with
    | none => simp [hp] at h
    | some t =>
      simp only [hp, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h
      cases hps : ps.mapM (extractTokenAt doc) with
      | none => simp [hps] at h
      | some ts =>
        simp only [hps, Option.bind_some, Option.some.injEq] at h
        subst h
        simp [extractTokenAt_offset hp, ih hps]

/-- Whenever `tokenizeIndexed doc` succeeds, its token offsets coincide identically with
`stage1Index doc`. -/
theorem tokenizeIndexed_offsets_eq_stage1 {doc : List Char} {toks : List IndexedToken}
    (h : tokenizeIndexed doc = some toks) :
    toks.map IndexedToken.offset = stage1Index doc :=
  mapM_extractTokenAt_offsets h

/-- Scanning an escaped string body followed by a closing quote recovers the exact escaped body
and length independently of any trailing text `rest`. -/
theorem scanStringBody_escapeChars (cs rest : List Char) :
    scanStringBody false (escapeChars cs ++ '"' :: rest) =
      some (escapeChars cs, (escapeChars cs).length + 1) := by
  induction cs with
  | nil => simp [escapeChars_nil, scanStringBody]
  | cons c tl ih =>
    rw [escapeChars_cons, List.append_assoc, List.length_append]
    rcases escapeChar_cases c with h | h | h | h | h | ⟨h, hq, hb⟩
    · rw [h]
      simp only [List.cons_append, List.nil_append, scanStringBody, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, ih, Option.map_some, List.length_cons, List.length_nil]
      congr 2; omega
    · rw [h]
      simp only [List.cons_append, List.nil_append, scanStringBody, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, ih, Option.map_some, List.length_cons, List.length_nil]
      congr 2; omega
    · rw [h]
      simp only [List.cons_append, List.nil_append, scanStringBody, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, ih, Option.map_some, List.length_cons, List.length_nil]
      congr 2; omega
    · rw [h]
      simp only [List.cons_append, List.nil_append, scanStringBody, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, ih, Option.map_some, List.length_cons, List.length_nil]
      congr 2; omega
    · rw [h]
      simp only [List.cons_append, List.nil_append, scanStringBody, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, ih, Option.map_some, List.length_cons, List.length_nil]
      congr 2; omega
    · rw [h]
      have hq' : (c == '"') = false := Bool.eq_false_iff.mpr (by simpa using hq)
      have hb' : (c == '\\') = false := Bool.eq_false_iff.mpr (by simpa using hb)
      simp only [List.cons_append, List.nil_append, scanStringBody, Bool.false_eq_true, ↓reduceIte,
        hb', hq', ih, Option.map_some, List.length_cons, List.length_nil]
      congr 2; omega

/-- Taking scalar characters across a scalar run followed by a non-scalar boundary stops cleanly at
the boundary. -/
theorem takeScalarChars_append {s post : List Char}
    (hs : ∀ c ∈ s, isScalarChar c = true) (hpost : NonScalarHead post) :
    takeScalarChars (s ++ post) = s := by
  induction s with
  | nil =>
    cases post with
    | nil => rfl
    | cons c rest =>
      simp only [NonScalarHead] at hpost
      simp [takeScalarChars, hpost]
  | cons c tl ih =>
    have hc := hs c (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, isScalarChar x = true := fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)
    simp [takeScalarChars, hc, ih htl]

/-- Outside strings, `stage1Scan` on a non-scalar-headed suffix is independent of `inScalar`. -/
theorem stage1Scan_nonScalarHead_indep {post : List Char} (hpost : NonScalarHead post)
    (inSc : Bool) (k : ℕ) :
    stage1Scan false false inSc k post = stage1Scan false false false k post := by
  cases post with
  | nil => rfl
  | cons c rest =>
    exact stage1Scan_nonScalar_indep_cons hpost inSc k rest

mutual
  /-- Exact inductive Stage-1 token-span encoding of a serialized `JsonValue` starting at
  character offset `k`. -/
  @[expose] def encodeTokensAt (k : ℕ) : JsonValue → List IndexedToken
    | .null => [⟨k, k + 4, .scalar ['n', 'u', 'l', 'l']⟩]
    | .bool true => [⟨k, k + 4, .scalar ['t', 'r', 'u', 'e']⟩]
    | .bool false => [⟨k, k + 5, .scalar ['f', 'a', 'l', 's', 'e']⟩]
    | .num s => [⟨k, k + s.toList.length, .scalar s.toList⟩]
    | .str s => [⟨k, k + (serializeString s).length, .str (escapeChars s.toList)⟩]
    | .arr xs =>
      ⟨k, k + 1, .lbrack⟩ :: encodeArrayTokensAt (k + 1) xs ++
        [⟨k + 1 + (serializeArrayElems xs).length, k + 2 + (serializeArrayElems xs).length,
          .rbrack⟩]
    | .obj fs =>
      ⟨k, k + 1, .lbrace⟩ :: encodeObjectTokensAt (k + 1) fs ++
        [⟨k + 1 + (serializeObjectFields fs).length, k + 2 + (serializeObjectFields fs).length,
          .rbrace⟩]

  /-- Exact inductive Stage-1 token-span encoding of comma-separated array elements. -/
  @[expose] def encodeArrayTokensAt (k : ℕ) : List JsonValue → List IndexedToken
    | [] => []
    | [x] => encodeTokensAt k x
    | x :: y :: rest =>
      encodeTokensAt k x ++
        ⟨k + (serialize x).length, k + (serialize x).length + 1, .comma⟩ ::
          encodeArrayTokensAt (k + (serialize x).length + 1) (y :: rest)

  /-- Exact inductive Stage-1 token-span encoding of comma-separated object fields. -/
  @[expose] def encodeObjectTokensAt (k : ℕ) : List (String × JsonValue) → List IndexedToken
    | [] => []
    | [(key, val)] =>
      let kl := (serializeString key).length
      ⟨k, k + kl, .str (escapeChars key.toList)⟩ ::
        ⟨k + kl, k + kl + 1, .colon⟩ ::
        encodeTokensAt (k + kl + 1) val
    | (key, val) :: f :: rest =>
      let kl := (serializeString key).length
      let vl := (serialize val).length
      ⟨k, k + kl, .str (escapeChars key.toList)⟩ ::
        ⟨k + kl, k + kl + 1, .colon⟩ ::
        encodeTokensAt (k + kl + 1) val ++
        ⟨k + kl + 1 + vl, k + kl + 1 + vl + 1, .comma⟩ ::
        encodeObjectTokensAt (k + kl + 1 + vl + 1) (f :: rest)
end

private theorem extractTokenAt_scalar_slice {pre s post : List Char}
    (hs : ∀ c ∈ s, isScalarChar c = true) (hne : s ≠ []) (hpost : NonScalarHead post) :
    extractTokenAt (pre ++ s ++ post) pre.length =
      some ⟨pre.length, pre.length + s.length, .scalar s⟩ := by
  cases s with
  | nil => exact absurd rfl hne
  | cons c tl =>
    have hsc : isScalarChar c = true := hs c (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, isScalarChar x = true := fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)
    obtain ⟨hst, _, hq⟩ := (isScalarChar_eq_true_iff c).mp hsc
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ne_structural_of_isStructuralChar_eq_false hst
    unfold extractTokenAt
    rw [List.append_assoc, List.drop_left]
    simp only [List.cons_append]
    simp [h1, h2, h3, h4, h5, h6, hq, hsc, takeScalarChars_append htl hpost]

private theorem extractTokenAt_string_slice (pre : List Char) (s : String) (post : List Char) :
    extractTokenAt (pre ++ serializeString s ++ post) pre.length =
      some ⟨pre.length, pre.length + (serializeString s).length, .str (escapeChars s.toList)⟩ := by
  unfold extractTokenAt
  rw [List.append_assoc, List.drop_left, serializeString_eq_quotes]
  simp only [List.cons_append, List.append_assoc, List.nil_append]
  have h1 : ('"' == '{') = false := by decide
  have h2 : ('"' == '}') = false := by decide
  have h3 : ('"' == '[') = false := by decide
  have h4 : ('"' == ']') = false := by decide
  have h5 : ('"' == ':') = false := by decide
  have h6 : ('"' == ',') = false := by decide
  have h7 : ('"' == '"') = true := by decide
  simp only [h1, h2, h3, h4, h5, h6, h7, Bool.false_eq_true, ↓reduceIte,
    scanStringBody_escapeChars]
  congr 1
  ext
  · rfl
  · simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  · rfl

private theorem mapM_cons_eq_some {α β : Type*} (f : α → Option β) {x : α} {xs : List α}
    {b : β} {bs : List β} (hx : f x = some b) (hxs : xs.mapM f = some bs) :
    (x :: xs).mapM f = some (b :: bs) := by
  simp only [List.mapM_cons, hx, hxs, Option.pure_def, Option.bind_eq_bind, Option.bind_some]

private theorem mapM_append_eq_some {α β : Type*} (f : α → Option β) {xs ys : List α}
    {bs₁ bs₂ : List β} (h₁ : xs.mapM f = some bs₁) (h₂ : ys.mapM f = some bs₂) :
    (xs ++ ys).mapM f = some (bs₁ ++ bs₂) := by
  induction xs generalizing bs₁ with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h₁
    subst h₁
    simpa using h₂
  | cons x rest ih =>
    simp only [List.mapM_cons] at h₁
    cases hx : f x with
    | none => simp [hx] at h₁
    | some b =>
      simp only [hx, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h₁
      cases hr : rest.mapM f with
      | none => simp [hr] at h₁
      | some bs =>
        simp only [hr, Option.bind_some, Option.some.injEq] at h₁
        subst h₁
        exact mapM_cons_eq_some f hx (ih hr)

private theorem nonScalarHead_cons_of_structural {c : Char} (hc : isStructuralChar c = true)
    (rest : List Char) : NonScalarHead (c :: rest) :=
  isScalarChar_eq_false_of_structural hc

mutual
  private theorem stage1Scan_serialize_aux (v : JsonValue) (hv : WellFormedJson v)
      (k : ℕ) (post : List Char) (hpost : NonScalarHead post) :
      stage1Scan false false false k (serialize v ++ post) =
        (encodeTokensAt k v).map IndexedToken.offset ++
          stage1Scan false false false (k + (serialize v).length) post := by
    match v with
    | .null =>
      have hsc : ∀ c ∈ ['n', 'u', 'l', 'l'], isScalarChar c = true := by decide
      simp only [serialize, encodeTokensAt, List.map_cons, List.map_nil, List.singleton_append]
      rw [stage1Scan_scalar_run hsc k, stage1Scan_nonScalarHead_indep hpost]
    | .bool true =>
      have hsc : ∀ c ∈ ['t', 'r', 'u', 'e'], isScalarChar c = true := by decide
      simp only [serialize, encodeTokensAt, List.map_cons, List.map_nil, List.singleton_append]
      rw [stage1Scan_scalar_run hsc k, stage1Scan_nonScalarHead_indep hpost]
    | .bool false =>
      have hsc : ∀ c ∈ ['f', 'a', 'l', 's', 'e'], isScalarChar c = true := by decide
      simp only [serialize, encodeTokensAt, List.map_cons, List.map_nil, List.singleton_append]
      rw [stage1Scan_scalar_run hsc k, stage1Scan_nonScalarHead_indep hpost]
    | .num s =>
      have hwf : isWellFormedNumber s.toList = true := hv
      have hne := isWellFormedNumber_nonempty hwf
      have hsc := isWellFormedNumber_forall_scalar hwf
      cases hs : s.toList with
      | nil => exact absurd hs hne
      | cons c tl =>
        rw [hs] at hsc
        simp only [serialize, encodeTokensAt, hs, List.map_cons, List.map_nil,
          List.singleton_append]
        rw [stage1Scan_scalar_run hsc k, stage1Scan_nonScalarHead_indep hpost]
    | .str s =>
      simp only [serialize, encodeTokensAt, List.map_cons, List.map_nil, List.singleton_append]
      exact stage1Scan_serializeString s post false k
    | .arr xs =>
      simp only [serialize, encodeTokensAt, List.cons_append, List.append_assoc, List.nil_append,
        List.map_append, List.map_cons, List.map_nil, List.length_cons, List.length_append,
        List.length_nil]
      rw [stage1Scan_structural (by decide)]
      have hpost' : NonScalarHead (']' :: post) := nonScalarHead_cons_of_structural (by decide) post
      rw [stage1Scan_serializeArray_aux xs hv (k + 1) (']' :: post) hpost']
      rw [stage1Scan_structural (by decide)]
      have hnum : k + 1 + (serializeArrayElems xs).length + 1 =
          k + ((serializeArrayElems xs).length + (0 + 1) + 1) := by omega
      rw [hnum]
    | .obj fs =>
      simp only [serialize, encodeTokensAt, List.cons_append, List.append_assoc, List.nil_append,
        List.map_append, List.map_cons, List.map_nil, List.length_cons, List.length_append,
        List.length_nil]
      rw [stage1Scan_structural (by decide)]
      have hpost' : NonScalarHead ('}' :: post) := nonScalarHead_cons_of_structural (by decide) post
      rw [stage1Scan_serializeObject_aux fs hv (k + 1) ('}' :: post) hpost']
      rw [stage1Scan_structural (by decide)]
      have hnum : k + 1 + (serializeObjectFields fs).length + 1 =
          k + ((serializeObjectFields fs).length + (0 + 1) + 1) := by omega
      rw [hnum]

  private theorem stage1Scan_serializeArray_aux (xs : List JsonValue) (hxs : WellFormedJsonList xs)
      (k : ℕ) (post : List Char) (hpost : NonScalarHead post) :
      stage1Scan false false false k (serializeArrayElems xs ++ post) =
        (encodeArrayTokensAt k xs).map IndexedToken.offset ++
          stage1Scan false false false (k + (serializeArrayElems xs).length) post := by
    match xs with
    | [] => simp [serializeArrayElems, encodeArrayTokensAt]
    | [x] =>
      simp only [serializeArrayElems, encodeArrayTokensAt]
      exact stage1Scan_serialize_aux x hxs.1 k post hpost
    | x :: y :: rest =>
      simp only [serializeArrayElems, encodeArrayTokensAt, List.append_assoc, List.map_append,
        List.map_cons, List.length_append, List.length_cons]
      have hcomma : NonScalarHead (',' :: serializeArrayElems (y :: rest) ++ post) :=
        nonScalarHead_cons_of_structural (by decide) _
      rw [stage1Scan_serialize_aux x hxs.1 k _ hcomma]
      rw [List.cons_append, stage1Scan_structural (by decide)]
      rw [stage1Scan_serializeArray_aux (y :: rest) hxs.2 (k + (serialize x).length + 1) post hpost]
      have hnum : k + (serialize x).length + 1 + (serializeArrayElems (y :: rest)).length =
          k + ((serialize x).length + ((serializeArrayElems (y :: rest)).length + 1)) := by omega
      rw [hnum, List.cons_append]

  private theorem stage1Scan_serializeObject_aux (fs : List (String × JsonValue))
      (hfs : WellFormedJsonFields fs) (k : ℕ) (post : List Char) (hpost : NonScalarHead post) :
      stage1Scan false false false k (serializeObjectFields fs ++ post) =
        (encodeObjectTokensAt k fs).map IndexedToken.offset ++
          stage1Scan false false false (k + (serializeObjectFields fs).length) post := by
    match fs with
    | [] => simp [serializeObjectFields, encodeObjectTokensAt]
    | [(key, val)] =>
      simp only [serializeObjectFields, encodeObjectTokensAt, List.append_assoc, List.map_cons,
        List.length_append, List.length_cons, List.cons_append]
      rw [stage1Scan_serializeString key (':' :: (serialize val ++ post)) false k]
      rw [stage1Scan_structural (by decide)]
      rw [stage1Scan_serialize_aux val hfs.1 (k + (serializeString key).length + 1) post hpost]
      have hnum : k + (serializeString key).length + 1 + (serialize val).length =
          k + ((serializeString key).length + ((serialize val).length + 1)) := by omega
      rw [hnum]
    | (key, val) :: f :: rest =>
      simp only [serializeObjectFields, encodeObjectTokensAt, List.append_assoc, List.map_append,
        List.map_cons, List.length_append, List.length_cons, List.cons_append]
      rw [stage1Scan_serializeString key _ false k]
      rw [stage1Scan_structural (by decide)]
      have hcomma : NonScalarHead (',' :: (serializeObjectFields (f :: rest) ++ post)) :=
        nonScalarHead_cons_of_structural (by decide) _
      rw [stage1Scan_serialize_aux val hfs.1 (k + (serializeString key).length + 1) _ hcomma]
      rw [stage1Scan_structural (by decide)]
      rw [stage1Scan_serializeObject_aux (f :: rest) hfs.2
        (k + (serializeString key).length + 1 + (serialize val).length + 1) post hpost]
      have hnum : k + (serializeString key).length + 1 + (serialize val).length + 1 +
            (serializeObjectFields (f :: rest)).length =
          k + ((serializeString key).length +
            ((serialize val).length + ((serializeObjectFields (f :: rest)).length + 1) + 1)) := by
        omega
      rw [hnum]
end

private theorem extractTokenAt_lbrack (pre post : List Char) :
    extractTokenAt (pre ++ '[' :: post) pre.length =
      some ⟨pre.length, pre.length + 1, .lbrack⟩ := by
  unfold extractTokenAt; rw [List.drop_left]; rfl

private theorem extractTokenAt_rbrack (pre post : List Char) :
    extractTokenAt (pre ++ ']' :: post) pre.length =
      some ⟨pre.length, pre.length + 1, .rbrack⟩ := by
  unfold extractTokenAt; rw [List.drop_left]; rfl

private theorem extractTokenAt_lbrace (pre post : List Char) :
    extractTokenAt (pre ++ '{' :: post) pre.length =
      some ⟨pre.length, pre.length + 1, .lbrace⟩ := by
  unfold extractTokenAt; rw [List.drop_left]; rfl

private theorem extractTokenAt_rbrace (pre post : List Char) :
    extractTokenAt (pre ++ '}' :: post) pre.length =
      some ⟨pre.length, pre.length + 1, .rbrace⟩ := by
  unfold extractTokenAt; rw [List.drop_left]; rfl

private theorem extractTokenAt_colon (pre post : List Char) :
    extractTokenAt (pre ++ ':' :: post) pre.length =
      some ⟨pre.length, pre.length + 1, .colon⟩ := by
  unfold extractTokenAt; rw [List.drop_left]; rfl

private theorem extractTokenAt_comma (pre post : List Char) :
    extractTokenAt (pre ++ ',' :: post) pre.length =
      some ⟨pre.length, pre.length + 1, .comma⟩ := by
  unfold extractTokenAt; rw [List.drop_left]; rfl

mutual
  private theorem mapM_extract_serialize_aux (v : JsonValue) (hv : WellFormedJson v)
      (pre post : List Char) (hpost : NonScalarHead post) :
      ((encodeTokensAt pre.length v).map IndexedToken.offset).mapM
          (extractTokenAt (pre ++ serialize v ++ post)) =
        some (encodeTokensAt pre.length v) := by
    match v with
    | .null =>
      have hsc : ∀ c ∈ ['n', 'u', 'l', 'l'], isScalarChar c = true := by decide
      have hne : ['n', 'u', 'l', 'l'] ≠ [] := by decide
      simp only [serialize, encodeTokensAt, List.map_cons, List.map_nil, List.mapM_cons,
        List.mapM_nil]
      rw [extractTokenAt_scalar_slice hsc hne hpost]
      rfl
    | .bool true =>
      have hsc : ∀ c ∈ ['t', 'r', 'u', 'e'], isScalarChar c = true := by decide
      have hne : ['t', 'r', 'u', 'e'] ≠ [] := by decide
      simp only [serialize, encodeTokensAt, List.map_cons, List.map_nil, List.mapM_cons,
        List.mapM_nil]
      rw [extractTokenAt_scalar_slice hsc hne hpost]
      rfl
    | .bool false =>
      have hsc : ∀ c ∈ ['f', 'a', 'l', 's', 'e'], isScalarChar c = true := by decide
      have hne : ['f', 'a', 'l', 's', 'e'] ≠ [] := by decide
      simp only [serialize, encodeTokensAt, List.map_cons, List.map_nil, List.mapM_cons,
        List.mapM_nil]
      rw [extractTokenAt_scalar_slice hsc hne hpost]
      rfl
    | .num s =>
      have hne := isWellFormedNumber_nonempty hv
      have hsc := isWellFormedNumber_forall_scalar hv
      simp only [serialize, encodeTokensAt, List.map_cons, List.map_nil, List.mapM_cons,
        List.mapM_nil]
      rw [extractTokenAt_scalar_slice hsc hne hpost]
      rfl
    | .str s =>
      simp only [serialize, encodeTokensAt, List.map_cons, List.map_nil, List.mapM_cons,
        List.mapM_nil]
      rw [extractTokenAt_string_slice pre s post]
      rfl
    | .arr xs =>
      simp only [serialize, encodeTokensAt, List.map_append, List.map_cons, List.map_nil]
      let doc := pre ++ ('[' :: serializeArrayElems xs ++ [']']) ++ post
      have hdoc1 : doc = pre ++ '[' :: (serializeArrayElems xs ++ ']' :: post) := by
        simp [doc, List.append_assoc]
      have hdoc2 : doc = (pre ++ ['[']) ++ serializeArrayElems xs ++ (']' :: post) := by
        simp [doc, List.append_assoc]
      have hdoc3 : doc = (pre ++ ['['] ++ serializeArrayElems xs) ++ ']' :: post := by
        simp [doc, List.append_assoc]
      have hlen1 : (pre ++ ['[']).length = pre.length + 1 := by simp
      have hlen2 : (pre ++ ['['] ++ serializeArrayElems xs).length =
          pre.length + 1 + (serializeArrayElems xs).length := by
        simp only [List.length_append, List.length_singleton]
      have hopen : extractTokenAt doc pre.length = some ⟨pre.length, pre.length + 1, .lbrack⟩ := by
        rw [hdoc1]; exact extractTokenAt_lbrack pre _
      have hmid := mapM_extract_serializeArray_aux xs hv (pre ++ ['[']) (']' :: post)
        (nonScalarHead_cons_of_structural (by decide) post)
      rw [hlen1, ← hdoc2] at hmid
      have hclose : extractTokenAt doc (pre.length + 1 + (serializeArrayElems xs).length) =
          some ⟨pre.length + 1 + (serializeArrayElems xs).length,
            pre.length + 2 + (serializeArrayElems xs).length, .rbrack⟩ := by
        rw [hdoc3, ← hlen2, extractTokenAt_rbrack]
        congr 2; omega
      change ((pre.length ::
          (encodeArrayTokensAt (pre.length + 1) xs).map IndexedToken.offset) ++
          [pre.length + 1 + (serializeArrayElems xs).length]).mapM (extractTokenAt doc) = _
      exact mapM_append_eq_some _ (mapM_cons_eq_some _ hopen hmid)
        (mapM_cons_eq_some _ hclose rfl)
    | .obj fs =>
      simp only [serialize, encodeTokensAt, List.map_append, List.map_cons, List.map_nil]
      let doc := pre ++ ('{' :: serializeObjectFields fs ++ ['}']) ++ post
      have hdoc1 : doc = pre ++ '{' :: (serializeObjectFields fs ++ '}' :: post) := by
        simp [doc, List.append_assoc]
      have hdoc2 : doc = (pre ++ ['{']) ++ serializeObjectFields fs ++ ('}' :: post) := by
        simp [doc, List.append_assoc]
      have hdoc3 : doc = (pre ++ ['{'] ++ serializeObjectFields fs) ++ '}' :: post := by
        simp [doc, List.append_assoc]
      have hlen1 : (pre ++ ['{']).length = pre.length + 1 := by simp
      have hlen2 : (pre ++ ['{'] ++ serializeObjectFields fs).length =
          pre.length + 1 + (serializeObjectFields fs).length := by
        simp only [List.length_append, List.length_singleton]
      have hopen : extractTokenAt doc pre.length = some ⟨pre.length, pre.length + 1, .lbrace⟩ := by
        rw [hdoc1]; exact extractTokenAt_lbrace pre _
      have hmid := mapM_extract_serializeObject_aux fs hv (pre ++ ['{']) ('}' :: post)
        (nonScalarHead_cons_of_structural (by decide) post)
      rw [hlen1, ← hdoc2] at hmid
      have hclose : extractTokenAt doc (pre.length + 1 + (serializeObjectFields fs).length) =
          some ⟨pre.length + 1 + (serializeObjectFields fs).length,
            pre.length + 2 + (serializeObjectFields fs).length, .rbrace⟩ := by
        rw [hdoc3, ← hlen2, extractTokenAt_rbrace]
        congr 2; omega
      change ((pre.length ::
          (encodeObjectTokensAt (pre.length + 1) fs).map IndexedToken.offset) ++
          [pre.length + 1 + (serializeObjectFields fs).length]).mapM (extractTokenAt doc) = _
      exact mapM_append_eq_some _ (mapM_cons_eq_some _ hopen hmid)
        (mapM_cons_eq_some _ hclose rfl)

  private theorem mapM_extract_serializeArray_aux (xs : List JsonValue)
      (hxs : WellFormedJsonList xs) (pre post : List Char) (hpost : NonScalarHead post) :
      ((encodeArrayTokensAt pre.length xs).map IndexedToken.offset).mapM
          (extractTokenAt (pre ++ serializeArrayElems xs ++ post)) =
        some (encodeArrayTokensAt pre.length xs) := by
    match xs with
    | [] => simp [serializeArrayElems, encodeArrayTokensAt, List.mapM_nil]
    | [x] =>
      simp only [serializeArrayElems, encodeArrayTokensAt]
      exact mapM_extract_serialize_aux x hxs.1 pre post hpost
    | x :: y :: rest =>
      simp only [serializeArrayElems, encodeArrayTokensAt, List.map_append, List.map_cons]
      let doc := pre ++ (serialize x ++ ',' :: serializeArrayElems (y :: rest)) ++ post
      have hdoc1 : doc =
          pre ++ serialize x ++ (',' :: (serializeArrayElems (y :: rest) ++ post)) := by
        simp [doc, List.append_assoc]
      have hdoc2 : doc =
          (pre ++ serialize x) ++ ',' :: (serializeArrayElems (y :: rest) ++ post) := by
        simp [doc, List.append_assoc]
      have hdoc3 : doc =
          (pre ++ serialize x ++ [',']) ++ serializeArrayElems (y :: rest) ++ post := by
        simp [doc, List.append_assoc]
      have hlen1 : (pre ++ serialize x).length = pre.length + (serialize x).length := by simp
      have hlen2 : (pre ++ serialize x ++ [',']).length =
          pre.length + (serialize x).length + 1 := by
        simp only [List.length_append, List.length_singleton]
      have hx := mapM_extract_serialize_aux x hxs.1 pre
        (',' :: (serializeArrayElems (y :: rest) ++ post))
        (nonScalarHead_cons_of_structural (by decide) _)
      rw [← hdoc1] at hx
      have hcomma : extractTokenAt doc (pre.length + (serialize x).length) =
          some ⟨pre.length + (serialize x).length, pre.length + (serialize x).length + 1,
            .comma⟩ := by
        rw [hdoc2, ← hlen1]; exact extractTokenAt_comma _ _
      have hrest := mapM_extract_serializeArray_aux (y :: rest) hxs.2
        (pre ++ serialize x ++ [',']) post hpost
      rw [hlen2, ← hdoc3] at hrest
      exact mapM_append_eq_some _ hx (mapM_cons_eq_some _ hcomma hrest)

  private theorem mapM_extract_serializeObject_aux (fs : List (String × JsonValue))
      (hfs : WellFormedJsonFields fs) (pre post : List Char) (hpost : NonScalarHead post) :
      ((encodeObjectTokensAt pre.length fs).map IndexedToken.offset).mapM
          (extractTokenAt (pre ++ serializeObjectFields fs ++ post)) =
        some (encodeObjectTokensAt pre.length fs) := by
    match fs with
    | [] => simp [serializeObjectFields, encodeObjectTokensAt, List.mapM_nil]
    | [(key, val)] =>
      simp only [serializeObjectFields, encodeObjectTokensAt, List.map_cons]
      let doc := pre ++ (serializeString key ++ ':' :: serialize val) ++ post
      have hdoc1 : doc = pre ++ serializeString key ++ (':' :: (serialize val ++ post)) := by
        simp [doc, List.append_assoc]
      have hdoc2 : doc = (pre ++ serializeString key) ++ ':' :: (serialize val ++ post) := by
        simp [doc, List.append_assoc]
      have hdoc3 : doc = (pre ++ serializeString key ++ [':']) ++ serialize val ++ post := by
        simp [doc, List.append_assoc]
      have hlen1 : (pre ++ serializeString key).length =
          pre.length + (serializeString key).length := by simp
      have hlen2 : (pre ++ serializeString key ++ [':']).length =
          pre.length + (serializeString key).length + 1 := by
        simp only [List.length_append, List.length_singleton]
      have hk : extractTokenAt doc pre.length =
          some ⟨pre.length, pre.length + (serializeString key).length,
            .str (escapeChars key.toList)⟩ := by
        rw [hdoc1]; exact extractTokenAt_string_slice pre key _
      have hcol : extractTokenAt doc (pre.length + (serializeString key).length) =
          some ⟨pre.length + (serializeString key).length,
            pre.length + (serializeString key).length + 1, .colon⟩ := by
        rw [hdoc2, ← hlen1]; exact extractTokenAt_colon _ _
      have hv := mapM_extract_serialize_aux val hfs.1
        (pre ++ serializeString key ++ [':']) post hpost
      rw [hlen2, ← hdoc3] at hv
      exact mapM_cons_eq_some _ hk (mapM_cons_eq_some _ hcol hv)
    | (key, val) :: f :: rest =>
      simp only [serializeObjectFields, encodeObjectTokensAt, List.map_append, List.map_cons]
      let doc := pre ++ (serializeString key ++ ':' :: serialize val ++
        ',' :: serializeObjectFields (f :: rest)) ++ post
      have hdoc1 : doc = pre ++ serializeString key ++
          (':' :: (serialize val ++ ',' :: (serializeObjectFields (f :: rest) ++ post))) := by
        simp [doc, List.append_assoc]
      have hdoc2 : doc = (pre ++ serializeString key) ++
          ':' :: (serialize val ++ ',' :: (serializeObjectFields (f :: rest) ++ post)) := by
        simp [doc, List.append_assoc]
      have hdoc3 : doc = (pre ++ serializeString key ++ [':']) ++ serialize val ++
          (',' :: (serializeObjectFields (f :: rest) ++ post)) := by
        simp [doc, List.append_assoc]
      have hdoc4 : doc = (pre ++ serializeString key ++ [':'] ++ serialize val) ++
          ',' :: (serializeObjectFields (f :: rest) ++ post) := by
        simp [doc, List.append_assoc]
      have hdoc5 : doc = (pre ++ serializeString key ++ [':'] ++ serialize val ++ [',']) ++
          serializeObjectFields (f :: rest) ++ post := by
        simp [doc, List.append_assoc]
      have hlen1 : (pre ++ serializeString key).length =
          pre.length + (serializeString key).length := by simp
      have hlen2 : (pre ++ serializeString key ++ [':']).length =
          pre.length + (serializeString key).length + 1 := by
        simp only [List.length_append, List.length_singleton]
      have hlen3 : (pre ++ serializeString key ++ [':'] ++ serialize val).length =
          pre.length + (serializeString key).length + 1 + (serialize val).length := by
        simp only [List.length_append, List.length_singleton]
      have hlen4 : (pre ++ serializeString key ++ [':'] ++ serialize val ++ [',']).length =
          pre.length + (serializeString key).length + 1 + (serialize val).length + 1 := by
        simp only [List.length_append, List.length_singleton]
      have hk : extractTokenAt doc pre.length =
          some ⟨pre.length, pre.length + (serializeString key).length,
            .str (escapeChars key.toList)⟩ := by
        rw [hdoc1]; exact extractTokenAt_string_slice pre key _
      have hcol : extractTokenAt doc (pre.length + (serializeString key).length) =
          some ⟨pre.length + (serializeString key).length,
            pre.length + (serializeString key).length + 1, .colon⟩ := by
        rw [hdoc2, ← hlen1]; exact extractTokenAt_colon _ _
      have hv := mapM_extract_serialize_aux val hfs.1
        (pre ++ serializeString key ++ [':'])
        (',' :: (serializeObjectFields (f :: rest) ++ post))
        (nonScalarHead_cons_of_structural (by decide) _)
      rw [hlen2, ← hdoc3] at hv
      have hcom : extractTokenAt doc
          (pre.length + (serializeString key).length + 1 + (serialize val).length) =
          some ⟨pre.length + (serializeString key).length + 1 + (serialize val).length,
            pre.length + (serializeString key).length + 1 + (serialize val).length + 1,
            .comma⟩ := by
        rw [hdoc4, ← hlen3]; exact extractTokenAt_comma _ _
      have hrest := mapM_extract_serializeObject_aux (f :: rest) hfs.2
        (pre ++ serializeString key ++ [':'] ++ serialize val ++ [',']) post hpost
      rw [hlen4, ← hdoc5] at hrest
      exact mapM_cons_eq_some _ hk
        (mapM_cons_eq_some _ hcol
          (mapM_append_eq_some _ hv (mapM_cons_eq_some _ hcom hrest)))
end

/-- Main Stage-1 indexing theorem: for every well-formed JSON document `v`, scanning and extracting
tokens from `serialize v` yields the exact structural token-span sequence `encodeTokensAt 0 v`. -/
theorem tokenizeIndexed_serialize (v : JsonValue) (hv : WellFormedJson v) :
    tokenizeIndexed (serialize v) = some (encodeTokensAt 0 v) := by
  unfold tokenizeIndexed
  rw [stage1Index_eq_scan]
  have h1 := stage1Scan_serialize_aux v hv 0 [] trivial
  rw [List.append_nil, stage1Scan_nil, List.append_nil] at h1
  rw [h1]
  have h2 := mapM_extract_serialize_aux v hv [] [] trivial
  simpa using h2

/-- Every encoded JSON value produces a nonempty token list whose first token starts at `k` and
whose last token ends at `k + (serialize v).length`. -/
theorem encodeTokensAt_span (k : ℕ) (v : JsonValue) :
    ∃ (tFirst tLast : IndexedToken),
      (encodeTokensAt k v).head? = some tFirst ∧
      (encodeTokensAt k v).getLast? = some tLast ∧
      tFirst.offset = k ∧
      tLast.endOffset = k + (serialize v).length := by
  cases v with
  | null =>
    exact ⟨⟨k, k + 4, .scalar ['n', 'u', 'l', 'l']⟩, ⟨k, k + 4, .scalar ['n', 'u', 'l', 'l']⟩,
      rfl, rfl, rfl, rfl⟩
  | bool b =>
    cases b
    · exact ⟨⟨k, k + 5, .scalar ['f', 'a', 'l', 's', 'e']⟩,
        ⟨k, k + 5, .scalar ['f', 'a', 'l', 's', 'e']⟩, rfl, rfl, rfl, rfl⟩
    · exact ⟨⟨k, k + 4, .scalar ['t', 'r', 'u', 'e']⟩,
        ⟨k, k + 4, .scalar ['t', 'r', 'u', 'e']⟩, rfl, rfl, rfl, rfl⟩
  | num s =>
    exact ⟨⟨k, k + s.toList.length, .scalar s.toList⟩,
      ⟨k, k + s.toList.length, .scalar s.toList⟩, rfl, rfl, rfl, rfl⟩
  | str s =>
    exact ⟨⟨k, k + (serializeString s).length, .str (escapeChars s.toList)⟩,
      ⟨k, k + (serializeString s).length, .str (escapeChars s.toList)⟩, rfl, rfl, rfl, rfl⟩
  | arr xs =>
    refine ⟨⟨k, k + 1, .lbrack⟩,
      ⟨k + 1 + (serializeArrayElems xs).length, k + 2 + (serializeArrayElems xs).length, .rbrack⟩,
      ?_, ?_, rfl, ?_⟩
    · simp [encodeTokensAt]
    · simp only [encodeTokensAt]
      exact List.getLast?_concat
    · simp only [serialize, List.length_cons, List.length_append, List.length_nil]
      omega
  | obj fs =>
    refine ⟨⟨k, k + 1, .lbrace⟩,
      ⟨k + 1 + (serializeObjectFields fs).length, k + 2 + (serializeObjectFields fs).length,
        .rbrace⟩,
      ?_, ?_, rfl, ?_⟩
    · simp [encodeTokensAt]
    · simp only [encodeTokensAt]
      exact List.getLast?_concat
    · simp only [serialize, List.length_cons, List.length_append, List.length_nil]
      omega

/-- Every encoded JSON value has at least one token. -/
theorem encodeTokensAt_pos_length (k : ℕ) (v : JsonValue) :
    1 ≤ (encodeTokensAt k v).length := by
  cases v with
  | bool b => cases b <;> simp [encodeTokensAt]
  | _ => simp [encodeTokensAt]

/-- On-Demand single-pointer iterator cursor (`json_iterator` in `main.tex:470-504`), recording
its current index into the Stage-1 token array and current container nesting depth. -/
@[ext] structure JsonCursor where
  /-- Current index in the Stage-1 token array. -/
  pos : ℕ
  /-- Current nesting depth (`+1` on entering `{`/`[`, `-1` on exiting `}`/`]`, `0` on error or
  completion, per `main.tex:499-503`). -/
  depth : ℕ
  deriving DecidableEq, Repr

/-- Single-token depth transition function (`main.tex:500-502`). -/
@[expose] def depthStep (d : ℕ) : TokenKind → ℕ
  | .lbrace | .lbrack => d + 1
  | .rbrace | .rbrack => d - 1
  | _ => d

/-- Depth trace recording `(token, depth)` along a token stream, modeling the depth model
illustrated in Table 2 (`main.tex:540-568`). For structural openers `{`/`[` the reported depth is
the container's outer depth before incrementing; for structural closers `}`/`]` the depth is
decremented to the outer container depth. -/
@[expose] def depthTrace (d : ℕ) : List IndexedToken → List (TokenKind × ℕ)
  | [] => []
  | t :: ts =>
    match t.kind with
    | .lbrace | .lbrack => (t.kind, d) :: depthTrace (d + 1) ts
    | .rbrace | .rbrack => (t.kind, d - 1) :: depthTrace (d - 1) ts
    | k => (k, d) :: depthTrace d ts

/-- Depth-counter balanced-container skipper: starting inside a container at relative depth
`relDepth ≥ 1`, consumes tokens incrementing on `{`/`[` and decrementing on `}`/`]` until
`relDepth` returns to `0`, returning the total number of tokens consumed. Never inspects string or
scalar payloads. -/
@[expose] def skipBalanced (relDepth : ℕ) : List IndexedToken → ℕ → Option ℕ
  | [], _ => none
  | t :: ts, consumed =>
    match t.kind with
    | .lbrace | .lbrack => skipBalanced (relDepth + 1) ts (consumed + 1)
    | .rbrace | .rbrack =>
      if relDepth = 1 then some (consumed + 1)
      else if relDepth > 1 then skipBalanced (relDepth - 1) ts (consumed + 1)
      else none
    | _ => skipBalanced relDepth ts (consumed + 1)

/-- Lazy On-Demand value skipper (`main.tex:493-503`): given the Stage-1 token stream and a cursor
pointing at the start of a JSON value, advances past the entire value (primitive or arbitrarily
nested container) without validating primitive payloads, preserving the cursor depth. -/
@[expose] def skipValue (toks : List IndexedToken) (cur : JsonCursor) : Option JsonCursor :=
  match toks.drop cur.pos with
  | [] => none
  | t :: ts =>
    match t.kind with
    | .str _ | .scalar _ => some ⟨cur.pos + 1, cur.depth⟩
    | .lbrace | .lbrack =>
      (skipBalanced 1 ts 1).map (fun n ↦ ⟨cur.pos + n, cur.depth⟩)
    | _ => none

/-- Zero-copy `raw_json` / `raw_json_token` slice extractor (`main.tex:533-537`): locates the end
of the value at token position `pos` via `skipValue` and slices `doc` directly between the opening
token's `offset` and the closing token's `endOffset`. -/
@[expose] def rawJsonSlice (doc : List Char) (toks : List IndexedToken) (pos : ℕ) :
    Option (List Char) :=
  match skipValue toks ⟨pos, 0⟩ with
  | none => none
  | some endCur =>
    match toks[pos]?, toks[endCur.pos - 1]? with
    | some tOpen, some tClose =>
      some ((doc.drop tOpen.offset).take (tClose.endOffset - tOpen.offset))
    | _, _ => none

mutual
  /-- Skipping inside a container passes over any encoded JSON value `v`, advancing `consumed` by
  `(encodeTokensAt k v).length` and leaving the relative depth unchanged. -/
  theorem skipBalanced_encodeTokens (v : JsonValue) (k : ℕ) (rest : List IndexedToken)
      {d : ℕ} (hd : 1 ≤ d) (c : ℕ) :
      skipBalanced d (encodeTokensAt k v ++ rest) c =
        skipBalanced d rest (c + (encodeTokensAt k v).length) := by
    match v with
    | .null => simp [encodeTokensAt, skipBalanced]
    | .bool true => simp [encodeTokensAt, skipBalanced]
    | .bool false => simp [encodeTokensAt, skipBalanced]
    | .num s => simp [encodeTokensAt, skipBalanced]
    | .str s => simp [encodeTokensAt, skipBalanced]
    | .arr xs =>
      simp only [encodeTokensAt, List.cons_append, List.append_assoc, List.nil_append,
        skipBalanced, List.length_cons, List.length_append, List.length_nil]
      rw [skipBalanced_encodeArray xs (k + 1) _ (by omega) (c + 1)]
      have hne1 : d + 1 ≠ 1 := by omega
      have hgt1 : d + 1 > 1 := by omega
      simp only [skipBalanced, hne1, ↓reduceIte, hgt1, Nat.add_sub_cancel]
      congr 1
      omega
    | .obj fs =>
      simp only [encodeTokensAt, List.cons_append, List.append_assoc, List.nil_append,
        skipBalanced, List.length_cons, List.length_append, List.length_nil]
      rw [skipBalanced_encodeObject fs (k + 1) _ (by omega) (c + 1)]
      have hne1 : d + 1 ≠ 1 := by omega
      have hgt1 : d + 1 > 1 := by omega
      simp only [skipBalanced, hne1, ↓reduceIte, hgt1, Nat.add_sub_cancel]
      congr 1
      omega

  /-- Skipping inside a container passes over comma-separated encoded array elements without
  changing relative depth. -/
  theorem skipBalanced_encodeArray (xs : List JsonValue) (k : ℕ) (rest : List IndexedToken)
      {d : ℕ} (hd : 1 ≤ d) (c : ℕ) :
      skipBalanced d (encodeArrayTokensAt k xs ++ rest) c =
        skipBalanced d rest (c + (encodeArrayTokensAt k xs).length) := by
    match xs with
    | [] => simp [encodeArrayTokensAt]
    | [x] =>
      simp only [encodeArrayTokensAt]
      exact skipBalanced_encodeTokens x k rest hd c
    | x :: y :: tl =>
      simp only [encodeArrayTokensAt, List.append_assoc, List.cons_append, List.length_append,
        List.length_cons]
      rw [skipBalanced_encodeTokens x k _ hd c]
      simp only [skipBalanced]
      rw [skipBalanced_encodeArray (y :: tl) (k + (serialize x).length + 1) rest hd
        (c + (encodeTokensAt k x).length + 1)]
      congr 1
      omega

  /-- Skipping inside a container passes over comma-separated encoded object fields without
  changing relative depth. -/
  theorem skipBalanced_encodeObject (fs : List (String × JsonValue)) (k : ℕ)
      (rest : List IndexedToken) {d : ℕ} (hd : 1 ≤ d) (c : ℕ) :
      skipBalanced d (encodeObjectTokensAt k fs ++ rest) c =
        skipBalanced d rest (c + (encodeObjectTokensAt k fs).length) := by
    match fs with
    | [] => simp [encodeObjectTokensAt]
    | [(key, val)] =>
      simp only [encodeObjectTokensAt, List.cons_append, skipBalanced, List.length_cons]
      rw [skipBalanced_encodeTokens val (k + (serializeString key).length + 1) rest hd (c + 1 + 1)]
      congr 1
      omega
    | (key, val) :: f :: tl =>
      simp only [encodeObjectTokensAt, List.append_assoc, List.cons_append, skipBalanced,
        List.length_append, List.length_cons]
      rw [skipBalanced_encodeTokens val (k + (serializeString key).length + 1) _ hd (c + 1 + 1)]
      simp only [skipBalanced]
      rw [skipBalanced_encodeObject (f :: tl)
        (k + (serializeString key).length + 1 + (serialize val).length + 1) rest hd
        (c + 1 + 1 + (encodeTokensAt (k + (serializeString key).length + 1) val).length + 1)]
      congr 1
      omega
end

/-- Main depth-balanced skipping theorem: skipping any encoded JSON value `v` starting at cursor
`⟨pre.length, d⟩` advances `pos` by `(encodeTokensAt k v).length` and preserves depth `d`. -/
theorem skipValue_encodeTokens (v : JsonValue) (k : ℕ)
    (pre rest : List IndexedToken) (d : ℕ) :
    skipValue (pre ++ encodeTokensAt k v ++ rest) ⟨pre.length, d⟩ =
      some ⟨pre.length + (encodeTokensAt k v).length, d⟩ := by
  unfold skipValue
  rw [List.append_assoc, List.drop_left]
  cases v with
  | null => simp [encodeTokensAt]
  | bool b => cases b <;> simp [encodeTokensAt]
  | num s => simp [encodeTokensAt]
  | str s => simp [encodeTokensAt]
  | arr xs =>
    simp only [encodeTokensAt, List.cons_append, List.append_assoc, List.nil_append,
      List.length_cons, List.length_append, List.length_nil]
    rw [skipBalanced_encodeArray xs (k + 1) _ (Nat.le_refl 1) 1]
    simp only [skipBalanced, ↓reduceIte, Option.map_some, Option.some.injEq, JsonCursor.mk.injEq,
      and_true]
    omega
  | obj fs =>
    simp only [encodeTokensAt, List.cons_append, List.append_assoc, List.nil_append,
      List.length_cons, List.length_append, List.length_nil]
    rw [skipBalanced_encodeObject fs (k + 1) _ (Nat.le_refl 1) 1]
    simp only [skipBalanced, ↓reduceIte, Option.map_some, Option.some.injEq, JsonCursor.mk.injEq,
      and_true]
    omega

private theorem skipBalanced_sameShape {ts₁ ts₂ : List IndexedToken}
    (h : List.Forall₂ (fun a b ↦ a.kind.sameShape b.kind = true) ts₁ ts₂)
    (d c : ℕ) :
    skipBalanced d ts₁ c = skipBalanced d ts₂ c := by
  induction h generalizing d c with
  | nil => rfl
  | cons hab hrest ih =>
    rename_i a b as bs
    cases ha : a.kind <;> cases hb : b.kind <;>
      simp [ha, hb, TokenKind.sameShape] at hab <;>
      simp [skipBalanced, ha, hb, ih]

/-- Payload-oblivious skipping theorem (`main.tex:493-498`): if two token streams share the same
structural token shape (even if skipped strings or scalars contain arbitrary invalid payloads such
as `1b`), `skipValue` yields the exact same resulting cursor. -/
theorem skipValue_sameShape {toks₁ toks₂ : List IndexedToken}
    (h : List.Forall₂ (fun a b ↦ a.kind.sameShape b.kind = true) toks₁ toks₂)
    (cur : JsonCursor) :
    skipValue toks₁ cur = skipValue toks₂ cur := by
  have hdrop : List.Forall₂ (fun a b ↦ a.kind.sameShape b.kind = true)
      (toks₁.drop cur.pos) (toks₂.drop cur.pos) := by
    have hgen : ∀ (n : ℕ) (l₁ l₂ : List IndexedToken),
        List.Forall₂ (fun a b ↦ a.kind.sameShape b.kind = true) l₁ l₂ →
        List.Forall₂ (fun a b ↦ a.kind.sameShape b.kind = true) (l₁.drop n) (l₂.drop n) := by
      intro n
      induction n with
      | zero => intro _ _ hl; simpa using hl
      | succ m ihm =>
        intro l₁ l₂ hl
        cases hl with
        | nil => simp
        | cons _ hr => simpa using ihm _ _ hr
    exact hgen cur.pos toks₁ toks₂ h
  generalize h1 : toks₁.drop cur.pos = l₁ at hdrop
  generalize h2 : toks₂.drop cur.pos = l₂ at hdrop
  unfold skipValue
  rw [h1, h2]
  cases hdrop with
  | nil => rfl
  | cons hab hrest =>
    rename_i a b as bs
    cases ha : a.kind <;> cases hb : b.kind <;>
      simp [ha, hb, TokenKind.sameShape] at hab <;>
      simp [ha, hb, skipBalanced_sameShape hrest]

/-- Exact `raw_json` / `raw_json_token` slice preservation theorem (`main.tex:533-537`): for any
sub-value `v` embedded in `doc = pre ++ serialize v ++ post` whose Stage-1 tokens appear at
`preToks.length` in `toks = preToks ++ encodeTokensAt pre.length v ++ postToks`, `rawJsonSlice`
recovers `serialize v` directly from `doc` without materializing a DOM tree. -/
theorem rawJsonSlice_encodeTokens (v : JsonValue) (pre post : List Char)
    (preToks postToks : List IndexedToken) :
    rawJsonSlice (pre ++ serialize v ++ post)
      (preToks ++ encodeTokensAt pre.length v ++ postToks) preToks.length =
      some (serialize v) := by
  unfold rawJsonSlice
  rw [skipValue_encodeTokens v pre.length preToks postToks 0]
  obtain ⟨tFirst, tLast, hFirst, hLast, hOff, hEnd⟩ := encodeTokensAt_span pre.length v
  have hpos := encodeTokensAt_pos_length pre.length v
  have hopen : (preToks ++ encodeTokensAt pre.length v ++ postToks)[preToks.length]? =
      some tFirst := by
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self]
    cases henc : encodeTokensAt pre.length v with
    | nil => simp [henc] at hpos
    | cons t0 ts =>
      simp only [henc, List.head?_cons, Option.some.injEq] at hFirst
      subst hFirst
      simp
  have hclose :
      (preToks ++ encodeTokensAt pre.length v ++ postToks)[preToks.length +
          (encodeTokensAt pre.length v).length - 1]? = some tLast := by
    have hidx : preToks.length + (encodeTokensAt pre.length v).length - 1 =
        preToks.length + ((encodeTokensAt pre.length v).length - 1) := by omega
    rw [hidx, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by omega)]
    rw [← List.getLast?_eq_getElem?]
    exact hLast
  dsimp only
  rw [hopen, hclose]
  dsimp only
  rw [hOff, hEnd]
  simp only [Nat.add_sub_cancel_left, Option.some.injEq]
  rw [List.append_assoc, List.drop_left, List.take_left]

end Papers.arxiv_2312_17149
