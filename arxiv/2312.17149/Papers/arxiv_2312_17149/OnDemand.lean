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

public import Papers.arxiv_2312_17149.DomParser
import Mathlib.Data.List.Nodup

/-!
# On-Demand Front-End: Lazy Navigation and Circular Object Key Lookup

Formalizes the On-Demand JSON front-end primitives described in Section 3 of Keiser and Lemire,
*"On-Demand JSON: A Better Way to Parse Documents?"* (`arXiv:2312.17149`, `main.tex:466-653`).

## Main definitions

- `ObjectHandle`, `FieldLookupOutcome`: thin wrapper handle recording an object's starting token
  position, container depth, and current field cursor (`main.tex:505-527`).
- `skipArrayPrefix`, `arrayElementAt`: lazy array navigation skipping earlier elements via
  `skipValue` without validating their primitive payloads.
- `scanObjectLinear`, `findFieldCircular`, `findFieldsSequential`: cursor-retaining circular
  object key search that scans from the current position, wraps once from `}` to the object's
  first field, and stops upon returning to the starting cursor (`main.tex:516-527`).
- `enterObject`, `navigateOnDemand`, `evalOnDemandPath`, `evalOnDemandDoc`: lazy On-Demand path
  navigation and leaf materialization directly over the Stage-1 token index.

## Main results

- `skipArrayPrefix_encodeArray`: lazy array prefix skipping lands on the exact token and character
  span of element `idx` (or reports `.indexOutOfBounds`) without inspecting skipped payloads.
- `encodeObjectTokensAt_append`, `scanObjectLinear_encodeSegment`: exact token-stream split and
  linear object-segment scanning invariants.
- `findFieldCircular_cyclic_correct`: from any valid field cursor `0 ≤ start ≤ fs.length`,
  circular key search terminates in `≤ fs.length` key comparisons, succeeds iff the target key
  occurs in `fs`, returns the value matching cyclic lookup in `fs.drop start ++ fs.take start`
  at depth `objDepth + 1` together with its exact token and character span, and advances the
  object handle.
- `findFieldCircular_uniqueKeys_eq_lookup`: when keys are unique, circular lookup from any valid
  cursor position agrees with canonical DOM lookup `fs.lookup`.
-/

public section

namespace Papers.arxiv_2312_17149

/-- Thin wrapper representing an `ondemand::object` handle (`main.tex:505-527`), storing only the
opening `{` token index, the object's nesting depth, and the current field-boundary cursor. -/
@[ext] structure ObjectHandle where
  /-- Token index of the opening `{` of this object. -/
  openPos : ℕ
  /-- Nesting depth of the object itself (`main.tex:508, 524`). -/
  objDepth : ℕ
  /-- Current field-boundary token index inside the object (starts at `openPos + 1`). -/
  curPos : ℕ
  deriving DecidableEq, Repr

/-- Outcome of a circular object-key lookup (`main.tex:516-527`). -/
@[ext] structure FieldLookupOutcome where
  /-- Cursor pointing directly at the matched field's value at depth `objDepth + 1`. -/
  valCursor : JsonCursor
  /-- Updated handle advanced past the matched field for subsequent sequential lookups. -/
  nextHandle : ObjectHandle
  /-- Number of object keys compared during this lookup. -/
  fieldsScanned : ℕ
  /-- Whether the lookup wrapped around from the end of the object back to its start. -/
  wrapped : Bool
  deriving DecidableEq, Repr

/-- Skips `idx` array elements starting at element cursor `cur`, landing on element `idx` without
validating skipped element payloads. -/
@[expose] def skipArrayPrefix (toks : List IndexedToken) :
    ℕ → JsonCursor → Except JsonError JsonCursor
  | 0, cur =>
    match toks[cur.pos]? with
    | none => .error .emptyInput
    | some t =>
      if t.kind == .rbrack then .error .indexOutOfBounds
      else .ok cur
  | idx + 1, cur =>
    match toks[cur.pos]? with
    | none => .error .emptyInput
    | some t =>
      if t.kind == .rbrack then .error .indexOutOfBounds
      else
        match skipValue toks cur with
        | none => .error .tapeError
        | some afterElem =>
          match toks[afterElem.pos]? with
          | some tSep =>
            if tSep.kind == .comma then
              skipArrayPrefix toks idx ⟨afterElem.pos + 1, cur.depth⟩
            else if tSep.kind == .rbrack then
              .error .indexOutOfBounds
            else .error .tapeError
          | none => .error .tapeError

/-- Enters a JSON array at `cur` (incrementing depth by `1`) and advances lazily to element
`idx` (`main.tex:372, 505-512`). -/
@[expose] def arrayElementAt (toks : List IndexedToken) (cur : JsonCursor) (idx : ℕ) :
    Except JsonError JsonCursor :=
  match toks[cur.pos]? with
  | none => .error .emptyInput
  | some t =>
    match t.kind with
    | .lbrack => skipArrayPrefix toks idx ⟨cur.pos + 1, cur.depth + 1⟩
    | .lbrace | .str _ | .scalar _ => .error .incorrectType
    | _ => .error .unexpectedToken

/-- Linear forward scan over object fields from token index `p` until either `target` is found,
the closing `}` is reached, or `stopAt` is reached. Returns `.inl (valCur, nextFieldPos, steps)`
on match and `.inr steps` when the segment ends without a match. -/
@[expose] def scanObjectLinear (toks : List IndexedToken) (target : String) (objDepth : ℕ)
    (stopAt : Option ℕ) :
    ℕ → ℕ → ℕ → Except JsonError (Sum (JsonCursor × ℕ × ℕ) ℕ)
  | 0, _, _ => .error .tapeError
  | fuel + 1, p, steps =>
    if stopAt == some p then .ok (.inr steps)
    else
      match toks[p]? with
      | none => .error .tapeError
      | some t =>
        match t.kind with
        | .rbrace => .ok (.inr steps)
        | .str inner =>
          match toks[p + 1]? with
          | some tCol =>
            if tCol.kind == .colon then
              match parseStringToken inner with
              | .error e => .error e
              | .ok key =>
                match skipValue toks ⟨p + 2, objDepth + 1⟩ with
                | none => .error .tapeError
                | some afterVal =>
                  let nextP :=
                    match toks[afterVal.pos]? with
                    | some tSep =>
                      if tSep.kind == .comma then afterVal.pos + 1 else afterVal.pos
                    | none => afterVal.pos
                  if key == target then
                    .ok (.inl (⟨p + 2, objDepth + 1⟩, nextP, steps + 1))
                  else
                    match toks[afterVal.pos]? with
                    | some tSep =>
                      if tSep.kind == .comma then
                        scanObjectLinear toks target objDepth stopAt fuel (afterVal.pos + 1)
                          (steps + 1)
                      else if tSep.kind == .rbrace then
                        .ok (.inr (steps + 1))
                      else .error .tapeError
                    | none => .error .tapeError
            else .error .tapeError
          | none => .error .tapeError
        | _ => .error .tapeError

/-- Circular object-key lookup (`main.tex:516-527`): scans forward from `h.curPos` to the end of
the object; if not found and `h.curPos ≠ h.openPos + 1`, wraps once to `h.openPos + 1` and scans
up to `h.curPos`. Leaves the returned value cursor at depth `h.objDepth + 1` on match, and
returns `.error .noSuchField` on miss. -/
@[expose] def findFieldCircular (toks : List IndexedToken) (h : ObjectHandle) (target : String) :
    Except JsonError FieldLookupOutcome :=
  let fuel := toks.length + 1
  match scanObjectLinear toks target h.objDepth none fuel h.curPos 0 with
  | .error e => .error e
  | .ok (.inl (valCur, nextP, steps)) =>
    .ok ⟨valCur, ⟨h.openPos, h.objDepth, nextP⟩, steps, false⟩
  | .ok (.inr steps₁) =>
    if h.curPos == h.openPos + 1 then
      .error .noSuchField
    else
      match scanObjectLinear toks target h.objDepth (some h.curPos) fuel (h.openPos + 1) 0 with
      | .error e => .error e
      | .ok (.inl (valCur, nextP, steps₂)) =>
        .ok ⟨valCur, ⟨h.openPos, h.objDepth, nextP⟩, steps₁ + steps₂, true⟩
      | .ok (.inr _) => .error .noSuchField

/-- Executes a sequence of key lookups on an `ObjectHandle`, threading the updated handle from each
lookup to the next (as in Fig. 3 and Fig. 4, `main.tex:416-423, 518-522, 593-615`), returning the
list of value cursors, total field comparisons performed, and total wrap-arounds. -/
@[expose] def findFieldsSequential (toks : List IndexedToken) :
    ObjectHandle → List String → Except JsonError (List JsonCursor × ℕ × ℕ)
  | _, [] => .ok ([], 0, 0)
  | h, k :: ks =>
    match findFieldCircular toks h k with
    | .error e => .error e
    | .ok out =>
      match findFieldsSequential toks out.nextHandle ks with
      | .error e => .error e
      | .ok (curs, steps, wraps) =>
        .ok (out.valCursor :: curs, out.fieldsScanned + steps,
          (if out.wrapped then 1 else 0) + wraps)

/-- Enters a JSON object at `cur` and constructs its initial `ObjectHandle` positioned at its first
field (`cur.pos + 1`). -/
@[expose] def enterObject (toks : List IndexedToken) (cur : JsonCursor) :
    Except JsonError ObjectHandle :=
  match toks[cur.pos]? with
  | none => .error .emptyInput
  | some t =>
    match t.kind with
    | .lbrace => .ok ⟨cur.pos, cur.depth, cur.pos + 1⟩
    | .lbrack | .str _ | .scalar _ => .error .incorrectType
    | _ => .error .unexpectedToken

/-- Lazy On-Demand path navigator: follows `path` from `cur` over the Stage-1 token stream without
materializing intermediate arrays, objects, or skipped sibling values. -/
@[expose] def navigateOnDemand (toks : List IndexedToken) (cur : JsonCursor) :
    JsonPath → Except JsonError JsonCursor
  | [] => .ok cur
  | .index idx :: rest =>
    match arrayElementAt toks cur idx with
    | .error e => .error e
    | .ok nextCur => navigateOnDemand toks nextCur rest
  | .field key :: rest =>
    match enterObject toks cur with
    | .error e => .error e
    | .ok handle =>
      match findFieldCircular toks handle key with
      | .error e => .error e
      | .ok out => navigateOnDemand toks out.valCursor rest

/-- Evaluates a `JsonPath` on demand directly over a Stage-1 token stream, starting at document
depth `1` (`Table 2`, `main.tex:544`) and materializing only the queried target value. -/
@[expose] def evalOnDemandPath (path : JsonPath) (toks : List IndexedToken) :
    Except JsonError JsonValue :=
  match navigateOnDemand toks ⟨0, 1⟩ path with
  | .error e => .error e
  | .ok targetCur => parseValueAt toks targetCur.pos

/-- End-to-end On-Demand JSON query pipeline from raw characters: runs Stage-1 indexing, lazily
navigates `path`, and materializes solely the target value. -/
@[expose] def evalOnDemandDoc (path : JsonPath) (doc : List Char) :
    Except JsonError JsonValue :=
  match tokenizeIndexed doc with
  | none => .error .invalidStringEscape
  | some toks => evalOnDemandPath path toks

/-! ### Exact Array Navigation Theorems -/

/-- Every encoded JSON value begins with a non-`]` token. -/
theorem encodeTokensAt_head_ne_rbrack_ond (k : ℕ) (v : JsonValue) :
    ∀ t rest, encodeTokensAt k v = t :: rest → t.kind ≠ .rbrack := by
  intro t rest h
  cases v with
  | null | num _ | str _ => simp only [encodeTokensAt, List.cons.injEq] at h; rw [← h.1]; simp
  | bool b => cases b <;> (simp only [encodeTokensAt, List.cons.injEq] at h; rw [← h.1]; simp)
  | arr _ | obj _ =>
    simp only [encodeTokensAt, List.cons_append, List.cons.injEq] at h; rw [← h.1]; simp

/-- Exact array-prefix skipping theorem: advancing `idx` elements through an encoded array
either reports `.indexOutOfBounds` when `idx ≥ xs.length` or lands on the exact token and
character span of `xs[idx]` without validating skipped sibling elements. -/
theorem skipArrayPrefix_encodeArray (idx : ℕ) (xs : List JsonValue) (k d : ℕ)
    (pre rest : List IndexedToken) (tClose : IndexedToken) (hClose : tClose.kind = .rbrack) :
    match xs[idx]? with
    | none =>
      skipArrayPrefix (pre ++ encodeArrayTokensAt k xs ++ tClose :: rest) idx ⟨pre.length, d⟩ =
        .error .indexOutOfBounds
    | some v =>
      ∃ (midPre midPost : List IndexedToken) (k' : ℕ) (cPre cPost : List Char),
        encodeArrayTokensAt k xs ++ tClose :: rest =
          midPre ++ encodeTokensAt k' v ++ midPost ∧
        serializeArrayElems xs = cPre ++ serialize v ++ cPost ∧
        k + cPre.length = k' ∧
        skipArrayPrefix (pre ++ encodeArrayTokensAt k xs ++ tClose :: rest) idx ⟨pre.length, d⟩ =
          .ok ⟨pre.length + midPre.length, d⟩ := by
  induction idx generalizing xs k pre with
  | zero =>
    cases xs with
    | nil =>
      simp only [List.getElem?_nil, encodeArrayTokensAt, List.append_nil, skipArrayPrefix]
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp [hClose]
    | cons x tl =>
      simp only [List.getElem?_cons_zero]
      have hpos := encodeTokensAt_pos_length k x
      have hhead : ∃ t0 ts0, encodeTokensAt k x = t0 :: ts0 ∧ t0.kind ≠ .rbrack := by
        cases hx : encodeTokensAt k x with
        | nil => simp [hx] at hpos
        | cons t0 ts0 => exact ⟨t0, ts0, rfl, encodeTokensAt_head_ne_rbrack_ond k x t0 ts0 hx⟩
      obtain ⟨t0, ts0, hcons, hne⟩ := hhead
      have hne' : (t0.kind == .rbrack) = false := Bool.eq_false_iff.mpr (by simpa using hne)
      cases tl with
      | nil =>
        refine ⟨[], tClose :: rest, k, [], [], by simp [encodeArrayTokensAt],
          by simp [serializeArrayElems], by simp, ?_⟩
        simp only [encodeArrayTokensAt, skipArrayPrefix, List.length_nil, Nat.add_zero]
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hcons]
        simp [hne']
      | cons y tl' =>
        refine ⟨[], ⟨k + (serialize x).length, k + (serialize x).length + 1, .comma⟩ ::
          encodeArrayTokensAt (k + (serialize x).length + 1) (y :: tl') ++ tClose :: rest,
          k, [], ',' :: serializeArrayElems (y :: tl'),
          by simp [encodeArrayTokensAt, List.append_assoc],
          by simp [serializeArrayElems], by simp, ?_⟩
        simp only [encodeArrayTokensAt, skipArrayPrefix, List.length_nil, Nat.add_zero]
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.append_assoc, hcons]
        simp [hne']
  | succ m ih =>
    cases xs with
    | nil =>
      simp only [List.getElem?_nil, encodeArrayTokensAt, List.append_nil, skipArrayPrefix]
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp [hClose]
    | cons x tl =>
      have hpos := encodeTokensAt_pos_length k x
      have hhead : ∃ t0 ts0, encodeTokensAt k x = t0 :: ts0 ∧ t0.kind ≠ .rbrack := by
        cases hx : encodeTokensAt k x with
        | nil => simp [hx] at hpos
        | cons t0 ts0 => exact ⟨t0, ts0, rfl, encodeTokensAt_head_ne_rbrack_ond k x t0 ts0 hx⟩
      obtain ⟨t0, ts0, hcons, hne⟩ := hhead
      have hne' : (t0.kind == .rbrack) = false := Bool.eq_false_iff.mpr (by simpa using hne)
      cases tl with
      | nil =>
        simp only [List.getElem?_cons_succ, List.getElem?_nil, encodeArrayTokensAt,
          skipArrayPrefix]
        have hget0 : (pre ++ encodeTokensAt k x ++ tClose :: rest)[pre.length]? = some t0 := by
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hcons]
          simp
        rw [hget0]
        simp only [hne', Bool.false_eq_true, ↓reduceIte]
        rw [skipValue_encodeTokens x k pre (tClose :: rest) d]
        dsimp only
        have hget1 : (pre ++ encodeTokensAt k x ++ tClose :: rest)[pre.length +
            (encodeTokensAt k x).length]? = some tClose := by
          rw [List.getElem?_append_right (by simp)]
          simp
        rw [hget1]
        have hnc : (tClose.kind == .comma) = false := by rw [hClose]; simp
        have hrb : (tClose.kind == .rbrack) = true := by rw [hClose]; simp
        simp [hnc, hrb]
      | cons y tl' =>
        simp only [List.getElem?_cons_succ]
        let tCom : IndexedToken :=
          ⟨k + (serialize x).length, k + (serialize x).length + 1, .comma⟩
        let restArr := encodeArrayTokensAt (k + (serialize x).length + 1) (y :: tl')
        have heqTok : pre ++ encodeArrayTokensAt k (x :: y :: tl') ++ tClose :: rest =
            (pre ++ encodeTokensAt k x ++ [tCom]) ++ restArr ++ tClose :: rest := by
          simp [encodeArrayTokensAt, tCom, restArr, List.append_assoc]
        have hskipTok : pre ++ encodeArrayTokensAt k (x :: y :: tl') ++ tClose :: rest =
            pre ++ encodeTokensAt k x ++ (tCom :: restArr ++ tClose :: rest) := by
          simp [encodeArrayTokensAt, tCom, restArr, List.append_assoc]
        have hget0 : (pre ++ encodeArrayTokensAt k (x :: y :: tl') ++ tClose :: rest)[pre.length]? =
            some t0 := by
          rw [hskipTok, List.append_assoc, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, hcons]
          simp
        have hskip : skipValue (pre ++ encodeArrayTokensAt k (x :: y :: tl') ++ tClose :: rest)
            ⟨pre.length, d⟩ = some ⟨pre.length + (encodeTokensAt k x).length, d⟩ := by
          rw [hskipTok]
          exact skipValue_encodeTokens x k pre _ d
        have hgetCom : (pre ++ encodeArrayTokensAt k (x :: y :: tl') ++ tClose :: rest)[
            pre.length + (encodeTokensAt k x).length]? = some tCom := by
          rw [hskipTok, List.getElem?_append_right (by simp)]
          simp
        have hcom : (tCom.kind == .comma) = true := by simp [tCom]
        have hstep : skipArrayPrefix
            (pre ++ encodeArrayTokensAt k (x :: y :: tl') ++ tClose :: rest) (m + 1)
            ⟨pre.length, d⟩ =
            skipArrayPrefix
              ((pre ++ encodeTokensAt k x ++ [tCom]) ++ restArr ++ tClose :: rest) m
              ⟨(pre ++ encodeTokensAt k x ++ [tCom]).length, d⟩ := by
          conv_lhs => unfold skipArrayPrefix
          rw [hget0]
          simp only [hne', Bool.false_eq_true, ↓reduceIte, hskip, hgetCom, hcom]
          rw [heqTok]
          simp only [List.length_append, List.length_singleton]
        have hih := ih (y :: tl') (k + (serialize x).length + 1)
          (pre ++ encodeTokensAt k x ++ [tCom])
        rw [hstep]
        cases hget : (y :: tl')[m]? with
        | none =>
          rw [hget] at hih
          exact hih
        | some v =>
          rw [hget] at hih
          obtain ⟨midPre, midPost, k', cPre, cPost, hsplit, hcSplit, hcLen, hnav⟩ := hih
          refine ⟨encodeTokensAt k x ++ tCom :: midPre, midPost, k',
            serialize x ++ ',' :: cPre, cPost, ?_, ?_, ?_, ?_⟩
          · simp only [encodeArrayTokensAt, List.append_assoc, List.cons_append]
            change encodeTokensAt k x ++ tCom :: (restArr ++ tClose :: rest) = _
            rw [hsplit]
            simp [List.append_assoc]
          · simp only [serializeArrayElems, hcSplit, List.append_assoc, List.cons_append]
          · simp only [List.length_append, List.length_cons]
            omega
          · rw [hnav]
            simp only [List.length_append, List.length_cons, List.length_nil]
            congr 2
            omega

/-! ### Exact Object Encoding Split and Circular Key Lookup Theorems -/

/-- Serialization decomposition for splitting a nonempty object field list. -/
theorem serializeObjectFields_append {pref suff : List (String × JsonValue)}
    (hp : pref ≠ []) (hs : suff ≠ []) :
    serializeObjectFields (pref ++ suff) =
      serializeObjectFields pref ++ ',' :: serializeObjectFields suff := by
  induction pref with
  | nil => exact absurd rfl hp
  | cons kv tl ih =>
    cases kv with
    | mk key val =>
      cases tl with
      | nil =>
        cases suff with
        | nil => exact absurd rfl hs
        | cons f fs => simp [serializeObjectFields]
      | cons p ps =>
        have hne : p :: ps ≠ [] := by simp
        have hih := ih hne
        simp only [List.cons_append] at hih
        simp only [List.cons_append, serializeObjectFields, hih, List.append_assoc]

/-- Exact Stage-1 token-stream decomposition for splitting an object's field list at any interior
boundary `pref ++ suff`. -/
theorem encodeObjectTokensAt_append (k : ℕ) {pref suff : List (String × JsonValue)}
    (hp : pref ≠ []) (hs : suff ≠ []) :
    encodeObjectTokensAt k (pref ++ suff) =
      encodeObjectTokensAt k pref ++
        ⟨k + (serializeObjectFields pref).length,
          k + (serializeObjectFields pref).length + 1, .comma⟩ ::
        encodeObjectTokensAt (k + (serializeObjectFields pref).length + 1) suff := by
  induction pref generalizing k with
  | nil => exact absurd rfl hp
  | cons kv tl ih =>
    cases kv with
    | mk key val =>
      cases tl with
      | nil =>
        cases suff with
        | nil => exact absurd rfl hs
        | cons f fs =>
          simp only [List.cons_append, List.nil_append, encodeObjectTokensAt, serializeObjectFields,
            List.length_append, List.length_cons]
          have hnum : k + ((serializeString key).length + ((serialize val).length + 1)) =
              k + (serializeString key).length + 1 + (serialize val).length := by omega
          rw [hnum]
      | cons p ps =>
        have hne : p :: ps ≠ [] := by simp
        have hih := ih (k + (serializeString key).length + 1 + (serialize val).length + 1) hne
        simp only [List.cons_append] at hih
        simp only [List.cons_append, encodeObjectTokensAt, serializeObjectFields,
          List.length_append, List.length_cons, List.append_assoc, hih]
        have hnum :
            k + (serializeString key).length + 1 + (serialize val).length + 1 +
              (serializeObjectFields (p :: ps)).length =
            k + ((serializeString key).length +
              ((serialize val).length + ((serializeObjectFields (p :: ps)).length + 1) + 1)) := by
          omega
        rw [hnum]

/-- The Stage-1 token encoding of an object's field list has at least as many tokens as fields. -/
theorem encodeObjectTokensAt_length_ge (k : ℕ) (fs : List (String × JsonValue)) :
    fs.length ≤ (encodeObjectTokensAt k fs).length := by
  induction fs generalizing k with
  | nil => simp [encodeObjectTokensAt]
  | cons kv tl ih =>
    cases kv with
    | mk key val =>
      cases tl with
      | nil =>
        have hpos := encodeTokensAt_pos_length (k + (serializeString key).length + 1) val
        simp only [encodeObjectTokensAt, List.length_cons, List.length_nil]
        omega
      | cons f tl' =>
        have hih := ih (k + (serializeString key).length + 1 + (serialize val).length + 1)
        simp only [encodeObjectTokensAt, List.length_cons, List.length_append] at hih ⊢
        omega

/-- Helper computing the exact local index (0-based) of the first matching key in `fs`. -/
@[expose] def firstKeyIndex (target : String) : List (String × JsonValue) → Option ℕ
  | [] => none
  | (k, _) :: fs => if k == target then some 0 else (firstKeyIndex target fs).map (· + 1)

private theorem firstKeyIndex_eq_none_iff {target : String} {fs : List (String × JsonValue)} :
    firstKeyIndex target fs = none ↔ fs.lookup target = none := by
  induction fs with
  | nil => simp [firstKeyIndex, List.lookup]
  | cons kv tl ih =>
    cases kv with
    | mk k v =>
      by_cases hk : k = target
      · subst hk; simp [firstKeyIndex, List.lookup]
      · have h1 : (k == target) = false := Bool.eq_false_iff.mpr (by simpa using hk)
        have h2 : (target == k) = false := Bool.eq_false_iff.mpr (by simpa using Ne.symm hk)
        simp [firstKeyIndex, List.lookup, h1, h2, ih]

private theorem firstKeyIndex_eq_some_lt {target : String} {fs : List (String × JsonValue)}
    {j : ℕ} (h : firstKeyIndex target fs = some j) :
    j < fs.length ∧ ∃ v, fs[j]? = some (target, v) ∧ fs.lookup target = some v := by
  induction fs generalizing j with
  | nil => simp [firstKeyIndex] at h
  | cons kv tl ih =>
    cases kv with
    | mk k v =>
      by_cases hk : k = target
      · subst hk
        simp only [firstKeyIndex, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨by simp, v, by simp, by simp [List.lookup]⟩
      · have h1 : (k == target) = false := Bool.eq_false_iff.mpr (by simpa using hk)
        have h2 : (target == k) = false := Bool.eq_false_iff.mpr (by simpa using Ne.symm hk)
        simp only [firstKeyIndex, h1, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨j', hj', rfl⟩ := h
        obtain ⟨hlt, w, hget, hlook⟩ := ih hj'
        exact ⟨by simp; omega, w, by simpa using hget, by simp [List.lookup, h2, hlook]⟩

/-- Core linear-scan correctness theorem for `scanObjectLinear` across an encoded field segment
`fs` terminated either by `}` (when `stopAt = none`, Pass 1) or by a comma followed by the
original starting cursor `stopAt = some (pre.length + (encodeObjectTokensAt k fs).length + 1)`
(Pass 2). -/
theorem scanObjectLinear_encodeSegment
    (fs : List (String × JsonValue)) (k objDepth : ℕ) (target : String)
    (pre rest : List IndexedToken) (tEnd : IndexedToken) (stopAt : Option ℕ)
    (hTerm : (tEnd.kind = .rbrace ∧ stopAt = none) ∨
      (fs ≠ [] ∧ tEnd.kind = .comma ∧
        stopAt = some (pre.length + (encodeObjectTokensAt k fs).length + 1)))
    (hStopNotBefore : ∀ s, stopAt = some s →
      pre.length + (encodeObjectTokensAt k fs).length < s)
    {fuel steps : ℕ} (hf : fs.length + 1 ≤ fuel) :
    let toks := pre ++ encodeObjectTokensAt k fs ++ tEnd :: rest
    match firstKeyIndex target fs with
    | none =>
      scanObjectLinear toks target objDepth stopAt fuel pre.length steps =
        .ok (.inr (steps + fs.length))
    | some j =>
      ∃ (v : JsonValue) (midPre midPost : List IndexedToken) (kv : ℕ) (nextP : ℕ)
          (cPre cPost : List Char),
        fs.lookup target = some v ∧
        encodeObjectTokensAt k fs ++ tEnd :: rest =
          midPre ++ encodeTokensAt kv v ++ midPost ∧
        serializeObjectFields fs = cPre ++ serialize v ++ cPost ∧
        k + cPre.length = kv ∧
        midPre.length + (encodeTokensAt kv v).length =
          (encodeObjectTokensAt k (fs.take (j + 1))).length ∧
        nextP =
          (if j + 1 < fs.length then
            pre.length + midPre.length + (encodeTokensAt kv v).length + 1
          else
            if tEnd.kind == .comma then
              pre.length + (encodeObjectTokensAt k fs).length + 1
            else
              pre.length + (encodeObjectTokensAt k fs).length) ∧
        scanObjectLinear toks target objDepth stopAt fuel pre.length steps =
          .ok (.inl (⟨pre.length + midPre.length, objDepth + 1⟩, nextP, steps + j + 1)) := by
  induction fs generalizing k pre fuel steps with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simp only [firstKeyIndex, encodeObjectTokensAt, List.append_nil, List.length_nil,
        Nat.add_zero] at hTerm ⊢
      rcases hTerm with ⟨hRbrace, rfl⟩ | ⟨hne, _, _⟩
      · unfold scanObjectLinear
        simp [hRbrace]
      · exact absurd rfl hne
  | cons kv tl ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      cases kv with
      | mk key val =>
        have hNotStop : (stopAt == some pre.length) = false := by
          cases hst : stopAt with
          | none => simp
          | some s =>
            have hlt := hStopNotBefore s hst
            have hne : s ≠ pre.length := by omega
            simp [hne]
        cases tl with
        | nil =>
          let tKey : IndexedToken :=
            ⟨k, k + (serializeString key).length, .str (escapeChars key.toList)⟩
          let tCol : IndexedToken :=
            ⟨k + (serializeString key).length, k + (serializeString key).length + 1, .colon⟩
          let valToks := encodeTokensAt (k + (serializeString key).length + 1) val
          let toks := pre ++ encodeObjectTokensAt k [(key, val)] ++ tEnd :: rest
          have htoks : toks = pre ++ tKey :: tCol :: (valToks ++ tEnd :: rest) := by
            simp [toks, encodeObjectTokensAt, tKey, tCol, valToks, List.append_assoc]
          have hgetKey : toks[pre.length]? = some tKey := by
            rw [htoks, List.getElem?_append_right (Nat.le_refl _)]; simp
          have hgetCol : toks[pre.length + 1]? = some tCol := by
            rw [htoks, List.getElem?_append_right (by omega)]; simp
          have hskip : skipValue toks ⟨pre.length + 2, objDepth + 1⟩ =
              some ⟨pre.length + 2 + valToks.length, objDepth + 1⟩ := by
            have htoks2 : toks = (pre ++ [tKey, tCol]) ++ valToks ++ (tEnd :: rest) := by
              rw [htoks]; simp [List.append_assoc]
            have hlen : (pre ++ [tKey, tCol]).length = pre.length + 2 := by simp
            rw [htoks2, ← hlen]
            exact skipValue_encodeTokens val (k + (serializeString key).length + 1)
              (pre ++ [tKey, tCol]) (tEnd :: rest) (objDepth + 1)
          have hgetEnd : toks[pre.length + 2 + valToks.length]? = some tEnd := by
            have htoks2 : toks = (pre ++ [tKey, tCol] ++ valToks) ++ tEnd :: rest := by
              rw [htoks]; simp [List.append_assoc]
            have hlen : (pre ++ [tKey, tCol] ++ valToks).length =
                pre.length + 2 + valToks.length := by
              simp only [List.length_append, List.length_cons, List.length_nil]
            rw [htoks2, ← hlen, List.getElem?_append_right (Nat.le_refl _)]; simp
          have hcolEq : (tCol.kind == .colon) = true := by simp [tCol]
          have hlenObj : (encodeObjectTokensAt k [(key, val)]).length = 2 + valToks.length := by
            simp only [encodeObjectTokensAt, valToks, List.length_cons]; omega
          by_cases hk : key = target
          · subst hk
            simp only [firstKeyIndex, beq_self_eq_true, ↓reduceIte]
            refine ⟨val, [tKey, tCol], tEnd :: rest, k + (serializeString key).length + 1,
              (if tEnd.kind == .comma then pre.length + (2 + valToks.length) + 1
                else pre.length + (2 + valToks.length)),
              serializeString key ++ [':'], [],
              by simp [List.lookup],
              by simp [encodeObjectTokensAt, tKey, tCol],
              by simp [serializeObjectFields],
              by simp only [List.length_append, List.length_singleton]; omega,
              by simp [encodeObjectTokensAt]; omega,
              by simp [hlenObj], ?_⟩
            unfold scanObjectLinear
            simp only [hNotStop, Bool.false_eq_true, ↓reduceIte]
            change match toks[pre.length]? with | _ => _ = _
            rw [hgetKey]
            simp only [tKey]
            rw [hgetCol]
            simp only [hcolEq, ↓reduceIte, parseStringToken_escapeChars]
            rw [hskip]
            dsimp only
            rw [hgetEnd]
            simp only [beq_self_eq_true, ↓reduceIte]
            by_cases hc : (tEnd.kind == .comma) = true
            · simp only [hc, ↓reduceIte, List.length_cons, List.length_nil, Nat.zero_add,
                Nat.add_assoc]
            · have hc' : (tEnd.kind == .comma) = false := Bool.eq_false_iff.mpr hc
              simp only [hc', Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
                Nat.zero_add, Nat.add_assoc]
          · have h1 : (key == target) = false := Bool.eq_false_iff.mpr (by simpa using hk)
            simp only [firstKeyIndex, h1, Bool.false_eq_true, ↓reduceIte, Option.map_none,
              List.length_singleton]
            unfold scanObjectLinear
            simp only [hNotStop, Bool.false_eq_true, ↓reduceIte]
            change match toks[pre.length]? with | _ => _ = _
            rw [hgetKey]
            simp only [tKey]
            rw [hgetCol]
            simp only [hcolEq, ↓reduceIte, parseStringToken_escapeChars]
            rw [hskip]
            dsimp only
            rw [hgetEnd]
            simp only [h1, Bool.false_eq_true, ↓reduceIte]
            rcases hTerm with ⟨hRb, rfl⟩ | ⟨_, hCom, hSt⟩
            · have hnc : (tEnd.kind == .comma) = false := by rw [hRb]; simp
              have hrb : (tEnd.kind == .rbrace) = true := by rw [hRb]; simp
              simp only [hnc, hrb, Bool.false_eq_true, ↓reduceIte]
            · have hcom : (tEnd.kind == .comma) = true := by rw [hCom]; simp
              simp only [hcom, ↓reduceIte]
              cases fuel' with
              | zero => simp at hf
              | succ fuel'' =>
                unfold scanObjectLinear
                have hhit : (stopAt == some (pre.length + 2 + valToks.length + 1)) = true := by
                  rw [hSt, hlenObj]; simp only [beq_iff_eq]; congr 1; omega
                simp [hhit]
        | cons f tl' =>
          let tKey : IndexedToken :=
            ⟨k, k + (serializeString key).length, .str (escapeChars key.toList)⟩
          let tCol : IndexedToken :=
            ⟨k + (serializeString key).length, k + (serializeString key).length + 1, .colon⟩
          let valToks := encodeTokensAt (k + (serializeString key).length + 1) val
          let tCom : IndexedToken :=
            ⟨k + (serializeString key).length + 1 + (serialize val).length,
              k + (serializeString key).length + 1 + (serialize val).length + 1, .comma⟩
          let kNext := k + (serializeString key).length + 1 + (serialize val).length + 1
          let tailToks := encodeObjectTokensAt kNext (f :: tl')
          let toks := pre ++ encodeObjectTokensAt k ((key, val) :: f :: tl') ++ tEnd :: rest
          have htoks : toks =
              pre ++ tKey :: tCol :: (valToks ++ tCom :: (tailToks ++ tEnd :: rest)) := by
            simp [toks, encodeObjectTokensAt, tKey, tCol, valToks, tCom, kNext, tailToks,
              List.append_assoc]
          have hgetKey : toks[pre.length]? = some tKey := by
            rw [htoks, List.getElem?_append_right (Nat.le_refl _)]; simp
          have hgetCol : toks[pre.length + 1]? = some tCol := by
            rw [htoks, List.getElem?_append_right (by omega)]; simp
          have hskip : skipValue toks ⟨pre.length + 2, objDepth + 1⟩ =
              some ⟨pre.length + 2 + valToks.length, objDepth + 1⟩ := by
            have htoks2 : toks = (pre ++ [tKey, tCol]) ++ valToks ++
                (tCom :: (tailToks ++ tEnd :: rest)) := by
              rw [htoks]; simp [List.append_assoc]
            have hlen : (pre ++ [tKey, tCol]).length = pre.length + 2 := by simp
            rw [htoks2, ← hlen]
            exact skipValue_encodeTokens val (k + (serializeString key).length + 1)
              (pre ++ [tKey, tCol]) _ (objDepth + 1)
          have hgetCom : toks[pre.length + 2 + valToks.length]? = some tCom := by
            have htoks2 : toks = (pre ++ [tKey, tCol] ++ valToks) ++
                tCom :: (tailToks ++ tEnd :: rest) := by
              rw [htoks]; simp [List.append_assoc]
            have hlen : (pre ++ [tKey, tCol] ++ valToks).length =
                pre.length + 2 + valToks.length := by
              simp only [List.length_append, List.length_cons, List.length_nil]
            rw [htoks2, ← hlen, List.getElem?_append_right (Nat.le_refl _)]; simp
          have hcolEq : (tCol.kind == .colon) = true := by simp [tCol]
          have hcomEq : (tCom.kind == .comma) = true := by simp [tCom]
          by_cases hk : key = target
          · subst hk
            simp only [firstKeyIndex, beq_self_eq_true, ↓reduceIte]
            refine ⟨val, [tKey, tCol], tCom :: (tailToks ++ tEnd :: rest),
              k + (serializeString key).length + 1,
              pre.length + 2 + valToks.length + 1,
              serializeString key ++ [':'], ',' :: serializeObjectFields (f :: tl'),
              by simp [List.lookup],
              by simp [encodeObjectTokensAt, tKey, tCol, tCom, kNext, tailToks,
                List.append_assoc],
              by simp [serializeObjectFields, List.append_assoc],
              by simp only [List.length_append, List.length_singleton]; omega,
              by simp [encodeObjectTokensAt]; omega,
              by simp only [List.length_cons, List.length_nil, Nat.zero_add,
                Nat.lt_add_left_iff_pos, Nat.zero_lt_succ, ↓reduceIte]; rfl, ?_⟩
            unfold scanObjectLinear
            simp only [hNotStop, Bool.false_eq_true, ↓reduceIte]
            change match toks[pre.length]? with | _ => _ = _
            rw [hgetKey]
            simp only [tKey]
            rw [hgetCol]
            simp only [hcolEq, ↓reduceIte, parseStringToken_escapeChars]
            rw [hskip]
            dsimp only
            rw [hgetCom]
            simp only [hcomEq, beq_self_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
              Nat.zero_add, Nat.add_zero]
          · have h1 : (key == target) = false := Bool.eq_false_iff.mpr (by simpa using hk)
            have h2 : (target == key) = false := Bool.eq_false_iff.mpr (by simpa using Ne.symm hk)
            let preNext := pre ++ [tKey, tCol] ++ valToks ++ [tCom]
            have hlenNext : preNext.length = pre.length + 2 + valToks.length + 1 := by
              simp only [preNext, List.length_append, List.length_cons, List.length_nil]
            have htoksNext : toks = preNext ++ tailToks ++ tEnd :: rest := by
              rw [htoks]; simp [preNext, List.append_assoc]
            have htotLen : pre.length +
                (encodeObjectTokensAt k ((key, val) :: f :: tl')).length =
                preNext.length + tailToks.length := by
              simp only [encodeObjectTokensAt, hlenNext, valToks, tailToks, kNext,
                List.length_cons, List.length_append]
              omega
            have hTermNext : (tEnd.kind = .rbrace ∧ stopAt = none) ∨
                ((f :: tl') ≠ [] ∧ tEnd.kind = .comma ∧
                  stopAt = some (preNext.length + tailToks.length + 1)) := by
              rcases hTerm with h | ⟨_, hc, hs⟩
              · exact Or.inl h
              · exact Or.inr ⟨by simp, hc, by rw [hs, htotLen]⟩
            have hStopNext : ∀ s, stopAt = some s → preNext.length + tailToks.length < s := by
              intro s hs; rw [← htotLen]; exact hStopNotBefore s hs
            have hih := ih kNext preNext hTermNext hStopNext (fuel := fuel') (steps := steps + 1)
              (by simp at hf; omega)
            have hstep : scanObjectLinear toks target objDepth stopAt (fuel' + 1) pre.length steps =
                scanObjectLinear (preNext ++ tailToks ++ tEnd :: rest) target objDepth stopAt
                  fuel' preNext.length (steps + 1) := by
              conv_lhs => unfold scanObjectLinear
              simp only [hNotStop, Bool.false_eq_true, ↓reduceIte]
              change match toks[pre.length]? with | _ => _ = _
              rw [hgetKey]
              simp only [tKey]
              rw [hgetCol]
              simp only [hcolEq, ↓reduceIte, parseStringToken_escapeChars, hskip, hgetCom, hcomEq,
                h1, Bool.false_eq_true]
              rw [← htoksNext, hlenNext]
            have hfk : firstKeyIndex target ((key, val) :: f :: tl') =
                (firstKeyIndex target (f :: tl')).map (· + 1) := by
              conv_lhs => unfold firstKeyIndex
              simp only [h1, Bool.false_eq_true, ↓reduceIte]
            rw [hfk]
            cases hfind : firstKeyIndex target (f :: tl') with
            | none =>
              rw [hfind] at hih
              simp only [Option.map_none]
              change scanObjectLinear toks target objDepth stopAt (fuel' + 1) pre.length steps = _
              rw [hstep, hih]
              simp only [List.length_cons]
              congr 2; omega
            | some j =>
              rw [hfind] at hih
              simp only [Option.map_some]
              obtain ⟨v, midPre, midPost, kv, nextP, cPre, cPost, hlook, hsplit, hcSplit, hcLen,
                htakeLen, hnext, hscan⟩ := hih
              refine ⟨v, [tKey, tCol] ++ valToks ++ tCom :: midPre, midPost, kv, nextP,
                serializeString key ++ ':' :: serialize val ++ ',' :: cPre, cPost,
                by conv_lhs => unfold List.lookup; simp only [h2]; exact hlook,
                ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp only [encodeObjectTokensAt, List.cons_append, List.append_assoc]
                change tKey :: tCol :: (valToks ++ tCom :: (tailToks ++ tEnd :: rest)) = _
                rw [hsplit]
                simp [List.append_assoc]
              · simp only [serializeObjectFields, hcSplit, List.append_assoc, List.cons_append]
              · simp only [List.length_append, List.length_cons]
                omega
              · have hneTake : (f :: tl').take (j + 1) ≠ [] := by simp
                have htakeCons : ((key, val) :: f :: tl').take (j + 1 + 1) =
                    (key, val) :: (f :: tl').take (j + 1) := rfl
                rw [htakeCons]
                cases htk : (f :: tl').take (j + 1) with
                | nil => exact absurd htk hneTake
                | cons g gs =>
                  rw [htk] at htakeLen
                  simp only [encodeObjectTokensAt, List.length_append, List.length_cons,
                    List.length_nil] at htakeLen ⊢
                  dsimp only [valToks, kNext] at htakeLen ⊢
                  omega
              · rw [hnext]
                by_cases hlt : j + 1 < (f :: tl').length
                · have hlt' : j + 1 + 1 < ((key, val) :: f :: tl').length := by
                    simp only [List.length_cons] at hlt ⊢; omega
                  simp only [hlt, hlt', ↓reduceIte]
                  simp only [List.length_append, List.length_cons, List.length_nil]
                  rw [hlenNext]
                  omega
                · have hlt' : ¬ (j + 1 + 1 < ((key, val) :: f :: tl').length) := by
                    simp only [List.length_cons] at hlt ⊢; omega
                  simp only [hlt, hlt', ↓reduceIte]
                  have htotLen' :
                      pre.length + (encodeObjectTokensAt k ((key, val) :: f :: tl')).length =
                        preNext.length + (encodeObjectTokensAt kNext (f :: tl')).length := htotLen
                  by_cases hc : (tEnd.kind == .comma) = true
                  · simp only [hc, ↓reduceIte]; omega
                  · have hc' : (tEnd.kind == .comma) = false := Bool.eq_false_iff.mpr hc
                    simp only [hc', Bool.false_eq_true, ↓reduceIte]; omega
              · change scanObjectLinear toks target objDepth stopAt (fuel' + 1) pre.length steps = _
                rw [hstep, hscan]
                simp only [List.length_append, List.length_cons, List.length_nil]
                rw [hlenNext]
                congr 4 <;> omega

/-- Exact field-boundary token index for the `start`-th field of an encoded object `obj fs` whose
opening `{` sits at `pre.length` and starts at character offset `k`. -/
@[expose] def fieldCursorPos (preLen k : ℕ) (fs : List (String × JsonValue)) (start : ℕ) : ℕ :=
  if start = 0 then preLen + 1
  else if start < fs.length then
    preLen + 1 + (encodeObjectTokensAt (k + 1) (fs.take start)).length + 1
  else preLen + 1 + (encodeObjectTokensAt (k + 1) fs).length

private theorem lookup_drop_append_take_of_nodup {fs : List (String × JsonValue)}
    (hnd : (fs.map Prod.fst).Nodup) (start : ℕ) (target : String) :
    (fs.drop start ++ fs.take start).lookup target = fs.lookup target := by
  have hmem : ∀ (l : List (String × JsonValue)), (l.map Prod.fst).Nodup →
      ∀ v, l.lookup target = some v ↔ (target, v) ∈ l := by
    intro l hl v
    induction l with
    | nil => simp [List.lookup]
    | cons kv tl ih =>
      cases kv with
      | mk k w =>
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hl
        by_cases hk : target = k
        · subst hk
          simp only [List.lookup, beq_self_eq_true, Option.some.injEq, List.mem_cons,
            Prod.mk.injEq, true_and]
          constructor
          · intro h; exact Or.inl h.symm
          · rintro (rfl | hmem)
            · rfl
            · exact absurd ⟨(target, v), hmem, rfl⟩ hl.1
        · have hb : (target == k) = false := Bool.eq_false_iff.mpr (by simpa using hk)
          simp only [List.lookup, hb, List.mem_cons, Prod.mk.injEq,
            hk, false_and, false_or]
          exact ih hl.2
  have hndRot : ((fs.drop start ++ fs.take start).map Prod.fst).Nodup := by
    rw [List.map_append]
    have hperm : List.Perm ((fs.drop start).map Prod.fst ++ (fs.take start).map Prod.fst)
        (fs.map Prod.fst) := by
      have h1 : fs.take start ++ fs.drop start = fs := List.take_append_drop start fs
      have h2 := List.perm_append_comm (l₁ := (fs.drop start).map Prod.fst)
        (l₂ := (fs.take start).map Prod.fst)
      exact h2.trans (by rw [← List.map_append, h1])
    exact hperm.nodup_iff.mpr hnd
  cases h : fs.lookup target with
  | none =>
    cases h' : (fs.drop start ++ fs.take start).lookup target with
    | none => rfl
    | some v =>
      have hm := (hmem _ hndRot v).mp h'
      rw [List.mem_append, or_comm, ← List.mem_append, List.take_append_drop] at hm
      have hsome := (hmem _ hnd v).mpr hm
      rw [h] at hsome
      cases hsome
  | some v =>
    have hm := (hmem _ hnd v).mp h
    have hm' : (target, v) ∈ fs.drop start ++ fs.take start := by
      rw [List.mem_append, or_comm, ← List.mem_append, List.take_append_drop]
      exact hm
    exact (hmem _ hndRot v).mpr hm'

/-- Stopping a linear object scan at the closing `}` position produces the exact same outcome as an
unbounded scan (`stopAt = none`). -/
theorem scanObjectLinear_stopAt_end (fs : List (String × JsonValue)) (k d : ℕ) (target : String)
    (pre rest : List IndexedToken) (tClose : IndexedToken) (hClose : tClose.kind = .rbrace)
    (fuel steps : ℕ) (hf : fs.length + 1 ≤ fuel) :
    scanObjectLinear (pre ++ encodeObjectTokensAt k fs ++ tClose :: rest) target d
      (some (pre.length + (encodeObjectTokensAt k fs).length)) fuel pre.length steps =
    scanObjectLinear (pre ++ encodeObjectTokensAt k fs ++ tClose :: rest) target d
      none fuel pre.length steps := by
  induction fs generalizing k pre fuel steps with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f' =>
      simp only [encodeObjectTokensAt, List.append_nil, List.length_nil, Nat.add_zero]
      unfold scanObjectLinear
      simp [hClose]
  | cons kv' tl' ih' =>
    cases fuel with
    | zero => omega
    | succ f' =>
      cases kv' with
      | mk kk vv =>
        have hpos' : 1 ≤ (encodeObjectTokensAt k ((kk, vv) :: tl')).length := by
          have := encodeObjectTokensAt_length_ge k ((kk, vv) :: tl')
          simp only [List.length_cons] at this; omega
        have hneS : (some (pre.length +
            (encodeObjectTokensAt k ((kk, vv) :: tl')).length) == some pre.length) = false := by
          simp only [beq_eq_false_iff_ne]
          intro hEq; have hEq' := Option.some.inj hEq; omega
        cases tl' with
        | nil =>
          let tk' : IndexedToken :=
            ⟨k, k + (serializeString kk).length, .str (escapeChars kk.toList)⟩
          let tc' : IndexedToken :=
            ⟨k + (serializeString kk).length, k + (serializeString kk).length + 1, .colon⟩
          let vt' := encodeTokensAt (k + (serializeString kk).length + 1) vv
          let L := pre ++ encodeObjectTokensAt k [(kk, vv)] ++ tClose :: rest
          have hL : L = pre ++ tk' :: tc' :: (vt' ++ tClose :: rest) := by
            simp [L, encodeObjectTokensAt, tk', tc', vt', List.append_assoc]
          have hg1 : L[pre.length]? = some tk' := by
            rw [hL, List.getElem?_append_right (Nat.le_refl _)]; simp
          have hg2 : L[pre.length + 1]? = some tc' := by
            rw [hL, List.getElem?_append_right (by omega)]; simp
          have hsk : skipValue L ⟨pre.length + 2, d + 1⟩ =
              some ⟨pre.length + 2 + vt'.length, d + 1⟩ := by
            rw [show L = (pre ++ [tk', tc']) ++ vt' ++ (tClose :: rest) by
                rw [hL]; simp [List.append_assoc],
              show pre.length + 2 = (pre ++ [tk', tc']).length by simp]
            exact skipValue_encodeTokens vv _ (pre ++ [tk', tc']) (tClose :: rest) (d + 1)
          have hg3 : L[pre.length + 2 + vt'.length]? = some tClose := by
            rw [show L = (pre ++ [tk', tc'] ++ vt') ++ tClose :: rest by
                rw [hL]; simp [List.append_assoc],
              show pre.length + 2 + vt'.length = (pre ++ [tk', tc'] ++ vt').length by
                simp only [List.length_append, List.length_cons, List.length_nil],
              List.getElem?_append_right (Nat.le_refl _)]; simp
          change scanObjectLinear L target d _ (f' + 1) pre.length steps =
            scanObjectLinear L target d none (f' + 1) pre.length steps
          unfold scanObjectLinear
          simp only [hneS, Bool.false_eq_true, ↓reduceIte, hg1, tk', hg2, tc', hsk, hg3,
            hClose, beq_self_eq_true, parseStringToken_escapeChars]
          have hnc : (TokenKind.rbrace == TokenKind.comma) = false := by simp
          simp [hnc]
        | cons f2 tl2 =>
          let tk' : IndexedToken :=
            ⟨k, k + (serializeString kk).length, .str (escapeChars kk.toList)⟩
          let tc' : IndexedToken :=
            ⟨k + (serializeString kk).length, k + (serializeString kk).length + 1, .colon⟩
          let vt' := encodeTokensAt (k + (serializeString kk).length + 1) vv
          let tcm' : IndexedToken :=
            ⟨k + (serializeString kk).length + 1 + (serialize vv).length,
              k + (serializeString kk).length + 1 + (serialize vv).length + 1, .comma⟩
          let kn' := k + (serializeString kk).length + 1 + (serialize vv).length + 1
          let tt' := encodeObjectTokensAt kn' (f2 :: tl2)
          let L := pre ++ encodeObjectTokensAt k ((kk, vv) :: f2 :: tl2) ++ tClose :: rest
          have hL : L = pre ++ tk' :: tc' :: (vt' ++ tcm' :: (tt' ++ tClose :: rest)) := by
            simp [L, encodeObjectTokensAt, tk', tc', vt', tcm', kn', tt', List.append_assoc]
          have hg1 : L[pre.length]? = some tk' := by
            rw [hL, List.getElem?_append_right (Nat.le_refl _)]; simp
          have hg2 : L[pre.length + 1]? = some tc' := by
            rw [hL, List.getElem?_append_right (by omega)]; simp
          have hsk : skipValue L ⟨pre.length + 2, d + 1⟩ =
              some ⟨pre.length + 2 + vt'.length, d + 1⟩ := by
            rw [show L = (pre ++ [tk', tc']) ++ vt' ++ (tcm' :: (tt' ++ tClose :: rest)) by
                rw [hL]; simp [List.append_assoc],
              show pre.length + 2 = (pre ++ [tk', tc']).length by simp]
            exact skipValue_encodeTokens vv _ (pre ++ [tk', tc']) _ (d + 1)
          have hg3 : L[pre.length + 2 + vt'.length]? = some tcm' := by
            rw [show L = (pre ++ [tk', tc'] ++ vt') ++ tcm' :: (tt' ++ tClose :: rest) by
                rw [hL]; simp [List.append_assoc],
              show pre.length + 2 + vt'.length = (pre ++ [tk', tc'] ++ vt').length by
                simp only [List.length_append, List.length_cons, List.length_nil],
              List.getElem?_append_right (Nat.le_refl _)]; simp
          let pre2 := pre ++ [tk', tc'] ++ vt' ++ [tcm']
          have hLNext : L = pre2 ++ tt' ++ tClose :: rest := by
            rw [hL]; simp [pre2, List.append_assoc]
          have hlNext : pre2.length = pre.length + 2 + vt'.length + 1 := by
            simp only [pre2, List.length_append, List.length_cons, List.length_nil]
          have hsum : pre.length + (encodeObjectTokensAt k ((kk, vv) :: f2 :: tl2)).length =
              pre2.length + tt'.length := by
            simp only [encodeObjectTokensAt, hlNext, vt', tt', kn', List.length_cons,
              List.length_append]; omega
          change scanObjectLinear L target d _ (f' + 1) pre.length steps =
            scanObjectLinear L target d none (f' + 1) pre.length steps
          unfold scanObjectLinear
          simp only [hneS, Bool.false_eq_true, ↓reduceIte, hg1, tk', hg2, tc', hsk, hg3,
            tcm', beq_self_eq_true, parseStringToken_escapeChars]
          by_cases hkk : kk = target
          · subst hkk; simp
          · have h1 : (kk == target) = false := Bool.eq_false_iff.mpr (by simpa using hkk)
            simp only [h1, Bool.false_eq_true, ↓reduceIte]
            rw [hsum, ← hlNext, hLNext]
            exact ih' kn' pre2 f' (steps + 1) (by simp at hf; omega)

/-- Main circular object-key lookup theorem (`main.tex:516-527`): starting from ANY valid field
boundary `start ≤ fs.length` inside an encoded object `obj fs` at cursor `⟨pre.length, d⟩`,
`findFieldCircular` always terminates in `≤ fs.length` key comparisons, succeeds iff `target`
occurs in `fs.drop start ++ fs.take start` (equivalently `fs`), lands at depth `d + 1` on the exact
encoded value of the first cyclic match, and advances the object handle to the next field boundary.
When keys are unique, the matched value equals `fs.lookup target` independently of `start`. -/
theorem findFieldCircular_cyclic_correct (fs : List (String × JsonValue)) (k d start : ℕ)
    (hstart : start ≤ fs.length) (target : String) (pre rest : List IndexedToken) :
    let toks := pre ++ encodeTokensAt k (.obj fs) ++ rest
    let h : ObjectHandle := ⟨pre.length, d, fieldCursorPos pre.length k fs start⟩
    match (fs.drop start ++ fs.take start).lookup target with
    | none =>
      findFieldCircular toks h target = .error .noSuchField
    | some v =>
      ∃ (out : FieldLookupOutcome) (midPre midPost : List IndexedToken) (kv : ℕ)
          (cPre cPost : List Char),
        findFieldCircular toks h target = .ok out ∧
        out.valCursor.depth = d + 1 ∧
        out.fieldsScanned ≤ fs.length ∧
        encodeTokensAt k (.obj fs) ++ rest = midPre ++ encodeTokensAt kv v ++ midPost ∧
        serialize (.obj fs) = cPre ++ serialize v ++ cPost ∧
        k + cPre.length = kv ∧
        out.valCursor.pos = pre.length + midPre.length ∧
        out.nextHandle.openPos = pre.length ∧
        out.nextHandle.objDepth = d := by
  let toks := pre ++ encodeTokensAt k (.obj fs) ++ rest
  let tOpen : IndexedToken := ⟨k, k + 1, .lbrace⟩
  let tClose : IndexedToken :=
    ⟨k + 1 + (serializeObjectFields fs).length, k + 2 + (serializeObjectFields fs).length, .rbrace⟩
  let fuel := toks.length + 1
  have hfuelLen : fs.length + 1 ≤ fuel := by
    have hge := encodeObjectTokensAt_length_ge (k + 1) fs
    simp only [fuel, toks, encodeTokensAt, List.length_append, List.length_cons, List.length_nil]
    omega
  by_cases hs0 : start = 0
  · subst hs0
    simp only [List.drop_zero, List.take_zero, List.append_nil, fieldCursorPos, ↓reduceIte]
    have htoks : toks = (pre ++ [tOpen]) ++ encodeObjectTokensAt (k + 1) fs ++ tClose :: rest := by
      simp [toks, encodeTokensAt, tOpen, tClose, List.append_assoc]
    have hlen1 : (pre ++ [tOpen]).length = pre.length + 1 := by simp
    have hscan := scanObjectLinear_encodeSegment fs (k + 1) d target (pre ++ [tOpen]) rest tClose
      none (Or.inl ⟨rfl, rfl⟩) (by intro s hs; cases hs) (fuel := fuel) (steps := 0) hfuelLen
    rw [← htoks, hlen1] at hscan
    unfold findFieldCircular
    dsimp only
    cases hidx : firstKeyIndex target fs with
    | none =>
      rw [hidx] at hscan
      have hlook : fs.lookup target = none := firstKeyIndex_eq_none_iff.mp hidx
      rw [hlook]
      change match scanObjectLinear toks target d none fuel (pre.length + 1) 0 with | _ => _ = _
      rw [hscan]
      simp
    | some j =>
      rw [hidx] at hscan
      obtain ⟨hlt, w, _, hlook⟩ := firstKeyIndex_eq_some_lt hidx
      obtain ⟨v, midPre, midPost, kv, nextP, cPre, cPost, hlook', hsplit, hcSplit, hcLen,
        _, _, hres⟩ := hscan
      rw [hlook'] at hlook
      cases hlook
      rw [hlook']
      refine ⟨⟨⟨pre.length + 1 + midPre.length, d + 1⟩, ⟨pre.length, d, nextP⟩, j + 1, false⟩,
        tOpen :: midPre, midPost, kv, '{' :: cPre, cPost ++ ['}'],
        ?_, rfl, by dsimp only; omega, ?_, ?_, ?_, by simp; omega, rfl, rfl⟩
      · change match scanObjectLinear toks target d none fuel (pre.length + 1) 0 with | _ => _ = _
        rw [hres]
        simp only [Nat.zero_add]
      · simp only [encodeTokensAt, List.cons_append, List.append_assoc]
        change tOpen :: (encodeObjectTokensAt (k + 1) fs ++ tClose :: rest) = _
        rw [hsplit]
        simp [List.append_assoc]
      · simp [serialize, hcSplit, List.append_assoc]
      · simp only [List.length_cons]; omega
  · by_cases hlt : start < fs.length
    · let pref := fs.take start
      let suff := fs.drop start
      have hpNe : pref ≠ [] := fun h ↦ by
        have := congrArg List.length h
        simp only [pref, List.length_take, List.length_nil] at this; omega
      have hsNe : suff ≠ [] := fun h ↦ by
        have := congrArg List.length h
        simp only [suff, List.length_drop, List.length_nil] at this; omega
      have hfsEq : pref ++ suff = fs := List.take_append_drop start fs
      have hsplitObj := encodeObjectTokensAt_append (k + 1) hpNe hsNe; rw [hfsEq] at hsplitObj
      have hserSplit := serializeObjectFields_append hpNe hsNe; rw [hfsEq] at hserSplit
      let tCom : IndexedToken :=
        ⟨k + 1 + (serializeObjectFields pref).length,
          k + 1 + (serializeObjectFields pref).length + 1, .comma⟩
      let kSuff := k + 1 + (serializeObjectFields pref).length + 1
      let prefToks := encodeObjectTokensAt (k + 1) pref
      let suffToks := encodeObjectTokensAt kSuff suff
      have hcurPos : fieldCursorPos pre.length k fs start =
          pre.length + 1 + prefToks.length + 1 := by simp [fieldCursorPos, hs0, hlt, prefToks, pref]
      have hposPref : 1 ≤ prefToks.length := by
        have := encodeObjectTokensAt_length_ge (k + 1) pref
        have : 1 ≤ pref.length := by simp only [pref, List.length_take]; omega
        change 1 ≤ (encodeObjectTokensAt (k + 1) pref).length; omega
      let preSuff := pre ++ [tOpen] ++ prefToks ++ [tCom]
      have hlenPreSuff : preSuff.length = pre.length + 1 + prefToks.length + 1 := by
        simp only [preSuff, List.length_append, List.length_singleton]
      have htoksSuff : toks = preSuff ++ suffToks ++ tClose :: rest := by
        simp only [toks, encodeTokensAt, hsplitObj, preSuff, tOpen, tClose, tCom, prefToks,
          suffToks, kSuff, List.cons_append, List.append_assoc]; simp
      have hfuelSuff : suff.length + 1 ≤ fuel := by
        have : suff.length ≤ fs.length := by simp [suff]
        omega
      have hscan1 := scanObjectLinear_encodeSegment suff kSuff d target preSuff rest tClose none
        (Or.inl ⟨rfl, rfl⟩) (by intro s hs; cases hs) (fuel := fuel) (steps := 0) hfuelSuff
      rw [← htoksSuff, hlenPreSuff] at hscan1
      have hlookApp : (suff ++ pref).lookup target =
          match suff.lookup target with
          | some v => some v
          | none => pref.lookup target := by
        induction suff with
        | nil => rfl
        | cons kv tl ih =>
          cases kv with
          | mk kk vv =>
            by_cases hk : target = kk
            · subst hk; simp [List.lookup]
            · have hb : (target == kk) = false := Bool.eq_false_iff.mpr (by simpa using hk)
              simp [List.lookup, hb, ih]
      change match (suff ++ pref).lookup target with | _ => _
      rw [hlookApp]
      unfold findFieldCircular
      dsimp only
      rw [hcurPos]
      cases hidx1 : firstKeyIndex target suff with
      | some j1 =>
        rw [hidx1] at hscan1
        obtain ⟨hlt1, w1, _, hlook1⟩ := firstKeyIndex_eq_some_lt hidx1
        obtain ⟨v, midPre, midPost, kv, nextP, cPre, cPost, hlook1', hsplit1, hcSplit1, hcLen1,
          _, _, hres1⟩ := hscan1
        rw [hlook1'] at hlook1
        cases hlook1
        rw [hlook1']
        have hj1le : j1 + 1 ≤ fs.length := by
          have : suff.length ≤ fs.length := by simp [suff]
          omega
        refine ⟨⟨⟨pre.length + 1 + prefToks.length + 1 + midPre.length, d + 1⟩,
            ⟨pre.length, d, nextP⟩, j1 + 1, false⟩,
          tOpen :: (prefToks ++ tCom :: midPre), midPost, kv,
          '{' :: (serializeObjectFields pref ++ ',' :: cPre), cPost ++ ['}'],
          ?_, rfl, hj1le, ?_, ?_, ?_, by simp; omega, rfl, rfl⟩
        · change match scanObjectLinear toks target d none fuel
              (pre.length + 1 + prefToks.length + 1) 0 with | _ => _ = _
          rw [hres1]
          simp only [Nat.zero_add]
        · simp only [encodeTokensAt, hsplitObj, List.cons_append, List.append_assoc]
          change tOpen :: (prefToks ++ tCom :: (suffToks ++ tClose :: rest)) = _
          rw [hsplit1]
          simp [List.append_assoc]
        · simp only [serialize, hserSplit, hcSplit1, List.cons_append, List.append_assoc]
        · simp only [List.length_cons, List.length_append]
          omega
      | none =>
        rw [hidx1] at hscan1
        have hlook1 : suff.lookup target = none := firstKeyIndex_eq_none_iff.mp hidx1
        rw [hlook1]
        have htoksPref : toks =
            (pre ++ [tOpen]) ++ prefToks ++ tCom :: (suffToks ++ tClose :: rest) := by
          simp only [toks, encodeTokensAt, hsplitObj, tOpen, tClose, tCom, prefToks, suffToks,
            kSuff, List.cons_append, List.append_assoc]; simp
        have hlenPre1 : (pre ++ [tOpen]).length = pre.length + 1 := by simp
        have hfuelPref : pref.length + 1 ≤ fuel := by
          have : pref.length ≤ fs.length := by
            simp only [pref, List.length_take]; exact Nat.min_le_right _ _
          omega
        have hTerm2 : (tCom.kind = .rbrace ∧
              some (pre.length + 1 + prefToks.length + 1) = none) ∨
            (pref ≠ [] ∧ tCom.kind = .comma ∧
              some (pre.length + 1 + prefToks.length + 1) =
                some ((pre ++ [tOpen]).length + prefToks.length + 1)) :=
          Or.inr ⟨hpNe, rfl, by rw [hlenPre1]⟩
        have hStop2 : ∀ s, some (pre.length + 1 + prefToks.length + 1) = some s →
            (pre ++ [tOpen]).length + prefToks.length < s := by
          intro s hs; cases hs; rw [hlenPre1]; omega
        have hscan2 := scanObjectLinear_encodeSegment pref (k + 1) d target (pre ++ [tOpen])
          (suffToks ++ tClose :: rest) tCom (some (pre.length + 1 + prefToks.length + 1))
          hTerm2 hStop2 (fuel := fuel) (steps := 0) hfuelPref
        rw [← htoksPref, hlenPre1] at hscan2
        have hcurNe' : (pre.length + 1 + prefToks.length + 1 == pre.length + 1) = false := by
          simp only [beq_eq_false_iff_ne]; omega
        cases hidx2 : firstKeyIndex target pref with
        | none =>
          rw [hidx2] at hscan2
          have hlook2 : pref.lookup target = none := firstKeyIndex_eq_none_iff.mp hidx2
          rw [hlook2]
          change match scanObjectLinear toks target d none fuel
              (pre.length + 1 + prefToks.length + 1) 0 with | _ => _ = _
          rw [hscan1]
          simp only [hcurNe', Bool.false_eq_true, ↓reduceIte]
          rw [hscan2]
        | some j2 =>
          rw [hidx2] at hscan2
          obtain ⟨hlt2, w2, _, hlook2⟩ := firstKeyIndex_eq_some_lt hidx2
          obtain ⟨v, midPre, midPost, kv, nextP, cPre, cPost, hlook2', hsplit2, hcSplit2, hcLen2,
            _, _, hres2⟩ := hscan2
          rw [hlook2'] at hlook2
          cases hlook2
          rw [hlook2']
          have hsumLen : suff.length + pref.length = fs.length := by
            simp only [suff, pref, List.length_drop, List.length_take]; omega
          refine ⟨⟨⟨pre.length + 1 + midPre.length, d + 1⟩, ⟨pre.length, d, nextP⟩,
              suff.length + (j2 + 1), true⟩,
            tOpen :: midPre, midPost, kv,
            '{' :: cPre, cPost ++ ',' :: serializeObjectFields suff ++ ['}'],
            ?_, rfl, by dsimp only; omega, ?_, ?_, ?_, by simp; omega, rfl, rfl⟩
          · change match scanObjectLinear toks target d none fuel
                (pre.length + 1 + prefToks.length + 1) 0 with | _ => _ = _
            rw [hscan1]
            simp only [hcurNe', Bool.false_eq_true, ↓reduceIte]
            rw [hres2]
            simp only [Nat.zero_add]
          · simp only [encodeTokensAt, hsplitObj, List.cons_append, List.append_assoc]
            change tOpen :: (prefToks ++ tCom :: (suffToks ++ tClose :: rest)) = _
            rw [hsplit2]
            simp [List.append_assoc]
          · simp only [serialize, hserSplit, hcSplit2, List.cons_append, List.append_assoc]
          · simp only [List.length_cons]; omega
    · have hEqLen : start = fs.length := by omega
      subst hEqLen
      simp only [List.drop_length, List.take_length, List.nil_append]
      have hcurPos : fieldCursorPos pre.length k fs fs.length =
          pre.length + 1 + (encodeObjectTokensAt (k + 1) fs).length := by
        simp [fieldCursorPos, hs0]
      have htoks :
          toks = (pre ++ [tOpen]) ++ encodeObjectTokensAt (k + 1) fs ++ tClose :: rest := by
        simp [toks, encodeTokensAt, tOpen, tClose, List.append_assoc]
      have hlen1 : (pre ++ [tOpen]).length = pre.length + 1 := by simp
      have hgetClose : toks[pre.length + 1 + (encodeObjectTokensAt (k + 1) fs).length]? =
          some tClose := by
        have htoks2 : toks =
            (pre ++ [tOpen] ++ encodeObjectTokensAt (k + 1) fs) ++ tClose :: rest := by
          rw [htoks]
        have hlen2 : (pre ++ [tOpen] ++ encodeObjectTokensAt (k + 1) fs).length =
            pre.length + 1 + (encodeObjectTokensAt (k + 1) fs).length := by
          simp only [List.length_append, List.length_singleton]
        rw [htoks2, ← hlen2, List.getElem?_append_right (Nat.le_refl _)]; simp
      have hscan1 : scanObjectLinear toks target d none fuel
          (pre.length + 1 + (encodeObjectTokensAt (k + 1) fs).length) 0 = .ok (.inr 0) := by
        simp only [fuel, scanObjectLinear, hgetClose, tClose]
        rfl
      have hposObj : 1 ≤ (encodeObjectTokensAt (k + 1) fs).length := by
        have h1 := encodeObjectTokensAt_length_ge (k + 1) fs
        omega
      have hcurNe' : (pre.length + 1 + (encodeObjectTokensAt (k + 1) fs).length ==
          pre.length + 1) = false := by
        simp only [beq_eq_false_iff_ne]; omega
      have hscan2 := scanObjectLinear_encodeSegment fs (k + 1) d target (pre ++ [tOpen]) rest
        tClose none (Or.inl ⟨rfl, rfl⟩) (by intro s hs; cases hs) (fuel := fuel) (steps := 0)
        hfuelLen
      have hscan2Stop :
          scanObjectLinear toks target d
            (some (pre.length + 1 + (encodeObjectTokensAt (k + 1) fs).length)) fuel
            (pre.length + 1) 0 =
          scanObjectLinear toks target d none fuel (pre.length + 1) 0 := by
        have h := scanObjectLinear_stopAt_end fs (k + 1) d target (pre ++ [tOpen]) rest tClose rfl
          fuel 0 hfuelLen
        rw [← htoks, hlen1] at h
        exact h
      rw [← htoks, hlen1] at hscan2
      unfold findFieldCircular
      dsimp only
      rw [hcurPos, hscan1, hcurNe', hscan2Stop]
      cases hidx : firstKeyIndex target fs with
      | none =>
        rw [hidx] at hscan2
        have hlook : fs.lookup target = none := firstKeyIndex_eq_none_iff.mp hidx
        rw [hlook]
        simp [hscan2]
      | some j =>
        rw [hidx] at hscan2
        obtain ⟨hlt2, w, _, hlook⟩ := firstKeyIndex_eq_some_lt hidx
        obtain ⟨v, midPre, midPost, kv, nextP, cPre, cPost, hlook', hsplit, hcSplit, hcLen,
          _, _, hres⟩ := hscan2
        rw [hlook'] at hlook
        cases hlook
        rw [hlook']
        refine ⟨⟨⟨pre.length + 1 + midPre.length, d + 1⟩, ⟨pre.length, d, nextP⟩, 0 + (j + 1),
            true⟩, tOpen :: midPre, midPost, kv, '{' :: cPre, cPost ++ ['}'],
          ?_, rfl, by dsimp only; omega, ?_, ?_, ?_, by simp; omega, rfl, rfl⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hres]
          simp only [Nat.zero_add]
        · simp only [encodeTokensAt, List.cons_append, List.append_assoc]
          change tOpen :: (encodeObjectTokensAt (k + 1) fs ++ tClose :: rest) = _
          rw [hsplit]
          simp [List.append_assoc]
        · simp [serialize, hcSplit, List.append_assoc]
        · simp only [List.length_cons]; omega

/-- Corollary: when an object has unique keys (`(fs.map Prod.fst).Nodup`), circular lookup from
any valid field cursor `start ≤ fs.length` agrees with canonical DOM lookup `fs.lookup target`. -/
theorem findFieldCircular_uniqueKeys_eq_lookup (fs : List (String × JsonValue))
    (hnd : (fs.map Prod.fst).Nodup) (k d start : ℕ) (hstart : start ≤ fs.length)
    (target : String) (pre rest : List IndexedToken) :
    let toks := pre ++ encodeTokensAt k (.obj fs) ++ rest
    let h : ObjectHandle := ⟨pre.length, d, fieldCursorPos pre.length k fs start⟩
    match fs.lookup target with
    | none => findFieldCircular toks h target = .error .noSuchField
    | some v =>
      ∃ (out : FieldLookupOutcome) (midPre midPost : List IndexedToken) (kv : ℕ),
        findFieldCircular toks h target = .ok out ∧
        out.valCursor.depth = d + 1 ∧
        out.fieldsScanned ≤ fs.length ∧
        encodeTokensAt k (.obj fs) ++ rest = midPre ++ encodeTokensAt kv v ++ midPost ∧
        out.valCursor.pos = pre.length + midPre.length := by
  have hmain := findFieldCircular_cyclic_correct fs k d start hstart target pre rest
  rw [lookup_drop_append_take_of_nodup hnd start target] at hmain
  cases hlook : fs.lookup target with
  | none =>
    rw [hlook] at hmain
    exact hmain
  | some v =>
    rw [hlook] at hmain
    obtain ⟨out, midPre, midPost, kv, _, _, h1, h2, h3, h4, _, _, h5, _, _⟩ := hmain
    exact ⟨out, midPre, midPost, kv, h1, h2, h3, h4, h5⟩

/-! ### Public Semantic Step Lemmas -/

/-- `skipArrayPrefix` at index `0` succeeds on any non-`]` token without inspecting its payload. -/
theorem skipArrayPrefix_zero_of_ne_rbrack {toks : List IndexedToken} {cur : JsonCursor}
    {t : IndexedToken} (hget : toks[cur.pos]? = some t) (hne : t.kind ≠ .rbrack) :
    skipArrayPrefix toks 0 cur = .ok cur := by
  have hb : (t.kind == .rbrack) = false := Bool.eq_false_iff.mpr (by simpa using hne)
  simp [skipArrayPrefix, hget, hb]

/-- `skipArrayPrefix` at `idx + 1` skips the element via `skipValue` and advances past `,`. -/
theorem skipArrayPrefix_succ_of_comma {toks : List IndexedToken} {idx : ℕ}
    {cur afterElem : JsonCursor} {t tCom : IndexedToken}
    (hget : toks[cur.pos]? = some t) (hne : t.kind ≠ .rbrack)
    (hskip : skipValue toks cur = some afterElem)
    (hcom : toks[afterElem.pos]? = some tCom) (hck : tCom.kind = .comma) :
    skipArrayPrefix toks (idx + 1) cur =
      skipArrayPrefix toks idx ⟨afterElem.pos + 1, cur.depth⟩ := by
  have hb : (t.kind == .rbrack) = false := Bool.eq_false_iff.mpr (by simpa using hne)
  have hc : (tCom.kind == .comma) = true := by rw [hck]; simp
  simp [skipArrayPrefix, hget, hb, hskip, hcom, hc]

/-- Entering an array at `[` increments depth by `1` and delegates to `skipArrayPrefix`. -/
theorem arrayElementAt_lbrack {toks : List IndexedToken} {cur : JsonCursor} {idx : ℕ}
    {t : IndexedToken} (hget : toks[cur.pos]? = some t) (hk : t.kind = .lbrack) :
    arrayElementAt toks cur idx = skipArrayPrefix toks idx ⟨cur.pos + 1, cur.depth + 1⟩ := by
  simp [arrayElementAt, hget, hk]

/-- Attempting array indexing on a non-array value token fails with `.incorrectType`. -/
theorem arrayElementAt_nonArr {toks : List IndexedToken} {cur : JsonCursor} {idx : ℕ}
    {t : IndexedToken} (hget : toks[cur.pos]? = some t)
    (hk : t.kind = .lbrace ∨ (∃ s, t.kind = .str s) ∨ (∃ r, t.kind = .scalar r)) :
    arrayElementAt toks cur idx = .error .incorrectType := by
  rcases hk with h | ⟨s, h⟩ | ⟨r, h⟩ <;> simp [arrayElementAt, hget, h]

/-- Entering an object at `{` creates its initial handle at `cur.pos + 1`. -/
theorem enterObject_lbrace {toks : List IndexedToken} {cur : JsonCursor} {t : IndexedToken}
    (hget : toks[cur.pos]? = some t) (hk : t.kind = .lbrace) :
    enterObject toks cur = .ok ⟨cur.pos, cur.depth, cur.pos + 1⟩ := by
  simp [enterObject, hget, hk]

/-- Attempting to enter a non-object value token fails with `.incorrectType`. -/
theorem enterObject_nonObj {toks : List IndexedToken} {cur : JsonCursor} {t : IndexedToken}
    (hget : toks[cur.pos]? = some t)
    (hk : t.kind = .lbrack ∨ (∃ s, t.kind = .str s) ∨ (∃ r, t.kind = .scalar r)) :
    enterObject toks cur = .error .incorrectType := by
  rcases hk with h | ⟨s, h⟩ | ⟨r, h⟩ <;> simp [enterObject, hget, h]

/-- Navigating an empty path leaves the cursor unchanged. -/
theorem navigateOnDemand_nil (toks : List IndexedToken) (cur : JsonCursor) :
    navigateOnDemand toks cur [] = .ok cur := rfl

/-- Navigating an array-index step delegates to `arrayElementAt` and recurses on success. -/
theorem navigateOnDemand_index (toks : List IndexedToken) (cur : JsonCursor) (idx : ℕ)
    (rest : JsonPath) :
    navigateOnDemand toks cur (.index idx :: rest) =
      match arrayElementAt toks cur idx with
      | .error e => .error e
      | .ok nextCur => navigateOnDemand toks nextCur rest := rfl

/-- Navigating an object-field step enters the object, calls `findFieldCircular`, and recurses. -/
theorem navigateOnDemand_field (toks : List IndexedToken) (cur : JsonCursor) (key : String)
    (rest : JsonPath) :
    navigateOnDemand toks cur (.field key :: rest) =
      match enterObject toks cur with
      | .error e => .error e
      | .ok h =>
        match findFieldCircular toks h key with
        | .error e => .error e
        | .ok out => navigateOnDemand toks out.valCursor rest := rfl

/-- When navigation fails, `evalOnDemandPath` returns the navigation error. -/
theorem evalOnDemandPath_of_navigate_error {path : JsonPath} {toks : List IndexedToken}
    {e : JsonError} (h : navigateOnDemand toks ⟨0, 1⟩ path = .error e) :
    evalOnDemandPath path toks = .error e := by
  simp [evalOnDemandPath, h]

/-- When navigation succeeds, `evalOnDemandPath` parses the target via `parseValueAt`. -/
theorem evalOnDemandPath_of_navigate_ok {path : JsonPath} {toks : List IndexedToken}
    {cur : JsonCursor} (h : navigateOnDemand toks ⟨0, 1⟩ path = .ok cur) :
    evalOnDemandPath path toks = parseValueAt toks cur.pos := by
  simp [evalOnDemandPath, h]

/-- When Stage-1 tokenization succeeds, `evalOnDemandDoc` reduces to `evalOnDemandPath`. -/
theorem evalOnDemandDoc_of_tokenize_some {path : JsonPath} {doc : List Char}
    {toks : List IndexedToken} (h : tokenizeIndexed doc = some toks) :
    evalOnDemandDoc path doc = evalOnDemandPath path toks := by
  simp [evalOnDemandDoc, h]

/-- `firstKeyIndex` on an empty field list returns `none`. -/
theorem firstKeyIndex_nil (target : String) : firstKeyIndex target [] = none := rfl

/-- `firstKeyIndex` returns `some 0` when the head key matches `target`. -/
theorem firstKeyIndex_cons_eq (target : String) (v : JsonValue)
    (fs : List (String × JsonValue)) :
    firstKeyIndex target ((target, v) :: fs) = some 0 := by
  simp [firstKeyIndex]

/-- `firstKeyIndex` shifts the tail result when the head key differs from `target`. -/
theorem firstKeyIndex_cons_ne {k target : String} (hne : k ≠ target) (v : JsonValue)
    (fs : List (String × JsonValue)) :
    firstKeyIndex target ((k, v) :: fs) = (firstKeyIndex target fs).map (· + 1) := by
  have hb : (k == target) = false := Bool.eq_false_iff.mpr (by simpa using hne)
  conv_lhs => unfold firstKeyIndex
  simp [hb]

/-- Field boundary `0` sits immediately after the opening `{`. -/
theorem fieldCursorPos_zero (preLen k : ℕ) (fs : List (String × JsonValue)) :
    fieldCursorPos preLen k fs 0 = preLen + 1 := rfl

/-- Interior field boundary `0 < start < fs.length` sits immediately after the prefix comma. -/
theorem fieldCursorPos_of_lt {preLen k start : ℕ} {fs : List (String × JsonValue)}
    (h0 : start ≠ 0) (hlt : start < fs.length) :
    fieldCursorPos preLen k fs start =
      preLen + 1 + (encodeObjectTokensAt (k + 1) (fs.take start)).length + 1 := by
  simp [fieldCursorPos, h0, hlt]

/-- End-of-object field boundary `start ≥ fs.length` (with `start ≠ 0`) sits on the closing `}`. -/
theorem fieldCursorPos_of_ge {preLen k start : ℕ} {fs : List (String × JsonValue)}
    (h0 : start ≠ 0) (hge : ¬ start < fs.length) :
    fieldCursorPos preLen k fs start =
      preLen + 1 + (encodeObjectTokensAt (k + 1) fs).length := by
  simp [fieldCursorPos, h0, hge]

/-- `scanObjectLinear` hitting a closing `}` returns `.ok (.inr steps)` immediately. -/
theorem scanObjectLinear_at_rbrace {toks : List IndexedToken} {target : String}
    {objDepth fuel p steps : ℕ} {t : IndexedToken}
    (hget : toks[p]? = some t) (hrb : t.kind = .rbrace) :
    scanObjectLinear toks target objDepth none (fuel + 1) p steps = .ok (.inr steps) := by
  simp [scanObjectLinear, hget, hrb]

/-- When Pass 1 of `findFieldCircular` finds the key, `findFieldCircular` returns with
`wrapped = false`. -/
theorem findFieldCircular_of_pass1_ok {toks : List IndexedToken} {h : ObjectHandle}
    {target : String} {valCur : JsonCursor} {nextP steps : ℕ}
    (hscan : scanObjectLinear toks target h.objDepth none (toks.length + 1) h.curPos 0 =
      .ok (.inl (valCur, nextP, steps))) :
    findFieldCircular toks h target =
      .ok ⟨valCur, ⟨h.openPos, h.objDepth, nextP⟩, steps, false⟩ := by
  simp [findFieldCircular, hscan]

/-- When Pass 1 misses at `h.curPos ≠ h.openPos + 1` and Pass 2 finds the key, `findFieldCircular`
returns with `wrapped = true` and total steps `steps₁ + steps₂`. -/
theorem findFieldCircular_of_pass1_miss_wrap_ok {toks : List IndexedToken} {h : ObjectHandle}
    {target : String} {valCur : JsonCursor} {nextP steps₁ steps₂ : ℕ}
    (hne : h.curPos ≠ h.openPos + 1)
    (h1 : scanObjectLinear toks target h.objDepth none (toks.length + 1) h.curPos 0 =
      .ok (.inr steps₁))
    (h2 : scanObjectLinear toks target h.objDepth (some h.curPos) (toks.length + 1)
      (h.openPos + 1) 0 = .ok (.inl (valCur, nextP, steps₂))) :
    findFieldCircular toks h target =
      .ok ⟨valCur, ⟨h.openPos, h.objDepth, nextP⟩, steps₁ + steps₂, true⟩ := by
  have hb : (h.curPos == h.openPos + 1) = false := Bool.eq_false_iff.mpr (by simpa using hne)
  simp [findFieldCircular, h1, hb, h2]

/-- Sequential lookup of an empty key list returns empty results and zero cost. -/
theorem findFieldsSequential_nil (toks : List IndexedToken) (h : ObjectHandle) :
    findFieldsSequential toks h [] = .ok ([], 0, 0) := rfl

/-- One step of `findFieldsSequential` when the head key succeeds with `out`. -/
theorem findFieldsSequential_cons_ok {toks : List IndexedToken} {h : ObjectHandle}
    {key : String} {ks : List String} {out : FieldLookupOutcome}
    {curs : List JsonCursor} {steps wraps : ℕ}
    (h1 : findFieldCircular toks h key = .ok out)
    (h2 : findFieldsSequential toks out.nextHandle ks = .ok (curs, steps, wraps)) :
    findFieldsSequential toks h (key :: ks) =
      .ok (out.valCursor :: curs, out.fieldsScanned + steps,
        (if out.wrapped then 1 else 0) + wraps) := by
  simp [findFieldsSequential, h1, h2]

end Papers.arxiv_2312_17149
