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

public import Papers.arxiv_2312_17149.OnDemand
import Mathlib.Data.List.Nodup

/-!
# On-Demand / DOM Query Equivalence, Laziness Separation, and Scan Optimality

Establishes the main semantic and algorithmic theorems comparing eager DOM parsing against
On-Demand JSON parsing as described in Sections 1–3 of Keiser and Lemire,
*"On-Demand JSON: A Better Way to Parse Documents?"* (`arXiv:2312.17149`, `main.tex:225-653`).

## Main definitions

- `rawJsonAtPath`: end-to-end zero-copy `raw_json` / `raw_json_token` extraction over raw JSON
  characters (`main.tex:533-537`).
- `lookupSubobjectRepeated`, `lookupSubobjectCached`: formal comparison between repeated
  `o["data"]["k"]` lookups (`main.tex:637-642`) and caching a sub-object `ObjectHandle`
  (`main.tex:643-649`).

## Main results

- `navigateOnDemand_encodeTokens`: exact path-navigation soundness on encoded Stage-1 token
  streams, recovering both the token split and the raw character substring of the target value.
- `evalOnDemandPath_encodeTokens`, `evalOnDemandDoc_eq_evalDomPath`,
  `evalOnDemandDoc_eq_parseAndQueryDom`: full semantic equivalence between On-Demand path
  evaluation and eager DOM parsing + querying on every well-formed JSON document.
- `rawJsonAtPath_serialize`: zero-copy `raw_json` extraction recovers the exact serialized target
  substring without constructing a DOM tree.
- `lazy_validation_separation`: strict separation between eager DOM parsing and lazy On-Demand
  parsing on partially invalid inputs `[v₀, badRaw]` (`main.tex:493-498, 652`).
- `findFieldCircular_inOrder_step`, `findFieldsSequential_inOrder`: in-order key access on an
  object with unique keys performs `0` wrap-arounds and at most `fs.length - start` total key
  comparisons (`main.tex:518-522`).
- `cached_subobject_fewer_outer_scans`: caching a sub-object handle reduces outer-object key
  comparisons from `m * (i + 1)` to `i + 1` (`main.tex:637-649`).
- `domNodes_arr_ge`, `domNodes_obj_ge`: eager DOM node-allocation lower bounds
  (`main.tex:235-236, 626-631`).
-/

public section

namespace Papers.arxiv_2312_17149

/-- Zero-copy On-Demand raw-slice extraction (`main.tex:533-537`): runs Stage-1 indexing, lazily
navigates `path`, and returns the exact raw character substring of the target JSON value without
parsing or materializing it. -/
@[expose] def rawJsonAtPath (path : JsonPath) (doc : List Char) :
    Except JsonError (List Char) :=
  match tokenizeIndexed doc with
  | none => .error .invalidStringEscape
  | some toks =>
    match navigateOnDemand toks ⟨0, 1⟩ path with
    | .error e => .error e
    | .ok targetCur =>
      match rawJsonSlice doc toks targetCur.pos with
      | some raw => .ok raw
      | none => .error .tapeError

/-- Repeatedly resolves `subKey` from `outer` before each inner key lookup (the anti-pattern in
`main.tex:637-642`), returning the fetched value cursors and total outer-object key comparisons. -/
@[expose] def lookupSubobjectRepeated (toks : List IndexedToken) (outer : ObjectHandle)
    (subKey : String) : List String → Except JsonError (List JsonCursor × ℕ)
  | [] => .ok ([], 0)
  | k :: ks =>
    match findFieldCircular toks outer subKey with
    | .error e => .error e
    | .ok outerOut =>
      match enterObject toks outerOut.valCursor with
      | .error e => .error e
      | .ok innerHandle =>
        match findFieldCircular toks innerHandle k with
        | .error e => .error e
        | .ok innerOut =>
          match lookupSubobjectRepeated toks outer subKey ks with
          | .error e => .error e
          | .ok (curs, outerSteps) =>
            .ok (innerOut.valCursor :: curs, outerOut.fieldsScanned + outerSteps)

/-- Resolves `subKey` once, caches the resulting `ObjectHandle`, and executes all inner lookups
sequentially on the cached handle (the recommended pattern in `main.tex:643-649`), returning the
value cursors, outer-object key comparisons, inner-object key comparisons, and inner
wrap-arounds. -/
@[expose] def lookupSubobjectCached (toks : List IndexedToken) (outer : ObjectHandle)
    (subKey : String) (innerKeys : List String) :
    Except JsonError (List JsonCursor × ℕ × ℕ × ℕ) :=
  match findFieldCircular toks outer subKey with
  | .error e => .error e
  | .ok outerOut =>
    match enterObject toks outerOut.valCursor with
    | .error e => .error e
    | .ok innerHandle =>
      match findFieldsSequential toks innerHandle innerKeys with
      | .error e => .error e
      | .ok (curs, innerSteps, innerWraps) =>
        .ok (curs, outerOut.fieldsScanned, innerSteps, innerWraps)

/-- Characterization of `lookupSubobjectCached` when outer lookup, object entry, and sequential
inner lookups all succeed. -/
theorem lookupSubobjectCached_of_ok {toks : List IndexedToken} {outer innerH : ObjectHandle}
    {subKey : String} {innerKeys : List String} {outerOut : FieldLookupOutcome}
    {curs : List JsonCursor} {innerSteps innerWraps : ℕ}
    (h1 : findFieldCircular toks outer subKey = .ok outerOut)
    (h2 : enterObject toks outerOut.valCursor = .ok innerH)
    (h3 : findFieldsSequential toks innerH innerKeys = .ok (curs, innerSteps, innerWraps)) :
    lookupSubobjectCached toks outer subKey innerKeys =
      .ok (curs, outerOut.fieldsScanned, innerSteps, innerWraps) := by
  simp [lookupSubobjectCached, h1, h2, h3]

/-! ### Path Navigation and DOM / On-Demand Equivalence -/

private theorem wellFormed_of_lookup {fs : List (String × JsonValue)} {key : String} {v : JsonValue}
    (hfs : WellFormedJsonFields fs) (hlook : fs.lookup key = some v) : WellFormedJson v := by
  induction fs with
  | nil => simp [List.lookup] at hlook
  | cons kv tl ih =>
    cases kv with
    | mk k w =>
      by_cases hk : key = k
      · subst hk
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hlook
        subst hlook
        exact hfs.1
      · have hb : (key == k) = false := Bool.eq_false_iff.mpr (by simpa using hk)
        simp only [List.lookup, hb] at hlook
        exact ih hfs.2 hlook

private theorem wellFormed_of_getElem? {xs : List JsonValue} {idx : ℕ} {v : JsonValue}
    (hxs : WellFormedJsonList xs) (hget : xs[idx]? = some v) : WellFormedJson v := by
  have hmem : v ∈ xs := List.mem_of_getElem? hget
  exact (wellFormedJsonList_iff.mp hxs) v hmem

/-- `WellFormedJson` is preserved along any successful `evalDomPath` evaluation. -/
theorem wellFormed_of_evalDomPath {v target : JsonValue} {path : JsonPath}
    (hv : WellFormedJson v) (heval : evalDomPath path v = .ok target) :
    WellFormedJson target := by
  induction path generalizing v with
  | nil =>
    rw [evalDomPath_nil] at heval
    injection heval with h
    subst h
    exact hv
  | cons step rest ih =>
    cases step with
    | field key =>
      cases v with
      | obj fs =>
        rw [evalDomPath_field_obj] at heval
        cases hlook : fs.lookup key with
        | none => rw [hlook] at heval; cases heval
        | some child =>
          rw [hlook] at heval
          exact ih (wellFormed_of_lookup hv hlook) heval
      | null => rw [evalDomPath_field_null] at heval; cases heval
      | bool b => rw [evalDomPath_field_bool] at heval; cases heval
      | num s => rw [evalDomPath_field_num] at heval; cases heval
      | str s => rw [evalDomPath_field_str] at heval; cases heval
      | arr xs => rw [evalDomPath_field_arr] at heval; cases heval
    | index idx =>
      cases v with
      | arr xs =>
        rw [evalDomPath_index_arr] at heval
        cases hget : xs[idx]? with
        | none => rw [hget] at heval; cases heval
        | some child =>
          rw [hget] at heval
          exact ih (wellFormed_of_getElem? hv hget) heval
      | null => rw [evalDomPath_index_null] at heval; cases heval
      | bool b => rw [evalDomPath_index_bool] at heval; cases heval
      | num s => rw [evalDomPath_index_num] at heval; cases heval
      | str s => rw [evalDomPath_index_str] at heval; cases heval
      | obj fs => rw [evalDomPath_index_obj] at heval; cases heval

/-- Exact path-navigation soundness on Stage-1 token streams: for any JSON value `v` and any
`path`, `navigateOnDemand` returns the exact same error as `evalDomPath path v` on failure, and on
success lands at depth `d + path.length` on the exact token span and character substring of the
queried target value. -/
theorem navigateOnDemand_encodeTokens (v : JsonValue) (path : JsonPath) (k d : ℕ)
    (pre rest : List IndexedToken) :
    match evalDomPath path v with
    | .error e =>
      navigateOnDemand (pre ++ encodeTokensAt k v ++ rest) ⟨pre.length, d⟩ path = .error e
    | .ok target =>
      ∃ (midPre midPost : List IndexedToken) (kt : ℕ) (cPre cPost : List Char),
        encodeTokensAt k v ++ rest = midPre ++ encodeTokensAt kt target ++ midPost ∧
        serialize v = cPre ++ serialize target ++ cPost ∧
        k + cPre.length = kt ∧
        navigateOnDemand (pre ++ encodeTokensAt k v ++ rest) ⟨pre.length, d⟩ path =
          .ok ⟨pre.length + midPre.length, d + path.length⟩ := by
  induction path generalizing v k d pre rest with
  | nil =>
    rw [evalDomPath_nil, navigateOnDemand_nil]
    exact ⟨[], rest, k, [], [], by simp, by simp, by simp, by simp⟩
  | cons step tl ih =>
    cases step with
    | index idx =>
      cases v with
      | null =>
        rw [evalDomPath_index_null, navigateOnDemand_index]
        have hg : (pre ++ encodeTokensAt k .null ++ rest)[pre.length]? =
            some ⟨k, k + 4, .scalar ['n', 'u', 'l', 'l']⟩ := by
          simp only [encodeTokensAt]
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
        rw [arrayElementAt_nonArr hg (Or.inr (Or.inr ⟨['n', 'u', 'l', 'l'], rfl⟩))]
      | bool b =>
        rw [evalDomPath_index_bool, navigateOnDemand_index]
        cases b with
        | true =>
          have hg : (pre ++ encodeTokensAt k (.bool true) ++ rest)[pre.length]? =
              some ⟨k, k + 4, .scalar ['t', 'r', 'u', 'e']⟩ := by
            simp only [encodeTokensAt]
            rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
          rw [arrayElementAt_nonArr hg (Or.inr (Or.inr ⟨['t', 'r', 'u', 'e'], rfl⟩))]
        | false =>
          have hg : (pre ++ encodeTokensAt k (.bool false) ++ rest)[pre.length]? =
              some ⟨k, k + 5, .scalar ['f', 'a', 'l', 's', 'e']⟩ := by
            simp only [encodeTokensAt]
            rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
          rw [arrayElementAt_nonArr hg (Or.inr (Or.inr ⟨['f', 'a', 'l', 's', 'e'], rfl⟩))]
      | num s =>
        rw [evalDomPath_index_num, navigateOnDemand_index]
        have hg : (pre ++ encodeTokensAt k (.num s) ++ rest)[pre.length]? =
            some ⟨k, k + s.toList.length, .scalar s.toList⟩ := by
          simp only [encodeTokensAt]
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
        rw [arrayElementAt_nonArr hg (Or.inr (Or.inr ⟨s.toList, rfl⟩))]
      | str s =>
        rw [evalDomPath_index_str, navigateOnDemand_index]
        have hg : (pre ++ encodeTokensAt k (.str s) ++ rest)[pre.length]? =
            some ⟨k, k + (serializeString s).length, .str (escapeChars s.toList)⟩ := by
          simp only [encodeTokensAt]
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
        rw [arrayElementAt_nonArr hg (Or.inr (Or.inl ⟨escapeChars s.toList, rfl⟩))]
      | obj fs =>
        rw [evalDomPath_index_obj, navigateOnDemand_index]
        have hg : (pre ++ encodeTokensAt k (.obj fs) ++ rest)[pre.length]? =
            some ⟨k, k + 1, .lbrace⟩ := by
          simp only [encodeTokensAt]
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
        rw [arrayElementAt_nonArr hg (Or.inl rfl)]
      | arr xs =>
        let tOpen : IndexedToken := ⟨k, k + 1, .lbrack⟩
        let tClose : IndexedToken :=
          ⟨k + 1 + (serializeArrayElems xs).length, k + 2 + (serializeArrayElems xs).length,
            .rbrack⟩
        let toks := pre ++ encodeTokensAt k (.arr xs) ++ rest
        have htoks : toks = (pre ++ [tOpen]) ++ encodeArrayTokensAt (k + 1) xs ++ tClose :: rest :=
          by simp [toks, encodeTokensAt, tOpen, tClose, List.append_assoc]
        have hlen1 : (pre ++ [tOpen]).length = pre.length + 1 := by simp
        have hArr : arrayElementAt toks ⟨pre.length, d⟩ idx =
            skipArrayPrefix ((pre ++ [tOpen]) ++ encodeArrayTokensAt (k + 1) xs ++ tClose :: rest)
              idx ⟨(pre ++ [tOpen]).length, d + 1⟩ := by
          have hget : toks[pre.length]? = some tOpen := by
            rw [htoks, List.append_assoc, List.append_assoc,
              List.getElem?_append_right (Nat.le_refl _)]
            simp
          rw [arrayElementAt_lbrack hget rfl, hlen1, ← htoks]
        have hskip := skipArrayPrefix_encodeArray idx xs (k + 1) (d + 1) (pre ++ [tOpen]) rest
          tClose rfl
        rw [evalDomPath_index_arr]
        cases hget : xs[idx]? with
        | none =>
          rw [hget] at hskip
          dsimp only
          change navigateOnDemand toks ⟨pre.length, d⟩ (.index idx :: tl) = _
          rw [navigateOnDemand_index, hArr, hskip]
        | some child =>
          rw [hget] at hskip
          obtain ⟨mPre, mPost, kc, cPre1, cPost1, hSplit1, hcSplit1, hcLen1, hRes1⟩ := hskip
          have hStep : navigateOnDemand toks ⟨pre.length, d⟩ (.index idx :: tl) =
              navigateOnDemand ((pre ++ [tOpen] ++ mPre) ++ encodeTokensAt kc child ++ mPost)
                ⟨(pre ++ [tOpen] ++ mPre).length, d + 1⟩ tl := by
            rw [navigateOnDemand_index, hArr, hRes1]
            have htoks2 : toks = (pre ++ [tOpen] ++ mPre) ++ encodeTokensAt kc child ++ mPost := by
              rw [htoks, List.append_assoc (pre ++ [tOpen]), hSplit1]
              simp [List.append_assoc]
            have hlen2 : (pre ++ [tOpen] ++ mPre).length = (pre ++ [tOpen]).length + mPre.length :=
              by simp; omega
            rw [← htoks2, hlen2]
          dsimp only
          have hih := ih child kc (d + 1) (pre ++ [tOpen] ++ mPre) mPost
          cases heval : evalDomPath tl child with
          | error e =>
            rw [heval] at hih
            change navigateOnDemand toks ⟨pre.length, d⟩ (.index idx :: tl) = .error e
            rw [hStep, hih]
          | ok target =>
            rw [heval] at hih
            obtain ⟨mPre2, mPost2, kt, cPre2, cPost2, hSplit2, hcSplit2, hcLen2, hRes2⟩ := hih
            refine ⟨tOpen :: (mPre ++ mPre2), mPost2, kt,
              '[' :: (cPre1 ++ cPre2), cPost2 ++ cPost1 ++ [']'], ?_, ?_, ?_, ?_⟩
            · simp only [encodeTokensAt, List.cons_append, List.append_assoc]
              change tOpen :: (encodeArrayTokensAt (k + 1) xs ++ tClose :: rest) = _
              rw [hSplit1, List.append_assoc, hSplit2]
              simp [List.append_assoc]
            · simp only [serialize, hcSplit1, hcSplit2, List.cons_append, List.append_assoc]
            · simp only [List.length_cons, List.length_append]
              omega
            · change navigateOnDemand toks ⟨pre.length, d⟩ (.index idx :: tl) = _
              rw [hStep, hRes2]
              simp only [List.length_append, List.length_cons, List.length_nil]
              congr 2 <;> omega
    | field key =>
      cases v with
      | null =>
        rw [evalDomPath_field_null, navigateOnDemand_field]
        have hg : (pre ++ encodeTokensAt k .null ++ rest)[pre.length]? =
            some ⟨k, k + 4, .scalar ['n', 'u', 'l', 'l']⟩ := by
          simp only [encodeTokensAt]
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
        rw [enterObject_nonObj hg (Or.inr (Or.inr ⟨['n', 'u', 'l', 'l'], rfl⟩))]
      | bool b =>
        rw [evalDomPath_field_bool, navigateOnDemand_field]
        cases b with
        | true =>
          have hg : (pre ++ encodeTokensAt k (.bool true) ++ rest)[pre.length]? =
              some ⟨k, k + 4, .scalar ['t', 'r', 'u', 'e']⟩ := by
            simp only [encodeTokensAt]
            rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
          rw [enterObject_nonObj hg (Or.inr (Or.inr ⟨['t', 'r', 'u', 'e'], rfl⟩))]
        | false =>
          have hg : (pre ++ encodeTokensAt k (.bool false) ++ rest)[pre.length]? =
              some ⟨k, k + 5, .scalar ['f', 'a', 'l', 's', 'e']⟩ := by
            simp only [encodeTokensAt]
            rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
          rw [enterObject_nonObj hg (Or.inr (Or.inr ⟨['f', 'a', 'l', 's', 'e'], rfl⟩))]
      | num s =>
        rw [evalDomPath_field_num, navigateOnDemand_field]
        have hg : (pre ++ encodeTokensAt k (.num s) ++ rest)[pre.length]? =
            some ⟨k, k + s.toList.length, .scalar s.toList⟩ := by
          simp only [encodeTokensAt]
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
        rw [enterObject_nonObj hg (Or.inr (Or.inr ⟨s.toList, rfl⟩))]
      | str s =>
        rw [evalDomPath_field_str, navigateOnDemand_field]
        have hg : (pre ++ encodeTokensAt k (.str s) ++ rest)[pre.length]? =
            some ⟨k, k + (serializeString s).length, .str (escapeChars s.toList)⟩ := by
          simp only [encodeTokensAt]
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
        rw [enterObject_nonObj hg (Or.inr (Or.inl ⟨escapeChars s.toList, rfl⟩))]
      | arr xs =>
        rw [evalDomPath_field_arr, navigateOnDemand_field]
        have hg : (pre ++ encodeTokensAt k (.arr xs) ++ rest)[pre.length]? =
            some ⟨k, k + 1, .lbrack⟩ := by
          simp only [encodeTokensAt]
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
        rw [enterObject_nonObj hg (Or.inl rfl)]
      | obj fs =>
        let tOpen : IndexedToken := ⟨k, k + 1, .lbrace⟩
        let toks := pre ++ encodeTokensAt k (.obj fs) ++ rest
        have hEnter : enterObject toks ⟨pre.length, d⟩ =
            .ok ⟨pre.length, d, fieldCursorPos pre.length k fs 0⟩ := by
          have hget : toks[pre.length]? = some tOpen := by
            simp only [toks, encodeTokensAt, tOpen]
            rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
            simp
          rw [enterObject_lbrace hget rfl, fieldCursorPos_zero]
        have hfind := findFieldCircular_cyclic_correct fs k d 0 (Nat.zero_le _) key pre rest
        simp only [List.drop_zero, List.take_zero, List.append_nil] at hfind
        rw [evalDomPath_field_obj]
        cases hlook : fs.lookup key with
        | none =>
          rw [hlook] at hfind
          dsimp only
          change navigateOnDemand toks ⟨pre.length, d⟩ (.field key :: tl) = _
          rw [navigateOnDemand_field, hEnter]
          dsimp only
          rw [hfind]
        | some child =>
          rw [hlook] at hfind
          obtain ⟨out, mPre, mPost, kc, cPre1, cPost1, hFindRes, hDepth, _, hSplit1, hcSplit1,
            hcLen1, hPos, _, _⟩ := hfind
          have hStep : navigateOnDemand toks ⟨pre.length, d⟩ (.field key :: tl) =
              navigateOnDemand ((pre ++ mPre) ++ encodeTokensAt kc child ++ mPost)
                ⟨(pre ++ mPre).length, d + 1⟩ tl := by
            rw [navigateOnDemand_field, hEnter]
            dsimp only
            rw [hFindRes]
            dsimp only
            have htoks2 : toks = (pre ++ mPre) ++ encodeTokensAt kc child ++ mPost := by
              simp only [toks]
              rw [List.append_assoc pre, hSplit1]
              simp [List.append_assoc]
            have hcur : out.valCursor = ⟨(pre ++ mPre).length, d + 1⟩ := by
              cases hvc : out.valCursor with
              | mk p dp =>
                simp only [hvc] at hPos hDepth
                simp only [List.length_append, hPos, hDepth]
            rw [← htoks2, hcur]
          dsimp only
          have hih := ih child kc (d + 1) (pre ++ mPre) mPost
          cases heval : evalDomPath tl child with
          | error e =>
            rw [heval] at hih
            change navigateOnDemand toks ⟨pre.length, d⟩ (.field key :: tl) = .error e
            rw [hStep, hih]
          | ok target =>
            rw [heval] at hih
            obtain ⟨mPre2, mPost2, kt, cPre2, cPost2, hSplit2, hcSplit2, hcLen2, hRes2⟩ := hih
            refine ⟨mPre ++ mPre2, mPost2, kt, cPre1 ++ cPre2, cPost2 ++ cPost1, ?_, ?_, ?_, ?_⟩
            · rw [hSplit1, List.append_assoc, hSplit2]
              simp [List.append_assoc]
            · rw [hcSplit1, hcSplit2]
              simp [List.append_assoc]
            · simp only [List.length_append]
              omega
            · change navigateOnDemand toks ⟨pre.length, d⟩ (.field key :: tl) = _
              rw [hStep, hRes2]
              simp only [List.length_append, List.length_cons]
              congr 2 <;> omega

/-- Token-level DOM / On-Demand equivalence: on the Stage-1 token stream of any well-formed JSON
value `v`, lazy On-Demand path evaluation `evalOnDemandPath path (encodeTokensAt 0 v)` produces
the exact same result (both on hit and on every error case) as `evalDomPath path v`. -/
theorem evalOnDemandPath_encodeTokens (v : JsonValue) (hv : WellFormedJson v) (path : JsonPath) :
    evalOnDemandPath path (encodeTokensAt 0 v) = evalDomPath path v := by
  have hnav := navigateOnDemand_encodeTokens v path 0 1 [] []
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at hnav
  cases heval : evalDomPath path v with
  | error e =>
    rw [heval] at hnav
    exact evalOnDemandPath_of_navigate_error hnav
  | ok target =>
    rw [heval] at hnav
    obtain ⟨mPre, mPost, kt, _, _, hSplit, _, _, hRes⟩ := hnav
    rw [evalOnDemandPath_of_navigate_ok hRes]
    have htWF : WellFormedJson target := wellFormed_of_evalDomPath hv heval
    rw [hSplit]
    exact parseValueAt_encodeTokens target htWF kt mPre mPost

/-- End-to-end character-level semantic equivalence (`main.tex:359-424, 466-537`): running the full
On-Demand JSON pipeline `evalOnDemandDoc path (serialize v)` on any well-formed JSON document
agrees identically with direct DOM evaluation `evalDomPath path v`. -/
theorem evalOnDemandDoc_eq_evalDomPath (v : JsonValue) (hv : WellFormedJson v) (path : JsonPath) :
    evalOnDemandDoc path (serialize v) = evalDomPath path v := by
  rw [evalOnDemandDoc_of_tokenize_some (tokenizeIndexed_serialize v hv)]
  exact evalOnDemandPath_encodeTokens v hv path

/-- Headline equivalence between the eager DOM query pipeline and the lazy On-Demand query
pipeline: on every serialized well-formed JSON document and every query path `path`, On-Demand
evaluation returns the exact same `Except JsonError JsonValue` outcome as parsing the full DOM tree
and querying it. -/
theorem evalOnDemandDoc_eq_parseAndQueryDom (v : JsonValue) (hv : WellFormedJson v)
    (path : JsonPath) :
    evalOnDemandDoc path (serialize v) = parseAndQueryDom path (serialize v) := by
  rw [evalOnDemandDoc_eq_evalDomPath v hv path, parseAndQueryDom_serialize v hv path]

/-- Zero-copy `raw_json` / `raw_json_token` soundness theorem (`main.tex:533-537`): for any
well-formed JSON document `v` and any query `path`, `rawJsonAtPath path (serialize v)` returns
`.ok (serialize target)` whenever `evalDomPath path v = .ok target` (and the same error otherwise)
without parsing or allocating a DOM representation of the target value. -/
theorem rawJsonAtPath_serialize (v : JsonValue) (hv : WellFormedJson v) (path : JsonPath) :
    rawJsonAtPath path (serialize v) =
      match evalDomPath path v with
      | .ok target => .ok (serialize target)
      | .error e => .error e := by
  unfold rawJsonAtPath
  rw [tokenizeIndexed_serialize v hv]
  dsimp only
  have hnav := navigateOnDemand_encodeTokens v path 0 1 [] []
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at hnav
  cases heval : evalDomPath path v with
  | error e =>
    rw [heval] at hnav
    rw [hnav]
  | ok target =>
    rw [heval] at hnav
    obtain ⟨mPre, mPost, kt, cPre, cPost, hSplit, hcSplit, hcLen, hRes⟩ := hnav
    rw [hRes]
    dsimp only
    subst hcLen
    rw [hcSplit, hSplit, rawJsonSlice_encodeTokens target cPre cPost mPre mPost]

/-! ### Lazy Partial Validation Separation (`main.tex:493-498, 652`) -/

/-- Strict semantic separation between eager DOM parsing and lazy On-Demand parsing
(`main.tex:493-498, 652`): given any well-formed JSON value `v₀` followed by a malformed scalar
token `badRaw` (with `parseScalar badRaw = .error e`) inside an array `[v₀, badRaw]`:
1. Eager `parseDom` rejects the entire document with `.error e`;
2. On-Demand `evalOnDemandPath [.index 0]` succeeds with `.ok v₀`, never validating `badRaw`;
3. On-Demand `evalOnDemandPath [.index 1]` detects the error and returns `.error e` when element `1`
   is actually queried. -/
theorem lazy_validation_separation (v₀ : JsonValue) (hv₀ : WellFormedJson v₀) (k : ℕ)
    (tOpen tComma tBad tClose : IndexedToken)
    (hOpen : tOpen.kind = .lbrack) (hComma : tComma.kind = .comma)
    (badRaw : List Char) (hBad : tBad.kind = .scalar badRaw)
    (e : JsonError) (he : parseScalar badRaw = .error e) :
    let toks := tOpen :: (encodeTokensAt k v₀ ++ [tComma, tBad, tClose])
    parseDom toks = .error e ∧
    evalOnDemandPath [.index 0] toks = .ok v₀ ∧
    evalOnDemandPath [.index 1] toks = .error e := by
  let toks := tOpen :: (encodeTokensAt k v₀ ++ [tComma, tBad, tClose])
  have hdom : parseDom toks = .error e :=
    parseDom_rejects_invalid_second_elem v₀ hv₀ k tOpen tComma tBad tClose hOpen hComma badRaw
      hBad e he
  have hpos := encodeTokensAt_pos_length k v₀
  have hhd : ∃ t0 ts0, encodeTokensAt k v₀ = t0 :: ts0 ∧ t0.kind ≠ .rbrack := by
    cases hx : encodeTokensAt k v₀ with
    | nil => simp [hx] at hpos
    | cons t0 ts0 => exact ⟨t0, ts0, rfl, encodeTokensAt_head_ne_rbrack_ond k v₀ t0 ts0 hx⟩
  obtain ⟨t0, ts0, hcons, hne⟩ := hhd
  have htoksEq : toks = [tOpen] ++ encodeTokensAt k v₀ ++ [tComma, tBad, tClose] := by
    simp [toks]
  have hget0 : toks[0]? = some tOpen := rfl
  have hget1 : toks[1]? = some t0 := by
    simp only [toks, hcons, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have h0 : evalOnDemandPath [.index 0] toks = .ok v₀ := by
    have hnav0 : navigateOnDemand toks ⟨0, 1⟩ [.index 0] = .ok ⟨1, 2⟩ := by
      rw [navigateOnDemand_index, arrayElementAt_lbrack hget0 hOpen,
        skipArrayPrefix_zero_of_ne_rbrack hget1 hne]
      dsimp only
      exact navigateOnDemand_nil toks ⟨1, 2⟩
    rw [evalOnDemandPath_of_navigate_ok hnav0, htoksEq]
    exact parseValueAt_encodeTokens v₀ hv₀ k [tOpen] [tComma, tBad, tClose]
  have h1 : evalOnDemandPath [.index 1] toks = .error e := by
    have hskip : skipValue toks ⟨1, 2⟩ = some ⟨1 + (encodeTokensAt k v₀).length, 2⟩ := by
      rw [htoksEq]
      exact skipValue_encodeTokens v₀ k [tOpen] [tComma, tBad, tClose] 2
    have hgetCom : toks[1 + (encodeTokensAt k v₀).length]? = some tComma := by
      rw [htoksEq]
      have hlen : ([tOpen] ++ encodeTokensAt k v₀).length = 1 + (encodeTokensAt k v₀).length := by
        simp; omega
      rw [← hlen, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hgetBad : toks[1 + (encodeTokensAt k v₀).length + 1]? = some tBad := by
      have htoks2 : toks = ([tOpen] ++ encodeTokensAt k v₀ ++ [tComma]) ++ [tBad, tClose] := by
        simp [toks, List.append_assoc]
      have hlen : ([tOpen] ++ encodeTokensAt k v₀ ++ [tComma]).length =
          1 + (encodeTokensAt k v₀).length + 1 := by
        simp only [List.length_append, List.length_singleton]
      rw [htoks2, ← hlen, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hbadNe : tBad.kind ≠ .rbrack := by rw [hBad]; simp
    have hnav : navigateOnDemand toks ⟨0, 1⟩ [.index 1] =
        .ok ⟨1 + (encodeTokensAt k v₀).length + 1, 2⟩ := by
      rw [navigateOnDemand_index, arrayElementAt_lbrack hget0 hOpen,
        skipArrayPrefix_succ_of_comma hget1 hne hskip hgetCom hComma,
        skipArrayPrefix_zero_of_ne_rbrack hgetBad hbadNe]
      dsimp only
      exact navigateOnDemand_nil toks ⟨1 + (encodeTokensAt k v₀).length + 1, 2⟩
    have hdrop : toks.drop (1 + (encodeTokensAt k v₀).length + 1) = [tBad, tClose] := by
      have htoks2 : toks = ([tOpen] ++ encodeTokensAt k v₀ ++ [tComma]) ++ [tBad, tClose] := by
        simp [toks, List.append_assoc]
      have hlen : ([tOpen] ++ encodeTokensAt k v₀ ++ [tComma]).length =
          1 + (encodeTokensAt k v₀).length + 1 := by
        simp only [List.length_append, List.length_singleton]
      rw [htoks2, ← hlen, List.drop_left]
    rw [evalOnDemandPath_of_navigate_ok hnav]
    exact parseValueAt_scalar_error hdrop hBad he
  exact ⟨hdom, h0, h1⟩

/-! ### In-Order Sequential Lookup Optimality (`main.tex:518-522`) -/

private theorem firstKeyIndex_of_nodup_getElem? {fs : List (String × JsonValue)}
    (hnd : (fs.map Prod.fst).Nodup) {i : ℕ} {key : String} {val : JsonValue}
    (hget : fs[i]? = some (key, val)) :
    firstKeyIndex key fs = some i := by
  induction fs generalizing i with
  | nil => simp at hget
  | cons kv tl ih =>
    cases kv with
    | mk k w =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
        rcases hget with ⟨rfl, rfl⟩
        exact firstKeyIndex_cons_eq k w tl
      | succ m =>
        simp only [List.getElem?_cons_succ] at hget
        have hmem : (key, val) ∈ tl := List.mem_of_getElem? hget
        have hne : k ≠ key := by
          intro hEq
          subst hEq
          exact hnd.1 ⟨(k, val), hmem, rfl⟩
        rw [firstKeyIndex_cons_ne hne w tl, ih hnd.2 hget]
        rfl

private theorem lookup_eq_some_iff_mem_of_nodup {l : List (String × JsonValue)}
    (hl : (l.map Prod.fst).Nodup) (key : String) (w : JsonValue) :
    l.lookup key = some w ↔ (key, w) ∈ l := by
  induction l with
  | nil => simp [List.lookup]
  | cons kv' tl' ih' =>
    cases kv' with
    | mk k' w' =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hl
      by_cases hk' : key = k'
      · subst hk'
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq, List.mem_cons,
          Prod.mk.injEq, true_and]
        constructor
        · intro h; exact Or.inl h.symm
        · rintro (rfl | hm)
          · rfl
          · exact absurd ⟨(key, w), hm, rfl⟩ hl.1
      · have hb : (key == k') = false := Bool.eq_false_iff.mpr (by simpa using hk')
        simp only [List.lookup, hb, List.mem_cons, Prod.mk.injEq, hk', false_and, false_or]
        exact ih' hl.2

/-- Single-step in-order key lookup theorem (`main.tex:518-522`): when an object `obj fs` has unique
keys and field `(key, val)` sits at index `i` with `start ≤ i < fs.length`, calling
`findFieldCircular` from field cursor `start` succeeds with **zero wrap-arounds**, performs exactly
`i - start + 1` key comparisons, lands at depth `d + 1` on `val`'s exact encoded tokens, and
advances the handle to exact field boundary `i + 1`. -/
theorem findFieldCircular_inOrder_step (fs : List (String × JsonValue))
    (hnd : (fs.map Prod.fst).Nodup) (k d start i : ℕ)
    (hstart : start ≤ i) (hi : i < fs.length) {key : String} {val : JsonValue}
    (hget : fs[i]? = some (key, val)) (pre rest : List IndexedToken) :
    let toks := pre ++ encodeTokensAt k (.obj fs) ++ rest
    let h : ObjectHandle := ⟨pre.length, d, fieldCursorPos pre.length k fs start⟩
    ∃ (out : FieldLookupOutcome) (midPre midPost : List IndexedToken) (kv : ℕ),
      findFieldCircular toks h key = .ok out ∧
      out.wrapped = false ∧
      out.fieldsScanned = i - start + 1 ∧
      out.nextHandle = ⟨pre.length, d, fieldCursorPos pre.length k fs (i + 1)⟩ ∧
      out.valCursor.depth = d + 1 ∧
      encodeTokensAt k (.obj fs) ++ rest = midPre ++ encodeTokensAt kv val ++ midPost ∧
      out.valCursor.pos = pre.length + midPre.length := by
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
    have hidx : firstKeyIndex key fs = some i := firstKeyIndex_of_nodup_getElem? hnd hget
    have htoks :
        toks = (pre ++ [tOpen]) ++ encodeObjectTokensAt (k + 1) fs ++ tClose :: rest := by
      simp [toks, encodeTokensAt, tOpen, tClose, List.append_assoc]
    have hlen1 : (pre ++ [tOpen]).length = pre.length + 1 := by simp
    have hscan := scanObjectLinear_encodeSegment fs (k + 1) d key (pre ++ [tOpen]) rest tClose
      none (Or.inl ⟨rfl, rfl⟩) (by intro s hs; cases hs) (fuel := fuel) (steps := 0) hfuelLen
    rw [← htoks, hlen1, hidx] at hscan
    obtain ⟨v, midPre, midPost, kv, nextP, _, _, hlook, hsplit, _, _, htakeLen, hnext, hres⟩ :=
      hscan
    have hveq : v = val := by
      have h1 := (lookup_eq_some_iff_mem_of_nodup hnd key val).mpr (List.mem_of_getElem? hget)
      rw [hlook] at h1
      exact Option.some.inj h1
    subst hveq
    have hnextEq : nextP = fieldCursorPos pre.length k fs (i + 1) := by
      rw [hnext]
      have hne0 : i + 1 ≠ 0 := Nat.succ_ne_zero i
      by_cases hlt : i + 1 < fs.length
      · rw [fieldCursorPos_of_lt hne0 hlt]
        simp only [hlt, ↓reduceIte]
        omega
      · rw [fieldCursorPos_of_ge hne0 hlt]
        have hnc : (tClose.kind == .comma) = false := by simp [tClose]
        simp only [hlt, hnc, Bool.false_eq_true, ↓reduceIte]
    have hres' : scanObjectLinear toks key d none (toks.length + 1)
        (fieldCursorPos pre.length k fs 0) 0 =
        .ok (.inl (⟨pre.length + 1 + midPre.length, d + 1⟩, nextP, i + 1)) := by
      rw [fieldCursorPos_zero]
      simpa only [Nat.zero_add] using hres
    refine ⟨⟨⟨pre.length + 1 + midPre.length, d + 1⟩, ⟨pre.length, d, nextP⟩, i + 1, false⟩,
      tOpen :: midPre, midPost, kv,
      findFieldCircular_of_pass1_ok hres', rfl, by simp, by simp [hnextEq], rfl, ?_, by simp; omega⟩
    simp only [encodeTokensAt, List.cons_append, List.append_assoc]
    change tOpen :: (encodeObjectTokensAt (k + 1) fs ++ tClose :: rest) = _
    rw [hsplit]
    simp [List.append_assoc]
  · have hlt : start < fs.length := by omega
    let pref := fs.take start
    let suff := fs.drop start
    have hpNe : pref ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp only [pref, List.length_take, List.length_nil] at hlen
      omega
    have hsNe : suff ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp only [suff, List.length_drop, List.length_nil] at hlen
      omega
    have hfsEq : pref ++ suff = fs := List.take_append_drop start fs
    have hsplitObj := encodeObjectTokensAt_append (k + 1) hpNe hsNe
    rw [hfsEq] at hsplitObj
    let tCom : IndexedToken :=
      ⟨k + 1 + (serializeObjectFields pref).length,
        k + 1 + (serializeObjectFields pref).length + 1, .comma⟩
    let kSuff := k + 1 + (serializeObjectFields pref).length + 1
    let prefToks := encodeObjectTokensAt (k + 1) pref
    let suffToks := encodeObjectTokensAt kSuff suff
    have hcurPos : fieldCursorPos pre.length k fs start =
        pre.length + 1 + prefToks.length + 1 := fieldCursorPos_of_lt hs0 hlt
    have hndSuff : (suff.map Prod.fst).Nodup := by
      have h1 : (pref.map Prod.fst ++ suff.map Prod.fst).Nodup := by
        rw [← List.map_append, hfsEq]
        exact hnd
      exact (List.nodup_append.mp h1).2.1
    have hgetSuff : suff[i - start]? = some (key, val) := by
      simp only [suff, List.getElem?_drop]
      have hadd : start + (i - start) = i := by omega
      rw [hadd]
      exact hget
    have hidxSuff : firstKeyIndex key suff = some (i - start) :=
      firstKeyIndex_of_nodup_getElem? hndSuff hgetSuff
    let preSuff := pre ++ [tOpen] ++ prefToks ++ [tCom]
    have hlenPreSuff : preSuff.length = pre.length + 1 + prefToks.length + 1 := by
      simp only [preSuff, List.length_append, List.length_singleton]
    have htoksSuff : toks = preSuff ++ suffToks ++ tClose :: rest := by
      simp only [toks, encodeTokensAt, hsplitObj, preSuff, tOpen, tClose, tCom, prefToks, suffToks,
        kSuff, List.cons_append, List.append_assoc]
      simp
    have hfuelSuff : suff.length + 1 ≤ fuel := by
      have : suff.length ≤ fs.length := by simp [suff]
      omega
    have hscan1 := scanObjectLinear_encodeSegment suff kSuff d key preSuff rest tClose none
      (Or.inl ⟨rfl, rfl⟩) (by intro s hs; cases hs) (fuel := fuel) (steps := 0) hfuelSuff
    rw [← htoksSuff, hlenPreSuff, hidxSuff] at hscan1
    obtain ⟨v, midPre, midPost, kv, nextP, _, _, hlook1, hsplit1, _, _, htakeLen1, hnext1, hres1⟩ :=
      hscan1
    have hveq : v = val := by
      have h1 :=
        (lookup_eq_some_iff_mem_of_nodup hndSuff key val).mpr (List.mem_of_getElem? hgetSuff)
      rw [hlook1] at h1
      exact Option.some.inj h1
    subst hveq
    have hnextEq : nextP = fieldCursorPos pre.length k fs (i + 1) := by
      rw [hnext1]
      have hsuffLen : suff.length = fs.length - start := List.length_drop
      have hne0 : i + 1 ≠ 0 := Nat.succ_ne_zero i
      by_cases hlt' : i + 1 < fs.length
      · have hltS : i - start + 1 < suff.length := by omega
        rw [fieldCursorPos_of_lt hne0 hlt']
        simp only [hltS, ↓reduceIte]
        have htakeNe : suff.take (i - start + 1) ≠ [] := by
          intro h
          have hl := congrArg List.length h
          simp only [List.length_take, List.length_nil] at hl
          omega
        have htakeEq : pref ++ suff.take (i - start + 1) = fs.take (i + 1) := by
          have h1 : (pref ++ suff).take (i + 1) = pref ++ suff.take (i + 1 - pref.length) := by
            rw [List.take_append]
            have hpLen : pref.length = start := by simp only [pref, List.length_take]; omega
            have htk : pref.take (i + 1) = pref := List.take_of_length_le (by omega)
            rw [htk]
          rw [hfsEq] at h1
          have hpLen : pref.length = start := by simp only [pref, List.length_take]; omega
          have hsub : i + 1 - pref.length = i - start + 1 := by omega
          rw [hsub] at h1
          exact h1.symm
        have happ := encodeObjectTokensAt_append (k + 1) hpNe htakeNe
        rw [htakeEq] at happ
        have hlenApp :
            (encodeObjectTokensAt (k + 1) (fs.take (i + 1))).length =
              prefToks.length + 1 +
                (encodeObjectTokensAt kSuff (suff.take (i - start + 1))).length := by
          rw [happ]
          simp only [prefToks, kSuff, List.length_append, List.length_cons]
          omega
        omega
      · have hltS : ¬ (i - start + 1 < suff.length) := by omega
        have hnc : (tClose.kind == .comma) = false := by simp [tClose]
        rw [fieldCursorPos_of_ge hne0 hlt']
        simp only [hltS, hnc, Bool.false_eq_true, ↓reduceIte]
        have hlenAll :
            (encodeObjectTokensAt (k + 1) fs).length =
              prefToks.length + 1 + suffToks.length := by
          rw [hsplitObj]
          simp only [prefToks, suffToks, kSuff, List.length_append, List.length_cons]
          omega
        change pre.length + 1 + prefToks.length + 1 + suffToks.length = _
        omega
    have hres1' : scanObjectLinear toks key d none (toks.length + 1)
        (fieldCursorPos pre.length k fs start) 0 =
        .ok (.inl (⟨pre.length + 1 + prefToks.length + 1 + midPre.length, d + 1⟩, nextP,
          i - start + 1)) := by
      rw [hcurPos]
      simpa only [Nat.zero_add] using hres1
    refine ⟨⟨⟨pre.length + 1 + prefToks.length + 1 + midPre.length, d + 1⟩,
        ⟨pre.length, d, nextP⟩, i - start + 1, false⟩,
      tOpen :: (prefToks ++ tCom :: midPre), midPost, kv,
      findFieldCircular_of_pass1_ok hres1', rfl, rfl, by simp [hnextEq], rfl, ?_, by simp; omega⟩
    simp only [encodeTokensAt, hsplitObj, List.cons_append, List.append_assoc]
    change tOpen :: (prefToks ++ tCom :: (suffToks ++ tClose :: rest)) = _
    rw [hsplit1]
    simp [List.append_assoc]

/-- Sequential in-order object lookup theorem (`main.tex:416-423, 518-522, 593-615`): querying a
strictly increasing subsequence of field indices `queries` on a well-formed object `obj fs` with
unique keys from starting field cursor `start`:
1. Succeeds with **zero wrap-arounds** (`wraps = 0`);
2. Performs at most `fs.length - start` total key comparisons across all lookups (single linear
   pass over the object);
3. Returns value cursors at exact depth `d + 1` that each materialize via `parseValueAt` to the
   exact corresponding field value. -/
theorem findFieldsSequential_inOrder (fs : List (String × JsonValue))
    (hnd : (fs.map Prod.fst).Nodup) (hfs : WellFormedJsonFields fs) (k d start : ℕ)
    (queries : List (ℕ × String × JsonValue))
    (hMem : ∀ q ∈ queries, fs[q.1]? = some (q.2.1, q.2.2))
    (hOrd : (queries.map Prod.fst).Pairwise (· < ·))
    (hStart : ∀ q ∈ queries, start ≤ q.1)
    (pre rest : List IndexedToken) :
    let toks := pre ++ encodeTokensAt k (.obj fs) ++ rest
    let h : ObjectHandle := ⟨pre.length, d, fieldCursorPos pre.length k fs start⟩
    ∃ (curs : List JsonCursor) (totalSteps : ℕ),
      findFieldsSequential toks h (queries.map (fun q ↦ q.2.1)) = .ok (curs, totalSteps, 0) ∧
      totalSteps ≤ fs.length - start ∧
      List.Forall₂ (fun c q ↦ c.depth = d + 1 ∧ parseValueAt toks c.pos = .ok q.2.2)
        curs queries := by
  induction queries generalizing start with
  | nil =>
    exact ⟨[], 0, findFieldsSequential_nil _ _, Nat.zero_le _, List.Forall₂.nil⟩
  | cons q qs ih =>
    rcases q with ⟨i, key, val⟩
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hOrd
    have hget : fs[i]? = some (key, val) := hMem (i, key, val) (List.mem_cons_self ..)
    have hi : i < fs.length := by
      by_contra hge
      have hnone : fs[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
      rw [hnone] at hget
      cases hget
    have hsi : start ≤ i := hStart (i, key, val) (List.mem_cons_self ..)
    obtain ⟨out, midPre, midPost, kv, hfind, hwrap, hsteps, hnextH, hdepth, hsplit, hpos⟩ :=
      findFieldCircular_inOrder_step fs hnd k d start i hsi hi hget pre rest
    have hMem' : ∀ q' ∈ qs, fs[q'.1]? = some (q'.2.1, q'.2.2) :=
      fun q' hq' ↦ hMem q' (List.mem_cons_of_mem _ hq')
    have hStart' : ∀ q' ∈ qs, i + 1 ≤ q'.1 := by
      intro q' hq'
      have hlt : i < q'.1 := hOrd.1 q'.1 ⟨q', hq', rfl⟩
      omega
    obtain ⟨curs', steps', hseq', hbound', hfor'⟩ := ih (i + 1) hMem' hOrd.2 hStart'
    refine ⟨out.valCursor :: curs', out.fieldsScanned + steps', ?_, ?_, ?_⟩
    · simp only [List.map_cons]
      rw [findFieldsSequential_cons_ok hfind (by rw [hnextH]; exact hseq')]
      simp only [hwrap, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    · omega
    · refine List.Forall₂.cons ⟨hdepth, ?_⟩ hfor'
      have hvalWF : WellFormedJson val :=
        (wellFormedJsonFields_iff.mp hfs) (key, val) (List.mem_of_getElem? hget)
      have htoksEq :
          pre ++ encodeTokensAt k (.obj fs) ++ rest =
            (pre ++ midPre) ++ encodeTokensAt kv val ++ midPost := by
        rw [List.append_assoc pre, hsplit]
        simp [List.append_assoc]
      have hposEq : out.valCursor.pos = (pre ++ midPre).length := by
        simp only [List.length_append, hpos]
      rw [htoksEq, hposEq]
      exact parseValueAt_encodeTokens val hvalWF kv (pre ++ midPre) midPost

/-! ### Cached Sub-Object Handle vs. Repeated Navigation (`main.tex:637-649`) -/

/-- Anti-pattern vs. cached-handle scan theorem (`main.tex:637-649`): if `outerFs` has unique keys
with `(subKey, .obj innerFs)` at field index `i` and `innerKeys` all exist in `innerFs` (with
unique keys), then:
1. Repeatedly navigating `o[subKey][k]` for each `k ∈ innerKeys` (`lookupSubobjectRepeated`)
   performs `innerKeys.length * (i + 1)` outer-object key comparisons;
2. Caching `ObjectHandle` for `subKey` (`lookupSubobjectCached`) performs only `i + 1` outer-object
   key comparisons — strictly fewer whenever `2 ≤ innerKeys.length` — while both methods resolve
   every key to the exact same value via `parseValueAt`. -/
theorem cached_subobject_fewer_outer_scans
    (outerFs innerFs : List (String × JsonValue))
    (hndOuter : (outerFs.map Prod.fst).Nodup)
    (hndInner : (innerFs.map Prod.fst).Nodup)
    (hInnerWF : WellFormedJsonFields innerFs)
    (k d i : ℕ) (hi : i < outerFs.length) (subKey : String)
    (hSub : outerFs[i]? = some (subKey, .obj innerFs))
    (innerKeys : List String)
    (hKeys : ∀ key ∈ innerKeys, (innerFs.lookup key).isSome = true)
    (pre rest : List IndexedToken) :
    let toks := pre ++ encodeTokensAt k (.obj outerFs) ++ rest
    let outerH : ObjectHandle := ⟨pre.length, d, fieldCursorPos pre.length k outerFs 0⟩
    ∃ (cursRep cursCached : List JsonCursor) (outerStepsRep outerStepsCached innerSteps
        innerWraps : ℕ),
      lookupSubobjectRepeated toks outerH subKey innerKeys = .ok (cursRep, outerStepsRep) ∧
      lookupSubobjectCached toks outerH subKey innerKeys =
        .ok (cursCached, outerStepsCached, innerSteps, innerWraps) ∧
      outerStepsRep = innerKeys.length * (i + 1) ∧
      outerStepsCached = i + 1 ∧
      (2 ≤ innerKeys.length → outerStepsCached < outerStepsRep) ∧
      List.Forall₂ (fun c₁ c₂ ↦ parseValueAt toks c₁.pos = parseValueAt toks c₂.pos)
        cursRep cursCached := by
  let toks := pre ++ encodeTokensAt k (.obj outerFs) ++ rest
  let outerH : ObjectHandle := ⟨pre.length, d, fieldCursorPos pre.length k outerFs 0⟩
  obtain ⟨outerOut, midPre, midPost, kv, hOuterFind, _, hOuterSteps, _, hOuterDepth, hOuterSplit,
    hOuterPos⟩ :=
    findFieldCircular_inOrder_step outerFs hndOuter k d 0 i (Nat.zero_le i) hi hSub pre rest
  have hOuterSteps' : outerOut.fieldsScanned = i + 1 := by omega
  have htoksInner : toks = (pre ++ midPre) ++ encodeTokensAt kv (.obj innerFs) ++ midPost := by
    simp only [toks]
    rw [List.append_assoc pre, hOuterSplit]
    simp [List.append_assoc]
  have hInnerCur : outerOut.valCursor = ⟨(pre ++ midPre).length, d + 1⟩ := by
    cases hvc : outerOut.valCursor with
    | mk p dp =>
      simp only [hvc] at hOuterPos hOuterDepth
      simp only [List.length_append, hOuterPos, hOuterDepth]
  have hEnterInner : enterObject toks outerOut.valCursor =
      .ok ⟨(pre ++ midPre).length, d + 1, fieldCursorPos (pre ++ midPre).length kv innerFs 0⟩ := by
    rw [hInnerCur, htoksInner]
    have hg :
        ((pre ++ midPre) ++ encodeTokensAt kv (.obj innerFs) ++ midPost)[(pre ++ midPre).length]? =
          some ⟨kv, kv + 1, .lbrace⟩ := by
      simp only [encodeTokensAt]
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
    rw [enterObject_lbrace hg rfl, fieldCursorPos_zero]
  have hInnerStep : ∀ (start : ℕ) (hstart : start ≤ innerFs.length) (key : String),
      (innerFs.lookup key).isSome = true →
      ∃ (out : FieldLookupOutcome) (v : JsonValue) (nextStart : ℕ),
        nextStart ≤ innerFs.length ∧
        innerFs.lookup key = some v ∧
        findFieldCircular toks
          ⟨(pre ++ midPre).length, d + 1, fieldCursorPos (pre ++ midPre).length kv innerFs start⟩
          key = .ok out ∧
        parseValueAt toks out.valCursor.pos = .ok v ∧
        out.nextHandle =
          ⟨(pre ++ midPre).length, d + 1,
            fieldCursorPos (pre ++ midPre).length kv innerFs nextStart⟩ := by
    intro start hstart key hSome
    cases hlook : innerFs.lookup key with
    | none => rw [hlook] at hSome; cases hSome
    | some v =>
      have hmemV : (key, v) ∈ innerFs :=
        (lookup_eq_some_iff_mem_of_nodup hndInner key v).mp hlook
      obtain ⟨j, hjLt, hjGet⟩ := List.getElem_of_mem hmemV
      have hjGet? : innerFs[j]? = some (key, v) := by
        rw [List.getElem?_eq_getElem hjLt, hjGet]
      have hvalWF : WellFormedJson v := (wellFormedJsonFields_iff.mp hInnerWF) (key, v) hmemV
      by_cases hle : start ≤ j
      · obtain ⟨out, mP, mPost', kv', hF, _, _, hNH, _, hSp, hPo⟩ :=
          findFieldCircular_inOrder_step innerFs hndInner kv (d + 1) start j hle hjLt hjGet?
            (pre ++ midPre) midPost
        rw [← htoksInner] at hF
        refine ⟨out, v, j + 1, by omega, rfl, hF, ?_, hNH⟩
        have htoksV : toks = (pre ++ midPre ++ mP) ++ encodeTokensAt kv' v ++ mPost' := by
          rw [htoksInner, List.append_assoc (pre ++ midPre), hSp]
          simp [List.append_assoc]
        have hposV : out.valCursor.pos = (pre ++ midPre ++ mP).length := by
          simp only [List.length_append, hPo]
        rw [htoksV, hposV]
        exact parseValueAt_encodeTokens v hvalWF kv' (pre ++ midPre ++ mP) mPost'
      · have hltJ : j < start := by omega
        have hstartPos : start ≠ 0 := by omega
        let preI := pre ++ midPre
        let tOpenI : IndexedToken := ⟨kv, kv + 1, .lbrace⟩
        let tCloseI : IndexedToken :=
          ⟨kv + 1 + (serializeObjectFields innerFs).length,
            kv + 2 + (serializeObjectFields innerFs).length, .rbrace⟩
        let fuel := toks.length + 1
        have hfuelLen : innerFs.length + 1 ≤ fuel := by
          have hge := encodeObjectTokensAt_length_ge (kv + 1) innerFs
          dsimp only [fuel]
          rw [htoksInner]
          simp only [encodeTokensAt, List.length_append, List.length_cons, List.length_nil]
          omega
        by_cases hstLt : start < innerFs.length
        · let pref := innerFs.take start
          let suff := innerFs.drop start
          have hpNe : pref ≠ [] := fun h ↦ by
            have := congrArg List.length h
            simp only [pref, List.length_take, List.length_nil] at this; omega
          have hsNe : suff ≠ [] := fun h ↦ by
            have := congrArg List.length h
            simp only [suff, List.length_drop, List.length_nil] at this; omega
          have hfsEq : pref ++ suff = innerFs := List.take_append_drop start innerFs
          have hsplitObj := encodeObjectTokensAt_append (kv + 1) hpNe hsNe
          rw [hfsEq] at hsplitObj
          let tComI : IndexedToken :=
            ⟨kv + 1 + (serializeObjectFields pref).length,
              kv + 1 + (serializeObjectFields pref).length + 1, .comma⟩
          let kSuff := kv + 1 + (serializeObjectFields pref).length + 1
          let prefToks := encodeObjectTokensAt (kv + 1) pref
          let suffToks := encodeObjectTokensAt kSuff suff
          have hcurPos : fieldCursorPos preI.length kv innerFs start =
              preI.length + 1 + prefToks.length + 1 := fieldCursorPos_of_lt hstartPos hstLt
          have hndSplit : (pref.map Prod.fst).Nodup ∧ (suff.map Prod.fst).Nodup ∧
              ∀ x ∈ pref.map Prod.fst, x ∉ suff.map Prod.fst := by
            have h1 : (pref.map Prod.fst ++ suff.map Prod.fst).Nodup := by
              rw [← List.map_append, hfsEq]
              exact hndInner
            have h2 := List.nodup_append.mp h1
            exact ⟨h2.1, h2.2.1, fun x hx hsx ↦ h2.2.2 x hx x hsx rfl⟩
          have hjPref : pref[j]? = some (key, v) := by
            simp only [pref, List.getElem?_take_of_lt hltJ]
            exact hjGet?
          have hkeyNotSuff : key ∉ suff.map Prod.fst :=
            hndSplit.2.2 key (List.mem_map.mpr ⟨(key, v), List.mem_of_getElem? hjPref, rfl⟩)
          have hidxSuffNone : firstKeyIndex key suff = none := by
            have hgen : ∀ (l : List (String × JsonValue)) (r : ℕ),
                firstKeyIndex key l = some r → ∃ w, l[r]? = some (key, w) := by
              intro l
              induction l with
              | nil => intro r hf; rw [firstKeyIndex_nil] at hf; cases hf
              | cons p ps ihs =>
                intro r hf
                cases p with
                | mk kp vp =>
                  by_cases hkp : kp = key
                  · subst hkp
                    rw [firstKeyIndex_cons_eq] at hf
                    injection hf with hr; subst hr
                    exact ⟨vp, rfl⟩
                  · rw [firstKeyIndex_cons_ne hkp vp ps, Option.map_eq_some_iff] at hf
                    obtain ⟨r', hr', rfl⟩ := hf
                    exact ihs r' hr'
            cases hf : firstKeyIndex key suff with
            | none => rfl
            | some r =>
              obtain ⟨w, hw⟩ := hgen suff r hf
              exact absurd (List.mem_map.mpr ⟨(key, w), List.mem_of_getElem? hw, rfl⟩) hkeyNotSuff
          have hidxPref : firstKeyIndex key pref = some j :=
            firstKeyIndex_of_nodup_getElem? hndSplit.1 hjPref
          let preSuff := preI ++ [tOpenI] ++ prefToks ++ [tComI]
          have hlenPreSuff : preSuff.length = preI.length + 1 + prefToks.length + 1 := by
            simp only [preSuff, List.length_append, List.length_singleton]
          have htoksSuff : toks = preSuff ++ suffToks ++ tCloseI :: midPost := by
            rw [htoksInner]
            simp only [encodeTokensAt, hsplitObj, preSuff, preI, tOpenI, tCloseI, tComI, prefToks,
              suffToks, kSuff, List.cons_append, List.append_assoc]
            simp
          have hfuelSuff : suff.length + 1 ≤ fuel := by
            have : suff.length ≤ innerFs.length := by simp [suff]
            omega
          have hscan1 := scanObjectLinear_encodeSegment suff kSuff (d + 1) key preSuff midPost
            tCloseI none (Or.inl ⟨rfl, rfl⟩) (by intro s hs; cases hs) (fuel := fuel) (steps := 0)
            hfuelSuff
          rw [← htoksSuff, hlenPreSuff, hidxSuffNone] at hscan1
          have htoksPref : toks =
              (preI ++ [tOpenI]) ++ prefToks ++ tComI :: (suffToks ++ tCloseI :: midPost) := by
            rw [htoksInner]
            simp only [encodeTokensAt, hsplitObj, preI, tOpenI, tCloseI, tComI, prefToks, suffToks,
              kSuff, List.cons_append, List.append_assoc]
            simp
          have hlenPre1 : (preI ++ [tOpenI]).length = preI.length + 1 := by simp
          have hfuelPref : pref.length + 1 ≤ fuel := by
            have : pref.length ≤ innerFs.length := by
              simp only [pref, List.length_take]; exact Nat.min_le_right _ _
            omega
          have hTerm2 : (tComI.kind = .rbrace ∧
                some (preI.length + 1 + prefToks.length + 1) = none) ∨
              (pref ≠ [] ∧ tComI.kind = .comma ∧
                some (preI.length + 1 + prefToks.length + 1) =
                  some ((preI ++ [tOpenI]).length + prefToks.length + 1)) :=
            Or.inr ⟨hpNe, rfl, by rw [hlenPre1]⟩
          have hStop2 : ∀ s, some (preI.length + 1 + prefToks.length + 1) = some s →
              (preI ++ [tOpenI]).length + prefToks.length < s := by
            intro s hs; cases hs; rw [hlenPre1]; omega
          have hscan2 := scanObjectLinear_encodeSegment pref (kv + 1) (d + 1) key
            (preI ++ [tOpenI]) (suffToks ++ tCloseI :: midPost) tComI
            (some (preI.length + 1 + prefToks.length + 1)) hTerm2 hStop2 (fuel := fuel) (steps := 0)
            hfuelPref
          rw [← htoksPref, hlenPre1, hidxPref] at hscan2
          obtain ⟨v2, mP2, mPost2, kv2, nextP2, _, _, hlook2, hsplit2, _, _, htakeLen2, hnext2,
            hres2⟩ := hscan2
          have hv2eq : v2 = v := by
            have h1 : (pref ++ suff).lookup key = some v := by rw [hfsEq]; exact hlook
            have h2 : ∀ l, l.lookup key = some v2 → (l ++ suff).lookup key = some v2 := by
              intro l hl
              induction l with
              | nil => simp [List.lookup] at hl
              | cons p ps ihp =>
                cases p with
                | mk kp vp =>
                  by_cases hkp : key = kp
                  · subst hkp; simpa [List.lookup] using hl
                  · have hb : (key == kp) = false := Bool.eq_false_iff.mpr (by simpa using hkp)
                    simp only [List.cons_append, List.lookup, hb] at hl ⊢
                    exact ihp hl
            rw [h2 pref hlook2] at h1
            exact Option.some.inj h1
          subst v2
          have hposPref : 1 ≤ prefToks.length := by
            have h1 := encodeObjectTokensAt_length_ge (kv + 1) pref
            have h2 : 1 ≤ pref.length := by simp only [pref, List.length_take]; omega
            change 1 ≤ (encodeObjectTokensAt (kv + 1) pref).length
            omega
          have hnextEq : nextP2 = fieldCursorPos preI.length kv innerFs (j + 1) := by
            rw [hnext2]
            have hjp1Lt : j + 1 < innerFs.length := by omega
            have hne0 : j + 1 ≠ 0 := Nat.succ_ne_zero j
            have hpLen : pref.length = start := by simp only [pref, List.length_take]; omega
            rw [fieldCursorPos_of_lt hne0 hjp1Lt]
            by_cases hjp1Pref : j + 1 < pref.length
            · simp only [hjp1Pref, ↓reduceIte]
              have htk : pref.take (j + 1) = innerFs.take (j + 1) := by
                simp only [pref, List.take_take]
                have hmin : min (j + 1) start = j + 1 := Nat.min_eq_left (by omega)
                rw [hmin]
              rw [htk] at htakeLen2
              omega
            · have hcomI : (tComI.kind == .comma) = true := by simp [tComI]
              simp only [hjp1Pref, hcomI, ↓reduceIte]
              have hjeq : j + 1 = start := by omega
              rw [hjeq]
          have hFindWrap :
              findFieldCircular toks
                ⟨preI.length, d + 1, fieldCursorPos preI.length kv innerFs start⟩ key =
                .ok ⟨⟨preI.length + 1 + mP2.length, d + 2⟩, ⟨preI.length, d + 1, nextP2⟩,
                  suff.length + (j + 1), true⟩ := by
            have hneC : fieldCursorPos preI.length kv innerFs start ≠ preI.length + 1 := by
              rw [hcurPos]; omega
            have h1' : scanObjectLinear toks key (d + 1) none (toks.length + 1)
                (fieldCursorPos preI.length kv innerFs start) 0 = .ok (.inr suff.length) := by
              rw [hcurPos]; simpa only [Nat.zero_add] using hscan1
            have h2' : scanObjectLinear toks key (d + 1)
                (some (fieldCursorPos preI.length kv innerFs start)) (toks.length + 1)
                (preI.length + 1) 0 =
                .ok (.inl (⟨preI.length + 1 + mP2.length, d + 2⟩, nextP2, j + 1)) := by
              rw [hcurPos]; simpa only [Nat.zero_add] using hres2
            exact findFieldCircular_of_pass1_miss_wrap_ok hneC h1' h2'
          refine ⟨⟨⟨preI.length + 1 + mP2.length, d + 2⟩, ⟨preI.length, d + 1, nextP2⟩,
              suff.length + (j + 1), true⟩, v, j + 1, by omega, rfl, hFindWrap, ?_,
            by simp [preI, hnextEq]⟩
          have htoksV : toks = (preI ++ [tOpenI] ++ mP2) ++ encodeTokensAt kv2 v ++ mPost2 := by
            rw [htoksPref, List.append_assoc (preI ++ [tOpenI]), hsplit2]
            simp [List.append_assoc]
          have hposV : preI.length + 1 + mP2.length = (preI ++ [tOpenI] ++ mP2).length := by
            simp only [List.length_append, List.length_singleton]
          rw [htoksV, hposV]
          exact parseValueAt_encodeTokens v hvalWF kv2 (preI ++ [tOpenI] ++ mP2) mPost2
        · have hstEq : start = innerFs.length := by omega
          subst hstEq
          have hcurPos : fieldCursorPos preI.length kv innerFs innerFs.length =
              preI.length + 1 + (encodeObjectTokensAt (kv + 1) innerFs).length :=
            fieldCursorPos_of_ge hstartPos hstLt
          have htoksI :
              toks = (preI ++ [tOpenI]) ++ encodeObjectTokensAt (kv + 1) innerFs ++
                tCloseI :: midPost := by
            rw [htoksInner]
            simp [encodeTokensAt, preI, tOpenI, tCloseI, List.append_assoc]
          have hlen1 : (preI ++ [tOpenI]).length = preI.length + 1 := by simp
          have hgetClose :
              toks[preI.length + 1 + (encodeObjectTokensAt (kv + 1) innerFs).length]? =
                some tCloseI := by
            have htoks2 :
                toks = (preI ++ [tOpenI] ++ encodeObjectTokensAt (kv + 1) innerFs) ++
                  tCloseI :: midPost := by
              rw [htoksI]
            have hlen2 : (preI ++ [tOpenI] ++ encodeObjectTokensAt (kv + 1) innerFs).length =
                preI.length + 1 + (encodeObjectTokensAt (kv + 1) innerFs).length := by
              simp only [List.length_append, List.length_singleton]
            rw [htoks2, ← hlen2, List.getElem?_append_right (Nat.le_refl _)]
            simp
          have hscan1 : scanObjectLinear toks key (d + 1) none (toks.length + 1)
              (preI.length + 1 + (encodeObjectTokensAt (kv + 1) innerFs).length) 0 =
              .ok (.inr 0) :=
            scanObjectLinear_at_rbrace hgetClose rfl
          have hposObj : 1 ≤ (encodeObjectTokensAt (kv + 1) innerFs).length := by
            have h1 := encodeObjectTokensAt_length_ge (kv + 1) innerFs
            omega
          have hscan2Stop :
              scanObjectLinear toks key (d + 1)
                (some (preI.length + 1 + (encodeObjectTokensAt (kv + 1) innerFs).length))
                (toks.length + 1) (preI.length + 1) 0 =
              scanObjectLinear toks key (d + 1) none (toks.length + 1) (preI.length + 1) 0 := by
            have h := scanObjectLinear_stopAt_end innerFs (kv + 1) (d + 1) key (preI ++ [tOpenI])
              midPost tCloseI rfl fuel 0 hfuelLen
            rw [← htoksI, hlen1] at h
            exact h
          have hidxAll : firstKeyIndex key innerFs = some j :=
            firstKeyIndex_of_nodup_getElem? hndInner hjGet?
          have hscan2 := scanObjectLinear_encodeSegment innerFs (kv + 1) (d + 1) key
            (preI ++ [tOpenI]) midPost tCloseI none (Or.inl ⟨rfl, rfl⟩) (by intro s hs; cases hs)
            (fuel := fuel) (steps := 0) hfuelLen
          rw [← htoksI, hlen1, hidxAll] at hscan2
          obtain ⟨v2, mP2, mPost2, kv2, nextP2, _, _, hlook2, hsplit2, _, _, htakeLen2, hnext2,
            hres2⟩ := hscan2
          rw [hlook] at hlook2
          have hv2eq : v2 = v := Option.some.inj hlook2.symm
          subst v2
          have hnextEq : nextP2 = fieldCursorPos preI.length kv innerFs (j + 1) := by
            rw [hnext2]
            have hne0 : j + 1 ≠ 0 := Nat.succ_ne_zero j
            by_cases hlt' : j + 1 < innerFs.length
            · rw [fieldCursorPos_of_lt hne0 hlt']
              simp only [hlt', ↓reduceIte]
              omega
            · have hnc : (tCloseI.kind == .comma) = false := by simp [tCloseI]
              rw [fieldCursorPos_of_ge hne0 hlt']
              simp only [hlt', hnc, Bool.false_eq_true, ↓reduceIte]
          have hFindWrap :
              findFieldCircular toks
                ⟨preI.length, d + 1, fieldCursorPos preI.length kv innerFs innerFs.length⟩ key =
                .ok ⟨⟨preI.length + 1 + mP2.length, d + 2⟩, ⟨preI.length, d + 1, nextP2⟩,
                  0 + (j + 1), true⟩ := by
            have hneC : fieldCursorPos preI.length kv innerFs innerFs.length ≠ preI.length + 1 := by
              rw [hcurPos]; omega
            have h1' : scanObjectLinear toks key (d + 1) none (toks.length + 1)
                (fieldCursorPos preI.length kv innerFs innerFs.length) 0 = .ok (.inr 0) := by
              rw [hcurPos]; exact hscan1
            have h2' : scanObjectLinear toks key (d + 1)
                (some (fieldCursorPos preI.length kv innerFs innerFs.length)) (toks.length + 1)
                (preI.length + 1) 0 =
                .ok (.inl (⟨preI.length + 1 + mP2.length, d + 2⟩, nextP2, j + 1)) := by
              rw [hcurPos, hscan2Stop]; simpa only [Nat.zero_add] using hres2
            exact findFieldCircular_of_pass1_miss_wrap_ok hneC h1' h2'
          refine ⟨⟨⟨preI.length + 1 + mP2.length, d + 2⟩, ⟨preI.length, d + 1, nextP2⟩,
              0 + (j + 1), true⟩, v, j + 1, by omega, rfl, hFindWrap, ?_,
            by simp [preI, hnextEq]⟩
          have htoksV : toks = (preI ++ [tOpenI] ++ mP2) ++ encodeTokensAt kv2 v ++ mPost2 := by
            rw [htoksI, List.append_assoc (preI ++ [tOpenI]), hsplit2]
            simp [List.append_assoc]
          have hposV : preI.length + 1 + mP2.length = (preI ++ [tOpenI] ++ mP2).length := by
            simp only [List.length_append, List.length_singleton]
          rw [htoksV, hposV]
          exact parseValueAt_encodeTokens v hvalWF kv2 (preI ++ [tOpenI] ++ mP2) mPost2
  have hSeqRun : ∀ (ks : List String) (start : ℕ), start ≤ innerFs.length →
      (∀ key ∈ ks, (innerFs.lookup key).isSome = true) →
      ∃ (cursR cursC : List JsonCursor) (outerStepsR innerSteps innerWraps : ℕ),
        lookupSubobjectRepeated toks outerH subKey ks = .ok (cursR, outerStepsR) ∧
        findFieldsSequential toks
          ⟨(pre ++ midPre).length, d + 1, fieldCursorPos (pre ++ midPre).length kv innerFs start⟩
          ks = .ok (cursC, innerSteps, innerWraps) ∧
        outerStepsR = ks.length * (i + 1) ∧
        List.Forall₂ (fun c₁ c₂ ↦ parseValueAt toks c₁.pos = parseValueAt toks c₂.pos)
          cursR cursC := by
    intro ks
    induction ks with
    | nil =>
      intro start _ _
      exact ⟨[], [], 0, 0, 0, rfl, findFieldsSequential_nil _ _, by simp, List.Forall₂.nil⟩
    | cons key restKs ihk =>
      intro start hstart hks
      have hKeySome : (innerFs.lookup key).isSome = true := hks key (List.mem_cons_self ..)
      have hRestSome : ∀ k' ∈ restKs, (innerFs.lookup k').isSome = true :=
        fun k' hk' ↦ hks k' (List.mem_cons_of_mem _ hk')
      obtain ⟨outR, vR, _, _, hlookR, hFindR, hParseR, _⟩ :=
        hInnerStep 0 (Nat.zero_le _) key hKeySome
      obtain ⟨outC, vC, nextStart, hNextLe, hlookC, hFindC, hParseC, hNextH⟩ :=
        hInnerStep start hstart key hKeySome
      rw [hlookR] at hlookC
      have hvEq : vR = vC := Option.some.inj hlookC
      subst hvEq
      obtain ⟨cursR, cursC, oStepsR, iSteps, iWraps, hRepRest, hSeqRest, hOSteps, hForRest⟩ :=
        ihk nextStart hNextLe hRestSome
      refine ⟨outR.valCursor :: cursR, outC.valCursor :: cursC,
        outerOut.fieldsScanned + oStepsR, outC.fieldsScanned + iSteps,
        (if outC.wrapped then 1 else 0) + iWraps, ?_, ?_, ?_, ?_⟩
      · unfold lookupSubobjectRepeated
        rw [hOuterFind]
        dsimp only
        rw [hEnterInner]
        dsimp only
        rw [hFindR]
        dsimp only
        rw [hRepRest]
      · exact findFieldsSequential_cons_ok hFindC (by rw [hNextH]; exact hSeqRest)
      · simp only [List.length_cons, hOuterSteps', hOSteps, Nat.succ_mul]
        omega
      · exact List.Forall₂.cons (by rw [hParseR, hParseC]) hForRest
  obtain ⟨cursRep, cursCached, outerStepsRep, innerSteps, innerWraps, hRep, hSeq, hOSteps, hFor⟩ :=
    hSeqRun innerKeys 0 (Nat.zero_le _) hKeys
  refine ⟨cursRep, cursCached, outerStepsRep, outerOut.fieldsScanned, innerSteps, innerWraps,
    hRep, lookupSubobjectCached_of_ok hOuterFind hEnterInner hSeq, hOSteps, hOuterSteps', ?_, hFor⟩
  intro hge
  have hmul : 2 * (i + 1) ≤ innerKeys.length * (i + 1) := Nat.mul_le_mul_right (i + 1) hge
  omega

/-! ### DOM Tree Allocation Lower Bounds (`main.tex:235-236, 626-631`) -/

/-- Eager DOM array allocation lower bound (`main.tex:235-236, 626-631`): materializing a DOM
array of `xs.length` elements allocates at least `xs.length + 1` DOM tree nodes even if the
application inspects only one element. -/
theorem domNodes_arr_ge (xs : List JsonValue) : xs.length + 1 ≤ domNodes (.arr xs) := by
  have hlist : xs.length ≤ domNodesList xs := by
    induction xs with
    | nil => simp [domNodesList]
    | cons x tl ih =>
      have hx := domNodes_pos x
      simp only [domNodesList, List.length_cons]
      omega
  simp only [domNodes]
  omega

/-- Eager DOM object allocation lower bound (`main.tex:235-236, 626-631`): materializing a DOM
object with `fs.length` fields allocates at least `fs.length + 1` DOM tree nodes even if the
application inspects only one field. -/
theorem domNodes_obj_ge (fs : List (String × JsonValue)) : fs.length + 1 ≤ domNodes (.obj fs) := by
  have hfields : fs.length ≤ domNodesFields fs := by
    induction fs with
    | nil => simp [domNodesFields]
    | cons kv tl ih =>
      cases kv with
      | mk _ v =>
        have hv := domNodes_pos v
        simp only [domNodesFields, List.length_cons]
        omega
  simp only [domNodes]
  omega

end Papers.arxiv_2312_17149
