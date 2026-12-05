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

public import Papers.arxiv_2312_17149.Equivalence

/-!
# Concrete Paper Examples, Depth Traces, and Non-Vacuity Instances

Instantiates the general theorems of `Syntax`, `IndexStream`, `DomParser`, `OnDemand`, and
`Equivalence` on every concrete JSON document and query example appearing in Sections 1–3 of
Keiser and Lemire, *"On-Demand JSON: A Better Way to Parse Documents?"* (`arXiv:2312.17149`),
and provides unconditional intended-domain non-vacuity and hypothesis-sharpness proofs.

## Main definitions

- `fig1Doc`: the 8-field JSON document from Figure 1 (`main.tex:250-268`), exercising all six JSON
  value constructors across three levels of nesting.
- `kostyaPointDoc`: the coordinate object `{"x":2.0,"y":0.5,"z":0.25}` from the Kostya benchmark
  (`main.tex:377, 416-423`).
- `carsDoc`: the 3-element `cars_json` array of objects from Figure 4 (`main.tex:594-601`).
- `nestedDataDoc`: concrete outer/inner object demonstrating the repeated-navigation anti-pattern
  vs. cached handle (`main.tex:637-649`).

## Main results

- `stage1Index_example_object`, `stage1Index_example_escaped_string`,
  `stage1Index_block64_sharpness`: exact Stage-1 index offsets (`main.tex:434-441`).
- `fig1Doc_wellFormed_and_unique`, `fig1Doc_domNodes`, `fig1Doc_queries`,
  `fig1Doc_rawJson_thumbnail`, `fig1Doc_depth_checks`: Figure 1 & Table 2 verification
  (`main.tex:250-306, 540-568`).
- `invalidArray_lazy_separation`: character-level lazy separation on `[1,1b]`
  (`main.tex:495-497`).
- `kostya_sequential_zero_wraps`, `kostya_outOfOrder_wraps`: sequential zero-wrap optimality and
  wrap-around non-vacuity (`main.tex:416-423, 518-522`).
- `carsDoc_wellFormed_and_unique`, `carsDoc_ondemand_queries`: Figure 4 partial field access
  (`main.tex:593-615`).
- `antipattern_vs_cached_example`: concrete 9 vs. 3 outer-scan reduction (`main.tex:637-649`).
- `duplicateKey_cursor_sensitivity`: sharpness of the unique-keys hypothesis in
  `findFieldCircular_uniqueKeys_eq_lookup`.
-/

public section

namespace Papers.arxiv_2312_17149

/-! ### Stage-1 Indexing Examples (`main.tex:434-441`) -/

/-- Exact Stage-1 index offsets on `{"abc":2000}` (`main.tex:434`): structural and value-start
indices are `[0, 1, 6, 7, 11]`. -/
theorem stage1Index_example_object :
    stage1Index "{\"abc\":2000}".toList = [0, 1, 6, 7, 11] := by
  decide

/-- Exact Stage-1 index offsets on `"[1,2]\""` (`main.tex:436-437`): characters inside quotes
(including structural characters `[`, `,`, `]` and an escaped `\"`) are ignored, leaving `[0]`. -/
theorem stage1Index_example_escaped_string :
    stage1Index "\"[1,2]\\\"\"".toList = [0] := by
  decide

/-- Sharpness instance for the 64-byte block remark (`main.tex:441`): a 64-byte block of `'['`
produces `64` Stage-1 indices (matching the proven bound `stage1Index_length_le`), exceeding the
informal `"zero to 32"` prose remark. -/
theorem stage1Index_block64_sharpness :
    (stage1Index (List.replicate 64 '[')).length = 64 := by
  rw [stage1Index_replicate_lbrack 64]
  simp

/-! ### Figure 1 and Table 2 (`main.tex:250-306, 540-568`) -/

/-- The nested `"Thumbnail"` object inside Figure 1 (`main.tex:257-261`). -/
@[expose] def fig1Thumbnail : JsonValue :=
  .obj [
    ("Url", .str "http://ex.com/th.png"),
    ("Height", .num "125"),
    ("Width", .num "100")
  ]

/-- The JSON document from Figure 1 (`main.tex:250-268`), exercising all six JSON value constructors
(`num`, `str`, `bool`, `obj`, `arr`, `null`) across three levels of nesting. -/
@[expose] def fig1Doc : JsonValue :=
  .obj [
    ("Width", .num "800"),
    ("Height", .num "600"),
    ("Title", .str "View from my room"),
    ("Url", .str "http://ex.com/img.png"),
    ("Private", .bool false),
    ("Thumbnail", fig1Thumbnail),
    ("array", .arr [.num "116", .num "943", .num "234"]),
    ("Owner", .null)
  ]

/-- Unconditional intended-domain non-vacuity instance: `fig1Doc` satisfies both `WellFormedJson`
and `UniqueKeys`. -/
theorem fig1Doc_wellFormed_and_unique :
    WellFormedJson fig1Doc ∧ UniqueKeys fig1Doc := by
  refine ⟨?_, ?_⟩
  · simp only [fig1Doc, fig1Thumbnail, WellFormedJson, WellFormedJsonFields, WellFormedJsonList]
    refine ⟨by decide, by decide, trivial, trivial, trivial,
      ⟨trivial, by decide, by decide, trivial⟩,
      ⟨by decide, by decide, by decide, trivial⟩, trivial, trivial⟩
  · simp only [fig1Doc, fig1Thumbnail, UniqueKeys, UniqueKeysFields, UniqueKeysList]
    refine ⟨by decide, trivial, trivial, trivial, trivial, trivial,
      ⟨by decide, trivial, trivial, trivial, trivial⟩,
      ⟨trivial, trivial, trivial, trivial⟩, trivial, trivial⟩

/-- Exact DOM tree node count for Figure 1 (`main.tex:275-303`): 15 materialized nodes (1 root
object + 5 top-level primitives + 1 `Thumbnail` object + 3 thumbnail primitives + 1 `array` +
3 array numbers + 1 `Owner` null). -/
theorem fig1Doc_domNodes : domNodes fig1Doc = 15 := by
  decide

/-- Concrete On-Demand and DOM query agreement on Figure 1 across nested object, array, null, and
missing-key paths. -/
theorem fig1Doc_queries :
    evalOnDemandDoc [.field "Thumbnail", .field "Height"] (serialize fig1Doc) = .ok (.num "125") ∧
    evalOnDemandDoc [.field "array", .index 1] (serialize fig1Doc) = .ok (.num "943") ∧
    evalOnDemandDoc [.field "Owner"] (serialize fig1Doc) = .ok .null ∧
    evalOnDemandDoc [.field "Missing"] (serialize fig1Doc) = .error .noSuchField := by
  have hwf : WellFormedJson fig1Doc := fig1Doc_wellFormed_and_unique.1
  rw [evalOnDemandDoc_eq_evalDomPath fig1Doc hwf,
    evalOnDemandDoc_eq_evalDomPath fig1Doc hwf,
    evalOnDemandDoc_eq_evalDomPath fig1Doc hwf,
    evalOnDemandDoc_eq_evalDomPath fig1Doc hwf]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Zero-copy `raw_json` extraction on Figure 1's nested `"Thumbnail"` object
(`main.tex:535-537`). -/
theorem fig1Doc_rawJson_thumbnail :
    rawJsonAtPath [.field "Thumbnail"] (serialize fig1Doc) = .ok (serialize fig1Thumbnail) := by
  rw [rawJsonAtPath_serialize fig1Doc fig1Doc_wellFormed_and_unique.1]
  rfl

/-- Table 2 depth-model verification (`main.tex:540-568`): navigating from root depth `1` reaches
top-level fields (`"Width"`, `"Thumbnail"`, `"array"`) at depth `2` and nested entries
(`"Thumbnail"."Url"`, `"array"[0]`) at depth `3`. -/
theorem fig1Doc_depth_checks :
    (∃ p, navigateOnDemand (encodeTokensAt 0 fig1Doc) ⟨0, 1⟩ [.field "Width"] = .ok ⟨p, 2⟩) ∧
    (∃ p, navigateOnDemand (encodeTokensAt 0 fig1Doc) ⟨0, 1⟩
      [.field "Thumbnail", .field "Url"] = .ok ⟨p, 3⟩) ∧
    (∃ p, navigateOnDemand (encodeTokensAt 0 fig1Doc) ⟨0, 1⟩
      [.field "array", .index 0] = .ok ⟨p, 3⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := navigateOnDemand_encodeTokens fig1Doc [.field "Width"] 0 1 [] []
    have hev : evalDomPath [.field "Width"] fig1Doc = .ok (.num "800") := rfl
    simp only [hev, List.nil_append, List.append_nil, List.length_nil, Nat.zero_add,
      List.length_singleton] at h
    obtain ⟨mPre, _, _, _, _, _, _, _, hRes⟩ := h
    exact ⟨mPre.length, hRes⟩
  · have h := navigateOnDemand_encodeTokens fig1Doc [.field "Thumbnail", .field "Url"] 0 1 [] []
    have hev : evalDomPath [.field "Thumbnail", .field "Url"] fig1Doc =
        .ok (.str "http://ex.com/th.png") := rfl
    simp only [hev, List.nil_append, List.append_nil, List.length_nil, Nat.zero_add,
      List.length_cons] at h
    obtain ⟨mPre, _, _, _, _, _, _, _, hRes⟩ := h
    exact ⟨mPre.length, hRes⟩
  · have h := navigateOnDemand_encodeTokens fig1Doc [.field "array", .index 0] 0 1 [] []
    have hev : evalDomPath [.field "array", .index 0] fig1Doc = .ok (.num "116") := rfl
    simp only [hev, List.nil_append, List.append_nil, List.length_nil, Nat.zero_add,
      List.length_cons] at h
    obtain ⟨mPre, _, _, _, _, _, _, _, hRes⟩ := h
    exact ⟨mPre.length, hRes⟩

/-! ### Partial Validation Separation on `[1,1b]` (`main.tex:495-497, 652`) -/

/-- Exact character-level partial-validation separation on the paper's example `[1,1b]`
(`main.tex:495-497`): eager DOM parsing rejects the document with `.invalidScalar`, On-Demand
access to index `0` succeeds with `.num "1"`, and On-Demand access to index `1` rejects with
`.invalidScalar`. -/
theorem invalidArray_lazy_separation :
    parseDomDoc "[1,1b]".toList = .error .invalidScalar ∧
    evalOnDemandDoc [.index 0] "[1,1b]".toList = .ok (.num "1") ∧
    evalOnDemandDoc [.index 1] "[1,1b]".toList = .error .invalidScalar := by
  have htok : tokenizeIndexed "[1,1b]".toList =
      some (⟨0, 1, .lbrack⟩ :: (encodeTokensAt 1 (.num "1") ++
        [⟨2, 3, .comma⟩, ⟨3, 5, .scalar ['1', 'b']⟩, ⟨5, 6, .rbrack⟩])) := by
    rfl
  have hbad : parseScalar ['1', 'b'] = .error .invalidScalar := rfl
  have hwf1 : WellFormedJson (.num "1") := by
    simp only [WellFormedJson]
    decide
  have hsep := lazy_validation_separation (.num "1") hwf1 1
    ⟨0, 1, .lbrack⟩ ⟨2, 3, .comma⟩ ⟨3, 5, .scalar ['1', 'b']⟩ ⟨5, 6, .rbrack⟩
    rfl rfl ['1', 'b'] rfl .invalidScalar hbad
  rw [parseDomDoc_of_tokenize_some htok, evalOnDemandDoc_of_tokenize_some htok,
    evalOnDemandDoc_of_tokenize_some htok]
  exact hsep

/-! ### Kostya Sequential Lookup and Wrap-Around (`main.tex:377, 416-423, 518-522`) -/

/-- Single coordinate object from the Kostya benchmark (`main.tex:377`). -/
@[expose] def kostyaPointFields : List (String × JsonValue) :=
  [("x", .num "2.0"), ("y", .num "0.5"), ("z", .num "0.25")]

/-- Sequential in-order lookup of `["x", "y", "z"]` on `{"x":2.0,"y":0.5,"z":0.25}`
(`main.tex:419-421, 518-522`): performs `3` key comparisons, `0` wrap-arounds, and resolves the
exact three coordinates. -/
theorem kostya_sequential_zero_wraps :
    let toks := encodeTokensAt 0 (.obj kostyaPointFields)
    ∃ curs,
      findFieldsSequential toks ⟨0, 1, 1⟩ ["x", "y", "z"] = .ok (curs, 3, 0) ∧
      curs.map (fun c ↦ parseValueAt toks c.pos) =
        [.ok (.num "2.0"), .ok (.num "0.5"), .ok (.num "0.25")] := by
  have hnd : (kostyaPointFields.map Prod.fst).Nodup := by decide
  have hwfX : WellFormedJson (.num "2.0") := by simp only [WellFormedJson]; decide
  have hwfY : WellFormedJson (.num "0.5") := by simp only [WellFormedJson]; decide
  have hwfZ : WellFormedJson (.num "0.25") := by simp only [WellFormedJson]; decide
  obtain ⟨out0, mP0, mPost0, kv0, hF0, hW0, hS0, hN0, _, hSp0, hP0⟩ :=
    findFieldCircular_inOrder_step kostyaPointFields hnd 0 1 0 0 (by omega) (by decide)
      (key := "x") (val := .num "2.0") rfl [] []
  obtain ⟨out1, mP1, mPost1, kv1, hF1, hW1, hS1, hN1, _, hSp1, hP1⟩ :=
    findFieldCircular_inOrder_step kostyaPointFields hnd 0 1 1 1 (by omega) (by decide)
      (key := "y") (val := .num "0.5") rfl [] []
  obtain ⟨out2, mP2, mPost2, kv2, hF2, hW2, hS2, _, _, hSp2, hP2⟩ :=
    findFieldCircular_inOrder_step kostyaPointFields hnd 0 1 2 2 (by omega) (by decide)
      (key := "z") (val := .num "0.25") rfl [] []
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at hF0 hN0 hSp0 hP0
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at hF1 hN1 hSp1 hP1
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at hF2 hSp2 hP2
  refine ⟨[out0.valCursor, out1.valCursor, out2.valCursor], ?_, ?_⟩
  · have hcp0 : fieldCursorPos 0 0 kostyaPointFields 0 = 1 := rfl
    rw [hcp0] at hF0
    have hseq2 := findFieldsSequential_cons_ok hF2 (findFieldsSequential_nil _ _)
    have hseq1 := findFieldsSequential_cons_ok hF1 (by rw [hN1]; exact hseq2)
    have hseq0 := findFieldsSequential_cons_ok hF0 (by rw [hN0]; exact hseq1)
    simp only [hW0, hW1, hW2, hS0, hS1, hS2, Bool.false_eq_true, ↓reduceIte] at hseq0
    exact hseq0
  · simp only [List.map_cons, List.map_nil]
    have hp0 : parseValueAt (encodeTokensAt 0 (.obj kostyaPointFields)) out0.valCursor.pos =
        .ok (.num "2.0") := by
      rw [hP0, hSp0]
      exact parseValueAt_encodeTokens (.num "2.0") hwfX kv0 mP0 mPost0
    have hp1 : parseValueAt (encodeTokensAt 0 (.obj kostyaPointFields)) out1.valCursor.pos =
        .ok (.num "0.5") := by
      rw [hP1, hSp1]
      exact parseValueAt_encodeTokens (.num "0.5") hwfY kv1 mP1 mPost1
    have hp2 : parseValueAt (encodeTokensAt 0 (.obj kostyaPointFields)) out2.valCursor.pos =
        .ok (.num "0.25") := by
      rw [hP2, hSp2]
      exact parseValueAt_encodeTokens (.num "0.25") hwfZ kv2 mP2 mPost2
    rw [hp0, hp1, hp2]

/-- Out-of-order lookup of `["z", "x"]` on `{"x":2.0,"y":0.5,"z":0.25}` performs `1` wrap-around
(confirming wrap-around behavior is non-vacuous) while still resolving both values accurately. -/
theorem kostya_outOfOrder_wraps :
    let toks := encodeTokensAt 0 (.obj kostyaPointFields)
    ∃ curs,
      findFieldsSequential toks ⟨0, 1, 1⟩ ["z", "x"] = .ok (curs, 4, 1) ∧
      curs.map (fun c ↦ parseValueAt toks c.pos) =
        [.ok (.num "0.25"), .ok (.num "2.0")] := by
  have hnd : (kostyaPointFields.map Prod.fst).Nodup := by decide
  have hwfX : WellFormedJson (.num "2.0") := by simp only [WellFormedJson]; decide
  have hwfZ : WellFormedJson (.num "0.25") := by simp only [WellFormedJson]; decide
  obtain ⟨outZ, mPZ, mPostZ, kvZ, hFZ, hWZ, hSZ, hNZ, _, hSpZ, hPZ⟩ :=
    findFieldCircular_inOrder_step kostyaPointFields hnd 0 1 0 2 (by omega) (by decide)
      (key := "z") (val := .num "0.25") rfl [] []
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at hFZ hNZ hSpZ hPZ
  have hcp0 : fieldCursorPos 0 0 kostyaPointFields 0 = 1 := rfl
  rw [hcp0] at hFZ
  let toks := encodeTokensAt 0 (.obj kostyaPointFields)
  let tOpen : IndexedToken := ⟨0, 1, .lbrace⟩
  let tClose : IndexedToken :=
    ⟨1 + (serializeObjectFields kostyaPointFields).length,
      2 + (serializeObjectFields kostyaPointFields).length, .rbrace⟩
  have hcp3 : fieldCursorPos 0 0 kostyaPointFields 3 =
      1 + (encodeObjectTokensAt 1 kostyaPointFields).length :=
    fieldCursorPos_of_ge (by omega) (by decide)
  have htoks : toks = [tOpen] ++ encodeObjectTokensAt 1 kostyaPointFields ++ tClose :: [] := by
    simp [toks, encodeTokensAt, tOpen, tClose]
  have hgetClose : toks[1 + (encodeObjectTokensAt 1 kostyaPointFields).length]? = some tClose := by
    have h2 : toks = ([tOpen] ++ encodeObjectTokensAt 1 kostyaPointFields) ++ [tClose] := by
      rw [htoks]
    have hl : ([tOpen] ++ encodeObjectTokensAt 1 kostyaPointFields).length =
        1 + (encodeObjectTokensAt 1 kostyaPointFields).length := by
      simp only [List.length_append, List.length_singleton]
    rw [h2, ← hl, List.getElem?_append_right (Nat.le_refl _)]
    simp
  have hscan1 : scanObjectLinear toks "x" 1 none (toks.length + 1)
      (fieldCursorPos 0 0 kostyaPointFields 3) 0 = .ok (.inr 0) := by
    rw [hcp3]
    exact scanObjectLinear_at_rbrace hgetClose rfl
  have hfuel : kostyaPointFields.length + 1 ≤ toks.length + 1 := by
    have hge := encodeObjectTokensAt_length_ge 1 kostyaPointFields
    simp only [toks, encodeTokensAt, List.length_cons, List.length_append, List.length_nil,
      Nat.zero_add]
    omega
  have hstop : scanObjectLinear toks "x" 1 (some (fieldCursorPos 0 0 kostyaPointFields 3))
      (toks.length + 1) 1 0 = scanObjectLinear toks "x" 1 none (toks.length + 1) 1 0 := by
    have h := scanObjectLinear_stopAt_end kostyaPointFields 1 1 "x" [tOpen] [] tClose rfl
      (toks.length + 1) 0 hfuel
    rw [← htoks, List.length_singleton, ← hcp3] at h
    exact h
  have hidx0 : firstKeyIndex "x" kostyaPointFields = some 0 :=
    firstKeyIndex_cons_eq "x" (.num "2.0") [("y", .num "0.5"), ("z", .num "0.25")]
  have hscan2 := scanObjectLinear_encodeSegment kostyaPointFields 1 1 "x" [tOpen] [] tClose none
    (Or.inl ⟨rfl, rfl⟩) (by intro s hs; cases hs) (fuel := toks.length + 1) (steps := 0) hfuel
  rw [← htoks, List.length_singleton, hidx0] at hscan2
  obtain ⟨vX, mPX, mPostX, kvX, nextPX, _, _, hlookX, hSpX, _, _, _, _, hresX⟩ := hscan2
  have hvX : vX = .num "2.0" := Option.some.inj hlookX.symm
  subst hvX
  have hneC : fieldCursorPos 0 0 kostyaPointFields 3 ≠ 0 + 1 := by
    have hge := encodeObjectTokensAt_length_ge 1 kostyaPointFields
    have hlenK : 1 ≤ kostyaPointFields.length := by decide
    rw [hcp3]; omega
  have hXwrap : findFieldCircular toks ⟨0, 1, fieldCursorPos 0 0 kostyaPointFields 3⟩ "x" =
      .ok ⟨⟨1 + mPX.length, 2⟩, ⟨0, 1, nextPX⟩, 1, true⟩ := by
    have hresX' : scanObjectLinear toks "x" 1 (some (fieldCursorPos 0 0 kostyaPointFields 3))
        (toks.length + 1) (0 + 1) 0 = .ok (.inl (⟨1 + mPX.length, 2⟩, nextPX, 1)) := by
      rw [hstop]
      simpa only [Nat.zero_add] using hresX
    simpa only [Nat.zero_add] using
      findFieldCircular_of_pass1_miss_wrap_ok (h := ⟨0, 1, fieldCursorPos 0 0 kostyaPointFields 3⟩)
        hneC hscan1 hresX'
  refine ⟨[outZ.valCursor, ⟨1 + mPX.length, 2⟩], ?_, ?_⟩
  · have hseq1 := findFieldsSequential_cons_ok hXwrap (findFieldsSequential_nil _ _)
    have hseq0 := findFieldsSequential_cons_ok hFZ (by rw [hNZ]; exact hseq1)
    simp only [hWZ, hSZ, Bool.false_eq_true, ↓reduceIte] at hseq0
    exact hseq0
  · simp only [List.map_cons, List.map_nil]
    have hpZ : parseValueAt toks outZ.valCursor.pos = .ok (.num "0.25") := by
      dsimp only [toks]
      rw [hPZ, hSpZ]
      exact parseValueAt_encodeTokens (.num "0.25") hwfZ kvZ mPZ mPostZ
    have hpX : parseValueAt toks (1 + mPX.length) = .ok (.num "2.0") := by
      have htoksX : toks = ([tOpen] ++ mPX) ++ encodeTokensAt kvX (.num "2.0") ++ mPostX := by
        rw [htoks, List.append_assoc [tOpen], hSpX]
        simp [List.append_assoc]
      have hlenX : ([tOpen] ++ mPX).length = 1 + mPX.length := by
        simp only [List.length_append, List.length_singleton]
      rw [htoksX, ← hlenX]
      exact parseValueAt_encodeTokens (.num "2.0") hwfX kvX ([tOpen] ++ mPX) mPostX
    rw [hpZ, hpX]

/-! ### Figure 4 `cars_json` Example (`main.tex:593-615`) -/

/-- The `cars_json` array of three car objects from Figure 4 (`main.tex:594-601`). -/
@[expose] def carsDoc : JsonValue :=
  .arr [
    .obj [
      ("make", .str "Toyota"),
      ("model", .str "Camry"),
      ("year", .num "2018"),
      ("tire_pressure", .arr [.num "40.1", .num "39.9", .num "37.7", .num "40.4"])
    ],
    .obj [
      ("make", .str "Kia"),
      ("model", .str "Soul"),
      ("year", .num "2012"),
      ("tire_pressure", .arr [.num "30.1", .num "31.0", .num "28.6", .num "28.7"])
    ],
    .obj [
      ("make", .str "Toyota"),
      ("model", .str "Tercel"),
      ("year", .num "1999"),
      ("tire_pressure", .arr [.num "29.8", .num "30.0", .num "30.2", .num "30.5"])
    ]
  ]

/-- `carsDoc` is both well-formed and has unique keys in every nested object. -/
theorem carsDoc_wellFormed_and_unique :
    WellFormedJson carsDoc ∧ UniqueKeys carsDoc := by
  refine ⟨?_, ?_⟩
  · simp only [carsDoc, WellFormedJson, WellFormedJsonList, WellFormedJsonFields]
    refine ⟨⟨trivial, trivial, by decide, ⟨by decide, by decide, by decide, by decide, trivial⟩,
        trivial⟩,
      ⟨trivial, trivial, by decide, ⟨by decide, by decide, by decide, by decide, trivial⟩,
        trivial⟩,
      ⟨trivial, trivial, by decide, ⟨by decide, by decide, by decide, by decide, trivial⟩,
        trivial⟩,
      trivial⟩
  · simp only [carsDoc, UniqueKeys, UniqueKeysList, UniqueKeysFields]
    refine ⟨⟨by decide, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial, trivial⟩,
        trivial⟩,
      ⟨by decide, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial, trivial⟩,
        trivial⟩,
      ⟨by decide, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial, trivial⟩,
        trivial⟩,
      trivial⟩

/-- Concrete On-Demand queries on Figure 4 (`main.tex:603-615`), skipping `"make"` and extracting
`"model"`, `"year"`, and `"tire_pressure"` elements. -/
theorem carsDoc_ondemand_queries :
    evalOnDemandDoc [.index 0, .field "model"] (serialize carsDoc) = .ok (.str "Camry") ∧
    evalOnDemandDoc [.index 0, .field "year"] (serialize carsDoc) = .ok (.num "2018") ∧
    evalOnDemandDoc [.index 0, .field "tire_pressure", .index 0] (serialize carsDoc) =
      .ok (.num "40.1") ∧
    evalOnDemandDoc [.index 2, .field "model"] (serialize carsDoc) = .ok (.str "Tercel") := by
  have hwf : WellFormedJson carsDoc := carsDoc_wellFormed_and_unique.1
  rw [evalOnDemandDoc_eq_evalDomPath carsDoc hwf,
    evalOnDemandDoc_eq_evalDomPath carsDoc hwf,
    evalOnDemandDoc_eq_evalDomPath carsDoc hwf,
    evalOnDemandDoc_eq_evalDomPath carsDoc hwf]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### Anti-Pattern vs. Cached Sub-Object Handle (`main.tex:637-649`) -/

/-- Inner `"data"` object for the Section 3 caching comparison (`main.tex:639-649`). -/
@[expose] def nestedDataInnerFields : List (String × JsonValue) :=
  [("make", .str "Toyota"), ("model", .str "Camry"), ("year", .num "2018")]

/-- Outer object placing `"data"` at field index `2` (3rd field). -/
@[expose] def nestedDataOuterFields : List (String × JsonValue) :=
  [("id", .num "1"), ("status", .str "ok"), ("data", .obj nestedDataInnerFields)]

/-- Concrete Section 3 anti-pattern vs. cached-handle comparison (`main.tex:637-649`): repeatedly
querying `o["data"]["make"]`, `o["data"]["model"]`, `o["data"]["year"]` performs `9` outer-object
key comparisons (`3 × 3`), whereas caching `ondemand::object data = o["data"]` performs only `3`
outer comparisons (`3 < 9`), `3` inner comparisons, and `0` wrap-arounds, returning the exact same
three values. -/
theorem antipattern_vs_cached_example :
    let toks := encodeTokensAt 0 (.obj nestedDataOuterFields)
    let outerH : ObjectHandle := ⟨0, 1, 1⟩
    let keys := ["make", "model", "year"]
    ∃ cursRep cursCached innerSteps innerWraps,
      lookupSubobjectRepeated toks outerH "data" keys = .ok (cursRep, 9) ∧
      lookupSubobjectCached toks outerH "data" keys = .ok (cursCached, 3, innerSteps, innerWraps) ∧
      innerSteps ≤ 3 ∧ innerWraps = 0 ∧
      cursRep.map (fun c ↦ parseValueAt toks c.pos) =
        [.ok (.str "Toyota"), .ok (.str "Camry"), .ok (.num "2018")] ∧
      cursCached.map (fun c ↦ parseValueAt toks c.pos) =
        [.ok (.str "Toyota"), .ok (.str "Camry"), .ok (.num "2018")] := by
  have hndOut : (nestedDataOuterFields.map Prod.fst).Nodup := by decide
  have hndIn : (nestedDataInnerFields.map Prod.fst).Nodup := by decide
  have hInWF : WellFormedJsonFields nestedDataInnerFields := by
    simp only [nestedDataInnerFields, WellFormedJsonFields, WellFormedJson]
    exact ⟨trivial, trivial, by decide, trivial⟩
  have hKeys : ∀ k ∈ ["make", "model", "year"],
      (nestedDataInnerFields.lookup k).isSome = true := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · rfl
    · rcases List.mem_cons.mp hk with rfl | hk
      · rfl
      · rcases List.mem_cons.mp hk with rfl | hk
        · rfl
        · cases hk
  obtain ⟨cursRep, cursCached, oRep, oCached, iSteps, iWraps, hRep, hCached, hORep, hOCached, _,
    hFor⟩ :=
    cached_subobject_fewer_outer_scans nestedDataOuterFields nestedDataInnerFields hndOut hndIn
      hInWF 0 1 2 (by decide) "data" rfl ["make", "model", "year"] hKeys [] []
  simp only [List.nil_append, List.append_nil, List.length_nil] at hRep hCached hFor
  have hcp0 : fieldCursorPos 0 0 nestedDataOuterFields 0 = 1 := rfl
  rw [hcp0] at hRep hCached
  have hORep9 : oRep = 9 := by simpa using hORep
  have hOCached3 : oCached = 3 := by simpa using hOCached
  subst hORep9 hOCached3
  obtain ⟨outerOut, midPre, midPost, kv, hOuterFind, _, _, _, hOuterDepth, hOuterSplit,
    hOuterPos⟩ :=
    findFieldCircular_inOrder_step nestedDataOuterFields hndOut 0 1 0 2 (by omega) (by decide)
      (key := "data") (val := .obj nestedDataInnerFields) rfl [] []
  simp only [List.nil_append, List.append_nil, List.length_nil] at hOuterFind
  simp only [List.append_nil, List.length_nil, Nat.zero_add] at hOuterSplit hOuterPos
  rw [hcp0] at hOuterFind
  let qs : List (ℕ × String × JsonValue) :=
    [(0, "make", .str "Toyota"), (1, "model", .str "Camry"), (2, "year", .num "2018")]
  have hMem : ∀ q ∈ qs, nestedDataInnerFields[q.1]? = some (q.2.1, q.2.2) := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · rfl
    · rcases List.mem_cons.mp hq with rfl | hq
      · rfl
      · rcases List.mem_cons.mp hq with rfl | hq
        · rfl
        · cases hq
  have hOrd : (qs.map Prod.fst).Pairwise (· < ·) := by decide
  have hStart : ∀ q ∈ qs, 0 ≤ q.1 := fun _ _ ↦ Nat.zero_le _
  obtain ⟨cursSeq, stepsSeq, hSeq, hLeSeq, hForSeq⟩ :=
    findFieldsSequential_inOrder nestedDataInnerFields hndIn hInWF kv 2 0 qs hMem hOrd hStart
      midPre midPost
  have htoksEq : encodeTokensAt 0 (.obj nestedDataOuterFields) =
      midPre ++ encodeTokensAt kv (.obj nestedDataInnerFields) ++ midPost := by
    rw [hOuterSplit]
  rw [← htoksEq] at hSeq hForSeq
  have hEnter : enterObject (encodeTokensAt 0 (.obj nestedDataOuterFields)) outerOut.valCursor =
      .ok ⟨midPre.length, 2, fieldCursorPos midPre.length kv nestedDataInnerFields 0⟩ := by
    have hvc : outerOut.valCursor = ⟨midPre.length, 2⟩ := by
      cases h : outerOut.valCursor with
      | mk p dp =>
        simp only [h] at hOuterPos hOuterDepth
        simp only [hOuterPos, hOuterDepth]
    rw [hvc, htoksEq]
    have hg :
        (midPre ++ encodeTokensAt kv (.obj nestedDataInnerFields) ++ midPost)[midPre.length]? =
          some ⟨kv, kv + 1, .lbrace⟩ := by
      simp only [encodeTokensAt]
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
    rw [enterObject_lbrace hg rfl, fieldCursorPos_zero]
  have hCachedEq : lookupSubobjectCached (encodeTokensAt 0 (.obj nestedDataOuterFields))
      ⟨0, 1, 1⟩ "data" ["make", "model", "year"] =
      .ok (cursSeq, outerOut.fieldsScanned, stepsSeq, 0) := by
    have hSeq' : findFieldsSequential (encodeTokensAt 0 (.obj nestedDataOuterFields))
        ⟨midPre.length, 2, fieldCursorPos midPre.length kv nestedDataInnerFields 0⟩
        ["make", "model", "year"] = .ok (cursSeq, stepsSeq, 0) := hSeq
    exact lookupSubobjectCached_of_ok hOuterFind hEnter hSeq'
  rw [hCached] at hCachedEq
  injection hCachedEq with hTup
  injection hTup with hCursEq hRest1
  injection hRest1 with _ hRest2
  injection hRest2 with hStepsEq hWrapsEq
  subst hCursEq hStepsEq hWrapsEq
  have hMapC : cursCached.map (fun c ↦ parseValueAt (encodeTokensAt 0 (.obj nestedDataOuterFields))
      c.pos) = [.ok (.str "Toyota"), .ok (.str "Camry"), .ok (.num "2018")] := by
    dsimp only [qs] at hForSeq
    rcases hForSeq with _ | ⟨h0, hForSeq⟩
    rcases hForSeq with _ | ⟨h1, hForSeq⟩
    rcases hForSeq with _ | ⟨h2, hForSeq⟩
    cases hForSeq
    simp only [List.map_cons, List.map_nil, h0.2, h1.2, h2.2]
  have hMapR : cursRep.map (fun c ↦ parseValueAt (encodeTokensAt 0 (.obj nestedDataOuterFields))
      c.pos) = [.ok (.str "Toyota"), .ok (.str "Camry"), .ok (.num "2018")] := by
    rw [← hMapC]
    clear hMapC hForSeq hLeSeq hSeq hCached hRep hEnter hOuterFind
    induction hFor with
    | nil => rfl
    | cons hEq _ ih => simp only [List.map_cons, hEq, ih]
  refine ⟨cursRep, cursCached, iSteps, 0, hRep, hCached, ?_, rfl, hMapR, hMapC⟩
  simpa [nestedDataInnerFields] using hLeSeq

/-! ### Hypothesis Sharpness: Duplicate Keys under Cursor-Sensitive Circular Lookup -/

/-- Sharpness of the unique-keys hypothesis `(fs.map Prod.fst).Nodup` in
`findFieldCircular_uniqueKeys_eq_lookup`: on the duplicate-key object `{"a":1,"a":2}`, starting
circular lookup at field boundary `start = 1` resolves `"a"` to `2` whereas canonical DOM lookup
returns `1`. -/
theorem duplicateKey_cursor_sensitivity :
    let fs : List (String × JsonValue) := [("a", .num "1"), ("a", .num "2")]
    let toks := encodeTokensAt 0 (.obj fs)
    let h1 : ObjectHandle := ⟨0, 1, fieldCursorPos 0 0 fs 1⟩
    fs.lookup "a" = some (.num "1") ∧
    ∃ out, findFieldCircular toks h1 "a" = .ok out ∧
      parseValueAt toks out.valCursor.pos = .ok (.num "2") := by
  let fs : List (String × JsonValue) := [("a", .num "1"), ("a", .num "2")]
  have hmain := findFieldCircular_cyclic_correct fs 0 1 1 (by decide) "a" [] []
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at hmain
  have hrot : (fs.drop 1 ++ fs.take 1).lookup "a" = some (.num "2") := rfl
  rw [hrot] at hmain
  obtain ⟨out, midPre, midPost, kv, _, _, hFind, _, _, hSplit, _, _, hPos, _, _⟩ := hmain
  have hwf2 : WellFormedJson (.num "2") := by simp only [WellFormedJson]; decide
  refine ⟨rfl, out, hFind, ?_⟩
  rw [hPos, hSplit]
  exact parseValueAt_encodeTokens (.num "2") hwf2 kv midPre midPost

end Papers.arxiv_2312_17149
