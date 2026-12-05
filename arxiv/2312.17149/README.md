# On-Demand JSON: A Better Way to Parse Documents? (`arXiv:2312.17149`)

Lean 4 formalization of the algorithmic and operational semantics of On-Demand JSON parsing from Sections 1–3 of John Keiser and Daniel Lemire, *"On-Demand JSON: A Better Way to Parse Documents?"* (`arXiv:2312.17149`, DOI `10.1002/spe.3313`).

## Source & Attribution

- **Title**: *On-Demand JSON: A Better Way to Parse Documents?*
- **Author(s)**: John Keiser, Daniel Lemire
- **Copyright**: Copyright © 2023 John Keiser, Daniel Lemire (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.17149 (`arXiv:2312.17149`); DOI: https://doi.org/10.1002/spe.3313
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

`arXiv:2312.17149` is a systems, interface-design, and benchmarking paper in `cs.DB` without formal theorem environments. This formalization models and proves the algorithmic and semantic properties presented in Sections 1–3 (`main.tex:225-653`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized in full**: RFC 8259 JSON syntax, DOM trees, Stage-1 pseudo-structural indexing, depth-tracked cursors, payload-oblivious skipping, zero-copy `raw_json` / `raw_json_token` slicing, eager DOM vs. lazy On-Demand query equivalence on well-formed JSON, strict partial-validation separation on malformed unqueried values, circular object-key lookup correctness and termination, zero-wrap linear-pass sequential key lookup, cached sub-object handle scan savings vs. repeated root-to-leaf lookup, DOM allocation lower bounds, and every concrete JSON document/query example from Sections 1–3.
- **Out of scope**: Section 4 empirical hardware benchmarks (CPU throughput in GiB/s, instruction counts, branch mispredictions, and processor energy measurements) and SIMD/C++ implementation details (UTF-8 bit-parallel intrinsics, `std::string_view` memory layout, compiler codegen).

## Module Structure

All declarations live in `namespace Papers.arxiv_2312_17149` and are re-exported by `Papers/arxiv_2312_17149.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2312_17149/Syntax.lean` | JSON character classes, RFC 8259 number validation, string escape/unescape round-trip, `JsonValue` DOM tree, `WellFormedJson`, `UniqueKeys`, `domNodes`, canonical `serialize`, and Stage-1 `stage1Index`. |
| `Papers/arxiv_2312_17149/IndexStream.lean` | Stage-1 indexed token stream (`tokenizeIndexed`), exact structural encoding (`encodeTokensAt`), depth-tracked `JsonCursor` & `depthTrace`, payload-oblivious `skipValue`, and zero-copy `rawJsonSlice`. |
| `Papers/arxiv_2312_17149/DomParser.lean` | Eager DOM parser (`parseDom`, `parseDomDoc`), local value materialization (`parseValueAt`), path queries (`evalDomPath`, `parseAndQueryDom`), and eager rejection of invalid unqueried elements. |
| `Papers/arxiv_2312_17149/OnDemand.lean` | Lazy array prefix skipping (`skipArrayPrefix`), `ObjectHandle`, circular object-key search (`findFieldCircular`, `findFieldsSequential`), and lazy path navigation (`navigateOnDemand`, `evalOnDemandDoc`). |
| `Papers/arxiv_2312_17149/Equivalence.lean` | DOM / On-Demand query equivalence, zero-copy `rawJsonAtPath_serialize`, lazy partial-validation separation, sequential in-order zero-wrap optimality, cached sub-object scan savings, and DOM allocation bounds. |
| `Papers/arxiv_2312_17149/Examples.lean` | Concrete instantiations of Figure 1, Table 2, Stage-1 offsets, `[1,1b]`, Kostya sequential/wrapped lookups, Figure 4 `cars_json`, Section 3 caching, and duplicate-key sensitivity. |

## Correspondence with Source Paper (`main.tex`)

| Paper Section / Element (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2312_17149` |
| :--- | :--- |
| §1 JSON grammar, 6 structural chars, DOM tree (`main.tex:230-236, 246-306`, Fig. 1) | `isStructuralChar`, `isWellFormedNumber`, `JsonValue`, `WellFormedJson`, `domNodes`, `domNodes_arr_ge`, `domNodes_obj_ge`, `fig1Doc`, `fig1Doc_domNodes` |
| §2 Stage-1 pseudo-structural indexing (`main.tex:431-441`) | `stage1Index`, `stage1Index_lt_length`, `stage1Index_strictlyIncreasing`, `stage1Index_length_le`, `stage1Index_example_object`, `stage1Index_example_escaped_string`, `tokenizeIndexed_offsets_eq_stage1`, `tokenizeIndexed_serialize` |
| §3 Depth-tracked cursor & skipping (`main.tex:481-512, 540-568`, Table 2) | `JsonCursor`, `depthStep`, `depthTrace`, `skipBalanced_encodeTokens`, `skipValue_encodeTokens`, `skipValue_sameShape`, `fig1Doc_depth_checks` |
| §3 Lazy partial validation (`main.tex:493-498, 652`) | `parseDom_rejects_invalid_second_elem`, `lazy_validation_separation`, `invalidArray_lazy_separation` |
| §3 Circular object-key lookup & sequential scans (`main.tex:416-423, 513-527`, Fig. 3) | `ObjectHandle`, `findFieldCircular`, `findFieldCircular_cyclic_correct`, `findFieldCircular_uniqueKeys_eq_lookup`, `findFieldCircular_inOrder_step`, `findFieldsSequential_inOrder`, `kostya_sequential_zero_wraps`, `kostya_outOfOrder_wraps`, `duplicateKey_cursor_sensitivity` |
| §3 Zero-copy `raw_json` / `raw_json_token` (`main.tex:529-537`) | `rawJsonSlice`, `rawJsonSlice_encodeTokens`, `rawJsonAtPath`, `rawJsonAtPath_serialize`, `fig1Doc_rawJson_thumbnail` |
| §1 & §3 DOM vs. On-Demand equivalence & Fig. 4 (`main.tex:359-424, 593-615`) | `parseDomDoc_serialize`, `navigateOnDemand_encodeTokens`, `evalOnDemandPath_encodeTokens`, `evalOnDemandDoc_eq_evalDomPath`, `evalOnDemandDoc_eq_parseAndQueryDom`, `fig1Doc_queries`, `carsDoc_ondemand_queries` |
| §3 Cached sub-object handle vs. anti-pattern (`main.tex:633-649`) | `lookupSubobjectRepeated`, `lookupSubobjectCached`, `cached_subobject_fewer_outer_scans`, `antipattern_vs_cached_example` |

## Formalization Notes

- **64-byte block Stage-1 index count (`main.tex:441`, `arXiv:2312.17149`)**: Section 2 remarks that *"each 64-byte block [generates] between zero to 32 index values."* In general JSON inputs, consecutive single-character structural tokens (such as nested brackets) can each generate an index entry, so a 64-byte block can emit up to `64` index values. `stage1Index_length_le` establishes the sharp bound `(stage1Index doc).length ≤ doc.length`, and `stage1Index_replicate_lbrack` together with `stage1Index_block64_sharpness` constructs the explicit 64-character input `List.replicate 64 '['` yielding `(stage1Index (List.replicate 64 '[')).length = 64`.
- **Object key–colon ordering (`main.tex:516-517`, `arXiv:2312.17149`)**: Section 3 informally describes object key scanning as looking for string instances *"preceded by a colon character (`:`)"*, whereas RFC 8259 JSON objects (and all examples in the paper itself, e.g., `{"abc":2000}`, Figure 1, and Figure 4) place the colon immediately *after* the key string (`"key":value`). The formalization follows RFC 8259 and the paper's examples by matching a string token followed by a colon token.
