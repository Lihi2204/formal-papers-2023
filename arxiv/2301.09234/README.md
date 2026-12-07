# Refutations of Pebble Minimization via Output Languages (`arXiv:2301.09234`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Sandra Kiefer, Lê Thành Dũng Nguyên, and Cécilia Pradic,
*"Refutations of pebble minimization via output languages"* (`arXiv:2301.09234`).

All compiled definitions, examples, lemmas, claims, propositions, theorems, and corollaries of the
paper — including the cited external pillars (`lem:2dftoutpump`, `thm:interp-polyreg`,
`thm:pebble-to-macro`, and `thm:bridge`) — are proved unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero megatheorems, and zero custom
axioms, under `namespace Papers.arxiv_2301_09234` exported via `Papers/arxiv_2301_09234.lean`.

## Source & Attribution

- **Title**: *Refutations of pebble minimization via output languages*
- **Author(s)**: Sandra Kiefer, Lê Thành Dũng Nguyên, Cécilia Pradic
- **Copyright**: Copyright © 2023 Sandra Kiefer, Lê Thành Dũng Nguyên, Cécilia Pradic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.09234 (`arXiv:2301.09234v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

This formalization builds directly on `Mathlib`, `Cslib`, and `CslibFrontier` carriers:

- `Cslib.Computability.Languages.RegularLanguage`: regular languages (`Language.IsRegular`) and
  closure properties.
- `CslibFrontier.Logics.FirstOrder.Interpretation`: general first-order interpretations
  (`FirstOrder.Language.Interpretation`, `foModel`, bridged via `TwoDimFOInterp.toFOInterpretation`
  and `TwoDimFOInterp.represents_iff_foModel_equiv`).
- `CslibFrontier.Logics.SecondOrder.WordMSO.FirstOrder`: first-order word language `wordLanguage`,
  word structure, and satisfaction semantics (`wfEval`, `wfSat`).
- `CslibFrontier.Logics.SecondOrder.WordMSO.Composition` &
  `CslibFrontier.Logics.SecondOrder.WordMSO.ToRegular`: Büchi–Elgot–Trakhtenbrot conversion from
  word first-order sentences to regular languages (`Language.IsRegular`).
- `Mathlib`: `FirstOrder.Language` (`Term`, `BoundedFormula`, `Formula`, `Sentence`), `Language`,
  `Finset`, `Fintype`, `List`, and `Prod.Lex`.

## Formalization Notes

During formalization of `main.tex` (`arXiv:2301.09234`), two printed
first-order formulas required minor boundary clarifications to hold uniformly on all inputs; in both
cases the literal printed formula is formalized alongside a compiling counterexample theorem under
standard Lean axioms, together with the repaired formula that satisfies every downstream claim:

1. **Order formula in Example `exa:innsq-interp` (`main.tex:871-879`, `arXiv:2301.09234`):**
   The literal printed formula `innsqInterpLiteral` omits the guard `¬#(x₃)` (and corresponding
   non-`#` guards on the block-comparison disjunct and symmetric `#(x₁)` case) in the block-start
   predicate. On the two-letter input `[#, a]`, both `(0, 1)` and `(1, 0)` belong to the interpreted
   domain and satisfy `≤` in both directions (via `x₃ = y₃ = 0` in one direction and `x₃ = 0, y₃ = 1`
   in the other), violating antisymmetry; hence `innsqInterpLiteral` does not represent any output
   word on `[#, a]` (`Papers.arxiv_2301_09234.innsqInterpLiteral_not_represents_hash_a`) and
   evaluates to `[] ≠ [#, a] = innsq [#, a]`
   (`Papers.arxiv_2301_09234.innsqInterpLiteral_eval_ne_innsq`). Adding `¬#(x₃)` and the symmetric
   `#` guards yields `Papers.arxiv_2301_09234.innsqInterp`, which is two-sorted
   (`innsqInterp_isTwoSorted`) and satisfies `innsqInterp.eval = innsq` (`innsqInterp_eval`).

2. **Diagonal branch in Lemma `lem:engelfrieteries` (`main.tex:1092-1096`, `arXiv:2301.09234`):**
   In the literal printed order formula `psiInterpLiteral` for `Ψ(I)_≤`, the relativized relation
   `I_≤^relat(x̂₁, x̂₂, ŷ₁, ŷ₂)` is conjoined only in the off-diagonal disjunct
   `(x̂₁, x̂₂) ≠ (ŷ₁, ŷ₂)` and omitted in the diagonal disjunct `(x̂₁, x̂₂) = (ŷ₁, ŷ₂)`. On any
   interpretation `I` whose order formula is reflexive on its domain, `psiInterp` and
   `psiInterpLiteral` compute the exact same function
   (`Papers.arxiv_2301_09234.psiInterp_eval_eq_literal_of_refl`). However, on a non-reflexive
   interpretation `I_bad := ⟨fun _ => ⊤, ⊥⟩`, `I_bad.image = {[]}` whereas on `[some ()]` the
   diagonal disjunct makes `psiInterpLiteral I_bad` reflexive and produces `[.inl ()]`, whose
   erasure `[()]` does not lie in `I_bad.image`
   (`Papers.arxiv_2301_09234.psiInterpLiteral_not_isDComplete`). Conjoining
   `I_≤^relat(x̂₁, x̂₂, ŷ₁, ŷ₂)` in both branches yields `Papers.arxiv_2301_09234.psiInterp`, which
   preserves two-sortedness (`psiInterp_isTwoSorted`), commutes with erasing `PsiSep`
   (`eraseRight_psiInterp_eval`), and satisfies `IsDComplete I.image (psiInterp I).image`
   unconditionally (`psiInterp_isDComplete`).

## Module Architecture

The formalization consists of 50 submodules under `Papers/arxiv_2301_09234/` exported through
`Papers/arxiv_2301_09234.lean`:

- **Two-way transducers, SSTs, regular images, and Rozoy pumping:**
  `TwoWayDFT`, `PrefixLookahead`, `Lookahead`, `CrossingDFA`, `LocalVisits`, `FlatMapIdx`,
  `CopylessSST`, `Composition`, `PrefixSST`, `RozoyPumping`, `RegularClosure`.
- **Abstract pebble / blind hierarchies, inner squaring, and polyblind minimization:**
  `Pebble`, `Innsq`, `InnsqHelpers`, `InnsqRefutation`, `BlindPoly`, `BlindMin`,
  `PartialLookahead`, `PebbleMachine`, `PebbleMachineBack`, `PebbleMachineEquiv`.
- **Two-dimensional FO interpretations, examples, and `Ψ`-construction:**
  `FOInterpretation`, `PsiInterp`, `FOExamples`, `PsiLiteral`.
- **Macro tree transducers, Bridge Theorem, HD0L lower bound, and pebble-to-MTT compilation:**
  `MacroTree`, `BridgeTheorem`, `HD0LBound`, `EngelfrietBase`, `PebbleTree`, `PebbleTreeZipper`,
  `PebbleTreeInner`, `PebbleTreeDecomp`, `PebbleTreeString`.
- **Simon factorization, Colcombet coloring, and FO-to-polyregular compilation (`thm:interp-polyreg`):**
  `FactorForest`, `OrderBands`, `PebbleComb`, `FOIndiscern`, `FOActiveTypes`, `FOMono`, `FOBands`,
  `FOFormulas`, `FOPlanFormulas`, `FORectEval`, `FOBlockAlgebra`, `FOChainExtract`,
  `FOPlanComplete`, `FORectStep`, `FOBandStep`, `FOToPebble`.

## Theorem-by-Theorem Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Example `exa:innsq` (`main.tex:158-175`) | `InnsqAlpha`, `innsq`, `innsq_length_le_sq` (`Innsq.lean`) | Source takes any word `w ∈ {a,b,#}^*`. Lean takes `(w : List InnsqAlpha)` with `[Fintype InnsqAlpha]` (`\|InnsqAlpha\| = 3`) and no extra binders. | `innsq` maps `w₀ # ... # wₙ ↦ w₀^n # ... # wₙ^n` with quadratic length bound `(innsq w).length ≤ w.length ^ 2`. | Inductive 3-letter alphabet `InnsqAlpha`, `splitHash`, `List.intercalate`, `List.replicate`. | Concrete non-empty witness `witness_innsq_summary` checks `innsq [.a, .b, .hash, .b, .hash, .a]` by `rfl`; empty input `innsq [] = []` guarded. | `FAITHFUL` |
| Section 3.1 regular functions with origins (`main.tex:570-594`) | `TwoWayDFT`, `TwoWayDFT.evalOrigin`, `TwoWayDFT.eval`, `IsRegularOriginFun`, `IsRegularFun`, `isRegularFun_iff_exists_origin` (`TwoWayDFT.lean`) | Source fixes finite alphabets `Γ, Δ` and deterministic two-way transducers with endmarkers. Lean quantifies over `{Γ Δ : Type*}` with `[Fintype Q]` inside `TwoWayDFT`. | `TwoWayDFT.evalOrigin` records output-letter and input-position pairs `(c, i)` with `i : Fin w.length`, `eval = Prod.fst ∘ evalOrigin`, and `IsRegularFun f ↔ ∃ f°, IsRegularOriginFun f° ∧ ∀ w, f w = (f° w).map Prod.fst`. | Concrete two-way deterministic transducer machine `TwoWayDFT` with bounded visit termination (`runAux`, `evalOrigin`), zero proxy records. | Non-degenerate witness `witness_reverse_blind_and_pebble` on `List.reverse : List Bool → List Bool`; empty-word origin convention `evalOrigin [] = []` matches Remark `main.tex:595-602`. | `FAITHFUL` |
| Section 3.2 `pebble`, `Pebble_k`, `Blind_k` (`main.tex:613-626`) | `Marked`, `markAt`, `pebbleStep`, `blindStep`, `Pebble`, `Blind`, `IsPolyregular`, `IsPolyblind`, `pebble_one_eq_isRegularFun`, `blind_one_eq_isRegularFun`, `Pebble.growth_le`, `Blind.growth_le` (`Pebble.lean`) | Source defines `Pebble_k` and `Blind_k` inductively for `k ∈ ℕ` over finite alphabets using `pebble(f°, g)` and `blind(f°, g)`. Lean quantifies over `{Γ Δ : Type*}` with `[Finite Γ]` where finite-alphabet combinators are invoked. | `Pebble 0` and `Blind 0` are constant-`[]` functions; `Pebble (k + 1)` and `Blind (k + 1)` apply `pebbleStep` / `blindStep` to a regular origin function and `g ∈ Pebble k` / `Blind k`; `Pebble 1 = Blind 1 = IsRegularFun` and `O(n^k)` growth bounds hold. | `Marked Γ := Γ ⊕ Γ`, `markAt w i`, `pebbleStep`, `blindStep` directly on `IsRegularOriginFun`. | Joint witnesses `witness_innsq_summary` (`innsq ∈ Pebble 3`) and `witness_reverse_blind_and_pebble` (`List.reverse ∈ Blind 1 ∩ Pebble 1`); zero empty-alphabet vacuity. | `FAITHFUL` |
| Example `exa:innsq-pebble` (`main.tex:639-647`) | `innsq_mem_pebble_three` (`Innsq.lean`) | No extra hypotheses (`innsq : List InnsqAlpha → List InnsqAlpha`). | `innsq ∈ Pebble 3`, proved via explicit nested `pebbleStep` decompositions of regular origin functions. | `innsq`, `Pebble 3`, explicit `TwoWayDFT` origin transducers. | Verified on concrete 6-letter witness in `witness_innsq_summary`; standard Lean axioms only. | `FAITHFUL` |
| Section 3.2 Proposition (`main.tex:654-656`) | `PebbleTransducer`, `IsPebbleTransducerFun`, `mem_pebble_iff_pebbleTransducer` (`PebbleMachine.lean`, `PebbleMachineBack.lean`, `PebbleMachineEquiv.lean`) | Source asserts for all `k ≥ 1` that `Pebble_k` coincides with functions computed by `k`-pebble string transducers. Lean takes `{Γ Δ : Type*} [Finite Γ] {k : ℕ} (hk : 1 ≤ k) (f : List Γ → List Δ)`. | `f ∈ Pebble k ↔ IsPebbleTransducerFun k hk f`, proved in both directions via partial-lookahead elimination and sub-transducer simulation. | Explicit stack-based `k`-pebble transducer machine `PebbleTransducer` with coincidence masks (`coincMask`) and endmarkers. | Witnessed on `List.reverse` in `witness_reverse_blind_and_pebble`; holds for arbitrary output types `Δ` without requiring `Finite Δ`. | `FAITHFUL` |
| Theorem `thm:blind-min` (`main.tex:670-673`) | `mem_blind_iff_poly_growth` (`BlindPoly.lean`, `BlindMin.lean`) | Source states for all `k ∈ ℕ` that `Blind_k` equals polyblind functions of growth `O(n^k)`. Lean takes `{Γ Δ : Type*} [Finite Γ] {f : List Γ → List Δ} {k : ℕ}`. | `f ∈ Blind k ↔ (∃ ℓ, f ∈ Blind ℓ) ∧ ∃ C, ∀ w, (f w).length ≤ C * w.length ^ k`, proved via DFA-context polynomial length expansions and simultaneous pumping. | `Blind`, `SimpleDFA`, `IsCtxPoly`, `simultaneous_splice`, `Blind.minimize_on_regular`. | Non-degenerate witness `witness_reverse_blind_and_pebble` at `k = 1` on `Bool`; works for all `k : ℕ` including `k = 0`. | `FAITHFUL` |
| Corollary `cor:innsq-not-polyblind` (`main.tex:675-678`) | `innsq_not_polyblind` (`BlindMin.lean`) | No hypotheses. | `∀ ℓ : ℕ, innsq ∉ Blind ℓ`, deduced directly from `thm:blind-min`, `innsq_length_le_sq`, and `thm:counterexample` (`innsq ∉ Pebble 2`). | `innsq`, `Blind`, `Blind.subset_pebble`, `mem_blind_iff_poly_growth`. | Checked jointly in `witness_innsq_summary`; exact match with paper proof. | `FAITHFUL` |
| Section 3.3 regular image & Lemma `lem:2dftoutpump` (`main.tex:688-690`, `main.tex:768-777`) | `IsRegularImage`, `pumpWord`, `regular_image_pumping` (`CopylessSST.lean`, `PrefixSST.lean`, `RozoyPumping.lean`) | Source assumes `L ⊆ Δ^*` is the image of some regular function `f : Γ^* → Δ^*`. Lean takes `{Δ : Type*} {L : Set (List Δ)} (hL : IsRegularImage L)`. | `∃ k K, ∀ w ∈ L, K ≤ w.length → ∃ u v, w = pumpWord u v 1 ∧ (∃ i, v i ≠ []) ∧ (∀ i, (v i).length ≤ K) ∧ ∀ n, pumpWord u v n ∈ L`. | `IsRegularImage L := ∃ (Γ : Type) (_ : Fintype Γ) (f : List Γ → List Δ), IsRegularFun f ∧ L = Set.range f`; proved from scratch via 2DFT-to-copyless-SST translation. | Matches Rozoy's pumping lemma unconditionally under standard Lean axioms; covers arbitrary universe `Δ : Type*`. | `FAITHFUL` |
| Claim `clm:reg-image-right-shape` (`main.tex:696-705`) | `innsqInputShape`, `bAnbWord`, `exists_regularImage_of_innsq_pebble_two` (`InnsqRefutation.lean`) | Source assumes `innsq ∈ Pebble 2` (or agrees with a `Pebble 2` function on `innsqInputShape`). Lean takes `(hpeb : ∃ f, f ∈ Pebble 2 ∧ ∀ u ∈ innsqInputShape, f u = innsq u)`. | Produces a regular image `L ⊆ b{a,b}^*b ∪ {ε}` whose words are infixes of `innsq` outputs on `innsqInputShape` and which contains `bAnbWord n r` for arbitrarily large `n, r ≥ N`. | `IsRegularImage`, `innsqInputShape`, `bAnbWord`, `Pebble 2`. | Strictly generalizes the source hypothesis from `innsq ∈ Pebble 2` to agreement on `innsqInputShape`, supporting Remark `rem:deatomization` as well. | `GENERALIZES` |
| Theorem `thm:counterexample` (`main.tex:544-547`) & Remark `rem:deatomization` (`main.tex:551-557`) | `innsq_not_mem_pebble_two`, `no_pebble_two_agrees_innsq_on_inputShape` (`InnsqRefutation.lean`) | No hypotheses. | `innsq ∉ Pebble 2`, obtained as a corollary of the stronger `no_pebble_two_agrees_innsq_on_inputShape` via `exists_regularImage_of_innsq_pebble_two` and `regular_image_pumping`. | `innsq`, `Pebble 2`, `innsqInputShape`, `regular_image_pumping`. | Verified jointly in `witness_innsq_summary`; zero external axioms. | `FAITHFUL` |
| Definition `def:fo-interp` (`main.tex:815-837`) | `TwoDimFOInterp`, `TwoDimFOInterp.Represents`, `TwoDimFOInterp.eval`, `TwoDimFOInterp.image`, `TwoDimFOInterp.IsTwoSorted`, `TwoDimFOInterp.toFOInterpretation`, `represents_iff_foModel_equiv`, `isFODefinable_validDomain` (`FOInterpretation.lean`) | Source defines 2D FO interpretations `(I_c)_{c ∈ Ω}, I_≤` over `wordLanguage Γ` with domain `{p \| ∃ c, I_c(p)}` and output `ε` when `O^I_u` is not a word structure. Lean takes `{Γ Ω : Type*}` with formulas over `CslibFrontier`'s `wordLanguage Γ`. | `I.Represents u v` expresses isomorphism of `(I.dom u, relLetter, relLe)` with `v`; `I.eval u` returns the unique `v` or `[]` (`eval_length_le_sq : (I.eval u).length ≤ u.length ^ 2`); `toFOInterpretation` bridges directly to `CslibFrontier.Logics.FirstOrder.Interpretation`. | Upstream `CslibFrontier.Logics.SecondOrder.WordMSO.FirstOrder` (`wordLanguage`) and `CslibFrontier.Logics.FirstOrder.Interpretation`. | Uniqueness (`represents_unique`) and FO-definability of the valid domain (`isFODefinable_validDomain`) proved; non-degenerate witnesses in `witness_innsqInterp_polyregular_and_psi`. | `FAITHFUL` |
| Example `exa:interp0` (`main.tex:838-841`) | `AB`, `abSqWord`, `interp0`, `interp0_isTwoSorted`, `interp0_eval`, `interp0_image` (`FOExamples.lean`) | Source defines `a^n ↦ (a^{n-1} b)^{n-1}` over unary input alphabet `{a}` and output `{a, b}`. Lean uses `Unit` and `AB` (`\|AB\| = 2`). | `interp0.eval (List.replicate n ()) = abSqWord (n - 1)`, `interp0.image = { v \| ∃ m, v = abSqWord m }`, and `interp0.IsTwoSorted`. | `TwoDimFOInterp Unit AB`, `abSqWord`. | Handles `n = 0` (`interp0.eval [] = []`) and `n = 1` (`interp0.eval [()] = []`) cleanly without junk values. | `FAITHFUL` |
| Example `exa:innsq-interp` (`main.tex:842-882`) | `innsqInterp`, `innsqInterp_isTwoSorted`, `innsqInterp_eval`, `innsqInterpLiteral`, `innsqInterpLiteral_not_represents_hash_a`, `innsqInterpLiteral_eval_ne_innsq` (`FOExamples.lean`) | Source constructs a two-sorted 2D FO interpretation computing `innsq` on `InnsqAlpha`. Literal order formula omits `¬#(x₃)` and symmetric `#` guards. | Literal formula fails on `[#, a]` (`innsqInterpLiteral_eval_ne_innsq`); repaired `innsqInterp` satisfies `innsqInterp.IsTwoSorted` and `innsqInterp.eval = innsq`. | `TwoDimFOInterp InnsqAlpha InnsqAlpha`, `wfInnsqBlockStart`, `HasTwoSorted`. | Both disproof and sharp repair proved unconditionally under standard Lean axioms; logged in `## Formalization Notes` and witnessed in `witness_innsq_summary`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Theorem `thm:interp-polyreg` (`main.tex:884-887`) | `twoDimFOInterp_polyregular` (`FactorForest.lean` .. `FOToPebble.lean`) | Source states every function specified by a (2D) first-order interpretation is polyregular (`∈ ⋃_k Pebble_k`). Lean takes `{Γ Ω : Type*} [Finite Γ] [Finite Ω] (I : TwoDimFOInterp Γ Ω)`. | `IsPolyregular I.eval ∧ ∀ u, (I.eval u).length ≤ u.length ^ 2`, proved from scratch via Simon factorization forests, Colcombet deterministic coloring, FO indiscernibility/active types, and recursive rectangle decomposition. | `TwoDimFOInterp`, `IsPolyregular`, `colcombetFull`, `ValidRectWord`, `StepPlan`, `MatchesPlan`. | Unconditional proof under standard Lean axioms (zero megatheorems); instantiated non-degenerately on `innsqInterp`, `iterInterp 1`, and `iterInterp 2`. | `FAITHFUL` |
| Theorem `thm:polyblind-refutation` (`main.tex:908-911`) | `polyblind_conjecture_refutation` (`FOExamples.lean`) | Source refutes the conjecture of Nguyen–Pradic (2021, §10) by exhibiting a two-sorted 2D FO interpretation whose function is not polyblind. No extra binders. | `∃ Γ Ω (_ : Fintype Γ) (_ : Fintype Ω) (I : TwoDimFOInterp Γ Ω), I.IsTwoSorted ∧ ∀ ℓ, I.eval ∉ Blind ℓ`, witnessed by `innsqInterp`. | `TwoDimFOInterp.IsTwoSorted`, `innsqInterp`, `innsq_not_polyblind`. | Witness alphabet `InnsqAlpha` has cardinality 3; directly pairs `innsqInterp_isTwoSorted`, `innsqInterp_eval`, and `innsq_not_polyblind`. | `FAITHFUL` |
| Claim `clm:clarification-mtt` (`main.tex:988-991`) | `TDTT_R`, `MTT`, `IsMTT`, `IsMTTPow`, `IsSOMTTPow`, `ImageSOMTTPow`, `isSOMTTPow_one_iff` (`MacroTree.lean`) | Source characterizes `SO(MTT^1)` as `{ yield ∘ f \| f computed by a TDTT_R }`. Lean takes `{Γ : RankedAlphabet.{u}} {Ω : Type v} [Fintype Ω] [DecidableEq Ω] (φ : RankedTree Γ → List Ω)`. | `IsSOMTTPow 1 φ ↔ ∃ Δ label (T : TDTT_R Γ Δ), φ = treeYield label ∘ T.run`, proved in both directions via `yieldTDTTRToMTT` and `MTT_R.toMTT`. | Concrete ranked trees `RankedTree`, bottom-up tree automata `BTA`, top-down tree transducers with regular lookahead `TDTT_R`, and macro tree transducers `MTT`. | Universe-polymorphic in input ranked alphabet and output alphabet; no surrogate tree types. | `FAITHFUL` |
| Definition `def:d-complete` (`main.tex:1010-1021`) | `eraseRight`, `interleaveSep`, `IsDeltaComplete`, `IsDComplete` (`FOInterpretation.lean`) | Source defines `Δ`-completeness and `d`-completeness for languages `L ⊆ Σ^*` and `L' ⊆ (Σ ⊔ Δ)^*`. Lean models disjoint union cleanly as `Ω ⊕ Θ` with `eraseRight : List (Ω ⊕ Θ) → List Ω`. | `IsDComplete L L'` holds iff `(∀ w ∈ L', eraseRight w ∈ L)` and `IsDeltaComplete L L'` (every `v ∈ L` admits a witnessing word in `L'` with distinct non-empty separator blocks between positions of `v`). | `Sum` (`Ω ⊕ Θ`), `eraseRight`, `interleaveSep`. | Disjointness `Σ ∩ Δ = ∅` is enforced structurally by `Ω ⊕ Θ`; witnessed on `innsqInterp` in `witness_innsqInterp_polyregular_and_psi`. | `FAITHFUL` |
| Theorem `thm:bridge` (`main.tex:1005-1009`) | `bridge_theorem` (`BridgeTheorem.lean`) | Source takes `k ≥ 1`, `L' ∈ Image(SO(MTT^{k+1}))`, and `L'` `d`-complete for `L`. Lean takes `{k : ℕ} (hk : 1 ≤ k) {Ω : Type u} {Θ : Type w} [Fintype Ω] [DecidableEq Ω] [Fintype Θ] [DecidableEq Θ] {L} {L'} (hL' : L' ∈ ImageSOMTTPow (k + 1) (Ω ⊕ Θ)) (hdc : IsDComplete L L')`. | `L ∈ ImageSOMTTPow k Ω`, proved from scratch via the Engelfriet–Vogler `MTT` bridge construction without external axioms. | `ImageSOMTTPow`, `IsDComplete`, `MTT`, `TDTT_R`. | Directly invoked in the inductive step of `iterInterp_not_mem_imageSOMTTPow`; matches all source hypotheses 1:1. | `FAITHFUL` |
| Lemma `lem:engelfrieteries` (`main.tex:1030-1032`) & Remark (`main.tex:1104-1106`) | `PsiSep`, `psiInterp`, `psiInterp_isTwoSorted`, `eraseRight_psiInterp_eval`, `psiInterp_isDComplete`, `psiInterpLiteral`, `psiInterp_eval_eq_literal_of_refl`, `psiInterpLiteral_not_isDComplete` (`PsiInterp.lean`, `PsiLiteral.lean`) | Source takes any 2D FO interpretation `I : Γ^* → Ω^*` and constructs `Ψ(I)` whose image is `d`-complete for `I.image`, preserving two-sortedness. Lean takes `{Γ Ω : Type*} [Fintype Ω] (I : TwoDimFOInterp Γ Ω)`. | Literal formula fails `IsDComplete` on non-reflexive `I_bad` (`psiInterpLiteral_not_isDComplete`); repaired `psiInterp` satisfies `psiInterp_isDComplete`, `eraseRight_psiInterp_eval`, and `psiInterp_isTwoSorted`, and agrees with `psiInterpLiteral` on all reflexive `I`. | `Option Γ` (`none` = `♣`), `Ω ⊕ PsiSep` (`□`, `◇`), `wfRelativize`, `wfClubBlock`. | Disproof and unconditional repair proved under standard Lean axioms; logged in `## Formalization Notes` and witnessed on `innsqInterp` in `witness_innsqInterp_polyregular_and_psi`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Theorem `thm:engelfrieteries` (`main.tex:927-934`) | `interp0_not_mem_imageSOMTTPow_one`, `iterInterp`, `iterInterp_isTwoSorted`, `iterInterp_not_mem_imageSOMTTPow`, `engelfrieteries_theorem` (`HD0LBound.lean`, `EngelfrietBase.lean`) | Source quantifies over any `k ≥ 1`. Lean takes `{k : ℕ} (hk : 1 ≤ k)`. | Produces finite alphabets `Γ_in, Ω_out` and a two-sorted 2D FO interpretation `I` with `Set.range I.eval ∉ ImageSOMTTPow k Ω_out` and `Set.range g ≠ Set.range (stringToTree ∘ I.eval)` for every `g ∈ IsMTTPow k`. | `iterInterp`, `interp0`, `psiInterp`, `bridge_theorem`, `hd0l_not_abSqWord_unbounded`. | Base case `k = 1` proved via HD0L growth bound (`HD0LBound.lean`); induction uses `bridge_theorem` and `psiInterp_isDComplete`. | `FAITHFUL` |
| Theorem `thm:pebble-to-macro` (`main.tex:940-943`) | `PebbleTreeTransducer`, `IsPebbleTreeFun`, `pebble_tree_to_mtt`, `pebbleTransducer_to_pebbleTree`, `pebble_subset_so_mttPow` (`PebbleTree.lean` .. `PebbleTreeString.lean`) | Source states every tree-to-tree function computed by a `k`-pebble tree transducer (`k ≥ 1`, paper's indexing) lies in `MTT^k`, and applies it to strings encoded as unary trees. Lean takes `{k : ℕ} (hk : 1 ≤ k) {Γ Δ : RankedAlphabet.{0}} {f} (hf : IsPebbleTreeFun k f)`. | `IsMTTPow k f`, plus string-transducer corollary `pebble_subset_so_mttPow : f ∈ Pebble k → IsSOMTTPow k (f ∘ treeToString) ∧ Set.range f ∈ ImageSOMTTPow k Δ`. | Explicit `k`-pebble tree transducer `PebbleTreeTransducer`, tree-zipper decomposition (`PebbleTreeZipper`, `PebbleTreeInner`), `stringRankedAlphabet`, `stringToTree`, `treeToString`. | Proved unconditionally under standard Lean axioms by induction on `k` via zipper-context encoding and single-pebble MTT compilation. | `FAITHFUL` |
| Main refutation of pebble minimization (Section 1 & Section 5 Corollary, `main.tex:945-951`) | `iterInterp_not_mem_pebble`, `engelfrieteries_not_mem_pebble`, `iterInterp_polyregular_not_pebble`, `pebble_minimization_refutation` (`PebbleTreeString.lean`, `FOToPebble.lean`) | Source quantifies over every `k ≥ 1`. Lean takes `{k : ℕ} (hk : 1 ≤ k)`. | Produces finite alphabets `Γ, Ω` and `f : List Γ → List Ω` (`f = (iterInterp (k - 1)).eval`) such that `IsPolyregular f`, `∀ u, (f u).length ≤ u.length ^ 2`, `f ∉ Pebble k`, and `∀ {Γ'} [Finite Γ'] (h : List Γ' → List Ω), h ∈ Pebble k → Set.range h ≠ Set.range f`. | `iterInterp`, `twoDimFOInterp_polyregular`, `iterInterp_not_mem_pebble`, `pebble_subset_so_mttPow`, `iterInterp_not_mem_imageSOMTTPow`. | Non-degenerate concrete witnesses at `k = 2` (`\|Γ\| = 2, \|Ω\| = 4`) and `k = 3` (`\|Γ\| = 3, \|Ω\| = 6`) verified in `witness_pebble_minimization_refutation_two_three`. | `FAITHFUL` |

## Verification

Built and checked with:

- `lake build`
- `lake exe module-system Papers.arxiv_2301_09234`
- `lake exe axioms --module Papers.arxiv_2301_09234`
- `lake exe runLinter --no-build`
