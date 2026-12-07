# On Semi-Peano Algebras (`arXiv:2306.12429v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Carles Cardó, *"On semi-Peano algebras"* (`arXiv:2306.12429v1`), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external
megatheorems and zero unproven hypotheses.

## Formalization Notes

All notes below refer to the compiled source `SEMIPEANO.tex` of
Carles Cardó, *"On semi-Peano algebras"*, `arXiv:2306.12429v1` (2023). None of these boundary
points affect the paper's main classification results (Section 3, Proposition 3.2, Lemma 3.3,
Lemma 3.4, Proposition 3.5, and Theorem 3.6).

### 1. Finite and One-Element Semi-Peano Algebras (`SEMIPEANO.tex`, Section 1, lines 123–124)

- **Source passage (`arXiv:2306.12429v1`, Section 1, lines 123–124)**:
  1. *"In particular, only the class of algebras with a single operation possesses trivial
     algebras."*
  2. *"Consequently, a non-trivial semi-Peano algebra is finite if and only if it is nullary or
     mono-unary."*
- **Formalization note**:
  1. In addition to signatures with a single fundamental operation
     (`subsingleton_sigma_functions_of_subsingleton` in `Basic.lean`), the empty signature with zero
     operations also admits a one-element semi-Peano algebra. Accordingly, `Basic.lean` states the
     exact upper bound `Subsingleton (Σ k, L.Functions k)` (at most one fundamental operation), and
     `unit_emptyLanguage_isSemiPeano` in `ExamplesAndGraphs.lean` exhibits the one-element
     `Language.empty`-structure on `Unit` with zero operations.
  2. The preceding paragraph proves the forward implication: every *finite* nontrivial semi-Peano
     algebra is either purely nullary or mono-unary
     (`finite_nontrivial_semiPeano_nullary_or_monounary` in `Basic.lean`). The converse implication
     does not hold without finiteness, since `(ℕ; succ)` (cited at the opening of Section 1) is an
     infinite nontrivial mono-unary semi-Peano algebra (`infinite_monounary_isSemiPeano` in
     `ExamplesAndGraphs.lean`).

### 2. Empty Intersections and Unsatisfiable Relation Sets in `\boxminus(R)` (`SEMIPEANO.tex`, Section 2, lines 196–198)

- **Source passage (`arXiv:2306.12429v1`, Section 2, lines 196–198, Definition 2.3)**:
  *"The arbitrary intersection of closed and balanced congruences is closed and balanced. Therefore,
  the following definition makes sense. ... Given an absolutely free algebra `\Free(X)` and a subset
  `R \subseteq \Free(X)^2`, the least closed and balanced congruence on `\Free(X)` containing `R`
  is denoted by `\boxminus(R)`."*
- **Formalization note**:
  While every intersection (including the empty intersection `sInf ∅ = ⊤`) of closed congruences is
  closed (`isClosedCongruence_sInf` in `UnaryAndCongruences.lean`), the universal congruence `⊤` on
  a nonempty carrier fails to be balanced whenever the signature has at least two distinct operation
  symbols (`top_not_isBalancedCongruence_of_nontrivial` and `empty_sInf_not_isBalancedCongruence`
  in `ExamplesAndGraphs.lean`). Consequently, if `R` forces two distinct operation symbols to agree
  — for example `R = {(f(x), g(x))}` with `f ≠ g` on `(unaryLanguage Bool).Term Unit` — no closed
  and balanced congruence contains `R`, and `spConGen R = ⊤` is not balanced
  (`spConGen_clash_eq_top_and_not_balanced` in `ExamplesAndGraphs.lean`). Nonempty intersections of
  balanced congruences are always balanced (`isBalancedCongruence_sInf`), `spConGen R` is balanced
  whenever at least one closed and balanced congruence contains `R`
  (`isBalancedCongruence_spConGen`), and `IsFinitelyPresentedSP` explicitly includes the condition
  that the presenting congruence `spConGen R` is closed and balanced (`isFinitelyPresentedSP_iff_spConGen`).
  In particular, every single-word cyclic relation `peanoRel ω` admits a closed and balanced
  congruence (`isClosedCongruence_peanoCong`, `isBalancedCongruence_peanoCong`).

### 3. Transitivity of the Direct Word-Orbit Relation (`SEMIPEANO.tex`, Section 2, line 215)

- **Source passage (`arXiv:2306.12429v1`, Section 2, line 215)**:
  *"Consider the following relation in a unary algebra: `x \sim y` if and only if there is a word
  `\varphi` such that `\varphi(x)=y` or `\varphi(y)=x`. `\sim` is an equivalence relation and
  defines a partition of the algebra into `\amalg`-irreducible subalgebras."*
- **Formalization note**:
  The direct word-orbit relation `UnaryOrbitRel x y` (`∃ φ, φ • x = y ∨ φ • y = x`) is reflexive
  and symmetric on every unary algebra, and it is an equivalence relation on every mono-unary
  semi-Peano algebra (`unaryOrbitRel_equivalence_of_subsingleton` in `Decomposition.lean`). However,
  transitivity fails both on multi-unary Peano algebras — on `(unaryLanguage Bool).Term Unit`,
  `false • var ()` and `true • var ()` are each related to `var ()` but not to one another
  (`not_isTrans_orbitRel_termBool` in `ExamplesAndGraphs.lean`) — and on non-semi-Peano mono-unary
  algebras such as `(Fin 3; const 2)` (`not_isTrans_orbitRel_fin3` in `ExamplesAndGraphs.lean`).
  Passing to its equivalence closure `Relation.EqvGen UnaryOrbitRel` yields the connected-component
  partition, which on any multi-unary semi-Peano algebra is characterized by sharing a common word
  ancestor `∃ w φ ψ, φ • w = x ∧ ψ • w = y` (`eqvGen_unaryOrbitRel_iff_exists_common_root` in
  `Decomposition.lean`).

### 4. Coproduct Irreducibility vs. Cyclicity Without Minimal Generating Sets (`SEMIPEANO.tex`, Section 2, line 215 & Section 3, line 256)

- **Source passage (`arXiv:2306.12429v1`, Section 2, line 215 & Section 3, line 256)**:
  *"Cyclic unary algebras are always `\amalg`-irreducible. The reciprocal is not in general true,
  except for semi-Peano algebras, as it is shown in the Proposition 3.2."* / *"By Proposition 3.2,
  a unary semi-Peano algebra is `\amalg`-irreducible if and only if it is cyclic."*
- **Formalization note**:
  Proposition 3.2 assumes that the unary semi-Peano algebra admits a
  minimal generating set `A` (and nonemptiness excludes the degenerate empty carrier). Without a
  minimal generating set, the bi-infinite successor algebra `(ℤ; (· + 1))` over `unaryLanguage Unit`
  is a nonempty mono-unary semi-Peano algebra that is coproduct-irreducible yet not cyclic and
  admits no minimal generating set (`isSemiPeano_intSucc`, `isCoprodIrreducible_intSucc`,
  `not_isCyclicUnary_intSucc`, `not_isMinimalGeneratingSet_intSucc` in `ExamplesAndGraphs.lean`).
  Under the hypotheses of Proposition 3.2 — existence of a minimal generating set (and hence for
  every finitely generated nonempty unary semi-Peano algebra) — coproduct irreducibility and
  cyclicity are equivalent (`isCoprodIrreducible_iff_isCyclic_of_minimalGeneratingSet` and
  `isCoprodIrreducible_iff_isCyclic_of_fg` in `Decomposition.lean`).

### 5. Informal Partial Orbit Listing and Semi-Peano Quotient Convention in Section 3 (`SEMIPEANO.tex`, lines 385 & 445)

- **Source passage (`arXiv:2306.12429v1`, Section 3, lines 385 & 445)**:
  1. Line 385 displays `\langle 1 \rangle = \{1, 3, 4, 6, 8, 10, 13, 16, \ldots\}` for the second
     component unarisation `\mathfrak{U}_2(\mathcal{G})` of `x \diamond y = \frac{1}{2}(x^2 + y^2 +
     2xy - x - 3y + 2)` on `\mathbb{N} = \{1, 2, 3, \ldots\}`.
  2. Line 445 remarks: *"The algebra `\Peano/fg^2f^2` has no proper quotients, Figure 1."*
- **Formalization note**:
  1. In `\mathfrak{U}_2(\mathcal{G})`, `1 \diamond 4 = 7`, `2 \diamond 3 = 8`, `2 \diamond 4 = 12`,
     `3 \diamond 3 = 13`, and `5 \diamond 1 = 15` all lie in `\langle 1 \rangle` (so `7, 12, 15 \in
     \langle 1 \rangle` as well), whereas `3 \diamond 2 = 9` and `1 \diamond 5 = 11` lie in
     `\langle 2 \rangle`; the exact partition `\mathbb{N}^+ = \langle 1 \rangle \sqcup
     \langle 2 \rangle` and isomorphism `\mathfrak{U}_2(\mathcal{G}) \cong \Peano/\diamond_1 \amalg
     \Peano/\diamond_1` hold as stated (`diamondUnary2_disjoint_closures`,
     `diamondUnary2_union_closures`, `diamondUnary2Equiv` in `ExamplesAndGraphs.lean`).
  2. On line 445, *"quotients"* refers to quotients within the class `\mathbf{SP}` of semi-Peano
     algebras (i.e., modulo closed and balanced congruences, per Lemma 2.2): for every primitive
     nonempty word `\omega` — and in particular `\omega = fg^2f^2` — every closed and balanced
     congruence on `\Peano/\omega` is `\bot` and every surjective homomorphism onto a semi-Peano
     algebra is bijective (`eq_bot_of_isClosed_isBalanced_of_isPrimitiveWord`,
     `eq_bot_of_isClosed_isBalanced_pentagon`, `pentagon_surjective_hom_bijective` in
     `ExamplesAndGraphs.lean`), whereas the universal unary congruence `\top` on `\Peano/fg^2f^2`
     yields a 1-element unary algebra outside `\mathbf{SP}`
     (`pentagon_top_congruence_ne_bot_and_not_semiPeano`).

## Source & Attribution

- **Title**: *On semi-Peano algebras*
- **Author(s)**: Carles Cardó
- **Copyright**: Copyright © 2023 Carles Cardó (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.12429 (`arXiv:2306.12429v1`); arXiv math.RA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, examples, and figure-illustrated properties in
`arXiv:2306.12429v1` are formalized inside `namespace Papers.arxiv_2306_12429` on Mathlib's
first-order model-theoretic structures (`FirstOrder.Language`, `FirstOrder.Language.Term`,
`FirstOrder.Language.Substructure`, `FreeMonoid`, `PNat`) and `PaperLib` universal-algebraic
congruences and direct products (`FirstOrder.Language.Congruence`, `FirstOrder.Language.Term.evalHom`):

1. **Section 1 (`Basic.lean`, `ExamplesAndGraphs.lean`)**:
   - Decomposable elements, semi-Peano algebras (`IsSemiPeano`), and Peano algebras (`IsPeano`),
     identification of Peano algebras over algebraic signatures with absolutely free term algebras
     (`instIsPeanoTerm`, `peanoEquivTerm`), and algebraic induction (`peano_induction`).
   - Closure of semi-Peano algebras under substructures (`Substructure.instIsSemiPeano`) and
     nonempty direct products (`instIsSemiPeanoPi`), failure of closure under quotients
     (`exists_quotient_not_isSemiPeano`), and arity and operation bounds for finite semi-Peano
     algebras (`subsingleton_sigma_functions_of_finite_non_nullary`,
     `finite_nontrivial_semiPeano_arity`, `finite_nontrivial_semiPeano_nullary_or_monounary`).
   - Jónsson–Tarski algebras (`IsJonssonTarski`, `jonssonTarski_reduct_isSemiPeano`), generalized
     Jónsson–Tarski algebras and component unarisations (`IsGenJonssonTarski`,
     `unarisation_genJonssonTarski_isSemiPeano`), and the magma `FreeIdemMagma`
     (`I * F ≅ ⟨a, b | a ≈ a + a⟩`, `isSemiPeano_freeIdemMagma`, `not_isPeano_freeIdemMagma`,
     `not_iso_freeMagma_freeIdemMagma`, `not_isJonssonTarski_freeIdemMagma`,
     `freeIdemMagma_coprod_universal`).

2. **Section 2 (`UnaryAndCongruences.lean`, `CyclicPresentations.lean`, `Decomposition.lean`)**:
   - Closed and balanced congruences (`IsClosedCongruence`, `IsBalancedCongruence`), equivalence
     between semi-Peano homomorphic images/quotients and closed balanced kernels
     (`isSemiPeano_quotient_iff`, `isSemiPeano_range_iff`), freeness of term algebras in the class
     of semi-Peano algebras (`term_free_for_semiPeano`, `equiv_term_of_spFree`), generated closed
     and balanced congruences (`spConGen`), and finite presentations (`IsFinitelyPresentedSP`).
   - Multi-unary signatures (`unaryLanguage`), `FreeMonoid F` word actions (`instMulActionFreeMonoid`,
     `termEquivWordProd`), prefix/suffix word quotients (`wordPrefixDiv`, `wordSuffixDiv`), word
     conjugacy (`WordConjugate`), binary and indexed free products (`instStructureBinaryCoprod`,
     `instStructureSigmaCoprod`), coproduct irreducibility (`IsCoprodIrreducible`), cyclicity
     (`IsCyclicUnary`), and orbit connectivity (`UnaryOrbitRel`).

3. **Section 3 (`CyclicPresentations.lean`, `Decomposition.lean`, `ExamplesAndGraphs.lean`)**:
   - Prefix division law in unary semi-Peano algebras (`prefix_of_smul_eq`).
   - Coproduct decomposition over minimal generating sets (`minimalGenCoprodEquiv`), equivalence of
     coproduct irreducibility and cyclicity for algebras with a minimal (or finite) generating set
     (`isCoprodIrreducible_iff_isCyclic_of_minimalGeneratingSet`), and invariance of rank
     (`minimalGeneratingSetEquiv`, `HasUnarySPRank`, `unarySPRank`).
   - Weight-reduction theorem reducing every cyclic finitely presented unary semi-Peano algebra to
     `PeanoQuotient F ω` (`exists_peanoQuotient_iso_of_cyclic_finitelyPresented`).
   - Stabilizer and fixed-point word structure of `PeanoQuotient F ω` (`smul_peanoGen_eq_self`,
     `smul_peanoGen_eq_smul`, `wordConjugate_pow_of_smul_eq_self`) and isomorphism characterization
     `PeanoQuotient F ω ≃ PeanoQuotient F ω' ↔ WordConjugate ω ω'`
     (`peanoQuotient_iso_iff_wordConjugate`).
   - Structure theorem classifying finitely presented unary semi-Peano algebras of rank `n` up to
     factor permutation and word conjugacy (`exists_peanoCoprod_iso`, `peanoCoprod_iso_iff`,
     `finitelyPresented_unary_semiPeano_classification`).
   - Concrete Cantor-type Jónsson–Tarski groupoid `(ℕ+; diamond)` and decompositions of its second
     and first component unarisations (`diamondUnary2Equiv`, `diamondUnary1Equiv`), unique directed
     cycle and generators of `PeanoQuotient F ω` (`peanoCycleSet`,
     `closure_singleton_peanoQuotient_eq_top_iff`), freeness of proper subalgebras
     (`isPeano_proper_substructure_of_isCyclicUnary`), quotient maps for `q ∣ p`
     (`peanoQuotientPowHom`, `hexagonToTriangleHom`), and absence of proper semi-Peano quotients
     for primitive words (`eq_bot_of_isClosed_isBalanced_pentagon`).

Minor boundary statement discrepancies in Sections 1–3 (with formal counterexamples and repaired
statements) are documented in `## Formalization Notes`.
