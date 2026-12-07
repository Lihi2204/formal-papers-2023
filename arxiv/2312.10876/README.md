# An Alternative Definition of Tense Operators on Residuated Lattices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ismael Calomino, Gustavo Pelaitay, and William Zuluaga Botero**,
*"An alternative definition of tense operators on residuated lattices"*,
`arXiv:2312.10876v1` (`math.LO`, 2023).

## Formalization Notes

The notes below record six mathematical statement discrepancies and typographical items encountered
while formalizing Ismael Calomino, Gustavo Pelaitay, and William Zuluaga Botero,
*"An alternative definition of tense operators on residuated lattices"*, `arXiv:2312.10876v1`
(`main.tex`). Each item below gives the exact compiled-source
location, a compiling finite counterexample satisfying all standing assumptions of the paper, and
the corresponding amended statement proved in `namespace Papers.arxiv_2312_10876`.

---

### 1. Section 2, Proposition 3(8) (`main.tex` line 119)

- **Compiled statement**: In any ICRDL-algebra `L` (`⟨L, ∨, ∧, *, →, 0, 1⟩`), double negation
  distributes over finite meets: `¬¬(x ∧ y) = ¬¬x ∧ ¬¬y`.
- **Analysis**: While `¬¬x * ¬¬y ≤ ¬¬(x * y)` and `¬¬(¬¬x * ¬¬y) = ¬¬(x * y)` hold in every
  ICRDL-algebra (`ICRDLAlgebra.neg_neg_mul_le`, `ICRDLAlgebra.neg_neg_mul_neg_neg`), `¬¬` need not
  preserve lattice meets `∧` when `L` is not pseudocomplemented (`x ∧ ¬x = 0` fails). On the
  5-element bounded distributive lattice `FiveElemDrastic = {0 < a, b < c < 1}` (`a ∧ b = 0`,
  `a ∨ b = c`) equipped with the drastic monoidal product (`x * 1 = 1 * x = x`, and `x * y = 0` for
  `x, y < 1`), the residual negation satisfies `¬0 = 1`, `¬1 = 0`, and `¬x = c` for
  `x ∈ {a, b, c}`. Hence `¬¬a = ¬c = c` and `¬¬b = ¬c = c`, whereas
  `¬¬(a ∧ b) = ¬¬0 = 0 ≠ c = ¬¬a ∧ ¬¬b`.
- **Lean counterexample**: `Papers.arxiv_2312_10876.FiveElemDrastic.not_neg_neg_inf`
  (`Papers/arxiv_2312_10876/ICRDLCounterexamples.lean`).
- **Formalization**: In every ICRDL-algebra one has `¬¬(x ∧ y) ≤ ¬¬x ∧ ¬¬y`
  (`ICRDLAlgebra.neg_neg_inf_le`), and equality `¬¬(x ∧ y) = ¬¬x ∧ ¬¬y` holds whenever
  `IsPseudocomplemented L` (`ICRDLAlgebra.neg_neg_inf_of_isPseudocomplemented` in
  `Papers/arxiv_2312_10876/ICRDL.lean`).

---

### 2. Section 2, Regular Algebra Distributivity (`main.tex` line 123)

- **Compiled statement**: For any ICRDL-algebra `L`, the regular elements
  `Reg(L) = {x ∈ L | ¬¬x = x}` equipped with `x ∨_r y = ¬¬(x ∨ y)`, `∧`, `x ·_r y = ¬¬(x * y)`,
  `→`, `0`, and `1` form an ICRDL-algebra (in particular, a *distributive* residuated lattice; cf.
  Cignoli and Torrens Torrell 2004).
- **Analysis**: Because `¬¬` is a multiplicative nucleus on `L` (`ICRDLAlgebra.isNucleus_neg_neg`),
  `Reg(L)` is always a bounded integral commutative residuated lattice
  (`ICRDLAlgebra.Regular.instCommResiduatedLattice`). However, the nuclear join `x ∨_r y = ¬¬(x ∨ y)`
  need not distribute over `∧` even when `L` itself is distributive: `TenElemNonDistribReg` is a
  10-element finite distributive residuated lattice (`{0} ⊕ Bool³ ⊕ {1}`) whose 7-element regular
  subposet `Reg(L)` contains the 5-element non-distributive diamond `M₃`.
- **Lean counterexample**: `Papers.arxiv_2312_10876.TenElemNonDistribReg.not_distrib_regular`
  (`Papers/arxiv_2312_10876/ICRDLCounterexamples.lean`).
- **Formalization**: `Regular L` carries a canonical bounded `CommResiduatedLattice` structure with
  `1 = ⊤` (`ICRDLAlgebra.Regular.instCommResiduatedLattice`), and by Theorem 5
  (`ICRDLAlgebra.isPseudocomplemented_iff_regular_boolean` in `Papers/arxiv_2312_10876/ICRDL.lean`),
  `Regular L` is a Boolean algebra (hence distributive) if and only if `IsPseudocomplemented L`.

---

### 3. Section 3.1, Remark 8 Operator Table (`main.tex` lines 213–229)

- **Compiled statement**: Exhibits a 6-element Heyting algebra `L = {0, a, b, c, d, 1}`
  (`0 < a, b < c < 1`, `a < d < 1`, `a ∧ b = 0`, `c ∧ d = a`, `c ∨ d = 1`) with an explicit
  operator table for `G, H, F, P` intended to define a tense Heyting (hence tense ICRDL) algebra in
  which `F` and `P` differ from Bakhshi's operators `F_B(x) = ¬G(¬x)` and `P_B(x) = ¬H(¬x)`.
- **Analysis**: In the printed table (`G(b) = 0`, `P(b) = b`, `H(a) = 0`, `H(c) = c`), the pair
  `(P, G)` does not form a Galois connection (`P(b) = b ≤ b` whereas `b ≰ G(b) = 0`, violating
  `(T1)`), and `H(a ∨ b) = H(c) = c ≰ b = 0 ∨ b = H(a) ∨ P(b)` violates `(T5)`.
- **Lean counterexamples**:
  `Papers.arxiv_2312_10876.SixElemRemark1.published_table_fails_T1` and
  `Papers.arxiv_2312_10876.SixElemRemark1.published_table_fails_T5`
  (`Papers/arxiv_2312_10876/TenseICRDLCounterexamples.lean`).
- **Formalization**: On the same 6-element Heyting lattice `SixElemRemark1`, choosing the identity
  tense operators `G = H = F = P = id` yields a valid `StrongTenseICRDLAlgebra`
  (`SixElemRemark1.instStrongTenseICRDLAlgebra`) on which `F(a) = a ≠ d = ¬G(¬a)` and
  `P(c) = c ≠ 1 = ¬H(¬c)` (`SixElemRemark1.id_not_bakhshi_F_P`), establishing the separation claim
  of Remark 8.

---

### 4. Section 3.2, Theorem 16 Converse (`main.tex` lines 354–373)

- **Compiled statement**: For a tense ICRDL-algebra `(L, G, H, F, P)`, condition `(1)` (`L` is
  pseudocomplemented and satisfies `(A1): ¬F(¬x) ≤ G(x)` and `(A2): ¬P(¬x) ≤ H(x)`) is equivalent
  to condition `(2)` (`⟨Reg(L), G_r, H_r⟩` is a tense Boolean algebra, where `G_r(x) := ¬¬G(x)` and
  `H_r(x) := ¬¬H(x)`).
- **Analysis**: Whenever `IsPseudocomplemented L` holds, `G_r` and `H_r`
  (`TenseICRDLAlgebra.regG`, `TenseICRDLAlgebra.regH`) already make `⟨Reg(L), G_r, H_r⟩` a tense
  Boolean algebra (`TenseICRDLAlgebra.regularTenseBooleanAlgebra`) in every pseudocomplemented tense
  ICRDL-algebra. Consequently, `(2) ⇒ (1)` does not force `(A1)` or `(A2)` on non-regular elements
  of `L`: on the 3-element Heyting chain `ThreeChainCounterexample = {0 < mid < 1}` equipped with
  `G = H = F = P = id`, `L` is pseudocomplemented (`x ∧ ¬x = 0`) and `⟨Reg(L), G_r, H_r⟩` on
  `Reg(L) = {0, 1}` is a tense Boolean algebra, yet at `x = mid` one has `¬mid = 0`, so
  `¬F(¬mid) = ¬0 = 1 ≰ mid = G(mid)` and `¬P(¬mid) = 1 ≰ mid = H(mid)`. What `(A1)` and `(A2)`
  ensure in `(1) ⇒ (2)` is the agreement of the nuclear existential operators `F_r(x) = ¬¬F(x)` and
  `P_r(x) = ¬¬P(x)` on `Reg(L)` with the Boolean conjugates `¬G_r(¬x)` and `¬H_r(¬x)`.
- **Lean counterexample**:
  `Papers.arxiv_2312_10876.ThreeChainCounterexample.regular_tenseBoolean_and_not_A1A2`
  (`Papers/arxiv_2312_10876/TenseICRDLCounterexamples.lean`).
- **Formalization**: `TenseICRDLAlgebra.isPseudocomplemented_iff_regular_tenseBooleanAlgebra` proves
  that `⟨Reg(L), G_r, H_r⟩` is a tense Boolean algebra if and only if `IsPseudocomplemented L`, and
  `TenseICRDLAlgebra.regular_tenseBooleanAlgebra_of_isPseudocomplemented_A1A2`
  (`Papers/arxiv_2312_10876/TenseICRDL.lean`) proves that under `IsPseudocomplemented L` and
  `HasA1A2 L`, the induced operators `F_r` and `P_r` coincide with `¬G_r(¬x)` and `¬H_r(¬x)`.

---

### 5. Section 4, Lemma 20 Typo in `(t8)` (`main.tex` line 461)

- **Compiled statement**: Lemma 20 states that in a tense DRL-algebra (equivalently, a centered
  DRL-algebra with unary `G, H` satisfying `(t0)`–`(t4)`), condition `(t5)`
  (`G(x → y) ≤ G(x) → G(y)` and `H(x → y) ≤ H(x) → H(y)`) is equivalent to each of `(t6)`, `(t7)`,
  and `(t8)`, where `(t8)` is printed as `F(x) * G(y) ≤ F(x * y)` and `P(x) * H(y) ≤ F(x * y)`.
- **Analysis**: The right-hand side of the second inequality in `(t8)` prints `F(x * y)` in place of
  the past existential operator `P(x * y)`. When `G ≠ H` (hence `F ≠ P`), the literal inequality
  `P(x) * H(y) ≤ F(x * y)` fails in genuine tense DRL-algebras — for example on
  `KalmanAlgebra ThreeChainAsymDual`, where `G` and `H` are asymmetric tense operators on the
  3-element Gödel chain.
- **Lean counterexample**: `Papers.arxiv_2312_10876.kalman_threeChain_fails_literal_t8`
  (`Papers/arxiv_2312_10876/Kalman.lean`).
- **Formalization**: Replacing the typo with `P(x) * H(y) ≤ P(x * y)` yields the intended pairwise
  equivalences `(t5) ↔ (t6)`, `(t5) ↔ (t7)`, and `(t5) ↔ (t8)`, proved in
  `TenseDRLAlgebra.t5_iff_t6`, `TenseDRLAlgebra.t5_iff_t7`, `TenseDRLAlgebra.t5_iff_t8`, and
  `TenseDRLAlgebra.t5_iff_t6_t7_t8` (`Papers/arxiv_2312_10876/TenseDRL.lean`).

---

### 6. Section 5 (Lemma 23, Theorem 28) & Sections 6–7: Meet-Conjunction Laws `(T4_inf)` for `K(L)`

- **Compiled statement**: Lemma 23 (`main.tex` lines 538–598) states that for any
  tense ICRDL-algebra `L` satisfying `(T1)`–`(T6)`, the centered Kalman algebra `K(L)` equipped with
  `G_K(x, y) = (G(x), F(y))` and `H_K(x, y) = (H(x), P(y))` is a tense DRL-algebra — in particular
  satisfying `(t4): G_K(u ∨ v) ≤ G_K(u) ∨ F_K(v)` and `H_K(u ∨ v) ≤ H_K(u) ∨ P_K(v)`. Sections 5–7
  build the categorical equivalence `tICRDL ≌ tDRL_c` (Theorem 28), the Kalman congruence and filter
  lattice isomorphisms (Lemmas 29–30, Theorem 31, Theorem 39), the adjunction `C ⊣ K` and free-cone
  quotients (Lemma 40–Corollary 43), and the 2-contextual equational translation between `tDRL` and
  `tICRL` (Lemma 44–Theorem 45) on top of `K`.
- **Analysis**: In `K(L)`, the lattice join is `(x, y) ∨ (z, w) = (x ∨ z, y ∧ w)` and the order is
  `(a, b) ≤ (c, d) ↔ a ≤ c ∧ d ≤ b`. Evaluating the second coordinate of
  `G_K((x, y) ∨ (z, w)) ≤ G_K(x, y) ∨ F_K(z, w) = (G(x) ∨ F(z), F(y) ∧ G(w))` requires
  `G(w) ∧ F(y) ≤ F(y ∧ w)` (and dually `H(w) ∧ P(y) ≤ P(y ∧ w)` for `H_K`), whereas axiom `(T4)` of
  `TenseICRDLAlgebra` only provides the monoidal inequality `G(w) * F(y) ≤ F(y * w)` (line 583 of
  `main.tex` conflates `*` and `∧`, which coincide in tense Heyting algebras where `* = ∧` but
  diverge in general residuated lattices). On the 6-element residuated lattice
  `SixElemKalmanCounterexample` (which satisfies all of `(T1)`–`(T6)`), `(t4)` fails in `K(L)`, and
  the `τ_*`-translated `(t4)` equation fails in `SixElemKalmanCounterexample` despite being valid in
  `tDRL`. Conversely, every tense Heyting algebra and every upper cone `ConeAlgebra A` of a tense
  DRL-algebra `A` automatically satisfies `G(x) ∧ F(y) ≤ F(x ∧ y)` and `H(x) ∧ P(y) ≤ P(x ∧ y)`
  (`ConeAlgebra.instStrongTenseICRDLAlgebra`).
- **Lean counterexamples**: `Papers.arxiv_2312_10876.sixElem_kalman_fails_t4`
  (`Papers/arxiv_2312_10876/Kalman.lean`) and
  `Papers.arxiv_2312_10876.not_kalman_translation_without_T4_inf`
  (`Papers/arxiv_2312_10876/ContextualTranslation.lean`).
- **Formalization**: `StrongTenseICRDLAlgebra` (`Papers/arxiv_2312_10876/TenseICRDL.lean`) extends
  `TenseICRDLAlgebra` with `G_inf_F_le : G x ⊓ F y ≤ F (x ⊓ y)` and
  `H_inf_P_le : H x ⊓ P y ≤ P (x ⊓ y)`. With `StrongTenseICRDLAlgebra` as the ambient variety
  `tICRL`, Lemma 23 (`KalmanAlgebra.instTenseDRLAlgebra`), Lemma 25 (`alphaNatIso`), Theorem 28
  (`kalmanConeEquivalence`), `C ⊣ K` (`coneKalmanAdj`), Lemmas 29–30, Theorem 31, and Theorem 39
  (`conKalmanOrderIso`, `tenseFilterKalmanOrderIso`), Lemma 40–Corollary 43 (`coneFree1TenseEquiv`,
  `coneFree2TenseEquiv`), and Lemma 44–Theorem 45 (`kalman_equational_consequence_iff`) all hold
  for every `StrongTenseICRDLAlgebra`.

## Source & Attribution

- **Title**: *An alternative definition of tense operators on residuated lattices*
- **Author(s)**: Ismael Calomino, Gustavo Pelaitay, William Zuluaga Botero
- **Copyright**: Copyright © 2023 Ismael Calomino, Gustavo Pelaitay, William Zuluaga Botero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.10876 (`arXiv:2312.10876v1`); arXiv math.LO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algebraic structures, finite models and counterexamples, categorical equivalences,
congruence and tense-filter lattice isomorphisms, free algebras, and 2-contextual equational
translations from Sections 1–7 of `arXiv:2312.10876v1` are formalized in
`namespace Papers.arxiv_2312_10876` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems or conditional conjecture
hypotheses. Remark 12 (`main.tex` lines 295–297) is a one-sentence literature comparison noting
that tense ICRDL-algebras fall under the external notion of fuzzy dynamic algebras of Chajda and
Paseka (2015), whose axiomatization is not stated in `arXiv:2312.10876v1`.

Six statement discrepancies and typographical items in `arXiv:2312.10876v1` (verified via finite
algebraic counterexamples and accompanied by sharp amended theorems, most notably the
meet-conjunction compatibility laws `G x ⊓ F y ≤ F (x ⊓ y)` and `H x ⊓ P y ≤ P (x ⊓ y)` packaged
in `StrongTenseICRDLAlgebra` for the Kalman functor across Sections 5–7) are documented in
`## Formalization Notes`.

## Module Map

- `Papers/arxiv_2312_10876/ICRDL.lean` — **Section 2**: Integral commutative residuated
  distributive lattices (`ICRDLAlgebra`, Definition 1), residuation and negation calculus
  (Propositions 2 and 3), pseudocomplemented ICRDL-algebras (`IsPseudocomplemented`), regular
  elements `Regular L` via the double-negation nucleus (`isNucleus_neg_neg`, Lemma 4), and
  Theorem 5 (`isPseudocomplemented_iff_regular_boolean`).
- `Papers/arxiv_2312_10876/ICRDLCounterexamples.lean` — **Section 2 counterexamples**: The
  5-element drastic ICRDL-algebra (`FiveElemDrastic.not_neg_neg_inf`) and the 10-element
  ICRDL-algebra whose regular elements contain the non-distributive diamond `M₃`
  (`TenElemNonDistribReg.not_distrib_regular`).
- `Papers/arxiv_2312_10876/TenseICRDL.lean` — **Sections 1 & 3**: Tense Boolean algebras
  (`TenseBooleanAlgebra`), Bakhshi tense residuated lattices (`BakhshiTenseRL`), tense
  ICRDL-algebras (`TenseICRDLAlgebra`, Definition 6) and meet-compatible tense ICRDL-algebras
  (`StrongTenseICRDLAlgebra`), tense Heyting embedding (Remark 7), derived calculus `(T7)`–`(T19)`
  (Proposition 10), Lemma 11, Proposition 13, nuclear tense operators `(G_r, H_r, F_r, P_r)` on
  `Regular L` and conditions `(A1)`–`(A2)` (Proposition 14, Remark 15), and characterization of
  tense Boolean regular algebras (Theorem 16).
- `Papers/arxiv_2312_10876/TenseICRDLCounterexamples.lean` — **Section 3 finite models**:
  6-element Heyting lattice for Remark 8 (`SixElemRemark1`), 4-element Łukasiewicz chain for
  Remark 9 (`FourChainRemark2`), and 3-element Gödel chain for Theorem 16
  (`ThreeChainCounterexample`).
- `Papers/arxiv_2312_10876/TenseDRL.lean` — **Section 4**: Centered involutive commutative
  distributive residuated lattices (`DRLAlgebra`, `DRLAlgebra.instDeMorganAlgebra`), upper-cone
  arithmetic above the fixed center `c` (Lemma 17), tense DRL-algebras (`TenseDRLAlgebra`,
  Definition 18), tense De Morgan algebra reducts (`TenseDeMorganAlgebra`,
  `TenseDRLAlgebra.instTenseDeMorganAlgebra`, Remark 19), equivalent multiplicative
  characterizations of `(t5)` with `(t6)`, `(t7)`, and `(t8)` (Lemma 20, `t5_iff_t6`, `t5_iff_t7`,
  `t5_iff_t8`, `t5_iff_t6_t7_t8`), and centering identities `(c1)`–`(c3)` (Proposition 21).
- `Papers/arxiv_2312_10876/Kalman.lean` — **Section 5 (objects)**: Centered Kalman construction
  `KalmanAlgebra L` (`{(x, y) ∈ L × L | x * y = ⊥}`), Lemmas 22–23, 6-element counterexample
  showing `(t4)` fails on `KalmanAlgebra L` without `(T4_inf)` (`sixElem_kalman_fails_t4`),
  3-element chain counterexample to the printed `(t8)` typo (`kalman_threeChain_fails_literal_t8`),
  upper cone `ConeAlgebra A` (`{x ∈ A | c ≤ x}`), and Lemma 24.
- `Papers/arxiv_2312_10876/KalmanEquivalence.lean` — **Section 5 (morphisms & equivalence)**:
  Homomorphisms `TenseICRDLHom` and `TenseDRLHom`, categories `StrongTenseICRDLCat`,
  `TenseDRLCat`, and `TenseDRLCatC`, functors `kalmanFunctor` (`K`) and `coneFunctor` (`C`),
  natural isomorphism `α : 𝟭 ≅ K ⋙ C` (Lemma 25, `alphaNatIso`), `(CK^\cdot)` surjectivity
  criterion for `β_A : A → K(C(A))` (Lemma 26, `hasCKMul_iff_betaFun_surjective`), injectivity and
  monomorphism property of `β_A` and natural isomorphism on `(CK^\cdot)`-algebras (Lemma 27,
  `betaHom_injective`, `betaHom_mono`, `betaNatIso`), categorical equivalence
  `StrongTenseICRDLCat ≌ TenseDRLCatC` (Theorem 28, `kalmanConeEquivalence`), and adjunction
  `C ⊣ K` (`coneKalmanAdj`).
- `Papers/arxiv_2312_10876/TenseFilters.lean` — **Section 6**: Congruences `TenseICRDLCon` and
  `TenseDRLCon`, Lemmas 29–30, lattice isomorphism `Con_{tICRL}(L) ≃o Con_{tDRL}(K(L))`
  (Theorem 31, `conKalmanOrderIso`), tense deductive filters (`TenseFilter`, Definition 32,
  Remark 33), lattice isomorphisms between congruences and tense filters (Theorem 34
  `tenseICRDLConFilterIso` and Corollary 35 `tenseDRLConFilterIso`), cone congruence isomorphism
  `Con_{tDRL}(A) ≃o Con_{tICRL}(C(A))` (`conConeOrderIso`), Lemmas 36–37, and tense-filter lattice
  isomorphisms across `C` and `K` (Theorem 38 `tenseFilterConeOrderIso` and Theorem 39
  `tenseFilterKalmanOrderIso`).
- `Papers/arxiv_2312_10876/TenseVarieties.lean` — **Section 7 (languages & varieties)**:
  First-order algebraic signatures `tDRLLang` and `tICRLLang`, hom-equivalences `tenseDRLHomEquiv`
  and `tenseICRDLHomEquiv`, bundled equational varieties `tDRLClass` and `tICRLClass`
  (`isEquationalVariety_tDRLClass`, `isEquationalVariety_tICRLClass`), algebra recovery from
  finitary equational theories, and quotient algebra structures.
- `Papers/arxiv_2312_10876/FreeTenseAlgebras.lean` — **Section 7 (free algebras & quotients)**:
  Relativized free algebras `FreeTenseDRL` and `FreeTenseICRL`, functorial generator maps,
  universal cone-morphism properties via `C ⊣ K` (Lemma 40 `existsUnique_hom_cone_free1` and
  Corollary 41 `existsUnique_hom_cone_free2`), and explicit quotient isomorphisms for
  `C(F_{tDRL}(1))` and `C(F_{tDRL}(2))` (Theorem 42 `coneFree1EquivQuot` / `coneFree1TenseEquiv`
  and Corollary 43 `coneFree2EquivQuot` / `coneFree2TenseEquiv`).
- `Papers/arxiv_2312_10876/ContextualTranslation.lean` — **Section 7 (contextual translations)**:
  2-matrix power languages `LangPow2` and structures `MatrixPower2`, arity-preserving
  2-translations `TwoTranslation`, explicit Kalman 2-translation `kalmanTwoTranslation` and
  commutative diagram `kalman_diagram_commutes` (Lemma 44), orthogonality context `kalmanContext`,
  proof of nontrivial 2-contextual translation (`isNontrivialTwoContextualTranslation_kalman`),
  bidirectional equational consequence theorem (Theorem 45, `kalman_equational_consequence_iff`),
  and sharpness without `(T4_inf)` (`not_kalman_translation_without_T4_inf`).
