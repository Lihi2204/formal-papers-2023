# Assemblies as Semigroups (`arXiv:2309.11078v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Assemblies as Semigroups* (`arXiv:2309.11078v1`) by Ulderico Dardano,
Bruno Dinis, and Giuseppina Terzo. All declarations are proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) without `sorry` or custom axioms.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing *Assemblies as Semigroups*
(`arXiv:2309.11078v1`, Ulderico Dardano, Bruno Dinis, Giuseppina Terzo) in Lean 4, together with
compiling counterexamples on genuine semigroups and assemblies in
`Papers/arxiv_2309_11078/ErrataCounterexamples.lean` and sharp amended statements in
`Defs.lean`, `SubassembliesAndHom.lean`, and `Examples.lean`.

### 1. Strong Assemblies and Total Order on Idempotents (Section 1, p. 2)

- **Source location**: `main.tex`, Section 1, line 77:
  > *an assembly is strong if and only if the set of idempotents (which are called magnitudes in
  > the literature) is totally ordered* by the usual relation $x \le y$ if and only if $xy = y$.
- **Note**: In a general noncommutative assembly, idempotents need not commute, so the
  relation $x \le y \iff x y = y$ on $E(S)$ need not be a total order (nor even a partial order)
  when $S$ is a strong assembly.
- **Counterexample**: `leftZeroBool_isStrongAssembly_not_totalOrder` in
  `ErrataCounterexamples.lean` shows that `LeftZeroSemigroup Bool` (a left-zero band, where
  $x y = x$ and $e(x) = x$) satisfies `Assembly.IsStrongAssembly`, yet its two distinct
  idempotents `⟨false⟩` and `⟨true⟩` satisfy `⟨false⟩ * ⟨true⟩ ≠ ⟨true⟩` and
  `⟨true⟩ * ⟨false⟩ ≠ ⟨false⟩`.
- **Formalized statement**: `Assembly.isStrongAssembly_iff_totalOrder_of_comm` in `Defs.lean`
  proves that when the idempotents of an assembly $S$ commute, `IsStrongAssembly S` is equivalent
  to $E(S)$ being totally ordered (`∀ f g ∈ idempotents S, f * g = g ∨ g * f = f`).

### 2. Equivalence of $(A_1)$ and $(A_1')$ (Section 2, Lemma 2.3, p. 3)

- **Source location**: `main.tex`, Lemma 2.3, lines
  142–154:
  > Condition $(A_1)$ is equivalent to $(A_1')$: $\forall x\,\exists! e = e(x)\,((xe = ex = x)
  > \wedge e^2 = e)$.
- **Note**: Neither direction of Lemma 2.3 holds in general: $(A_1) \not\Rightarrow (A_1')$
  because an absorbing local identity $e(x)$ may be accompanied by larger idempotents $f$ that
  also act as two-sided local identities of $x$ (absorbing $f$ via $e(x)f = e(x) = fe(x)$ rather
  than forcing $f = e(x)$), and $(A_1') \not\Rightarrow (A_1)$ because $(A_1')$ requires uniqueness
  only among *idempotent* two-sided local identities of $x$ and does not force $e(x)$ to absorb
  non-idempotent two-sided local identities $f$ of $x$.
- **Counterexamples**:
  - `infSemigroupBool_hasA1_not_hasA1Prime` in `ErrataCounterexamples.lean` shows that
    `InfSemigroup Bool` is an assembly (so `HasAssemblyA1` holds), yet fails `HasAssemblyA1Prime`
    at `⟨false⟩` because both `⟨false⟩` and `⟨true⟩` are idempotent two-sided local identities
    of `⟨false⟩`.
  - `A1PrimeNotA1Semigroup` (`ℤ ⊕ ℕ` with `inl k₁ * inl k₂ = inl (k₁ + k₂)`,
    `inl k * inr n = inr n = inr n * inl k`, and `inr m * inr n = inr (m + n + 1)`) in
    `ErrataCounterexamples.lean` has `inl 0` as its unique idempotent and satisfies
    `HasAssemblyA1Prime` (`A1PrimeNotA1Semigroup.hasAssemblyA1Prime`), yet fails `HasAssemblyA1` at
    `inr 0` (`A1PrimeNotA1Semigroup.not_hasAssemblyA1`) because every `inl k` is a two-sided local
    identity of `inr 0`.
- **Formalized statement**: `hasAssemblyA1_iff_unique_absorbing` in `Defs.lean` characterizes $(A_1)$
  as the existence of a unique idempotent two-sided local identity $e(x)$ that additionally
  absorbs every two-sided local identity $f$ of $x$ ($e(x) f = e(x) = f e(x)$).

### 3. Equivalence of $(A_2)$ and $(A_2')$ (Section 2, Lemma 2.5 & Proposition 2.6(1), pp. 3–4)

- **Source location**: `main.tex`, Lemma 2.5, lines
  164–177, and Proposition 2.6(1), lines 182–189:
  > Assume that in a semigroup $S$ condition $(A_1)$ holds. Then condition $(A_2)$ is equivalent to
  > $(A_2')$: $\forall x\,\exists! s = s(x)\,(xs = sx = e(x))$.
- **Note**: $(A_2') \implies (A_2)$ holds under $(A_1)$, whereas $(A_2) \not\Rightarrow
  (A_2')$ because $(A_2')$ omits the condition $e(s) = e(x)$: an element $x$ can admit multiple
  elements $s$ with $xs = sx = e(x)$ lying in Clifford components above $e(x)$. Consequently,
  item (1) of Proposition 2.6 requires $(A_1) \land (A_2)$ rather than
  $(A_1') \land (A_2')$.
- **Counterexample**: `infSemigroupBool_hasA2_not_hasA2Prime` in `ErrataCounterexamples.lean`
  shows that `InfSemigroup Bool` (a semilattice, hence an assembly and a union of disjoint
  groups) satisfies `HasAssemblyA1` and `HasAssemblyA2`, yet fails `HasAssemblyA2Prime` at
  `⟨false⟩` because both `s = ⟨false⟩` and `s = ⟨true⟩` satisfy `⟨false⟩ * s = e ⟨false⟩ =
  s * ⟨false⟩`.
- **Amended statements**: `HasAssemblyA2.of_a2Prime`, `hasAssemblyA2_iff_unique_in_component`,
  `hasAssemblyA1_and_a2_iff_isUnionOfGroups`, and `hasAssemblyA1_and_a2_iff_cliffordComponents`
  in `Defs.lean`.

### 4. Antiautomorphism Law $(xy)^{-1} = y^{-1}x^{-1}$ (Section 2, Formulas `(F)`, p. 4)

- **Source location**: `main.tex`, Formulas `(F)`,
  lines 199–201:
  > $x^0 = x^{-1}x = x^{-1}x\ ,\quad (x^{-1})^{-1} = x\ ,\quad (xy)^{-1} = y^{-1}x^{-1}$.
  *(Note: $x^0 = x^{-1}x = x^{-1}x$ is also a typographical repetition of $x^{-1}x = xx^{-1}$.)*
- **Note**: In an arbitrary assembly whose idempotents do not commute, $(xy)^{-1} =
  y^{-1}x^{-1}$ need not hold across distinct Clifford components.
- **Counterexample**: `leftZeroBool_s_mul_ne` in `ErrataCounterexamples.lean` shows that in the
  assembly `LeftZeroSemigroup Bool`, `Assembly.s (⟨false⟩ * ⟨true⟩) = ⟨false⟩`, whereas
  `Assembly.s ⟨true⟩ * Assembly.s ⟨false⟩ = ⟨true⟩`.
- **Amended statements**: `Assembly.s_mul_of_e_eq` (when $e(x) = e(y)$) and
  `Assembly.s_mul_of_idem_central` (when idempotents are central) in `Defs.lean`.

### 5. Converse of Theorem 2.12 (Section 2, p. 5)

- **Source location**: `main.tex`, Theorem 2.12, lines
  273–287:
  > A semigroup is an assembly if and only if it is a band of groups.
- **Note**: Every assembly is a band of groups, but a band of groups $\varphi : S \to B$
  is an assembly if and only if it is an *orthodox* band of groups (i.e. $E(S)$ is closed under
  multiplication). In the converse proof on lines 283–286, the bijection $\varphi_1 : E(S) \to B$
  need not be a semigroup homomorphism when $E(S)$ is not closed under multiplication.
- **Counterexample**: `NonOrthodoxRees2x2` (`Fin 2 × Multiplicative (ZMod 2) × Fin 2` with
  sandwich matrix $P = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$) in
  `ErrataCounterexamples.lean` is a band of groups (`NonOrthodoxRees2x2.isBandOfGroups`) via
  projection onto the rectangular band `Fin 2 × Fin 2`, yet is not an assembly
  (`NonOrthodoxRees2x2.not_isAssembly`) because the idempotents `(0, 1, 1)` and `(1, 1, 0)`
  multiply to `(0, -1, 0)`, which is not idempotent.
- **Formalized statement**: `isAssembly_iff_isOrthodoxBandOfGroups` in `Defs.lean`.

### 6. Subgroup Coset Assemblies $\mathcal{A}(H) \subseteq \mathcal{A}(G)$ (Section 3, Example 3.2(7), p. 6)

- **Source location**: `main.tex`, Example 3.2(7), line 376:
  > If $H$ is any subgroup of a group $G$, then $\mathcal{A}(H)$ is a subassembly of
  > $\mathcal{A}(G)$.
- **Note**: Elements of $\mathcal{A}(H)$ are cosets $h K$ of subgroups $K \trianglelefteq H$,
  whereas elements of $\mathcal{A}(G)$ are cosets $g N$ of subgroups $N \trianglelefteq G$. When
  $H$ is not normal in $G$ (or when $K \trianglelefteq H$ is not normal in $G$), $1 \cdot H \in
  \mathcal{A}(H)$ does not belong to $\mathcal{A}(G)$.
- **Counterexample**: `permFin3_subgroup_not_normalCoset` in `ErrataCounterexamples.lean` shows
  that for $G = S_3$ (`Equiv.Perm (Fin 3)`) and $H = \langle (0\,1) \rangle$, $(H : \text{Set } G)$
  lies in $\mathcal{A}(H)$ (`mkCoset 1 ⊤`) but does not satisfy `IsNormalCoset` in $G$.
- **Formalized statement**: `NormalCosetSemigroup.isSubassembly_normalCosetSubgroupSet` in
  `Examples.lean` proves that for any subgroup $H \le G$, the subset $\{h N \in \mathcal{A}(G)
  \mid h \in H,\ N \le H,\ N \trianglelefteq G\}$ is a subassembly of $\mathcal{A}(G)$.

### 7. Nonemptiness of the Center $Z(A)$ (Section 3, Proposition 3.5, p. 7)

- **Source location**: `main.tex`, Proposition 3.5, lines 411–416:
  > The subset $Z(A)$ of elements of an assembly $A$ commuting with all elements of $A$ is a
  > subassembly of $A$ that we call the centre of $A$.
- **Note**: By Proposition 3.1 (line 323), a subassembly must be
  nonempty, whereas the center $Z(A)$ of a noncommutative assembly can be empty.
- **Counterexample**: `leftZeroBool_center_empty_not_isSubassembly` in
  `ErrataCounterexamples.lean` proves `center (LeftZeroSemigroup Bool) = ∅` and
  `¬ IsSubassembly (center (LeftZeroSemigroup Bool))`.
- **Formalized statement**: `isSubassembly_center` in `SubassembliesAndHom.lean` proves that
  `center A` is a subassembly whenever `(center A).Nonempty`.

### 8. Componentwise Injectivity and Surjectivity (Section 4, Proposition 4.5, p. 8)

- **Source location**: `main.tex`, Proposition 4.5, lines 541–543:
  > An assembly homomorphism is into (resp. onto) if and only if all components of its are into
  > (resp. onto).
- **Note**: Componentwise injectivity does not imply global injectivity unless $\varphi$ is
  also injective on $E(A)$, and componentwise surjectivity onto $B_{\varphi(e)}$ does not imply
  global surjectivity unless $\varphi(E(A)) = E(B)$ (and conversely, surjectivity of $\varphi$
  means $B_\varepsilon = \bigcup_{\varphi(e) = \varepsilon} \varphi_e(A_e)$ for every
  $\varepsilon \in E(B)$).
- **Counterexamples**:
  - `toUnitHom_components_bijective_and_kernel_not_injective` in `ErrataCounterexamples.lean`
    shows that the unique homomorphism `toUnitHom : InfSemigroup Bool →ₙ* Unit` has bijective
    component homomorphisms on both Clifford components yet is not injective.
  - `fromUnitHom_components_bijective_not_surjective` in `ErrataCounterexamples.lean` shows that
    `fromUnitHom : Unit →ₙ* InfSemigroup Bool` (`() ↦ ⟨false⟩`) has a bijective component
    homomorphism on its sole Clifford component yet is not surjective.
- **Amended statements**: `injective_iff_componentHom_injective`,
  `surjective_iff_exists_component_surjective`,
  `surjective_of_surjOn_idempotents_of_componentHom_surjective`, and
  `surjective_iff_componentHom_surjective_of_injOn_idempotents` in `SubassembliesAndHom.lean`.

### 9. Kernel Injectivity Criterion and Homomorphisms into Groups (Section 4, Corollary 4.6 & Example 4.7, p. 8)

- **Source location**: `main.tex`, Corollary 4.6, lines 551–552,
  and Example 4.7, lines 554–559:
  > An homomorphism of assemblies $\varphi$ is injective if and only if $\mathrm{Ker}_\varphi =
  > E(A)$ ... If $A$ is an assembly and its semilattice $E(A)$ of idempotents has maximum $m$,
  > then there are no non-trivial homomorphisms $\varphi : A \to G$ to any group $G$.
- **Note**:
  - In Corollary 4.6, $\mathrm{Ker}(\varphi) = \varphi^{-1}(\varphi(E(A))) = \{x \in A \mid \varphi(x)
    = \varphi(x^0)\}$ always contains $E(A)$, so $\mathrm{Ker}(\varphi) = E(A)$ can hold even when
    $\varphi$ collapses distinct idempotents (for instance, when $A = E(A)$ is a band with
    $|A| \ge 2$ and $\varphi$ is constant).
  - In Example 4.7, a maximum idempotent $m \in E(A)$ satisfies $\varphi(m) = 1_G$ and
    $\varphi(a) = \varphi(a m)$, which forces $\varphi(a) = 1_G$ for all $a \in A$ when $A_m =
    \{m\}$ (so $m$ is a two-sided zero of $A$, as holds in $\mathcal{A}(G)$ for $m = G$), but
    not when $A_m$ is nontrivial.
- **Counterexamples**:
  - `toUnitHom_components_bijective_and_kernel_not_injective` in `ErrataCounterexamples.lean`
    shows `homKernel toUnitHom = idempotents (InfSemigroup Bool)` while `¬ Function.Injective
    toUnitHom`.
  - `idHom_zmod2_top_idem_nontrivial` in `ErrataCounterexamples.lean` shows that on the
    nontrivial group $G = \text{Multiplicative } (\mathbb{Z}/2)$, $1$ is the maximum of
    $E(G)$, yet $\mathrm{id}_G : G \toₙ* G$ is nontrivial.
- **Amended statements**: `homKernel_eq`, `injective_iff_homKernel_eq_idempotents`, and
  `trivial_hom_to_group_of_top_trivial` in `SubassembliesAndHom.lean`, and
  `NormalCosetSemigroup.hom_to_group_trivial` in `Examples.lean`.

## Source & Attribution

- **Title**: *Assemblies as Semigroups*
- **Author(s)**: Ulderico Dardano, Bruno Dinis, Giuseppina Terzo
- **Copyright**: Copyright © 2023 Ulderico Dardano, Bruno Dinis, Giuseppina Terzo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.11078 (`arXiv:2309.11078v1`); arXiv math.GR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

This formalization covers all definitions, structural characterizations, propositions, theorems,
corollaries, and standard algebraic examples and counterexamples across Sections 1–4 of
`arXiv:2309.11078v1`:

- **Foundations and characterizations (`Defs.lean`)**: Formalizes assembly axioms $(A_1)$,
  $(A_2)$, and $(A_3)$ (`HasAssemblyA1`, `HasAssemblyA2`, `HasAssemblyA3`, `IsAssembly`),
  uniqueness and calculus of local identities `Assembly.e` ($x^0$) and local inverses
  `Assembly.s` ($x^{-1}$), strong assemblies (`Assembly.IsStrongAssembly`) and their total-order
  characterization when idempotents commute, equivalence of $(A_1) \land (A_2)$ with
  `Semigroup.IsUnionOfGroups` and disjoint Clifford components `Assembly.cliffordComponent`,
  Clifford's theorem for unions of groups with commuting idempotents, and the characterization of
  assemblies as orthodox bands of groups (`IsOrthodoxBandOfGroups`) and of assemblies with
  commuting/central magnitudes as semilattices of groups (`IsSemilatticeOfGroups`).
- **Subassemblies and homomorphisms (`SubassembliesAndHom.lean`)**: Formalizes subassemblies
  (`IsSubassembly`), closure under multiplication, `Assembly.e`, and `Assembly.s`, induced
  assembly structures and Clifford components on subassemblies, Cartesian products, intersections,
  and commutative products of subassemblies, the center `center A` when nonempty, automatic
  preservation of `Assembly.e` and `Assembly.s` by semigroup homomorphisms (`map_e`, `map_s`),
  homomorphic images, fiberwise component group homomorphisms (`componentHom`), assembly kernels
  (`homKernel`), injectivity and surjectivity criteria, and triviality of homomorphisms into
  groups when the top idempotent has a trivial Clifford component.
- **Examples and counterexamples (`Examples.lean`)**: Formalizes groups, zero-adjoined groups
  (`WithZero G`), division rings, bands, power-set semilattices, linear orders and ordinal
  initial segments under `min`/`max`, arbitrary Cartesian products of assemblies and the
  non-strong product `{0, 1} × {0, 1}`, the quotient class of cosets of convex subgroups of a
  linearly ordered abelian group/field (`convexCosetSet`), the 4-element matrix subsemigroup
  `{0, A, M, AM}`, left-zero semigroups, the normal coset assembly $\mathcal{A}(G)$
  (`NormalCosetSemigroup G`) together with its cyclic prime-power cardinalities and
  epimorphism from $G \times N(G)$, the subgroup-coset subassembly `normalCosetSubgroupSet`,
  the 8-element Rees $2 \times 2$ matrix counterexample (`Rees2x2Elem`) over any field of
  characteristic $\neq 2$, and semilattice-by-group products.
- **Statement discrepancies and counterexamples (`ErrataCounterexamples.lean`, `## Formalization Notes`)**:
  Where a statement in `arXiv:2309.11078v1` omits an additional hypothesis needed in full generality
  (such as commutativity of idempotents, orthodox closure of idempotents, nonemptiness of the
  center, or injectivity on idempotents), the sharp amended theorems are proved in the main
  modules and compiling counterexamples on genuine semigroups and assemblies are provided in
  `ErrataCounterexamples.lean`.
- **Nonstandard external-number illustrations**: Passing examples formulated in Nelson's
  Internal Set Theory external set theory ($\mathbb{E}$, neutrices $\mathcal{N}$, $\oslash$,
  $\pounds$, citing Dinis–van den Berg 2011/2019 and Koudjeti 1995 in Examples 2.2(5),
  3.2(1)–(5), 3.4, 4.2(3)–(6), and Counterexample 4.3) belong to nonstandard external set theory
  rather than standard Lean axioms type theory and are outside the scope of this formalization; by
  contrast, the ordered-field convex-subgroup quotient class $\mathcal{Q}$ (Example 2.2(6)) is
  formalized in full on `TauCeti.ConvexSubgroup`.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2309_11078/Defs.lean` | Sections 1–2 | `HasAssemblyA1`, `HasAssemblyA2`, `HasAssemblyA3`, `IsAssembly`, `Assembly.e`, `Assembly.s`, `Assembly.IsStrongAssembly`, `Assembly.cliffordComponent`, `hasAssemblyA1_and_a2_iff_isUnionOfGroups`, `isAssembly_of_isUnionOfGroups_of_idem_comm`, `IsBandOfGroups`, `IsOrthodoxBandOfGroups`, `IsSemilatticeOfGroups`, `isAssembly_iff_isOrthodoxBandOfGroups`, `semilatticeOfGroups_tfae` |
| `Papers/arxiv_2309_11078/SubassembliesAndHom.lean` | Sections 3–4 | `IsSubassembly`, `isSubassembly_iff_closed`, `IsSubassembly.isAssembly`, `isSubassembly_prod`, `isSubassembly_inter`, `isSubassembly_setMul`, `center`, `isSubassembly_center`, `map_e`, `map_s`, `isSubassembly_range`, `componentHom`, `homKernel`, `homKernel_eq`, `injective_iff_componentHom_injective`, `injective_iff_homKernel_eq_idempotents`, `trivial_hom_to_group_of_top_trivial` |
| `Papers/arxiv_2309_11078/Examples.lean` | Sections 2–4 | `isAssembly_of_group`, `isAssembly_withZero`, `isAssembly_of_divisionRing`, `not_isAssembly_int`, `SetCapSemigroup`, `SetCupSemigroup`, `InfSemigroup`, `SupSemigroup`, `instPiAssembly`, `convexCosetSet`, `example24_matrix_idempotents_not_closed`, `NormalCosetSemigroup`, `normalCosetSubgroupSet`, `Rees2x2Elem`, `example214_prod_semilattice_group` |
| `Papers/arxiv_2309_11078/ErrataCounterexamples.lean` | Sections 1–4 | Compiling counterexamples for the unamended statements documented in `## Formalization Notes` |
