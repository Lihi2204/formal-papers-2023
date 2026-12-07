# Formalization of `arXiv:2308.14354v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two quantifier-domain oversights in Martin Lind,
*Some remarks related to the density of $\{(b^n\pmod n)/n:n\in\mathbb{N}\}$* (`arXiv:2308.14354v2`),
along with concrete counterexamples and sharp amended statements in Lean 4.

### 1. Domain of $\beta_k(\alpha)$ in Theorem 9(2)

- **Source location**: `arXiv:2308.14354v2`, Section 3, Theorem 9(2) (,
  , eq. (18), `main.tex` lines 349–353).
- **Note**: Equation (18) states that for *each* $\alpha \in \mathbb{Z}^*[q-1]$ and
  $k \in \{1, \ldots, q-1\}$, $\beta_k(\alpha)$ is the unique solution in $\mathbb{Z}^*[q]$ to
  $$b - k\beta \equiv b^{\alpha \pmod{\delta}} \pmod{q}.$$
  When $\alpha \in \mathcal{N} = \{\alpha \in \mathbb{Z}^*[q-1] : \alpha \equiv 1 \pmod{\delta}\}$,
  one has $b^{\alpha \bmod \delta} \equiv b^1 = b \pmod{q}$, reducing eq. (18) to
  $k\beta \equiv 0 \pmod{q}$, which has no solution $\beta \in \mathbb{Z}^*[q]$ when
  $k \not\equiv 0 \pmod{q}$. Both eq. (19) and the proof of Theorem 9(2)
  (`main.tex` line 372: *"Take now $\alpha \in \mathbb{Z}^*[q-1] \setminus \mathcal{N}$ and
  $k \ne 0$"*) restrict $\alpha$ to $\mathbb{Z}^*[q-1] \setminus \mathcal{N}$.
- **Counterexample**: `Papers.arxiv_2308_14354.not_exists_betaSol_at_one` in
  `Papers/arxiv_2308_14354/Errata.lean` verifies at $b = 2, q = 13, k = 8 \ne 0$, and
  $\alpha = 1 \in \mathcal{N} \subseteq (\mathbb{Z}/12\mathbb{Z})^\times$ that no
  $\beta \in (\mathbb{Z}/13\mathbb{Z})^\times$ solves eq. (18).
- **Formalized statement**: `Papers.arxiv_2308_14354.existsUnique_betaSol` and
  `Papers.arxiv_2308_14354.solSet_eq_image_of_ne_zero` in
  `Papers/arxiv_2308_14354/StructureAndCounting.lean` restrict $\alpha$ to
  $(\mathbb{Z}/(q-1)\mathbb{Z})^\times \setminus \mathcal{N}$.

### 2. Standing Coprimality Assumption $\gcd(b, q) = 1$ in Proposition 3(i)

- **Source location**: `arXiv:2308.14354v2`, Section 1, Proposition 3(i) (,
  , `main.tex` lines 130–136).
- **Note**: Proposition 3(i) states *"Let $b \in \mathbb{N}, b \ge 2$ and $q \in \mathbb{P}$.
  If $b^2 \not\equiv 1 \pmod{q}$, then (3) holds"* without repeating the Section 3 standing
  assumption $\gcd(b, q) = 1$ (equivalently $q \nmid b$, which holds automatically in Theorem 1
  since $q > b^2 > b$). When $q \mid b$ (for example, $b = 2$ and $q = 2$), $b^2 \equiv 0
  \not\equiv 1 \pmod{q}$ holds, yet $Z_1 = \emptyset$ and $\mathcal{S}_{2,2}' \ne \{0, 1/2\}$
  (for every prime $p \ge 5$, $2^{2p} \bmod 2p = 4$, so $(2^{2p} \bmod 2p)/(2p) = 2/p \le 2/5$,
  leaving $(5/12, 7/12)$ disjoint from $\mathcal{S}_{2,2}$).
- **Counterexample**: `Papers.arxiv_2308_14354.two_sq_ne_one_mod_two`,
  `Papers.arxiv_2308_14354.solSet_two_two_one_empty`, and
  `Papers.arxiv_2308_14354.derivedSet_primePairSeqSet_two_two_ne_limitRationalSet` in
  `Papers/arxiv_2308_14354/Errata.lean` verify at $b = 2, q = 2$ that $2^2 \not\equiv 1 \pmod{2}$,
  $Z_1 = \emptyset$, and $\mathcal{S}_{2,2}' \ne \{0, 1/2\}$.
- **Formalized statement**: `Papers.arxiv_2308_14354.derivedSet_primePairSeqSet_dichotomy` in
  `Papers/arxiv_2308_14354/StructureAndCounting.lean` includes the explicit standing hypothesis
  `Nat.Coprime b q`.

## Source & Attribution

- **Title**: *Some remarks related to the density of $\{(b^n\pmod n)/n:n\in\mathbb{N}\}$*
- **Author(s)**: Martin Lind
- **Copyright**: Copyright © 2023 Martin Lind (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.14354 (`arXiv:2308.14354v2`); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes all mathematical definitions, lemmas, propositions, theorems,
corollaries, and concrete computations from Martin Lind's preprint (`arXiv:2308.14354v2`) in
Lean 4 (`v4.36.0`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Sequence sets and unit congruence fibers (`Defs.lean`)**:
   - The normalized fractional-part set $\mathcal{S}_b = \{(b^n \bmod n)/n : n \ge 1\}$ (`seqSet`),
     the prime-indexed slice $\mathcal{S}_{b,q} = \{(b^{qp} \bmod qp)/(qp) : p \text{ prime}\}$
     (`primePairSeqSet`), and the rational set $\{k/q : 0 \le k < q\}$ (`limitRationalSet`).
   - The modular solution sets $Z_k = \{x \in (\mathbb{Z}/q(q-1)\mathbb{Z})^\times:
     b^x \equiv kx + b \pmod{q}\}$ (`solSet`), their pairwise disjointness (`solSet_disjoint`),
     and their full partition $\bigsqcup_{k=0}^{q-1} Z_k = (\mathbb{Z}/q(q-1)\mathbb{Z})^\times$
     (`existsUnique_mem_solSet`, `biUnion_solSet`, Lemma 8(ii)).
   - The Chinese remainder unit bijection $(\mathbb{Z}/(N-1)\mathbb{Z})^\times \times
     (\mathbb{Z}/N\mathbb{Z})^\times \simeq (\mathbb{Z}/N(N-1)\mathbb{Z})^\times$ for $N \ge 3$
     (`crtUnit`, `crtUnitEquiv`, Lemma 6).
   - The multiplicative order $\delta = |\langle b \rangle|$ in $(\mathbb{Z}/q\mathbb{Z})^\times$
     (`baseOrder`), the normal congruence set $\mathcal{N} = \{\alpha \in
     (\mathbb{Z}/(q-1)\mathbb{Z})^\times: \alpha \equiv 1 \pmod{\delta}\}$ (`normalUnits`),
     and $m_b(q) = |\mathcal{N}|$ (`normalUnitCount`, eq. (21)).
2. **Nonemptiness of $Z_k$, derived set $\mathcal{S}_{b,q}'$, and density of $\mathcal{S}_b$ (`DerivedSet.lean`)**:
   - Proof that $Z_k \ne \emptyset$ for all $k \in \mathbb{Z}/q\mathbb{Z}$ whenever $q > b^2$ is
     prime (`solSet_nonempty_of_gt_sq`, Lemma 8(i)).
   - Determination of the topological derived set $\mathcal{S}_{b,q}' = \{k/q : 0 \le k < q\}$
     for every prime $q > b^2$ via Dirichlet's theorem on primes in arithmetic progressions
     (`derivedSet_primePairSeqSet_eq`, Theorem 1).
   - Density of $\mathcal{S}_b$ in $[0, 1]$ (`dense_seqSet_Icc`, `closure_seqSet_eq_Icc`,
     Corollary 2).
3. **Exact structure of $Z_k$, dichotomy, and cardinality formulas (`StructureAndCounting.lean`)**:
   - Explicit CRT representation $Z_0 = \{\alpha q + \beta(q-1) \bmod q(q-1): \alpha \in
     \mathcal{N}, \beta \in (\mathbb{Z}/q\mathbb{Z})^\times\}$ (`solSet_zero_eq_image`,
     Theorem 9(1)).
   - Unique solution $\beta_k(\alpha) \in (\mathbb{Z}/q\mathbb{Z})^\times$ to $b - k\beta \equiv
     b^{\alpha \bmod \delta} \pmod{q}$ for $\alpha \in (\mathbb{Z}/(q-1)\mathbb{Z})^\times
     \setminus \mathcal{N}$ and $k \ne 0$, and the bijection $Z_k = \{x(\alpha): \alpha \in
     (\mathbb{Z}/(q-1)\mathbb{Z})^\times \setminus \mathcal{N}\}$ (`existsUnique_betaSol`,
     `betaSol`, `solSet_eq_image_of_ne_zero`, Theorem 9(2)).
   - Dichotomy for $\mathcal{S}_{b,q}'$ between $b^2 \not\equiv 1 \pmod{q}$ and $b^2 \equiv 1
     \pmod{q}$ (`derivedSet_primePairSeqSet_dichotomy`, Proposition 3).
   - Exact cardinalities $|Z_0| = (q-1)m_b(q)$ and $|Z_k| = \varphi(q-1) - m_b(q)$ for $k \ne 0$
     (`card_solSet_zero`, `card_solSet_of_ne_zero`, Proposition 4).
   - Concrete benchmark evaluation at $b = 2, q = 13$: $\delta = 12$, $m_2(13) = 1$, $|Z_0| = 12$,
     $|Z_8| = 3$, and $Z_8 = \{19, 137, 155\}$ (`baseOrder_two_thirteen`,
     `normalUnitCount_two_thirteen`, `card_solSet_zero_two_thirteen`,
     `card_solSet_eight_two_thirteen`, `solSet_eight_two_thirteen_vals`, Remarks 10 and 11).
4. **Domain clarifications (`Errata.lean` and `## Formalization Notes`)**:
   - Counterexamples on genuine carriers for the two quantifier-domain notes on Theorem 9(2) and
     Proposition 3(i).

## Paper-to-Module Mapping

| Paper Reference (`arXiv:2308.14354v2`) | Lean File | Primary Declaration(s) |
| --- | --- | --- |
| Section 1, eq. (1) | `Defs.lean` | `seqSet`, `seqSet_subset_Ico`, `seqSet_subset_Icc` |
| Section 1, eq. (3) | `Defs.lean` | `primePairSeqSet`, `limitRationalSet` |
| Section 1, eqs. (4)–(5) | `Defs.lean` | `solSet`, `mem_solSet_iff`, `mem_solSet_iff_modEq` |
| Section 1, Theorem 1 | `DerivedSet.lean` | `derivedSet_primePairSeqSet_eq` |
| Section 1, Corollary 2 | `DerivedSet.lean` | `dense_seqSet_Icc`, `closure_seqSet_eq_Icc` |
| Section 1, Proposition 3 | `StructureAndCounting.lean` | `derivedSet_primePairSeqSet_dichotomy` |
| Section 1, Proposition 4 (, eqs. (6)–(7)) | `StructureAndCounting.lean` | `card_solSet_zero`, `card_solSet_of_ne_zero` |
| Section 2, Lemma 6 (, eq. (8)) | `Defs.lean` | `crtCombine_coprime`, `crtUnit`, `existsUnique_crtUnit`, `crtUnitEquiv` |
| Section 2, Lemma 8(i) (, eq. (9)) | `DerivedSet.lean` | `solSet_nonempty_of_gt_sq` |
| Section 2, Lemma 8(ii) (, eq. (10)) | `Defs.lean` | `solSet_disjoint`, `existsUnique_mem_solSet`, `biUnion_solSet` |
| Section 3, eq. (21) | `Defs.lean` | `baseUnit`, `baseOrder`, `normalUnits`, `normalUnitCount` |
| Section 3, Theorem 9(1) (, eq. (17)) | `StructureAndCounting.lean` | `solSet_zero_eq_image` |
| Section 3, Theorem 9(2) (, , eqs. (18)–(20)) | `StructureAndCounting.lean` | `existsUnique_betaSol`, `betaSol`, `solSet_eq_image_of_ne_zero` |
| Section 3, Remarks 10 & 11 | `StructureAndCounting.lean` | `baseOrder_two_thirteen`, `normalUnitCount_two_thirteen`, `card_solSet_zero_two_thirteen`, `card_solSet_eight_two_thirteen`, `solSet_eight_two_thirteen_vals` |
