# Rings whose Nil-Clean and Clean Elements are Uniquely Nil-Clean

Formalization in Lean 4 of Jian Cui, Peter Danchev, and Danya Jin, *Rings whose Nil-Clean and Clean Elements are Uniquely Nil-Clean*, `arXiv:2307.16237v1`.

## Formalization Notes

All references below are to `main.tex` (`arXiv:2307.16237v1`).

### 1. Proposition 3.5(2) (`main.tex` lines 439–440 and 452–458) — Infinite Direct Products

- **Paper statement**: Proposition 3.5(2) states for an arbitrary direct product $\prod R_i$ of rings that $\prod R_i$ is a CUNC-ring if and only if each factor $R_i$ is a CUNC-ring, arguing in the sufficiency direction (`main.tex` lines 456–457) that if every coordinate $a_i$ is nil-clean in $R_i$, then $(a_i)$ is nil-clean in $\prod R_i$.
- **Note**: Over an infinite index set, coordinatewise nilpotency indices need not be uniformly bounded, so a family of nilpotent elements need not be nilpotent in the direct product $\prod_{i \in I} R_i$.
- **Counterexample**: Consider $R_n = \mathbb{Z}/2^{n+1}\mathbb{Z}$ for $n \in \mathbb{N}$ (`Papers.arxiv_2307_16237.ZMod.not_isCUNCRing_pi_two_pow_succ` and `Papers.arxiv_2307_16237.ZMod.isCleanElem_and_not_isNilCleanElement_neg_one_pi_two_pow_succ` in `Papers/arxiv_2307_16237/CUNC.lean`). Each factor $\mathbb{Z}/2^{n+1}\mathbb{Z}$ is a nontrivial commutative CUNC-ring, yet in $P = \prod_{n \in \mathbb{N}} \mathbb{Z}/2^{n+1}\mathbb{Z}$ the unit $-1$ is clean while $(-1) - 1 = -2$ fails to be nilpotent because $2^k \not\equiv 0 \pmod{2^{k+1}}$ for every $k \in \mathbb{N}$; hence $P$ is not a CUNC-ring.
- **Formalization resolution**: Necessity holds for arbitrary index types (`Papers.arxiv_2307_16237.Pi.forall_isCUNCRing_of_isCUNCRing`), and the full equivalence holds for binary products (`Papers.arxiv_2307_16237.Prod.isCUNCRing_iff`) and finite indexed products (`Papers.arxiv_2307_16237.Pi.isCUNCRing_iff` under `[Finite ι]`).

## Source & Attribution

- **Title**: *Rings whose Nil-Clean and Clean Elements are Uniquely Nil-Clean*
- **Author(s)**: Jian Cui, Peter Danchev, Danya Jin
- **Copyright**: Copyright © 2023 Jian Cui, Peter Danchev, Danya Jin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.16237 (`arXiv:2307.16237v1`); arXiv math.RA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, lemma, theorem, corollary, and remark in Sections 2–4 of `arXiv:2307.16237v1` (`main.tex`, lines 197–628) is formalized and proved completely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms. All declarations in `Papers/arxiv_2307_16237/` are isolated inside `namespace Papers.arxiv_2307_16237`.

An infinite-product statement discrepancy in Proposition 3.5(2) is proved in full generality alongside a concrete counterexample; see `## Formalization Notes`. Standard nonzero-ring assumptions (`[Nontrivial R]`, reflecting $1 \neq 0$) are accommodated directly alongside unconditional `Subsingleton R ∨ IsPGroup 2 G` generalizations in Section 4.

## Module Structure

- [`Papers/arxiv_2307_16237.lean`](Papers/arxiv_2307_16237/): Top-level module importing and re-exporting all formalization files.
- [`Papers/arxiv_2307_16237/NCUNC.lean`](Papers/arxiv_2307_16237/NCUNC.lean) (**Section 2 — Nil-clean elements are uniquely nil-clean**):
  - Characterization of rings in which every nilpotent element is uniquely nil-clean (`Ring.forall_isNilpotent_isUniquelyNilCleanElement_iff`, Proposition 2.1).
  - Definition of NCUNC-rings (`Ring.IsNCUNCRing`) and the six-way equivalence proving that NCUNC-rings coincide with abelian rings (`Ring.isNCUNCRing_tfae`, `Ring.isNCUNCRing_iff_isIdempotentCentral`, Theorem 2.2).
  - Consequences for commutative, reduced, and trivial-idempotent rings, the $T_2(\mathbb{Z}/2\mathbb{Z})$ separation example (Remark 2.3), centrality of uniquely nil-clean idempotents (Corollary 2.4), and nil-ideal quotient lifting (Corollary 2.5).
- [`Papers/arxiv_2307_16237/CUNC.lean`](Papers/arxiv_2307_16237/CUNC.lean) (**Section 3 — Clean elements are uniquely nil-clean**):
  - Definition of CUNC-rings (`Ring.IsCUNCRing`) and CUC-rings (`Ring.IsCUCRing`), and the equivalence showing that CUNC-rings are precisely abelian $UU$-rings (`Ring.isCUNCRing_iff_isIdempotentCentral_and_isUURing`, Theorem 3.1).
  - Clean/nil-clean and Jacobson-radical quotient characterizations (`Ring.isCUNCRing_tfae_clean_nilClean`, Corollary 3.2; `Ring.isCUNCRing_iff_jacobson_isNil_and_quotient`, Corollary 3.3).
  - Failure of the CUNC property for $T_n(R)$ and $M_n(R)$ ($n \ge 2$, $R$ nontrivial), and closure under idempotent corners (`IsIdempotentElem.instIsCUNCRingCorner`, Corollary 3.4), arbitrary subrings, finite direct products (with the infinite-product counterexample $\prod_{n \in \mathbb{N}} \mathbb{Z}/2^{n+1}\mathbb{Z}$, Proposition 3.5), and commutative polynomial rings `R[X]`, contrasted with failure for nontrivial formal power series rings `R⟦X⟧` (Proposition 3.6).
  - Characterization of uniquely nil-clean rings as semipotent CUNC-rings (`Ring.isUniquelyNilCleanRing_tfae_cunc`, Theorem 3.7), five-way equivalence on CUNC-rings (Corollary 3.8), and comparison with CUC-rings over semipotent rings (`Ring.isCUNCRing_iff_isCUCRing_and_jacobson_isNil`, Proposition 3.9).
- [`Papers/arxiv_2307_16237/GroupRings.lean`](Papers/arxiv_2307_16237/GroupRings.lean) (**Section 4 — CUNC group rings**):
  - Nilpotency of $2$ and quotient invariance modulo nil two-sided ideals (`Ring.IsCUNCRing.isNilpotent_two_and_quotient_of_isNil`, Lemma 4.1).
  - Necessity that $R$ is CUNC and (for nontrivial $R$) $G$ is a $2$-group whenever $RG$ is CUNC (`MonoidAlgebra.isCUNCRing_and_isPGroup_two_of_isCUNCRing`, Lemma 4.2).
  - Surjectivity and $\{1 - g \mid g \in G\}$ generation of the augmentation ideal, centrality of idempotents and sufficiency for locally finite $2$-groups (`MonoidAlgebra.isCUNCRing_of_isCUNCRing_of_isLocallyFinite_of_isPGroup_two`, Lemma 4.3), and the complete equivalence for locally finite group rings (`MonoidAlgebra.isCUNCRing_iff_of_isLocallyFinite`, Theorem 4.4).
