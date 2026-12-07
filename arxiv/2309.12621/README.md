# Formalization of *The Rational Hull of Modules* (`arXiv:2309.12621v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gangyong Lee, *The rational hull of modules* (`arXiv:2309.12621v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All sound definitions, propositions, lemmas, theorems, corollaries, and concrete examples in `main.tex` (Sections 1–4) are formalized, while **Corollary 4.10** (`main.tex:673-678`, `arXiv:2309.12621v1`) is formally refuted as stated by a counterexample over $\mathbb{Z}$ with $M = \mathbb{Q}/\mathbb{Z}$ and sharply repaired under the additional polyform hypothesis (`[Module.IsPolyform Rᵐᵒᵖ M]`).

## Source & Attribution

- **Title**: *The rational hull of modules*
- **Author(s)**: Gangyong Lee
- **Copyright**: Copyright © 2023 Gangyong Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.12621 (`arXiv:2309.12621v1`); arXiv math.RA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Corollary 4.10 (`main.tex:673-678`, `arXiv:2309.12621v1`)**:
  - The compiled statement asserts that if $M$ is a quasi-injective right $R$-module, then $Q(\mathrm{End}_R(M)) \cong \mathrm{End}_R(\widetilde{E}(M))$, claiming in the proof that $\mathrm{End}_R(M)$ is a right self-injective ring. By Utumi's endomorphism theorem, $\mathrm{End}_R(M)$ is right self-injective (and von Neumann regular) when $M$ is *polyform* and quasi-injective, but not for arbitrary quasi-injective modules.
  - Over $R = \mathbb{Z}$, the module $M = \mathbb{Q}/\mathbb{Z}$ is injective (hence quasi-injective and rationally complete, $\widetilde{E}(M) = M$), while multiplication by $2$ is a non-zero-divisor in $S = \mathrm{End}_{\mathbb{Z}}(\mathbb{Q}/\mathbb{Z})$ (since $\mathbb{Q}/\mathbb{Z}$ is divisible), hence invertible in $Q(S)$, yet not invertible in $\mathrm{End}_{\mathbb{Z}}(\widetilde{E}(\mathbb{Q}/\mathbb{Z})) \cong S$ because $\frac{1}{2} + \mathbb{Z} \neq 0$ has order $2$.
  - In `Papers/arxiv_2309_12621/PolyformEndomorphism.lean`, `Papers.arxiv_2309_12621.not_isRightSelfInjective_end_ratModInt`, `Papers.arxiv_2309_12621.isEmpty_maximalRightQuotientEnd_ringEquiv_endRationalHull_ratModInt`, and `Papers.arxiv_2309_12621.not_forall_isQuasiInjective_maximalRightQuotientEnd_ringEquiv` formalize this counterexample disproof (with standing-hypothesis non-vacuity witness `Papers.arxiv_2309_12621.nonvacuity_quasiInjectiveModule`), while `Papers.arxiv_2309_12621.maximalRightQuotientEndRingEquivEndRationalHull` proves the sharp repair under the additional hypothesis `[Module.IsPolyform Rᵐᵒᵖ M]`. All subsequent results in Section 4 (Example 4.11, Corollary 4.12, and Corollary 4.13) depend only on Proposition 4.9, Theorem 4.1, and Remark 4.2, and are formalized in full.
- **Example 4.7 proof step (`main.tex:629`, `arXiv:2309.12621v1`)**:
  - For $Q = \prod_{n=1}^\infty \mathbb{Z}_2$, the eventually-constant subring $R \le Q$, and $I = \{(a_n) \in Q \mid a_n = 0 \text{ eventually}\}$, line 629 writes $(1+I)r = 0+I$ for all $r \in R \setminus \{1\}$, forcing $r = 1$ for $(1+I)r \neq 0+I$. More accurately, $(1+I)r = 0+I$ holds iff $r \in I$ (eventually $0$), while $(1+I)r \neq 0+I$ holds iff $r \in R \setminus I$ (eventually $1$). For every $r \in R \setminus I$ and $q = (0, 1, 0, 1, \dots)$, $qr \notin R$ still holds, and `Papers.arxiv_2309_12621.not_isRelDense_cofiniteConst_quotient` (`Papers/arxiv_2309_12621/CofiniteConstExample.lean`) proves the non-density statement directly.
- **Open Question 1 (`main.tex:415-416`, `arXiv:2309.12621v1`)**:
  - The question asking whether the rational hull of a continuous module is always continuous is posed as an open problem (`\begin{quest}`) in the source and is not a claim.

## Scope & Summary

1. **Rational hulls, relative density, and endomorphism embeddings (Sections 1–2)**:
   - Characterizations of dense and $K$-dense submodules $N \le^{\mathrm{den}}_K M$ via $\mathrm{Hom}_R(P/N, K) = 0$, $\mathrm{Hom}_R(M/N, E(K)) = 0$, and annihilators (`Basic.lean`).
   - Characterizations of the rational hull $\widetilde{E}(M)$ as maximal dense / minimal rationally complete essential extension, via $x^{-1}M \le^{\mathrm{den}}_M R$, and via annihilators and $\mathrm{Hom}_R(R/x^{-1}M, E(M)) = 0$, together with specializations to the maximal right ring of quotients $Q(R) = \widetilde{E}(R_R)$ (`Basic.lean`).
   - Rationally complete modules, unique homomorphic extensions from $K$-dense submodules into $\widetilde{E}(K)$, and the canonical ring embedding $\Omega : \mathrm{End}_R(M) \hookrightarrow \mathrm{End}_R(\widetilde{E}(M))$ (`Basic.lean`).
   - Permanence of quasi-continuity, quasi-injectivity, and the extending property from $M$ to $\widetilde{E}(M)$ (and to $Q(R)$), alongside separating examples over $\mathbb{Z}$, $\mathbb{Z}_{(p)} \oplus \mathbb{Z}_p$, $\left(\begin{smallmatrix} F & F \\ 0 & F \end{smallmatrix}\right)$, and $\mathbb{Z}^{(\mathbb{N})}$ (`ContinuousAndExamples.lean`, `QuotientEndomorphism.lean`).
2. **Direct sums of rational hulls (Section 3)**:
   - Direct-sum characterizations of $K$-density and density, the inclusion $\widetilde{E}(\bigoplus_{k \in \Lambda} M_k) \le \bigoplus_{k \in \Lambda} \widetilde{E}(M_k)$ when $R$ is right Noetherian or $\Lambda$ is finite, and equivalence with $M_i \le^{\mathrm{den}}_{M_j} \widetilde{E}(M_i)$ for all $i, j \in \Lambda$ (`DirectSum.lean`).
   - Sharpness counterexamples over $\mathbb{Z} \oplus \mathbb{Z}_p$ and over the non-Noetherian rings $\langle \bigoplus_{k \in \Lambda} \mathbb{Z}_2, 1 \rangle$ and $\{(a_k) \in \prod_{k \in \Lambda} \mathbb{Z} \mid a_k \text{ eventually constant}\}$, homogeneous/rationally complete corollaries, and Storrer's theorem on singular simple modules (`Counterexamples.lean`, `DirectSum.lean`).
3. **Endomorphism rings over right rings of quotients (Section 4)**:
   - Equality $\mathrm{End}_R(M) = \mathrm{End}_H(M)$ when $R$ is $M_R$-dense in a right ring of quotients $H$, with specializations to nonsingular modules and submodules of projective $H$-modules (`QuotientEndomorphism.lean`), plus the flat non-projective counterexample $Q/I$ (`CofiniteConstExample.lean`).
   - Identification $\mathrm{End}_R(\widetilde{E}(M^{(\Lambda)})) \simeq \mathsf{CFM}_\Lambda(Q(\mathrm{End}_R(M)))$ for finitely generated free right $R$-modules when $R$ is right Noetherian or $\Lambda$ is finite (`QuotientEndomorphism.lean`).
   - Polyform modules, $\mathrm{End}_R(M) \simeq \mathrm{End}_R(\widetilde{E}(M))$ for quasi-injective modules (and converse on polyform modules), the counterexample disproof and polyform repair for Corollary 4.10, and nonsingular/projective corollaries (`PolyformEndomorphism.lean`).

## Module Map

- `Papers/arxiv_2309_12621/Basic.lean` — Sections 1–2.1: dense and relatively dense submodules, rational hulls, rational completeness, unique extensions, and $\mathrm{End}_R(M) \hookrightarrow \mathrm{End}_R(\widetilde{E}(M))$.
- `Papers/arxiv_2309_12621/ContinuousAndExamples.lean` — Section 2.2: permanence to $\widetilde{E}(M)$ for quasi-continuous, quasi-injective, and extending modules, plus separating examples.
- `Papers/arxiv_2309_12621/Counterexamples.lean` — Section 3: non-Noetherian infinite direct-sum counterexamples (`Remark 3.3`, `Example 3.7`).
- `Papers/arxiv_2309_12621/DirectSum.lean` — Section 3: rational hulls of direct sums (`Example 3.1`–`Proposition 3.11`).
- `Papers/arxiv_2309_12621/QuotientEndomorphism.lean` — Corollary 2.19, Remark 2.20, and Section 4.1 (`Theorem 4.1`–`Corollary 4.6`).
- `Papers/arxiv_2309_12621/CofiniteConstExample.lean` — Section 4.1 (`Example 4.7`): flat non-projective counterexample over $\prod_{n \in \mathbb{N}} \mathbb{Z}_2$ and its eventually-constant subring.
- `Papers/arxiv_2309_12621/PolyformEndomorphism.lean` — Section 4.2 (`Lemma 4.8`–`Corollary 4.13`, including Corollary 4.10 disproof and polyform repair).
- `PaperLib/RingTheory/Localization/MaximalQuotient/{RationalHull,ContinuousModule,Polyform,QuotientRing}.lean` and `PaperLib/RingTheory/OreLocalization/ConductorIdeal.lean` — Reusable library modules for injective envelopes, relative density, rational hulls, continuous/quasi-continuous modules, polyform modules, Utumi's endomorphism theorem, maximal right rings of quotients, and right Noetherian rings.
