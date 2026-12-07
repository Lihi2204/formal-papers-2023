# Hypergeometry and the AGM over Finite Fields (`arXiv:2302.10387v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eleanor McSpirit and Ken Ono, *Hypergeometry and the AGM over Finite Fields*.

## Formalization Notes

The notes below record five compiled mathematical discrepancies identified during the Lean 4 formalization of Eleanor McSpirit and Ken Ono, *Hypergeometry and the AGM over Finite Fields* (`arXiv:2302.10387v2`, 2023-02-20; source file `Hyper_Jelly_Draft.tex`). Each item below includes a compiling Lean 4 counterexample on genuine finite-field carriers in [`Counterexamples.lean`](Papers/arxiv_2302_10387/Counterexamples.lean) and the corresponding sharp mathematical statement proved in `Papers/arxiv_2302_10387/`.

---

### 1. Normalization and Sign in Equations (1.4)–(1.5) and AGM Invariance

- **Compiled location (`arXiv:2302.10387v2`)**: `Hyper_Jelly_Draft.tex`, lines 150–175 (Eqs. (1.4)–(1.5) and following display).
- **Preprint claim**: The paper defines
  $$I_{\mathbb{F}_q}(a, b) := \frac{1}{2a} \sum_{x \in \mathbb{F}_q} \phi_q(x)\phi_q(x - 1)\phi_q(x - (1 - b^2/a^2)),$$
  writes Eq. (1.5) as $I_{\mathbb{F}_q}(a, b) = \frac{q}{2a} \cdot {}_2F_1(\phi_q, \phi_q; \varepsilon_q \mid 1 - b^2/a^2)_q$, and states that $I_{\mathbb{F}_q}(a_1, b_1) = I_{\mathbb{F}_q}(a_2, b_2) = \cdots$ along the AGM sequence.
- **Note**:
  1. The prefactor $\frac{1}{2a}$ is not invariant under the AGM step $(a_1, b_1) \mapsto (a_2, b_2) = ((a_1 + b_1)/2, \sqrt{a_1 b_1})$, whereas the unnormalized character sum $\sum_{x \in \mathbb{F}_q} \phi_q(x(x - 1)(x - (1 - b^2/a^2)))$ is invariant; furthermore, $2a \in \mathbb{F}_q^\times$ while the character sum and ${}_2F_1$ take values in $\mathbb{Z} \subset \mathbb{C}$ (and $q = 0$ in $\mathbb{F}_q$).
  2. In $\mathbb{C}$, the relation between the unnormalized character sum and $q \cdot {}_2F_1(\phi_q, \phi_q; \varepsilon_q \mid 1 - b^2/a^2)_q$ carries the sign factor $\phi_q(-1)$ (which equals $-1$ whenever $q \equiv 3 \pmod 4$).
- **Lean counterexample (`ZMod 11`)**: `Papers.arxiv_2302_10387.discrepancy1_eq14_15_l175_zmod11` (`Counterexamples.lean`) exhibits $v_1 = (1, 3)$ and $v_2 = \mathrm{agmStep}(v_1) = (2, 6)$ in `ZMod 11`, proving that both unnormalized sums equal $S_1 = S_2 = 4$, yet $(2 a_1)^{-1} S_1 = 2 \neq 1 = (2 a_2)^{-1} S_2$ in `ZMod 11`, and $(S_1 : \mathbb{C}) = 4 \neq -4 = 11 \cdot {}_2F_1(\phi_{11}, \phi_{11}; \varepsilon_{11} \mid 1 - \lambda_1)_{11}$.
- **Formalization**: Formalized for the unnormalized sum `agmPeriodSum` in [`IsogenyPeriod.lean`](Papers/arxiv_2302_10387/IsogenyPeriod.lean): `agmPeriodSum_eq_agmCurve_frobeniusTrace`, `agmPeriodSum_agmStep`, `agmPeriodSum_eq_greene2F1` ($\text{sum} = \phi_q(-1) \cdot q \cdot {}_2F_1(\phi_q, \phi_q; \varepsilon_q \mid 1 - \lambda)_q$), and `agmPeriodSum_eq_greene2F1_of_card_mod_four` ($\text{sum} = -q \cdot {}_2F_1(\phi_q, \phi_q; \varepsilon_q \mid 1 - \lambda)_q$ when $q \equiv 3 \pmod 4$).

---

### 2. Missing $\phi_q(-1)$ Sign Factor in Equation (1.6)

- **Compiled location (`arXiv:2302.10387v2`)**: `Hyper_Jelly_Draft.tex`, lines 183–188 (Eq. (1.6)).
- **Preprint claim**: For $\operatorname{char}(\mathbb{F}_q) \ge 5$ and $\lambda \in \mathbb{F}_q \setminus \{0, 1\}$,
  $$a_\lambda(q) = -q \cdot {}_2F_1(\phi_q, \phi_q; \varepsilon_q \mid \lambda)_q.$$
- **Note**: The factor $\phi_q(-1)$ is omitted; the exact formula is $a_\lambda(q) = -\phi_q(-1) \cdot q \cdot {}_2F_1(\phi_q, \phi_q; \varepsilon_q \mid \lambda)_q$. Since $\phi_q(-1) = -1$ whenever $q \equiv 3 \pmod 4$ (the standing setting of the paper), Eq. (1.6) has the opposite sign ($a_\lambda(q) = +q \cdot {}_2F_1(\dots)_q$) in all $q \equiv 3 \pmod 4$ cases.
- **Lean counterexample (`ZMod 11`)**: `Papers.arxiv_2302_10387.discrepancy2_eq16_zmod11` (`Counterexamples.lean`) proves at $q = 11$, $\lambda = 3$ that $a_3(11) = -4$ whereas $-11 \cdot {}_2F_1(\phi_{11}, \phi_{11}; \varepsilon_{11} \mid 3)_{11} = 4$.
- **Formalization**: `legendreCurve_frobeniusTrace_eq_greene2F1` and `legendreCurve_frobeniusTrace_eq_greene2F1_of_card_mod_four` in [`Hypergeometric.lean`](Papers/arxiv_2302_10387/Hypergeometric.lean).

---

### 3. Supersingular Term in Theorem 1.1(2) for Prime Powers $q = p^r$ ($r \ge 3$)

- **Compiled location (`arXiv:2302.10387v2`)**: `Hyper_Jelly_Draft.tex`, lines 248–251 (Theorem 1.1(2)).
- **Preprint claim**: For $q = p^r \equiv 7 \pmod 8$ ($p > 3$),
  $$q = 3 + 4 \cdot \left[ h(-q) + \sum_{\substack{|t| \le 2\sqrt{q},\, (t, q) = 1 \\ t \equiv q + 1 \pmod 8}} H\left(\frac{4q - t^2}{4}\right) \right].$$
- **Note**: The formula holds when $q = p$ is prime ($r = 1$), but fails for non-prime odd powers $q = p^r$ ($r \ge 3$). As noted in Item 4 below, the supersingular isomorphism classes of trace $0$ with full $\mathbb{F}_q$-rational $2$-torsion correspond to the maximal order $\mathcal{O}(-p)$ of discriminant $-p$, giving $h(-p)$ rather than $h(-q)$.
- **Lean counterexample (`GaloisField 7 3`, $q = 343$)**: `Papers.arxiv_2302_10387.discrepancy5_theorem11_gf343` (`Counterexamples.lean`) proves over `GaloisField 7 3` that `#(squareParams) = 170` (`3 + 2 * 170 = 343`), $h(-343) = 7$, and the literal right-hand side of Theorem 1.1(2) evaluates to $367 \neq 343$, whereas replacing $h(-343)$ with $h(-7) = 1$ evaluates to $343$.
- **Formalization**: Replace $h(-q)$ by $h(-p)$, proved for all prime powers $q = p^r \equiv 7 \pmod 8$ ($p > 3$) in [`ClassNumberIdentity.lean`](Papers/arxiv_2302_10387/ClassNumberIdentity.lean) (`thm_classnumber_seven_mod_eight_repaired`, `thm_classnumber_seven_mod_eight_repaired_sqrt`, `thm_classnumber_seven_mod_eight_repaired_of_primePow`), together with the prime specialization $q = p$ (`thm_classnumber_seven_mod_eight_prime`, `thm_classnumber_seven_mod_eight_of_prime`).

---

### 4. Lemma 3.5: $h(-p)$ vs. $h(-q)$ and $j$-Invariant Pairing

- **Compiled location (`arXiv:2302.10387v2`)**: `Hyper_Jelly_Draft.tex`, lines 426–433 (Lemma 3.5).
- **Preprint claim**: For $q \equiv 7 \pmod 8$ and $p > 3$, $h(-q) = M_{\mathbb{F}_q}(0)$, arguing that $\mathcal{O}(-q)$ is the unique order with conductor prime to $p$ containing $\mathcal{O}(-q)$.
- **Note**: The equality $h(-q) = M_{\mathbb{F}_q}(0)$ fails for two distinct reasons:
  1. For prime powers $q = p^r$ ($r \ge 3$), the maximal order $\mathcal{O}(-p) = \mathcal{O}_{\mathbb{Q}(\sqrt{-p})}$ strictly contains $\mathcal{O}(-q)$ with index $p^{(r-1)/2}$ and has conductor $1$, which is prime to $p$; indeed, Waterhouse's classification forbids $p$ from dividing the conductor when $t = 0$ over $\mathbb{F}_{p^r}$ ($r$ odd), and $2$-descent selects discriminant $-p$ rather than $-4p$. Hence the number of supersingular $\mathbb{F}_q$-isomorphism classes in AGM form is $h(-p)$, not $h(-q)$.
  2. $M_{\mathbb{F}_q}(0)$ counts distinct *$j$-invariants* rather than $\mathbb{F}_q$-isomorphism classes. At trace $t = 0$, every $\mathbb{F}_q$-isomorphism class with $j \neq 1728$ is distinct from its nontrivial quadratic twist $E^{(-1)}$ (which also has trace $-0 = 0$ and the same $j$-invariant), whereas $j = 1728$ is fixed up to $\mathbb{F}_q$-isomorphism by its quadratic twist. Therefore $2 M_{\mathbb{F}_q}(0) = h(-p) + 1$ rather than $M_{\mathbb{F}_q}(0) = h(-p)$ or $h(-q)$.
- **Lean counterexamples (`ZMod 23` and `GaloisField 7 3`)**:
  - Prime case (`q = 23`): `Papers.arxiv_2302_10387.discrepancy4_lemma35_zmod23` (`Counterexamples.lean`) proves $M_{\mathbb{F}_{23}}(0) = 2 \neq 3 = h(-23)$.
  - Prime-power case (`q = 343 = 7^3`): `Papers.arxiv_2302_10387.discrepancy4_lemma35_gf343` (`Counterexamples.lean`) proves $M_{\mathbb{F}_{343}}(0) = 1 \neq 7 = h(-343)$.
- **Formalization**: `lemma_3_5_repaired` and `lemma_3_5_repaired_prime` in [`Taxonomy.lean`](Papers/arxiv_2302_10387/Taxonomy.lean), proving `traceIsoClassCount F h2 0 = quadClassNumber (ringChar F)` and `2 * traceJCount F h2 0 = quadClassNumber (ringChar F) + 1` (and $2 M_{\mathbb{F}_p}(0) = h(-p) + 1$ when $q = p$ is prime).

---

### 5. Lemma 3.7: Trace $t = 0$ and $j \neq 1728$

- **Compiled location (`arXiv:2302.10387v2`)**: `Hyper_Jelly_Draft.tex`, lines 452–468 (Lemma 3.7).
- **Preprint claim**: For all pairs $(t, j)$ with $L_{\mathbb{F}_q}(t, j) \neq 0$, $L_{\mathbb{F}_q}(t, j) = 2$.
- **Note**: The proof notes correctly that $E_{1-\lambda}$ and $E_{(\lambda-1)/\lambda}$ are nontrivial quadratic twists of $E_\lambda$ and $E_{1/\lambda}$, and concludes that they cannot have trace $t$. However, when $t = 0$, the quadratic twist has trace $-t = 0 = t$, and whenever $j \neq 1728$ the $6$-element cross-ratio orbit is distinct and splits into two square-parameter isomorphism classes (`{λ, 1/λ}` and either `{1 - λ, 1/(1 - λ)}` or `{λ/(λ - 1), (λ - 1)/λ}`), giving $L_{\mathbb{F}_q}(0, j) = 4$ rather than $2$. (Every $\mathbb{F}_q$-isomorphism class still contains exactly two square parameters $\{\lambda, \lambda^{-1}\}$, which is what the proof of Theorem 1.1 actually uses.)
- **Lean counterexample (`ZMod 23`)**: `Papers.arxiv_2302_10387.discrepancy3_lemma37_zmod23` (`Counterexamples.lean`) proves at $q = 23$, $t = 0$, $j = 19$ (witnessed by $\lambda = 3 = 7^2$) that $L_{\mathbb{F}_{23}}(0, 19) = 4 \neq 2$.
- **Formalization**: `card_squareParams_isoClass_eq_two`, `lambdaCount_eq_two_of_ne_zero_or_1728` ($L_{\mathbb{F}_q}(t, j) = 2$ when $t \neq 0$ or $j = 1728$), and `lambdaCount_zero_eq_four_of_ne_1728` ($L_{\mathbb{F}_q}(0, j) = 4$ when $t = 0$ and $j \neq 1728$) in [`LegendreLambdas.lean`](Papers/arxiv_2302_10387/LegendreLambdas.lean).

## Source & Attribution

- **Title**: *Hypergeometry and the AGM over Finite Fields*
- **Author(s)**: Eleanor McSpirit, Ken Ono
- **Copyright**: Copyright © 2023 Eleanor McSpirit, Ken Ono (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.10387 (`arXiv:2302.10387v2`, 2023-02-20; `Hyper_Jelly_Draft.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Faithfulness & compiled-source corrections**: All sound definitions, constructions, lemmas, theorems, and remarks in `Hyper_Jelly_Draft.tex` (`arXiv:2302.10387v2`) are formalized faithfully. Five compiled claims in the preprint require sharp corrections or sign factors (`Eqs. (1.4)–(1.5)`, `Eq. (1.6)`, `Theorem 1.1(2)` for non-prime odd powers $q = p^r$, `Lemma 3.5`, and `Lemma 3.7`); for every one of these, `Papers/arxiv_2302_10387/Counterexamples.lean` commits a compiling counterexample on genuine finite-field carriers (`ZMod 11`, `ZMod 23`, `GaloisField 7 3`), and the main modules prove the sharp corrected theorems (along with the prime specializations where the preprint statements hold as written). Details and exact line citations are in `## Formalization Notes`.
- **Notation convention**: Section 3 of `Hyper_Jelly_Draft.tex` (and `Section 4`, line 478) occasionally writes $H((t^2 - 4q)/4)$ using the negative-discriminant convention ($H(\mathcal{O})$ of discriminant $D = (t^2 - 4q)/4 < 0$), whereas Theorem 1.1 (lines 246, 249) and Section 4 (line 476) write $H((4q - t^2)/4)$. Throughout this formalization, `TauCeti.hurwitzClassNumber M` takes the positive integer $M = ((4q - t^2)/4).\mathrm{toNat}$.
- **Non-theorem content**: The numerical table of jellyfish counts $d(q)$ (Section 1), the 13-row numerical table for $q = 271$ (Example in Section 1), and empirical figures (`J19Swarm.png` and commented figure placeholders) are non-theorem illustrations; the concrete $q = 7$ jellyfish graph (`J7Preview.png`) is verified in `JellyfishGraph.lean` (`jellyfishSize_zmod7 = 12`), and the divisibility remark following the $q = 271$ example is proved in `JellyfishSize.lean` (`remark_jellysize_quotient_dvd_card_sub_one`).

## Module Map

### Paper Modules (`Papers.arxiv_2302_10387`)

- [`Defs.lean`](Papers/arxiv_2302_10387/Defs.lean): Admissible pairs (`AdmissiblePair`), AGM iteration (`agmStep`), jellyfish swarm graph (`agmGraph`), connected components (`Jellyfish`), vertex size (`jellyfishSize`), Legendre curves via `TauCeti.freyCurve 1 (-λ)`, `squareParams`, isomorphism classes (`legendreIsoClass`, `pairIsoClass`), `jellyfishCurveSet`, multiplicity (`jellyfishMultiplicity`), `traceJCount` ($M_{\mathbb{F}_q}(t)$), `traceIsoClassCount`, `lambdaCount` ($L_{\mathbb{F}_q}(t, j)$), and `quadClassNumber` ($h(-D)$).
- [`Hypergeometric.lean`](Papers/arxiv_2302_10387/Hypergeometric.lean): Greene's normalized Jacobi-sum binomial coefficient (`greeneBinom`) and finite-field hypergeometric functions (`greeneHypergeom`, `greene2F1`), quadratic-character trace formula (`legendreCurve_frobeniusTrace_eq_neg_sum_quadraticChar`), and exact Greene ${}_2F_1$ trace identities (`legendreCurve_frobeniusTrace_eq_greene2F1`, `legendreCurve_frobeniusTrace_eq_greene2F1_of_card_mod_four`).
- [`JellyfishGraph.lean`](Papers/arxiv_2302_10387/JellyfishGraph.lean): Cardinality of `SquareParam F` (`squareParam_card`), skew-product bijection (`admissiblePairEquiv`), Theorem 3.1 (`thm: counts`: `card_admissiblePair`, `card_admissiblePair_legendreParam_eq`), cycle/tentacle graph decomposition (`jellyfishSize_eq_two_mul_period`), scaling-orbit period/multiplicity formulas, and the concrete $q = 7$ example (`agmStep_zmod7_orbit`, `card_admissiblePair_zmod7`, `jellyfishSize_zmod7`).
- [`LegendreCurves.lean`](Papers/arxiv_2302_10387/LegendreCurves.lean): Pair curve `pairCurve`, $E_\lambda \cong_F E_{1/\lambda}$ (`legendreCurve_inv_iso`), nontrivial quadratic twist $E_{1-\lambda}$ (`legendreCurve_one_sub_frobeniusTrace`), $6$-element cross-ratio $j$-orbit (`legendreCurve_j_eq_iff`), non-occurrence of $j = 0$, and characterization of $j = 1728$ ($\lambda \in \{2, 2^{-1}\}$ iff $q \equiv 7 \pmod 8$).
- [`LegendreLambdas.lean`](Papers/arxiv_2302_10387/LegendreLambdas.lean): Exact $2$-to-$1$ correspondence from `squareParams F` to `F`-isomorphism classes (`legendreIsoClass_eq_iff_of_squareParams`, `card_squareParams_isoClass_eq_two`), unique cycle parameter (`existsUnique_cycle_squareParam`), and amended Lemma 3.7 (`lambdaCount_eq_two_of_ne_zero_or_1728`, `lambdaCount_zero_eq_four_of_ne_1728`).
- [`TwoDescent.lean`](Papers/arxiv_2302_10387/TwoDescent.lean): Full rational $2$-torsion (`hasFullNTorsion_two_of_legendreCurve`), explicit order-$4$ point (`exists_point_order_four_of_squareParam`), `eight_dvd_pointCount_of_squareParam`, and $2$-descent equivalence (`mem_agmIsoClasses_iff`).
- [`IsogenyStep.lean`](Papers/arxiv_2302_10387/IsogenyStep.lean): Explicit Vélu $2$-isogeny `agmIsogeny : agmCurve v → agmCurve (agmStep hnsq v)`, endomorphism discriminant `≡ 7 (mod 8)` (`endDiscr_agmCurve_mod_eight`), and splitting of $(2)$ coprime to the conductor (`exists_splitting_two_of_discr_mod_eight`, `prime_above_two_pic_orderOf`).
- [`IsogenyPeriod.lean`](Papers/arxiv_2302_10387/IsogenyPeriod.lean): Horizontal order preservation (`agmIsogeny_preserves_order`), ideal-kernel identification (`exists_prime_above_two_ker_agmIsogeny`, `ker_agmIsogeny_iterate`), faithful Picard group action and exact base period `orderOf (O.picClass ⟨𝔭, _⟩)` (`pairIsoClass_agmStep_iterate_eq_iff`), and the invariant unnormalized AGM period sum (`agmPeriodSum`, `agmPeriodSum_agmStep`, `agmPeriodSum_eq_greene2F1`).
- [`Taxonomy.lean`](Papers/arxiv_2302_10387/Taxonomy.lean): Hurwitz class number reduction (`hurwitzClassNumber_eq_card_reducedForms_of_mod_eight`), Theorems 3.2 and 3.4 (`thm_hurwitz3mod8`, `thm_hurwitz7mod8`), Remark 3.3 (`ordinary_of_agmIsoClasses_mod_three_eight`), amended Lemma 3.5 (`lemma_3_5_repaired`, `lemma_3_5_repaired_prime`), Waterhouse classification (Theorem 3.6: `waterhouse_trace_classification`), and appearing-trace equivalences (`agmIsoClasses_nonempty_iff`, `traceJCount_pos_iff`, `traceJCount_pos_iff_of_mod_three_eight`).
- [`ClassNumberIdentity.lean`](Papers/arxiv_2302_10387/ClassNumberIdentity.lean): Trace-indexed double counting (`card_squareParams_eq_sum_traceIsoClassCount`), Theorem 1.1(1) (`thm_classnumber_three_mod_eight`, `thm_classnumber_three_mod_eight_sqrt`, `thm_classnumber_three_mod_eight_of_primePow`), amended Theorem 1.1(2) (`thm_classnumber_seven_mod_eight_repaired`, `thm_classnumber_seven_mod_eight_repaired_sqrt`, `thm_classnumber_seven_mod_eight_repaired_of_primePow`), prime case (`thm_classnumber_seven_mod_eight_prime`, `thm_classnumber_seven_mod_eight_of_prime`), and Remark 1.2 (`remark_1_2_same_form_prime`, `remark_1_2_same_form_prime_sqrt`, `remark_1_2_same_form_of_prime`).
- [`JellyfishSize.lean`](Papers/arxiv_2302_10387/JellyfishSize.lean): Degree-$1$ order isomorphism `agmCurveOrderEquivLegendreCurve`, `Pic` order transfer (`agmStep_pic_orderOf_eq_legendreCurve`), fiber/orbit equality (`jellyfishCurveSet_eq_iff_mem_scaleOrbit`, `jellyfishMultiplicity_eq_scaleOrbit_ncard`), Theorem 1.3 (`thm_jellysize`, `thm_jellysize_of_primePow`), and post-Example divisibility remark (`remark_jellysize_quotient_dvd_card_sub_one`).
- [`Counterexamples.lean`](Papers/arxiv_2302_10387/Counterexamples.lean): Standing-hypothesis non-vacuity witnesses (`nonvacuity_zmod7`, `nonvacuity_zmod23`, `nonvacuity_gf343`) and compiling genuine-carrier counterexamples (`discrepancy1_eq14_15_l175_zmod11`, `discrepancy2_eq16_zmod11`, `discrepancy3_lemma37_zmod23`, `discrepancy4_lemma35_zmod23`, `discrepancy4_lemma35_gf343`, `discrepancy5_theorem11_gf343`).
- `## Formalization Notes`: Detailed analysis, counterexample pointers, and adjusted formulations for the five compiled preprint discrepancies.

### Reusable Mathematical Infrastructure (`PaperLib`)

- [`PaperLib/AlgebraicGeometry/EllipticCurve/WaterhouseClassification.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicGeometry/EllipticCurve/WaterhouseClassification.lean): Proves Waterhouse's full necessary and sufficient Frobenius-trace classification (`WeierstrassCurve.frobeniusTrace_waterhouse_iff`) over finite fields under standard Lean axioms.
