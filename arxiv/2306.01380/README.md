# $q$-Crossed Modules and $q$-Capability of Lie Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Emzar Khmaladze and Manuel Ladra,
*$q$-crossed modules and $q$-capability of Lie algebras* (`arXiv:2306.01380`),
from `main.tex`, proved completely with zero `sorry`s
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All compiled definitions, constructions, lemmas, propositions, theorems, and corollaries
in the paper are formalized on canonical shared Lie-algebra, divided-power, and exterior-power
carriers. Six literal statement discrepancies in `main.tex`
(repairable missing hypotheses or ground-ring adjustments) are accompanied by both formal
counterexamples of the literal claims and proofs of the sharp amended statements,
documented in `## Formalization Notes`.

## Formalization Notes

The notes below record six statement discrepancies identified in the compiled LaTeX source
`main.tex` (`arXiv:2306.01380`, Emzar Khmaladze and Manuel Ladra,
*$q$-crossed modules and $q$-capability of Lie algebras*). Each item cites the exact line numbers
in `main.tex` together with a formal standard-Lean-axioms counterexample refuting the literal
statement and the sharp amended theorem formalized in `namespace Papers.arxiv_2306_01380`.

---

### 1. Proposition 3.1 (`main.tex:364–398`, `arXiv:2306.01380`): missing `0 < q` hypothesis (and diagram identity typo)

- **Source statement (`main.tex:364–373`)**: For any abelian Lie algebra $\mathfrak{g}$ and
  nonnegative integer $q \ge 0$ (`main.tex:183`), Proposition 3.1 states
  $\mathfrak{g} \otimes^q \mathfrak{g} \cong \mathfrak{g} \times ((\mathfrak{g}/q\mathfrak{g})
  \otimes_{\mathsf{R}_q} (\mathfrak{g}/q\mathfrak{g}))$ and
  $\mathfrak{g} \wedge^q \mathfrak{g} \cong \mathfrak{g} \times ((\mathfrak{g}/q\mathfrak{g})
  \wedge_{\mathsf{R}_q} (\mathfrak{g}/q\mathfrak{g}))$.
  (In addition, `main.tex:396` writes $\pi_1 \sigma_1 + \pi_2 \sigma_2 = 1$ in place of
  $\sigma_1 \pi_1 + \sigma_2 \pi_2 = 1_{\mathfrak{g} \otimes^q \mathfrak{g}}$.)
- **Note**: At $q = 0$, the generators $\{g\}$ are absent (`main.tex:291`), so the direct
  factor $\mathfrak{g}$ does not occur: $\mathfrak{g} \otimes^0 \mathfrak{g} \cong
  \mathfrak{g} \otimes_{\mathsf{R}} \mathfrak{g}$ and $\mathfrak{g} \wedge^0 \mathfrak{g}
  \cong \mathfrak{g} \wedge_{\mathsf{R}} \mathfrak{g}$. For $\mathsf{R} = \mathbb{Z}$, $q = 0$,
  and $\mathfrak{g} = \mathbb{Z}$ (abelian), $\mathbb{Z} \wedge^0 \mathbb{Z} = 0$ whereas
  $\mathbb{Z} \times (\mathbb{Z} \wedge_{\mathbb{Z}} \mathbb{Z}) \cong \mathbb{Z}$, and
  $\mathbb{Z} \otimes^0 \mathbb{Z} \cong \mathbb{Z}$ has rank $1$ whereas
  $\mathbb{Z} \times (\mathbb{Z} \otimes_{\mathbb{Z}} \mathbb{Z}) \cong \mathbb{Z}^2$ has
  rank $2$.
- **Formal disproofs (`Papers.arxiv_2306_01380`)**:
  - `not_nonempty_qExterior_zero_equiv_abelian1_int` and
    `not_nonempty_qExterior_zero_lieEquiv_abelian1_int` (`QProductProperties.lean`)
  - `not_nonempty_qTensor_zero_equiv_abelian1_int` and
    `not_nonempty_qTensor_zero_lieEquiv_abelian1_int` (`QProductProperties.lean`)
- **Adjusted formulations (`Papers.arxiv_2306_01380`)**:
  - For $0 < q$: `qTensorAbelianEquiv` and `qExteriorAbelianEquiv` (`QProductProperties.lean`),
    verifying both $\pi_1 \circ \sigma_1 = \mathrm{id}$, $\pi_2 \circ \sigma_2 = \mathrm{id}$ and
    $\sigma_1 \circ \pi_1 + \sigma_2 \circ \pi_2 = \mathrm{id}$.
  - For $q = 0$: `qTensorZeroAbelianEquiv` and `qExteriorZeroAbelianEquiv`
    (`QProductProperties.lean`).

---

### 2. Theorem 3.4(iii) (`main.tex:432, 447, 469–488`, `arXiv:2306.01380`) and Proposition 5.3 / Eq. (13) (`main.tex:724–760`, `arXiv:2306.01380`): Whitehead divided square $\Gamma_{\mathsf{R}}$ vs. $\Gamma_{\mathsf{R}_q}$

- **Source statement**: Theorem 3.4 forms the map
  $i \colon \Gamma_{\mathsf{R}}(\mathfrak{g}/(\mathfrak{g} \#_q \mathfrak{g})) \to
  \mathfrak{g} \otimes^q \mathfrak{g}$ using Whitehead's universal quadratic functor $\Gamma$
  over the ground ring $\mathsf{R}$, and part (iii) (`main.tex:447`) claims $i$ is injective
  whenever $\mathfrak{g}/(\mathfrak{g} \#_q \mathfrak{g})$ is a free $\mathsf{R}_q$-module.
  Likewise, Proposition 5.3 (Eq. (13), `main.tex:724–729`) states
  $\mathfrak{g} \otimes^q \mathfrak{g} \cong (\mathfrak{g} \wedge^q \mathfrak{g}) \times
  \Gamma_{\mathsf{R}}(\mathfrak{g}/(\mathfrak{g} \#_q \mathfrak{g}))$ under the same
  $\mathsf{R}_q$-freeness hypothesis.
- **Note**: For $\mathsf{R} = \mathbb{Z}$, $q = 2$, and the abelian Lie algebra
  $\mathfrak{g} = \mathbb{Z}/2\mathbb{Z}$, the quotient $\mathfrak{g}/(\mathfrak{g} \#_2
  \mathfrak{g}) \cong \mathbb{Z}/2\mathbb{Z}$ is a free module of rank $1$ over
  $\mathsf{R}_2 = \mathbb{Z}/2\mathbb{Z}$. However, $\Gamma_{\mathbb{Z}}(\mathbb{Z}/2\mathbb{Z})
  \cong \mathbb{Z}/4\mathbb{Z}$, and the element $2 \cdot \gamma(1) \neq 0$ maps to
  $2(1 \otimes 1) = \{[1, 1]\} = 0$ in $\mathfrak{g} \otimes^2 \mathfrak{g}$, so $i$ over
  $\mathbb{Z}$ is not injective. Moreover, $|\mathfrak{g} \otimes^2 \mathfrak{g}| = 4$ while
  $|(\mathfrak{g} \wedge^2 \mathfrak{g}) \times \Gamma_{\mathbb{Z}}(\mathbb{Z}/2\mathbb{Z})|
  = 2 \cdot 4 = 8$, so no isomorphism with $\Gamma_{\mathbb{Z}}$ exists.
- **Formal disproofs (`Papers.arxiv_2306_01380`)**:
  - `free_qAbQuot_int_zmod_two` (establishing $\mathbb{Z}/2\mathbb{Z}$-freeness),
    `not_injective_qTensorDividedSquareMap_int_zmod_two` (`QProductProperties.lean`)
  - `not_nonempty_qTensor_equiv_prod_dividedSquare_int_zmod_two`,
    `not_nonempty_qTensor_lieEquiv_prod_dividedSquare_int_zmod_two`, and
    `not_forall_qTensor_lieEquiv_prod_dividedSquare` (`QCenters.lean`)
- **Adjusted formulations (`Papers.arxiv_2306_01380`)**:
  - Parts (i) and (ii) of Theorem 3.4 hold verbatim for $\Gamma_{\mathsf{R}}$ and all
    $q \ge 0$ (`range_qTensorDividedSquareMap_eq_ker_qExteriorMk`,
    `exact_qTensorDividedSquareMap_qExteriorMk`, `qTensorDividedSquareLieHom`).
  - Factoring through $\Gamma_{\mathsf{R}_q}(\mathfrak{g}/(\mathfrak{g} \#_q \mathfrak{g}))$
    gives `qTensorDividedSquareModQMap`, whose range agrees with `qTensorDividedSquareMap` and
    which is injective for all $q \ge 0$ whenever $\mathfrak{g}/(\mathfrak{g} \#_q \mathfrak{g})$
    is a free $\mathsf{R}_q$-module (`qTensorDividedSquareModQMap_injective_of_free`,
    `QProductProperties.lean`).
  - Consequently, Lemma 5.2 holds verbatim (`inf_range_qTensorDividedSquareMap_ker_mapQTensor`),
    and Proposition 5.3 holds for all $q \ge 0$ when $\Gamma_{\mathsf{R}}$ is
    replaced by $\Gamma_{\mathsf{R}_q}$ (`qTensorEquivQExteriorProdDividedSquareModQ`,
    `QCenters.lean`).

---

### 3. Lemma 4.5 (`main.tex:614–616`, `arXiv:2306.01380`) and Theorem 4.6 (`main.tex:627–629`, `arXiv:2306.01380`): missing $q$-torsion-free hypothesis on $\mathsf{R}$

- **Source statement**: Both Lemma 4.5 and Theorem 4.6 are stated in
  Section 4 without repeating the hypothesis from Lemma 3.5 (`main.tex:516`) that
  the ground ring $\mathsf{R}$ is $q$-torsion-free (or $q = 0$).
- **Note**: For $\mathsf{R} = \mathbb{Z}/2\mathbb{Z}$, $q = 2$, and the abelian Lie algebra
  $\mathfrak{g} = \mathbb{Z}/2\mathbb{Z}$, `qExteriorAbelianEquiv` shows $\{1\} \neq 0$ in
  $\mathfrak{g} \wedge^2 \mathfrak{g}$, so $\mathsf{Z}_2^{\wedge}(\mathfrak{g}) = 0$.
  On the other hand, since $2 = 0$ in $\mathbb{Z}/2\mathbb{Z}$, any Lie algebra $\mathfrak{m}$
  over $\mathbb{Z}/2\mathbb{Z}$ satisfies $\mathsf{Z}_2(\mathfrak{m}) = \mathsf{Z}(\mathfrak{m})$.
  A quotient $\mathfrak{m}/\mathsf{Z}(\mathfrak{m})$ cannot be a cyclic $1$-dimensional module
  over $\mathbb{Z}/2\mathbb{Z}$ (otherwise $\mathfrak{m}$ would be abelian), so $\mathfrak{g}$ is
  not $2$-capable. Furthermore, taking the free presentation
  $\pi \colon \mathrm{FreeLie}_{\mathbb{Z}/2\mathbb{Z}}(\{*\}) \twoheadrightarrow \mathfrak{g}$
  yields an element $c$ in the $2$-center of the induced $2$-central extension whose image
  $1 \notin \mathsf{Z}_2^{\wedge}(\mathfrak{g}) = 0$, giving a counterexample to literal Lemma 4.5 as well.
- **Formal disproofs (`Papers.arxiv_2306_01380`)**:
  - `qExteriorCenter_zmod_two_abelian_eq_bot`, `not_isQCapable_zmod_two_abelian`,
    `not_literal_theorem2_zmod_two`, and `not_literal_cor1_zmod_two` (`QCapability.lean`)
- **Adjusted formulations (`Papers.arxiv_2306_01380`)**:
  - Under `hq : q = 0 ∨ IsQTorsionFree R q`: `mem_qCenter_inducedQCentralQuot_iff`,
    `qCenter_inducedQCentralQuot_eq_ker_iff`, and `isQCapable_iff_qExteriorCenter_eq_bot`
    (`QCapability.lean`).

---

### 4. Theorem 5.4 (`main.tex:762–766`, `arXiv:2306.01380`): missing $0 < q$ hypothesis

- **Source statement (`main.tex:762–766`)**: Theorem 5.4 claims
  $\mathsf{Z}_q^{\otimes}(\mathfrak{g}) = \mathsf{Z}_q^{\wedge}(\mathfrak{g})$ whenever
  $\mathfrak{g}/(\mathfrak{g} \#_q \mathfrak{g})$ is a free $\mathsf{R}_q$-module, without
  requiring $0 < q$.
- **Note**: The proof (`main.tex:790–801`) relies on Proposition 3.1, which
  fails at $q = 0$. For $\mathsf{R} = \mathbb{Q}$, $q = 0$, and the abelian Lie algebra
  $\mathfrak{g} = \mathbb{Q}$, the quotient $\mathfrak{g}/[\mathfrak{g}, \mathfrak{g}] =
  \mathbb{Q}$ is free of rank $1$ over $\mathsf{R}_0 \cong \mathbb{Q}$, yet
  $\mathsf{Z}_0^{\otimes}(\mathbb{Q}) = 0$ (since $1 \otimes 1 \neq 0$ in
  $\mathbb{Q} \otimes_{\mathbb{Q}} \mathbb{Q}$) whereas $\mathsf{Z}_0^{\wedge}(\mathbb{Q}) =
  \mathbb{Q}$ (since $\mathbb{Q} \wedge_{\mathbb{Q}} \mathbb{Q} = 0$).
- **Formal disproofs (`Papers.arxiv_2306_01380`)**:
  - `free_qAbQuot_rat_zero`, `qTensorCenter_rat_zero_abelian_eq_bot`,
    `qExteriorCenter_rat_zero_abelian_eq_top`, `not_literal_t_e_centers_rat_zero`, and
    `not_forall_qTensorCenter_eq_qExteriorCenter` (`QCenters.lean`)
- **Adjusted formulation (`Papers.arxiv_2306_01380`)**:
  - For $0 < q$ and `[Module.Free (QRing R q) (QAbQuot R q L)]`:
    `qTensorCenter_eq_qExteriorCenter` (`QCenters.lean`).

---

### 5. Proposition 6.2 (`main.tex:843–849`, `arXiv:2306.01380`): middle exactness fails for $q > 0$

- **Source statement (`main.tex:843–849`)**: For an exact sequence of Lie algebras
  $0 \to \mathfrak{h} \to \mathfrak{g} \to \mathfrak{g}' \to 0$, Proposition 6.2
  asserts exactness of $\mathfrak{h} \curlywedge^q \mathfrak{g} \to \mathfrak{g} \curlywedge^q
  \mathfrak{g} \to \mathfrak{g}' \curlywedge^q \mathfrak{g}' \to 0$ for all $q \ge 0$.
- **Note**: While right exactness holds for all $q \ge 0$ and middle exactness holds at
  $q = 0$, middle exactness fails in general for $q > 0$. Take $\mathsf{R} = \mathbb{Z}$, $q = 2$,
  $\mathfrak{g} = \mathfrak{h}_3(\mathbb{Z})$ (the $3$-dimensional integral Heisenberg Lie
  algebra), and $\mathfrak{h} = \mathsf{Z}(\mathfrak{g}) \cong \mathbb{Z}$, so
  $\mathfrak{g}' \cong \mathbb{Z} \times \mathbb{Z}$ is abelian. Let $x, y$ be the standard
  non-central generators of $\mathfrak{h}_3(\mathbb{Z})$ with $z = [x, y]$. In
  $\mathfrak{g}' \wedge^2 \mathfrak{g}'$, $2(\bar{x} \wedge \bar{y}) = \{[\bar{x}, \bar{y}]\}
  = 0$, so $2(x \wedge y) \in \mathfrak{g} \curlywedge^2 \mathfrak{g}$ lies in the kernel of
  $\mathfrak{g} \curlywedge^2 \mathfrak{g} \to \mathfrak{g}' \curlywedge^2 \mathfrak{g}'$.
  However, the Lie homomorphism $\Phi \colon \mathfrak{h}_3(\mathbb{Z}) \wedge^2
  \mathfrak{h}_3(\mathbb{Z}) \to \mathbb{Z}/4\mathbb{Z}$ defined on generators by
  $u \wedge v \mapsto u_{01} v_{12} - u_{12} v_{01} \pmod 4$ and
  $\{u\} \mapsto 2 u_{02} \pmod 4$ vanishes on $\mathrm{Im}(\mathfrak{h} \curlywedge^2
  \mathfrak{g} \to \mathfrak{g} \curlywedge^2 \mathfrak{g})$ while sending $2(x \wedge y)$
  to $2 \neq 0 \pmod 4$.
- **Formal disproof (`Papers.arxiv_2306_01380`)**:
  - `not_exact_propE1_heisenberg_int_two` (`StrongQCapability.lean`)
- **Adjusted formulations (`Papers.arxiv_2306_01380`)**:
  - Surjectivity for all $q \ge 0$: `qCurlywedgeQuot_surjective` (`StrongQCapability.lean`).
  - Exactness for $q = 0$: `exact_qCurlywedgeMap_qCurlywedgeQuot_zero` (`StrongQCapability.lean`).
  - Kernel characterization for all $q \ge 0$ via $\mathrm{Im}(\mathfrak{h} \wedge^q
    \mathfrak{g} \to \mathfrak{g} \wedge^q \mathfrak{g})$: `mem_ker_qCurlywedgeQuot_iff` and
    `ker_qCurlywedgeQuot` (`StrongQCapability.lean`).

---

### 6. Corollary 6.10 (`main.tex:988–989`, `arXiv:2306.01380`): "$q$-capable" vs. "strongly $q$-capable" for perfect Lie algebras

- **Source statement (`main.tex:988–989`)**: Immediately following Proposition 6.9 proving
  $\mathsf{Z}_q^{\boxtimes}(\mathfrak{g}) = \mathsf{Z}_q^{\curlywedge}(\mathfrak{g}) =
  \mathsf{Z}(\mathfrak{g})$ for any perfect Lie algebra $\mathfrak{g} = [\mathfrak{g},
  \mathfrak{g}]$, Corollary 6.10 states: "A perfect Lie algebra $\mathfrak{g}$ is $q$-capable if
  and only if $\mathsf{Z}(\mathfrak{g}) = 0$."
- **Note**: Under the Section 6 standing assumption that $\mathsf{R}$ is $q$-torsion-free,
  Theorem 6.8 characterizes *strong* $q$-capability via
  $\mathsf{Z}_q^{\curlywedge}(\mathfrak{g}) = 0$, whereas $q$-capability is characterized by
  $\mathsf{Z}_q^{\wedge}(\mathfrak{g}) = 0$. Over $\mathsf{R} = \mathbb{Q}$ with $q = 2$, the
  semidirect product $\mathfrak{g} = \mathfrak{h}_3(\mathbb{Q}) \rtimes \mathfrak{sl}_2(\mathbb{Q})$
  (`heisenbergSemidirectSl2 ℚ`) is perfect ($[\mathfrak{g}, \mathfrak{g}] = \mathfrak{g}$) and
  has trivial $2$-center $\mathsf{Z}_2(\mathfrak{g}) = 0$ (hence is $2$-capable), yet has
  non-trivial $1$-dimensional center $\mathsf{Z}(\mathfrak{g}) \neq 0$ (and is therefore not
  strongly $2$-capable).
- **Formal disproofs (`Papers.arxiv_2306_01380`)**:
  - `heisenbergSemidirectSl2_rat_perfect_qCapable_ne_bot`,
    `not_literal_perfect_qCapable_iff_center_eq_bot`,
    `not_literal_perfect_qCapable_iff_center_eq_bot_heisenbergSemidirectSl2`, and
    `not_isStronglyQCapable_heisenbergSemidirectSl2_rat` (`StrongQCapability.lean`; using
    `derivedSeries_heisenbergSemidirectSl2_rat_one_eq_top`,
    `isQCapable_heisenbergSemidirectSl2_rat`, and `center_heisenbergSemidirectSl2_ne_bot` from
    `HeisenbergSl2.lean`)
- **Adjusted formulation (`Papers.arxiv_2306_01380`)**:
  - Under `hq : q = 0 ∨ IsQTorsionFree R q` and `derivedSeries R L 1 = ⊤`:
    `isStronglyQCapable_iff_center_eq_bot_of_perfect` (`StrongQCapability.lean`), inhabited on
    `SpecialLinear.sl (Fin 2) ℚ` via `isStronglyQCapable_sl_fin_two_rat`.

## Source & Attribution

- **Title**: *$q$-crossed modules and $q$-capability of Lie algebras*
- **Author(s)**: Emzar Khmaladze, Manuel Ladra
- **Copyright**: Copyright © 2023 Emzar Khmaladze, Manuel Ladra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.01380v1 (`arXiv:2306.01380v1`); DOI: https://doi.org/10.1142/s0219498825501233; Journal of Algebra and Its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Main Declarations

All paper declarations live inside `namespace Papers.arxiv_2306_01380` and build atop
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`LieAlgebra.CrossedModule`,
`LieAlgebra.AbelianLie`, `TauCeti.heisenberg`, `SpecialLinear.sl`, and Whitehead's
universal quadratic functor / divided square `DividedPowerAlgebra.homogeneousSubmodule`):

- **`PaperLib/LinearAlgebra/QuadraticForm/DividedSquareExact.lean`**: reusable
  Whitehead–Simson–Tyc quadratic-map presentation (`QuadraticMap.ofSimsonTyc`), base-change
  restriction (`DividedPowerAlgebra.restrictHomogeneousTwo`), exact sequence
  `Γ^2_R(M) → M ⊗_R M → ⋀^2_R M → 0`, free-module splitting (`tensorSquareEquivProdOfFree`),
  and the `ℤ`-vs-`ℤ/2ℤ` kernel witness (`homogeneousSubmoduleTwoIntZModTwoEquiv`).
- **`Papers/arxiv-2306.01380/QCrossedModule.lean`** (§1–§2, §4, §6): `IsQTorsionFree`,
  `qCenter`, `IsQCentralExtension`, `centralExtensionAct`, `centralExtensionKerAct`,
  `IsQCrossed`, `FixedBaseHom`, `IsQCapable`, `IsStronglyQCapable`, `IsFreeLieAlgebra`,
  and `freePresentation`.
- **`Papers/arxiv-2306.01380/InnerQDerivations.lean`** (§4): inner `$q`-derivations `IDer`,
  `qCrossedModuleOfInnerQDeriv` (`\label{Prop q-crossed}`), and
  `isQCapable_iff_exists_equiv_innerQDeriv` (`\label{Cor q-der}`).
- **`Papers/arxiv-2306.01380/HeisenbergSl2.lean`**: concrete central extension
  `heisenbergCenterProj` and the perfect non-centerless semidirect product
  `heisenbergSemidirectSl2` (`\mathfrak{h}_3 \rtimes \mathfrak{sl}_2`).
- **`Papers/arxiv-2306.01380/QTensorProduct.lean`** (§2): non-abelian `$q`-tensor and
  `$q`-exterior products `QTensor` and `QExterior`, `qHash` (`H #_q L`), `xiTensor` and
  `xiExterior` (`\label{lemma xi}`), crossed-module actions `qTensorCrossedModule` /
  `qExteriorCrossedModule` (`\label{Prop 2.6}`), and `$q`-perfect universal properties
  (`existsUnique_hom_xiTensor_of_isQPerfect`).
- **`Papers/arxiv-2306.01380/QProductProperties.lean`** (§3): `QRing`, `QAbQuot`
  (`L / (L #_q L)`), abelian splittings (`\label{abelian1}`: `qTensorZeroAbelianEquiv`,
  `qExteriorZeroAbelianEquiv`, `qTensorAbelianEquiv`, `qExteriorAbelianEquiv` for `0 < q`),
  divided-square sequence (`\label{theorem1}`: `qTensorDividedSquareMap`,
  `exact_qTensorDividedSquareMap_qExteriorMk`, `qTensorDividedSquareLieHom`, and sharp
  `Γ_{R_q}` injectivity `qTensorDividedSquareModQMap_injective_of_free`), plus `q = 0` and
  `Γ_ℤ(ZMod 2)` counterexamples.
- **`Papers/arxiv-2306.01380/FreeLieQExterior.lean`** (§3): right exact sequence
  `exact_qExteriorIncl_qExteriorQuot` (`\label{prop1}`), characteristic-free freeness theorem
  `xiExterior_injective_freeLieAlgebra` and `isFreeLieAlgebraQExteriorEquivQHash`
  (`\label{lemma1}`), induced `$q`-central extension `inducedQCentralProj`, and
  `qHashInducedEquivQExterior` (`\label{lemma2}`).
- **`Papers/arxiv-2306.01380/QCapability.lean`** (§4): `$q`-exterior center `qExteriorCenter`
  (`\label{Def q-exterior}`), `mem_qCenter_inducedQCentralQuot_iff` (`\label{cor1}`),
  `isQCapable_iff_qExteriorCenter_eq_bot` (`\label{theorem2}`), and non-torsion-free
  counterexamples over `ZMod 2`.
- **`Papers/arxiv-2306.01380/QCenters.lean`** (§5): `$q`-tensor center `qTensorCenter`
  (`\label{Def q-tensor center}`), intersection lemma (`\label{lemma3}`), sharp splitting
  `qTensorEquivQExteriorProdDividedSquareModQ` (`\label{P:pr}` / `\label{E:eq2}`),
  center coincidence `qTensorCenter_eq_qExteriorCenter` (`\label{T:t_e_centers}` for
  `0 < q`), and `Γ_ℤ(ZMod 2)` / `q = 0` counterexamples.
- **`Papers/arxiv-2306.01380/StrongQCapability.lean`** (§6): `qBox`, `qCurlywedge`,
  `\label{propE1}` (surjectivity, `q = 0` exactness, sharp kernel characterization, and
  `TauCeti.heisenberg ℤ` counterexample), `freeQCurlywedgeEquivDerivedSeries`
  (`\label{lemmaE1}`), `derivedSeries_inducedQCentralQuot_equiv_qCurlywedge`
  (`\label{lemmaE2}`), Ellis centers `qBoxCenter` and `qCurlywedgeCenter`, strict separation
  on `AbelianLie R`, `mem_center_inducedQCentralQuot_iff` (`\label{corE1}`),
  `isStronglyQCapable_iff_qCurlywedgeCenter_eq_bot` (`\label{theoremE1}`), perfect Lie
  algebra center identities and `isStronglyQCapable_iff_center_eq_bot_of_perfect`,
  joint witness `isStronglyQCapable_sl_fin_two_rat`, and the `heisenbergSemidirectSl2 ℚ`
  counterexample to the literal §6 Corollary.

## Verification

Verified under `lake build`,
`lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms --module`,
with all declarations audited solely against `[propext, Classical.choice, Quot.sound]`.
