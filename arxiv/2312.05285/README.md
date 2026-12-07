# A generalization of the Cosine-Sine functional equation on a semigroup

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Omar Ajebbar and Elhoucien Elqorachi, *A generalization of the Cosine-Sine functional equation on a semigroup* (`arXiv:2312.05285v1`), classifying complex-valued solutions $(f, g, h)$ of the generalized cosine–sine functional equation

$$f(x\sigma(y)) = f(x)g(y) + g(x)f(y) + h(x)h(y), \qquad x, y \in S,$$

on an arbitrary semigroup $S$ equipped with an involutive automorphism $\sigma : S \to S$.

## Formalization Notes

The items below record minor typographical omissions and side-condition discrepancies encountered when formalizing Omar Ajebbar and Elhoucien Elqorachi, *A generalization of the Cosine-Sine functional equation on a semigroup* (`arXiv:2312.05285v1`, `A_generalization_of_cosine-sine.tex`), as exact bidirectional equivalences (`↔`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Linear Independence of $\{f, g, h\}$ in Lemma 3.7(1)

- **Source location**: `arXiv:2312.05285v1`, Section 3.3, Lemma 3.7 (line 225) and Subcase B1 of its proof (line 284).
- **Note**: Part (1) of Lemma 3.7 states that when $\{f^e, h^e\}$ is linearly independent, either $f, g, h$ are even and $\{f, g, h\}$ is linearly independent and satisfies the cosine–sine addition law, or one of parts (2)–(3) holds. In Subcase B1 of the proof (line 284), when $f^o = 0$ and $2\alpha \neq \beta^2$, the functions $f, g, h$ are indeed even and satisfy the cosine–sine addition law, but $g = \alpha f + \beta h$ is linearly dependent on $\{f, h\}$.
- **Counterexample (`PreliminaryLemmas.lean`)**: `Papers.arxiv_2312_05285.lem_3_7_counterexample` exhibits a 3-element commutative idempotent semigroup `Fin 3` ($x \cdot y = x$ if $x = y$ and $0$ otherwise) with $\sigma = \mathrm{id}$, $f = (0, 1, -4/3)$, $g = (0, 1/2, 2/3)$, and $h = (0, 0, 2/3)$. Here $\{f^e, h^e\}$ is linearly independent, $(f, g, h)$ solves the generalized cosine–sine equation, parts (2) and (3) fail, and $f - 2g + 4h = 0$.
- **Amended formalization**: `Papers.arxiv_2312_05285.lem_3_7` states part (1) without the extra linear independence claim on $\{f, g, h\}$; Theorem 4.3 (`thm_4_3`) is unaffected because its ordinary cosine–sine classification (`thm_ordinary_cosine_sine`) requires linear independence only of $\{f^e, h^e\}$.

### 2. Factor of $\tfrac{1}{2}$ and $m \neq 0$ Condition in Theorem 4.2(A)

- **Source location**: `arXiv:2312.05285v1`, Section 4, Theorem 4.2 (lines 332–334).
- **Note**:
  1. In family `(A)` (line 332), the formula for $h$ is printed as $h = \frac{\lambda}{\lambda^2 - 2\mu}(m + m^*) - \rho(m - m^*) + \eta k$, omitting the factor $\tfrac{1}{2}$ in the first term; in the proof (Subcase B2.1, eq. (67), line 449), the even part is derived as $h^e = \frac{\lambda}{2(\lambda^2 - 2\mu)}(m + m^*)$.
  2. Line 333 places $m \neq 0$ only inside subcase `(i)` ($m = m^* \neq 0$), whereas if $m = 0$ and $k = 0$ (which is permitted in `(i)` when $\eta = \mu = 0$ and $\lambda \neq 0$), one obtains $f = g = h = 0$, violating the standing hypothesis $f^e(S^2) \neq \{0\}$.
- **Counterexamples (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2312_05285.erratum_thm_4_2_A_half_factor` constructs a solution on $\mathrm{Multiplicative}(\mathbb{N} \times \mathbb{N})$ with swap involution $\sigma(a, b) = (b, a)$, $m(a, b) = 2^a$, $k = 0$, $\lambda = 2$, $\mu = 0$, $\rho = i/4$, $\eta = 0$ showing that the un-repaired expression for $h$ violates the generalized cosine–sine equation at $((0, 0), (0, 0))$.
  - `Papers.arxiv_2312_05285.erratum_thm_4_2_A_m_nonzero` verifies that $m = 0, k = 0$ produces $f = 0$, violating $f^e(S^2) \neq \{0\}$.
- **Amended formalization**: `Papers.arxiv_2312_05285.IsThm42Form` uses $\frac{\lambda}{2(\lambda^2 - 2\mu)}(m + m^*)$ in $h$ and requires $m \neq 0$ throughout family `(A)`.

### 3. Cosine–Sine Type of $\psi$ in Theorem 4.2(D) and Additivity of $\varphi$ in Theorem 4.2(F)

- **Source location**: `arXiv:2312.05285v1`, Section 4, Theorem 4.2 (lines 331, 337–342, 349–354).
- **Note**:
  1. Line 331 states globally that $\psi$ is of type $(\chi, \sigma, \varphi)$-cosine–sine, whereas in family `(D)` (derived in Subcase A2.1, line 378), $\psi$ is of type $(\chi, \varphi)$-cosine–sine (i.e., $\psi(xy) = \psi(x)\chi(y) + \chi(x)\psi(y) + \varphi(x)\varphi(y)$ without $\sigma$).
  2. Line 331 states globally that $\varphi$ is non-zero $\chi$-additive, whereas in family `(F)` (derived in Subcase B1, line 430), $\varphi$ is $0$-additive ($\varphi(xy) = 0$) with $\varphi \neq 0$ (since $f^e(xy) = \varphi(x)\varphi(y)$ must not vanish identically on $S^2$).
- **Counterexamples (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2312_05285.erratum_thm_4_2_D_involution` exhibits a $(\chi, \sigma, \varphi)$-cosine–sine function $\psi$ on $\mathrm{Multiplicative}(\mathbb{N} \times \mathbb{N})$ with swap involution whose associated triple in `(D)` fails the generalized cosine–sine equation.
  - `Papers.arxiv_2312_05285.erratum_thm_4_2_F_zero_additive` exhibits a $\chi$-additive function $\varphi$ with $\chi \neq 0$ whose associated triple in `(F)` fails the generalized cosine–sine equation.
- **Amended formalization**: `Papers.arxiv_2312_05285.IsThm42Form` specifies `IsCosineSineType χ φ ψ` in branch `(D)` and `IsChiAdditive 0 φ ∧ φ ≠ 0 ∧ IsCosineSineType 0 φ ψ` in branch `(F)`.

### 4. Omitted Parameter Constraints $a, b \in \mathbb{C} \setminus \{0\}$ and $1 + ab^2 = 0$ in Theorem 4.3(C)

- **Source location**: `arXiv:2312.05285v1`, Section 4, Theorem 4.3 (lines 469, 479–482).
- **Note**: Branch `(C)` uses scalar parameters $a, b$ in the formulas for $f$ and $g$, but line 469 omits $a, b \in \mathbb{C} \setminus \{0\}$ and the relation $1 + ab^2 = 0$ used in the proof (line 522, citing Theorem 4.2 of Ajebbar–Elqorachi 2023).
- **Counterexample (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2312_05285.erratum_thm_4_3_C_relation` exhibits a triple of the form `(C)` with $a = 1, b = 1$ ($1 + ab^2 = 2 \neq 0$) on $\mathrm{Multiplicative}(\mathbb{N})$ with $\sigma = \mathrm{id}$ that fails the generalized cosine–sine equation.
- **Amended formalization**: `Papers.arxiv_2312_05285.IsThm43FormAD` includes $a \neq 0$, $b \neq 0$, and $1 + ab^2 = 0$ in branch `(C)`.

### 5. Parity Assumption on $\Phi_0, \Psi_0$ in Theorem 4.3(F) and Branch Label Typos

- **Source location**: `arXiv:2312.05285v1`, Section 4, Theorem 4.3 (lines 467, 494–499, 552–563).
- **Note**:
  1. Line 467 imposes $\Phi_0^* = \Phi_0$ and $\Psi_0^* = \Psi_0$ in parts `(F)–(H)`, whereas Case C of the proof (lines 552–562) routes solutions with $\beta f^o + h^o \neq 0$ and $k = 0$ into branch `(F)` via $\Psi_0 := f$ and $\Phi_0 := \beta f + h$, where $\Phi_0^o = \beta f^o + h^o \neq 0$ so $\Phi_0^* \neq \Phi_0$.
  2. Lines 467, 524, and 563 contain minor branch-label typos (`(F)–(H)`, `(H)`, and `(A)–(I)`) for the seven listed branches `(A)–(G)` (Subcases B(3) and B(5-3) both lie in branch `(G)` via $c = ab$, line 551).
- **Counterexample (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2312_05285.erratum_thm_4_3_F_even_restriction` constructs a concrete solution of the generalized cosine–sine equation with $\{f^e, h^e\}$ linearly independent and $\beta f^o + h^o \neq 0$ on a 4-element nilpotent semigroup with swap involution, proving that it cannot be represented in `(A)–(G)` if $\Phi_0^* = \Phi_0$ and $\Psi_0^* = \Psi_0$ are imposed in `(F)`.
- **Amended formalization**: `Papers.arxiv_2312_05285.IsThm43Form` omits the $\sigma$-evenness restriction on $\Psi_0, \Phi_0$ in branch `(F)` while retaining `LinearIndependent ℂ ![evenPart σ Ψ₀, evenPart σ Φ₀]`, yielding an exact equivalence in `Papers.arxiv_2312_05285.thm_4_3`.

### 6. Non-Zero Constraint on $\chi, \mu, \chi_1, \chi_2, \chi_3$ in Theorem 4.3(A)–(D)

- **Source location**: `arXiv:2312.05285v1`, Section 4, Theorem 4.3 (line 465).
- **Note**: The preamble of Theorem 4.3 states that $\chi, \mu, \chi_1, \chi_2, \chi_3 : S \to \mathbb{C}$ are non-zero even multiplicative functions. However, allowing one of these multiplicative functions to be identically zero can still yield valid solutions of the generalized cosine–sine equation with $\{f^e, h^e\}$ linearly independent (for example, $\mu = 0$ with $\chi \neq 0$ in branch `(B)` on a monoid, or $\chi = 0$ in branch `(A)` when $\varphi \neq 0$ is $0$-additive and $\psi(x\sigma(y)) = \varphi(x)\varphi(y)$).
- **Amended formalization**: `Papers.arxiv_2312_05285.IsThm43FormAD` omits the global $\neq 0$ constraint on $\chi, \mu, \chi_1, \chi_2, \chi_3$ in branches `(A)–(D)` (while retaining $\chi \neq \mu$ in `(B)–(C)` and pairwise distinctness of $\chi_1, \chi_2, \chi_3$ in `(D)`), so that `Papers.arxiv_2312_05285.thm_4_3` holds as an exact bidirectional equivalence (`↔`).

## Source & Attribution

- **Title**: *A generalization of the Cosine-Sine functional equation on a semigroup*
- **Author(s)**: Omar Ajebbar, Elhoucien Elqorachi
- **Copyright**: Copyright © 2023 Omar Ajebbar, Elhoucien Elqorachi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.05285 (`arXiv:2312.05285v1`); arXiv math.GM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalizable definition, proposition, lemma, and theorem of `arXiv:2312.05285v1` (Sections 2–4) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- All declarations for the paper reside inside `namespace Papers.arxiv_2312_05285`, built directly on canonical carriers (`Semigroup S`, `S →ₙ* S`, `Function.Involutive σ`, `LinearIndependent ℂ`) and shared semigroup functional-equation modules:
  - [`PaperLib.Analysis.FunctionalEquation.SemigroupCharacterExt`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/FunctionalEquation/SemigroupCharacter.lean): multiplicative, additive, central, involution-even/odd, and $\chi$-additive maps on semigroups, including linear independence of distinct non-zero multiplicative functions (Stetkær 2013, Theorem 3.18(b) & Corollary 3.19) and vanishing of $\chi$-additive linear combinations of multiplicative functions.
  - [`PaperLib.Analysis.FunctionalEquation.SemigroupSine`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/FunctionalEquation/SemigroupSine.lean): sine addition, ordinary cosine–sine, twisted cosine–sine, and twisted d'Alembert functional equations on semigroups, including solutions of the sine addition law (Stetkær 2013, Theorem 4.1(b)) and twisted d'Alembert equation (Elqorachi–Redouani 2018, Lemma 3.2).
- Minor typographical and side-condition discrepancies in Lemma 3.7(1), Theorem 4.2, and Theorem 4.3 of `arXiv:2312.05285v1` are documented with concrete counterexamples and repaired bidirectional equivalences (`↔`); see `## Formalization Notes`.

## Source-to-Module Map

| Source section / item (`arXiv:2312.05285v1`) | Lean module | Main declarations (`Papers.arxiv_2312_05285.*`) |
|:--- |:--- |:--- |
| Section 2 (`Notations and terminology`) | [`Defs.lean`](Papers/arxiv_2312_05285/Defs.lean) | `mulSquareSet`, `EqOnMulSquare`, `starMap`, `evenPart`, `oddPart`, `IsGenCosineSine` |
| Section 3.1, Proposition 3.1 | [`Defs.lean`](Papers/arxiv_2312_05285/Defs.lean) | `prop_3_1` |
| Section 3.2, Lemma 3.3 | [`Defs.lean`](Papers/arxiv_2312_05285/Defs.lean) | `lem_3_3_evenPart_central`, `lem_3_3_oddPart_skew`, `lem_3_3_oddPart_triple_eq_zero`, `lem_3_3_oddPart_eq`, `lem_3_3_evenPart_eq` |
| Section 3.2, Lemma 3.4 | [`Defs.lean`](Papers/arxiv_2312_05285/Defs.lean) | `lem_3_4_odd_solution` |
| Section 3.1 / 3.3 / 4, Proposition 3.2 (ordinary cosine–sine equation) | [`CosineSine.lean`](Papers/arxiv_2312_05285/CosineSine.lean) | `IsProp32Form12`, `prop_3_2`, `IsOrdinaryCosineSineForm14`, `IsOrdinaryCosineSineForm`, `thm_ordinary_cosine_sine`, `prop_3_6_ajelq2` |
| Section 3.3, Lemma 3.5 | [`PreliminaryLemmas.lean`](Papers/arxiv_2312_05285/PreliminaryLemmas.lean) | `lem_3_5` |
| Section 3.3, Lemma 3.6 | [`PreliminaryLemmas.lean`](Papers/arxiv_2312_05285/PreliminaryLemmas.lean) | `lem_3_6` |
| Section 3.3, Lemma 3.7 | [`PreliminaryLemmas.lean`](Papers/arxiv_2312_05285/PreliminaryLemmas.lean) | `lem_3_7`, `lem_3_7_counterexample` |
| Section 4, Theorem 4.1 | [`DependentSolutions.lean`](Papers/arxiv_2312_05285/DependentSolutions.lean) | `IsThm41Form`, `thm_4_1`, `thm_4_1_witness` |
| Section 4, Theorem 4.2 | [`DependentSolutions.lean`](Papers/arxiv_2312_05285/DependentSolutions.lean) | `IsThm42Form`, `thm_4_2`, `thm_4_2_witness` |
| Section 4, Theorem 4.3 | [`IndependentSolutions.lean`](Papers/arxiv_2312_05285/IndependentSolutions.lean) | `IsThm43FormAD`, `IsThm43Form`, `thm_4_3`, `thm_4_3_monoid_witness`, `thm_4_3_semigroup_witness` |
| Formalization notes counterexamples (Theorems 4.2 & 4.3) | [`ErrataCounterexamples.lean`](Papers/arxiv_2312_05285/ErrataCounterexamples.lean) | `erratum_thm_4_2_A_half_factor`, `erratum_thm_4_2_A_m_nonzero`, `erratum_thm_4_2_D_involution`, `erratum_thm_4_2_F_zero_additive`, `erratum_thm_4_3_C_relation`, `erratum_thm_4_3_F_even_restriction` |
