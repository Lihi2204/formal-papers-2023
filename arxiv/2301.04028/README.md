# On the Characters of a Certain Series of $N=4$ Superconformal Modules

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Minoru Wakimoto, *On the characters of a certain series of N=4
superconformal modules* (`arXiv:2301.04028v2`, 2023-01-10), in `namespace Papers.arxiv_2301_04028`.

## Formalization Notes

### Source Formula Adjustments for `arXiv:2301.04028v2`

**Paper**: Minoru Wakimoto, *On the characters of a certain series of N=4 superconformal modules*,
`arXiv:2301.04028v2` (2023-01-10).

All four items below are repairable boundary or typographical discrepancies in
`main.tex` (`arXiv:2301.04028v2`). Throughout, the affine
$\widehat{A}(1,1) = \widehat{\mathfrak{psl}}(2\mid 2)$ modules carry the exact 2-Cartan
Weyl--Kac denominator `a11Denom` (prefactor $e^{\pi i \tau / 6} \eta(\tau)^4$, net Euler
product $\prod_{n \ge 1}(1 - q^n)^2$), and in each item the downstream main theorems of the
paper (**Theorem 1.1**, **Theorems 9.1--9.2**, **Propositions 10.1--10.2**, **Lemma 11.1**, and
**Theorem 11.1**) hold **verbatim as printed**. Each discrepancy is accompanied in
`Counterexamples.lean`, `CounterexamplesProp51.lean`, and `CounterexamplesProp82.lean` (inside
`namespace Papers.arxiv_2301_04028`) by an explicit joint non-vacuity witness and a `0-sorry`
disproof proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
together with the repaired theorem in the corresponding section module.

---

### 1. Note 4.1 Cases `(II)` and `(IV)` (`main.tex:1007–1051`, `arXiv:2301.04028v2`)

- **Printed statement** (`main.tex:1009–1049`):
  - Writing $z = (z_1, z_2) := (z_2 - z_1)\frac{\alpha_1 + \alpha_3}{2} - z_1 \alpha_2 \in
    \overline{\mathfrak{h}}$ (`main.tex:1009–1010`), Case `(II)` ($\overline{y} = r_\theta
    r_{\alpha_2}$, `main.tex:1024–1031`) prints $\overline{y}^{-1} z = (z_2, z_1)$ and
    $\overline{y}^{-1}(z + \tau\beta) = \big(z_2 + k_1\tau,\, z_1 - (k_1 + k_2)\tau\big)$.
  - Case `(IV)` ($\overline{y} = r_\theta$, `main.tex:1042–1049`) prints $\overline{y}^{-1} z =
    (-z_1, -z_2)$ and $\overline{y}^{-1}(z + \tau\beta) = \big(-z_1 + k_1\tau,\, -z_2 - (k_1 +
    k_2)\tau\big)$.
- **Mathematical note**: The formulas for $\overline{y}^{-1} z$ and $\overline{y}^{-1}(z +
  \tau\beta)$ in `(II)` and `(IV)` are transposed. Under the paper's coordinate convention $z =
  (z_1, z_2) := (z_2 - z_1)\frac{\alpha_1 + \alpha_3}{2} - z_1 \alpha_2$, one has
  $r_\theta(z_1, z_2) = (z_2, z_1)$ and $r_{\alpha_2}(z_1, z_2) = (-z_2, -z_1)$. Hence
  $(r_\theta r_{\alpha_2})^{-1}(z_1, z_2) = (-z_1, -z_2)$ in Case `(II)` and
  $r_\theta^{-1}(z_1, z_2) = (z_2, z_1)$ in Case `(IV)`. Evaluating at $(z_1, z_2) = (1, 0)$
  compares the $\alpha_2$-coordinates (`1 ≠ 0` in Case `(II)` and `0 ≠ 1` in Case `(IV)`). Note
  that Lemma 4.1 (`main.tex:1058–1102`) already uses the true expressions for all four cases
  `(I)`--`(IV)`.
- **Formal disproofs & witness (standard Lean axioms)**:
  - `Papers.arxiv_2301_04028.erratum_note_4_1_witness`
  - `Papers.arxiv_2301_04028.not_note_4_1_II_verbatim`
  - `Papers.arxiv_2301_04028.not_note_4_1_IV_verbatim`
- **Repaired theorem**:
  - `Papers.arxiv_2301_04028.note_4_1_repaired` (`Papers/arxiv_2301_04028/IntegrableAndAdmissible.lean`)

---

### 2. Eq. `(5.2a)`, Proposition 5.1 `2)`, Lemma 7.1 `2)`, and Proposition 8.2 `2)` (`main.tex:1669–1683, 1879–1918, 2798–2821, 3360–3372`, `arXiv:2301.04028v2`)

- **Printed statement**:
  - Proposition 5.1 `2)(i)–(iv)` (`main.tex:1879–1918`), Lemma 7.1 `2)(i)–(iv)`
    (`main.tex:2798–2821`), and Proposition 8.2 `2)(i)–(ii)` (`main.tex:3360–3372`) state the
    untwisted Neveu--Schwarz supercharacter numerators
    $\overset{N=4}{R}{}^{(-)} \cdot \mathrm{ch}^{(-)}$ without a leading minus sign.
  - In Proposition 5.1 `2)(iv)` (`main.tex:1915`), the mock-theta superscript prints
    $[1, m_2 + 1]$ instead of $[m, m_2 + 1]$.
  - In Proposition 8.2 `2)(i)` (`main.tex:3364`), the mock-theta superscript prints
    $[M, 1, 0; 0]$ instead of $[M, m, m; 0]$.
- **Mathematical note**: In Equation `(5.2a)` (`main.tex:1669–1683`, formalized with its exact
  `(-1)` prefactor in `eq_5_2_qhr_euler_poincare`), specializing the untwisted $\widehat{A}(1,1)$
  superdenominator $\widehat{R}^{(-)}$ along the QHR specialization $(\tau, z + \tau/2, z -
  \tau/2, \tau/4)$ (`Eq. (5.1)`) produces a relative minus sign against the chosen prefactor $+i$
  of $\overset{N=4}{R}{}^{(-)}(\tau, z)$ in `Eq. (5.4b)` (`main.tex:1749–1756`), so multiplying
  $\mathrm{ch}^{(-)}$ by $+\overset{N=4}{R}{}^{(-)}$ carries an overall factor of $-1$. At
  $(M, m, m_2, k_1, k_2) = (1, 1, 0, 0, 0)$ with $\heartsuit = \mathrm{I}$, the module
  $H(\Lambda^{(1)[K(1), 0](\mathrm{I})}_{0, 0})$ is the trivial Neveu--Schwarz module
  $L^{\mathrm{NS}}(0, 0, 0; \bar{0})$ with $\mathrm{ch}^{(-)} = 1$, while both the Proposition 5.1
  `2)(i)` prefactor-$\Phi^{(A(1|1))[1, 1]}$ formula and $\Psi^{[1, 1, 0; 0]}_{1/2, -1/2;
  1/2}(\tau, z, z, 0)$ equal $-\overset{N=4}{R}{}^{(-)}(\tau, z) \ne +\overset{N=4}{R}{}^{(-)}(\tau,
  z)$ at $(\tau, z) = (i, -i/4) \in \mathcal{S}_{N=4}$. Furthermore, at $(M, m, m_2, k_1, k_2) =
  (2, 3, 0, 1, 0)$ and $(\tau, z) = (i/4, -i/16) \in \mathcal{S}_{N=4}$,
  $\Phi^{(A(1|1))[3, 1]} \ne \pm\Phi^{(A(1|1))[1, 1]}$ (refuting `[1, m_2 + 1]` in Proposition 5.1
  `2)(iv)` even after sign restoration), and at $(M, m, m_2, k_1, k_2) = (1, 2, 1, 0, 0)$ and
  $(\tau, z) = (i/2, -i/8) \in \mathcal{S}_{N=4}$,
  $-\Psi^{[1, 2, 2; 0]}_{1/2, -1/2; 1/2} \ne \pm\Psi^{[1, 1, 0; 0]}_{1/2, -1/2; 1/2}$ (refuting
  `[M, 1, 0; 0]` in Proposition 8.2 `2)(i)` both verbatim and after sign restoration). Wakimoto
  subsequently restored the overall minus sign and corrected indices in Lemma 9.1 `2)(i)–(ii)`
  (`main.tex:3455–3466`) and Lemma 11.1 `2)(i)–(ii)` (`main.tex:4513–4524`), so Theorem 9.1,
  Theorem 1.1 `1)`, Lemma 11.1, and Theorem 11.1 hold verbatim.
- **Formal disproofs & witnesses (standard Lean axioms)**:
  - `Papers.arxiv_2301_04028.erratum_prop_5_1_2_witness`
  - `Papers.arxiv_2301_04028.erratum_prop_5_1_2_i_witness`
  - `Papers.arxiv_2301_04028.appellPsi_one_trivial_eq_neg_smallN4Denom`
  - `Papers.arxiv_2301_04028.appellA11Phi_one_trivial_eq_neg_smallN4Denom`
  - `Papers.arxiv_2301_04028.not_prop_5_1_2_i_verbatim`
  - `Papers.arxiv_2301_04028.erratum_prop_5_1_2_iv_witness`
  - `Papers.arxiv_2301_04028.appellA11Phi_three_one_ne_one_one`
  - `Papers.arxiv_2301_04028.not_prop_5_1_2_iv_verbatim`
  - `Papers.arxiv_2301_04028.not_prop_8_2_2_i_verbatim`
  - `Papers.arxiv_2301_04028.erratum_prop_8_2_2_i_m2_witness`
  - `Papers.arxiv_2301_04028.appellPsi_one_two_two_ne_pm_one_one_zero`
  - `Papers.arxiv_2301_04028.not_prop_8_2_2_i_superscript_verbatim`
- **Repaired theorems**:
  - `Papers.arxiv_2301_04028.prop_5_1_repaired` (`Papers/arxiv_2301_04028/QuantumReductionAndParams.lean`)
  - `Papers.arxiv_2301_04028.lemma_7_1_repaired` (`Papers/arxiv_2301_04028/NonIrreducibleAndNice.lean`)
  - `Papers.arxiv_2301_04028.prop_8_2_repaired` (`Papers/arxiv_2301_04028/NonIrreducibleAndNice.lean`)

---

### 3. Lemma 9.2 `2)(i)` (`main.tex:3570–3582`, `arXiv:2301.04028v2`)

- **Printed statement**: Lemma 9.2 `2)(i)` (`main.tex:3570–3582`) writes
  $\Psi^{[M, 1, 0; 1/2]}_{j, j; 0}(\tau, z, z, 0) / \overset{N=4}{R}{}^{(+)\mathrm{tw}}(\tau, z)$
  with a `+` sign on the right-hand side, whereas `1)(i)`, `1)(ii)`, and `2)(ii)` all carry a
  leading `-` sign.
- **Mathematical note**: In the proof of Lemma 9.2 (`main.tex:3617–3621`, Eq. `(9.2a)`), the
  numerator has prefactor $+i$, while $\overset{N=4}{R}{}^{(+)\mathrm{tw}}(\tau, z)$
  (`main.tex:1759–1766`, Eq. `(5.4c)`) has prefactor $-i$; since $(+i)/(-i) = -1$, the quotient
  carries the same leading `-` sign as the other three cases. At $M = 1, j = 0, (\tau, z) =
  (i, -i/4) \in \mathcal{S}_{N=4}$, the left-hand side equals $-1$ while the printed right-hand
  side without `-` equals $+1$. In the proof of Theorem 9.2 (`main.tex:3881–3890`), the author
  already used the true `-` sign, so Theorem 9.2 and Theorem 1.1 `2)` hold verbatim.
- **Formal disproof & witness (standard Lean axioms)**:
  - `Papers.arxiv_2301_04028.erratum_lemma_9_2_2_i_witness`
  - `Papers.arxiv_2301_04028.not_lemma_9_2_2_i_verbatim`
- **Repaired theorem**:
  - `Papers.arxiv_2301_04028.lemma_9_2_repaired` (`Papers/arxiv_2301_04028/NonIrreducibleAndNice.lean`)

---

### 4. Lemma 3.3 `m = 0` Boundary (`main.tex:894–912`, `arXiv:2301.04028v2`)

- **Printed statement** (`main.tex:896`): "Let $m$ and $m_2$ be non-negative integers such that
  $0 \le m_2 \le m$."
- **Mathematical note**: For the affine Lie superalgebra
  $\widehat{A}(1,1) = \widehat{\mathfrak{psl}}(2\mid 2)$ (Cartan dimension $2$, exact Weyl--Kac
  denominator `a11Denom` carrying $e^{\pi i \tau / 6} \eta(\tau)^4$ and net Euler product
  $\prod_{n \ge 1}(1 - q^n)^2$), at $m = m_2 = 0$ ($\Lambda^{[K(0), 0]} = 0$, trivial module
  $L(0; \bar{0})$ with $\mathrm{ch}^{(-)} = 1$) the Lemma 3.3 identity equates `a11Denom false τ z₁
  z₂` with $\Phi^{(A(1|1))[0, 1]}(\tau, z_1, z_2, 0)$ throughout $\mathcal{C}_{\mathrm{WK}}$.
  Comparing the double-pole coefficient as $z_1 = ir \to 0^+$ forces $\eta(\tau)^2 =
  e^{\pi i \tau / 6}$ for all $\tau \in \mathbb{H}$, contradicting Dedekind's modular
  $S$-transformation at $\tau = 12i$. Requiring $m > 0$ (`0 < m`, matching Section 4
  `main.tex:1176`) repairs Lemma 3.3 for $\widehat{\mathfrak{psl}}(2\mid 2)$; all downstream
  Sections 4--11 already satisfy $m > 0$.
- **Formal disproof & witness (standard Lean axioms)**:
  - `Papers.arxiv_2301_04028.erratum_lemma_3_3_witness`
  - `Papers.arxiv_2301_04028.not_lemma_3_3_verbatim`
- **Repaired theorem**:
  - `Papers.arxiv_2301_04028.lemma_3_3_integrable_character_repaired` (`Papers/arxiv_2301_04028/IntegrableAndAdmissible.lean`)

## Source & Attribution

- **Title**: *On the characters of a certain series of N=4 superconformal modules*
- **Author(s)**: Minoru Wakimoto
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2301.04028 (`arXiv:2301.04028`, pinned version `arXiv:2301.04028v2`, 2023-01-10); arXiv math.RT (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation in `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every numbered definition, note, lemma, proposition, corollary, example, and theorem across
Sections 1--11 of `arXiv:2301.04028v2` is formalized in Lean 4:

- **Main Results Proved Verbatim**:
  - **Theorem 1.1 (`1)` & `2)`)**: `theorem_1_1_1_NS` and `theorem_1_1_2_R` establish (under the
    explicit open-conjecture hypothesis `hKW : PaperLib.Algebra.Lie.AffineA11.KacWakimotoA11AdmissibleConjecture`;
    see [Conditional Hypotheses](#conditional-hypotheses))
    Wakimoto's explicit Mumford-theta character and supercharacter formulas for the irreducible
    highest-weight Neveu--Schwarz modules $V^{[M, j]}$ ($j \in I^{[M]}$) and Ramond modules
    $V^{[M, j]R}$ ($j \in I^{[M], R}$) on the convergence strip $\mathcal{S}_{N=4} =
    \{(\tau, z) \mid \mathrm{Im}\,\tau > 0 \wedge -\frac{1}{2}\mathrm{Im}\,\tau < \mathrm{Im}\,z
    < 0\}$, together with their minimal quantum Hamiltonian reduction module isomorphisms
    `moduleVNS_qhr_realization` and `moduleVR_qhr_realization`.
  - **Theorems 9.1 & 9.2**: `theorem_9_1_nice_NS_characters` and `theorem_9_2_nice_R_characters`
    (under `hKW : KacWakimotoA11AdmissibleConjecture`) for all nice boundary weights
    $\Lambda^{(M)[K(1), 0](\heartsuit)}_{k_1, k_2}$ ($\heartsuit \in \{\mathrm{I}, \mathrm{III}\}$,
    $2k_1 + k_2 = M - 1$).
  - **Section 10 Examples ($M = 1$ and $M = 2$)**: `example_10_1_M_eq_1` (derived directly from
    `theorem_1_1_1_NS`, `theorem_1_1_2_R`, and `eq_10_1_theta_half_tau` on $\mathcal{S}_{N=4}$,
    taking `hKW`), `example_10_1_trivial_consistency` (unconditional consistency check via
    `char_irred_zero`), `prop_10_1_1_params`, `prop_10_1_2_chars`,
    `prop_10_1_3_leading_terms`, `prop_10_2_1_params`, `prop_10_2_2_chars`, and
    `prop_10_2_3_leading_terms` (the character and `Filter.Tendsto` leading-term asymptotics
    results taking `hKW`).
  - **Lemma 11.1 & Theorem 11.1 (`1)` & `2)`)**: `lemma_11_1_m_one_ddotH`,
    `theorem_11_1_1_SL2Z_span_invariance`, `theorem_11_1_2_SL2Z_span_invariance_R_minus`
    (both proved unconditionally without `hKW`),
    and the strip-character bridges `ddotHCharExt_eq_char_on_strip`,
    `ddotHCharExt_eq_qhr_sum_on_strip`, `mem_ddotHSpan1_strip_eq`, `mem_ddotHSpan2_strip_eq`,
    `theorem_11_1_1_ddotH_char_invariance`, `theorem_11_1_2_ddotH_char_invariance`, and
    `theorem_11_1_ddotH_char_nonvacuity` (taking `hKW`), establishing $SL_2(\mathbb{Z})$-invariance
    of the $\mathbb{C}$-linear spans of the $m = 1$ direct-sum characters $\mathrm{ch}_{\ddot{H}}$
    under the weight-$0$, index-$\frac{1 - M}{M}$ Jacobi slash representation `jacobiSlash` on
    `GenericJacobiPt → ℂ`.
- **Lemma 8.1 Setting**: Both `1)` and `2)` of Lemma 8.1 (`lemma_8_1_vanishing`) are formalized
  specialized to non-critical, Casimir-normalized $\widehat{A}(1,1)$ weights `lam : Cartan`
  (`lam.lam0 ≠ 0` and `bilinearForm (lam + rho) (lam + rho) = 0`),
  matching Wakimoto's own proof (`main.tex:3148–3180`, via Eq. `(5.1)` and $(\alpha_2 \mid \theta) =
  0$) and Proposition 8.1 (`main.tex:3307–3325`), rather than for an arbitrary affine Lie
  superalgebra minimal $W$-superalgebra $W(\widehat{\mathfrak{g}}, f, x)_K$.
- **Source Repairs**: The intermediate boundary and typographical discrepancies in
  `arXiv:2301.04028v2` (the `m = 0` boundary of Lemma 3.3; transposed cases `(II)`/`(IV)` in
  Note 4.1; missing `-` signs and superscripts in untwisted `(-)` supercharacter numerators in
  Proposition 5.1 `2)`, Lemma 7.1 `2)`, and Proposition 8.2 `2)`; and a missing `-` sign in
  Lemma 9.2 `2)(i)`) are formally refuted across `Counterexamples.lean`,
  `CounterexamplesProp51.lean`, and `CounterexamplesProp82.lean`, repaired in place (with
  `lemma_3_3_integrable_character_repaired` proved without `hKW`), and documented in
  [Formalization Notes](#formalization-notes). Because downstream Sections 4--11 satisfy $m > 0$
  and the author used the repaired signs, superscripts, and Weyl reflections in later sections, all
  main theorems hold verbatim. Reusable Appell--Lerch modular/elliptic identities live in
  `PaperLib.NumberTheory.ModularForms.JacobiTheta.ZwegersAppell`.

## Module Layout

| Module | Sections | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2301_04028/Counterexamples.lean` | §§3, 4, 5, 7, 8, 9 | Standard-Lean-axioms disproofs & witnesses for source boundary & typographical discrepancies |
| `Papers/arxiv_2301_04028/CounterexamplesProp51.lean` | §5 | Series-bound disproof of verbatim Proposition 5.1 `2)(iv)` (`[1, m₂ + 1]`) |
| `Papers/arxiv_2301_04028/CounterexamplesProp82.lean` | §8 | Series-bound disproof of verbatim Proposition 8.2 `2)(i)` (`[M, 1, 0; 0]`) |
| `Papers/arxiv_2301_04028/IntegrableAndAdmissible.lean` | §§2, 3, 4 | Appell--Lerch identities, integrable & principal admissible $\widehat{A}(1,1)$ characters |
| `Papers/arxiv_2301_04028/QuantumReductionAndParams.lean` | §§5, 6 | Minimal QHR characters, $(h_\lambda, s_\lambda)$, module equivalences, nice parameters |
| `Papers/arxiv_2301_04028/NonIrreducibleAndNice.lean` | §§1, 7, 8, 9 | $\ddot{L}$ & $\ddot{H}$ sums, QHR vanishing, nice characters, **Theorem 1.1** |
| `Papers/arxiv_2301_04028/ExamplesAsymptotics.lean` | §10 | Standard-Lean-axioms $q$-asymptotic helpers (`tendsto_*`), `eventually_inSmallN4Strip`, `one_sub_cexp_ne_zero_of_im_neg` |
| `Papers/arxiv_2301_04028/Examples.lean` | §10 | $M = 1$ trivial characters and $M = 2$ NS parameters & 2-isogeny formulas |
| `Papers/arxiv_2301_04028/ExamplesNSLeading.lean` | §10 | $M = 2$ NS leading-term $q$-asymptotics (`prop_10_1_3_leading_terms`) |
| `Papers/arxiv_2301_04028/ExamplesRamond.lean` | §10 | $M = 2$ Ramond parameters, 2-isogeny formulas, and leading-term $q$-asymptotics |
| `Papers/arxiv_2301_04028/ModularSpan.lean` | §11 | $m = 1$ $\ddot{H}$ numerators and $SL_2(\mathbb{Z})$ span invariance |

## Complete Source-to-Lean Correspondence (`main.tex`)

| Paper Label | `main.tex` Lines | Lean Declaration(s) in `Papers.arxiv_2301_04028` |
| :--- | :--- | :--- |
| Eq. (1.1a–b), (1.2), (1.3) | `146–222` | `indexIM`, `indexIMR`, `wakimotoSgn`, `centralChargeM`, `weightHNS`, `chargeSNS`, `weightHR`, `chargeSR`, `moduleVNS`, `moduleVR` |
| **Theorem 1.1 `1)` & `2)`** | `161–262` | `moduleVNS_qhr_realization`, `moduleVR_qhr_realization`, `theorem_1_1_1_NS`, `theorem_1_1_2_R` |
| Eq. (2.1a–b) | `326–359` | `ModularForm.appellPsi` (`AppellLerchTheta.lean`), `PaperLib.ModularForm.appellPsiTilde` (`ZwegersAppell.lean`) |
| Eq. (2.2) & (2.3) | `362–390` | `eq_2_2_appellPhi_one_int`, `eq_2_3_appellPsi_one_int` |
| **Lemma 2.1 `1)` & `2)`** | `403–424` | `lemma_2_1_1_S_transform`, `lemma_2_1_2_T_transform` |
| **Lemma 2.2 `1)`–`4)`** | `430–461` | `lemma_2_2_1_lattice_shift`, `lemma_2_2_2_neg_swap`, `lemma_2_2_3_swap`, `lemma_2_2_4_neg_pair` |
| Eq. (2.4a–c) & **Note 2.1** | `471–556` | `ModularForm.appellA11Phi{1,2,}` (`AppellLerch.lean`), `note_2_1_appellA11Phi_sub_succ` |
| **Lemma 3.1** | `627–632` | `levelK`, `atypicality_integrableWeight`, `lemma_3_1_integrable_iff` |
| **Note 3.1 `(i)`–`(ii)`** | `741–792` | `integrableSumTerm`, `integrableSumF`, `note_3_1_i`, `note_3_1_ii` |
| **Note 3.2** | `808–823` | `note_3_2` |
| **Lemma 3.2 `1)` & `2)`** | `831–884` | `lemma_3_2_1`, `lemma_3_2_2` |
| **Lemma 3.3 `1)` & `2)`** (repaired + disproof) | `894–912` | `lemma_3_3_integrable_character_repaired`, `not_lemma_3_3_verbatim` |
| **Note 4.1** (repaired + disproof) | `1007–1051` | `admissibleSimpleRoots_eq_image`, `note_4_1_repaired`, `not_note_4_1_II_verbatim`, `not_note_4_1_IV_verbatim` |
| **Lemma 4.1** | `1058–1102` | `lemma_4_1_admissibleCoord` |
| **Note 4.2** & **Note 4.3** | `1113–1166` | `note_4_2`, `note_4_3` |
| **Lemma 4.2** | `1227–1273` | `lemma_4_2_admissible_char_eq_integrable` |
| **Proposition 4.1** | `1283–1388` | `prop_4_1_admissible_char` |
| **Proposition 4.2** | `1441–1624` | `prop_4_2_admissible_char_tw` |
| Eq. (5.1)–(5.6) | `1640–1809` | `qhrModule`, `qhrModuleTw`, `eq_5_1_qhrCoord`, `eq_5_2_qhr_euler_poincare`, `eq_5_4_smallN4Denom_theta`, `eq_5_5_smallN4Denom_modular`, `eq_5_6_smallN4Denom_add_half` |
| **Proposition 5.1** (repaired + disproofs) | `1823–1920` | `prop_5_1_repaired`, `not_prop_5_1_2_i_verbatim`, `not_prop_5_1_2_iv_verbatim` |
| **Proposition 5.2** | `1973–2066` | `prop_5_2_twisted_qhr_char` |
| **Lemma 6.1** & **Lemma 6.2**, Eq. (6.2) | `2156–2344` | `lemma_6_1_jCharge`, `lemma_6_2_conformalWeight`, `eq_6_2_centralCharge` |
| **Proposition 6.1 `1)` & `2)`** | `2354–2393` | `prop_6_1_1_equiv_I_IV`, `prop_6_1_2_equiv_III_II` |
| **Proposition 6.2** | `2405–2438` | `prop_6_2_nice_params` |
| **Corollary 6.1** | `2557–2647` | `niceJNS`, `niceJR`, `cor_6_1_nice_params_j` |
| Eq. (7.1)–(7.3) | `2684–2753` | `ddotLIntegrableGrading`, `ddotLAdmissibleGrading`, `ddotH`, `eq_7_1_ddotLIntegrable_char`, `eq_7_2_ddotLAdmissible_char`, `eq_7_3_ddotH_char` |
| **Lemma 7.1** (repaired) & **Lemma 7.2** | `2759–3002` | `lemma_7_1_repaired`, `lemma_7_2_twisted_ddotH` |
| **Lemma 8.1** & **Lemma 8.2** | `3124–3215` | `lemma_8_1_vanishing`, `lemma_8_2_alpha0_pairing_and_iff` |
| **Proposition 8.1** | `3307–3325` | `prop_8_1_vanishing_and_ddotH_equiv` |
| **Proposition 8.2** (repaired + disproofs) | `3335–3403` | `prop_8_2_repaired`, `not_prop_8_2_2_i_verbatim`, `not_prop_8_2_2_i_superscript_verbatim` |
| **Lemma 9.1** | `3433–3497` | `lemma_9_1_nice_numerators` |
| **Lemma 9.2** (repaired + disproof) | `3528–3601` | `wakimotoThetaRatio`, `lemma_9_2_repaired`, `not_lemma_9_2_2_i_verbatim` |
| **Theorem 9.1** & **Theorem 9.2** | `3663–3872` | `theorem_9_1_nice_NS_characters`, `theorem_9_2_nice_R_characters` |
| **Example 10.1**, Eq. (10.1) | `3948–4049` | `eq_10_1_theta_half_tau`, `example_10_1_M_eq_1`, `example_10_1_trivial_consistency` (`Examples.lean`) |
| **Proposition 10.1 `1)`–`3)`** | `4061–4115` | `indexIM_two`, `prop_10_1_1_params`, `prop_10_1_2_chars` (`Examples.lean`); `prop_10_1_3_leading_terms` (`ExamplesNSLeading.lean`; asymptotic helpers in `ExamplesAsymptotics.lean`) |
| **Proposition 10.2 `1)`–`3)`** | `4291–4360` | `indexIMR_two`, `prop_10_2_1_params`, `prop_10_2_2_chars`, `prop_10_2_3_leading_terms` (`ExamplesRamond.lean`; asymptotic helpers in `ExamplesAsymptotics.lean`) |
| **Lemma 11.1** | `4490–4553` | `lemma_11_1_m_one_ddotH` |
| **Theorem 11.1 `1)` & `2)`** | `4568–4596` | `IsGenericJacobiPt`, `GenericJacobiPt`, `genericJacobiPt_witness_in_strip`, `sl2ActPt`, `jacobiSlash`, `jacobiSlash_one`, `jacobiSlash_mul`, `ddotHCharExt`, `ddotHCharExt_eq_char_on_strip`, `ddotHCharExt_eq_qhr_sum_on_strip`, `ddotHSpan1`, `ddotHSpan2`, `theorem_11_1_1_SL2Z_span_invariance`, `theorem_11_1_2_SL2Z_span_invariance_R_minus`, `theorem_11_1_1_ddotH_char_invariance`, `theorem_11_1_2_ddotH_char_invariance`, `theorem_11_1_nonvacuity`, `theorem_11_1_ddotH_char_nonvacuity` |

## Conditional Hypotheses

- `PaperLib.Algebra.Lie.AffineA11.KacWakimotoA11AdmissibleConjecture` (`PaperLib.Algebra.Lie.AffineA11.AffineA11Characters`) is passed explicitly as a `Prop` hypothesis `(hKW : KacWakimotoA11AdmissibleConjecture)` to all fractional-level ($M \ge 2$) principal admissible character results:
  - `IntegrableAndAdmissible.lean`: `lemma_4_2_admissible_char_eq_integrable`, `prop_4_1_admissible_char`, `prop_4_2_admissible_char_tw`
  - `QuantumReductionAndParams.lean`: `qhrReducedModule_admissible_numerator`, `prop_5_1_repaired`, `prop_5_2_twisted_qhr_char`
  - `NonIrreducibleAndNice.lean`: `lemma_7_1_repaired`, `lemma_7_2_twisted_ddotH`, `prop_8_2_repaired`, `lemma_9_1_nice_numerators`, `theorem_9_1_nice_NS_characters`, `theorem_9_2_nice_R_characters`, `theorem_1_1_1_NS`, `theorem_1_1_2_R`
  - Section 10 (`Examples.lean`, `ExamplesNSLeading.lean`, `ExamplesRamond.lean`): `example_10_1_M_eq_1`, `prop_10_1_2_chars`, `prop_10_1_3_leading_terms`, `prop_10_2_2_chars`, `prop_10_2_3_leading_terms`
  - `ModularSpan.lean`: `lemma_11_1_m_one_ddotH`, `ddotHCharExt_eq_char_on_strip`, `ddotHCharExt_eq_qhr_sum_on_strip`, `mem_ddotHSpan1_strip_eq`, `mem_ddotHSpan2_strip_eq`, `theorem_11_1_1_ddotH_char_invariance`, `theorem_11_1_2_ddotH_char_invariance`, `theorem_11_1_ddotH_char_nonvacuity`
- By contrast, `lemma_3_3_integrable_character_repaired`, `eq_7_1_ddotLIntegrable_char`, `eq_7_2_ddotLAdmissible_char`, Section 2, `ExamplesAsymptotics.lean`, `example_10_1_trivial_consistency`, `theorem_11_1_{1,2}_SL2Z_span_invariance`, and `Counterexamples*.lean` do not assume `hKW`.
- **Tracked `PaperLib` Megatheorems** (listed in `formalization.yaml` `status.axioms`):
  - `PaperLib.Algebra.Lie.AffineA11.kac_roan_wakimoto_minimal_qhr` (`PaperLib.Algebra.Lie.AffineA11.MinimalQHR`): Kac--Roan--Wakimoto / Arakawa minimal quantum Hamiltonian reduction functor for $\widehat{\mathfrak{psl}}(2\mid 2) \to W_k(\mathfrak{psl}(2\mid 2), f_{\min})$.
  - `PaperLib.Algebra.Lie.AffineA11.kac_wakimoto_a11_admissible_character` (`PaperLib.Algebra.Lie.AffineA11.AffineA11Characters`): Kac--Wakimoto integrable character formula for $\widehat{\mathfrak{psl}}(2\mid 2)$.
