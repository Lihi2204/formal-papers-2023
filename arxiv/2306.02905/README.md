# Inner and Partial Non-Degeneracy of Mixed Functions (`arXiv:2306.02905v1`)

Lean 4 formalization of all mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, and examples in the compiled source of:

> Benjamin Bode and Eder L. Sánchez Quiceno,
> *Inner and Partial non-degeneracy of mixed functions*,
> `arXiv:2306.02905v1` (*Kodai Math. J.* 48(3): 341–387, October 2025, DOI `10.2996/kmj48301`).

## Source & Attribution

- **Title**: *Inner and Partial non-degeneracy of mixed functions*
- **Author(s)**: Benjamin Bode, Eder L. Sanchez Quiceno
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2306.02905 (`arXiv:2306.02905`, version `arXiv:2306.02905v1`); DOI: https://doi.org/10.2996/kmj48301; Kodai Math. J. 48(3): 341-387 (October 2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- **Verification**: Every Lean declaration in `Papers.«arxiv-2306.02905»` and its supporting shared modules builds with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only—zero custom axioms or external axiomatized theorems are introduced.
- **Compiled TeX scope**: Corresponds to `NecessaryCond_withoutsemi.tex` (`arXiv:2306.02905v1`) strictly up to `\end{document}` (lines 1–1960); post-`\end{document}` draft fragments (lines 1961–2104) are excluded.
- **Condition `(M-iii)` formalization note (Proposition 4.3)**: On line 1252 of `NecessaryCond_withoutsemi.tex`, Condition `(M-iii)` writes $(f_x(u, 0))_{P_i} = 0$ and $(f_x(0, v))_{P_i} = 0$ (`SatisfiesCondMiiiPrinted`), whereas lines 1310–1326 of the proof evaluate $((f_x)_{P_i})(u, 0) = 0$ and $((f_x)_{P_i})(0, v) = 0$ (`SatisfiesCondMiii`). Proposition 4.3 (`isolatedSingularity_iff_isSPND_of_condM`) is formalized with the proof-consistent `SatisfiesCondMiii`, alongside `satisfiesCondMiii_imp_satisfiesCondMiiiPrinted` and the concrete witness `condMiiiWitnessPoly` (`satisfiesCondMiiiPrinted_not_imp_satisfiesCondMiii`) proving that `SatisfiesCondMiiiPrinted` is strictly weaker.
- **Source discrepancies**: Five compiled claims require sharp repairs or corrected witnesses (Lemma 3.4(i), Example 3.5, Example 4.1, Condition `(M-ii)` in Proposition 4.3, and the inverted negation in Corollary 4.4). Each has a compiling counterexample and sharp repair detailed in [Formalization Notes](#formalization-notes).

## Module Map

### Shared Library Modules

- `PaperLib.Geometry.RealAlgebraic.AnalyticCurveSelection` (`namespace RealAlgebraic`): Real-analytic curve selection lemma on semialgebraic sets over $\mathbb{R}^n$, `EuclideanSpace ℝ ι`, and `EuclideanSpace ℂ ι`, proved under standard Lean axioms from o-minimal curve selection and univariate Puiseux germs.
- `PaperLib.AlgebraicGeometry.SingularityTheory.RealMilnorFibration` (`namespace MilnorFibration`): Real singular locus $\Sigma_f$, angular Milnor vector field, $M_{\arg f}$, spherical Milnor bundles, and the Araújo dos Santos–Tibăr strong Milnor criterion, proved under standard Lean axioms.

### Paper Modules (`namespace Papers.«arxiv-2306.02905»`)

| Module | Contents |
| :--- | :--- |
| `Papers.«arxiv-2306.02905»` ([`arxiv-2306.02905.lean`](Papers/arxiv_2306_02905/)) | Root umbrella re-exporting all 12 modules |
| [`Defs.lean`](Papers/arxiv_2306_02905/Defs.lean) | `MixedPolynomial` (`MvPolynomial (Fin 4) ℂ`), `evalMixed` on `C2 := EuclideanSpace ℂ (Fin 2)`, Wirtinger derivatives, real-analyticity/semialgebraicity, $s_{1,f}, s_{2,f}, s_{3,f}$, singular locus $\Sigma_f$, semiholomorphicity, (weakly) isolated singularities |
| [`NewtonBoundary.lean`](Papers/arxiv_2306_02905/NewtonBoundary.lean) | Radial support, positive weight vectors, `minRadialDeg`, weighted homogeneous parts, face functions, Wirtinger commutation, Newton boundary $\Gamma_f$, ordered 1-faces, extreme/non-extreme vertices, convenience, niceness |
| [`NonDegeneracy.lean`](Papers/arxiv_2306_02905/NonDegeneracy.lean) | Axis restrictions, `firstWeight`/`lastWeight` slope-interval classification, `(S)ND`, `(S)IND`, `(S)PND` (Definitions 2.2, 2.3, 3.1, 3.2), `IsConvenient + (S)ND → (S)IND` |
| [`PartialNonDegeneracy.lean`](Papers/arxiv_2306_02905/PartialNonDegeneracy.lean) | Theorem 1.1, Lemma 3.4 repaired part (i) + counterexample + part (ii), Theorem 1.2, Corollary 3.6, Figure 1 forward arrows |
| [`Counterexamples.lean`](Papers/arxiv_2306_02905/Counterexamples.lean) | Example 3.3, Example 3.5 (disproof of `SPND` + genuine `spndNotSindPoly` witness), `holoNonConvPoly`, `degIsolatedPoly`, Theorem 1.3 |
| [`PolarDeformation.lean`](Papers/arxiv_2306_02905/PolarDeformation.lean) | Polar face maps `polarFaceMap`/`polarFaceMapU`, $r$-parameter deformations, smooth lifts, radial Euler formula, IFT root parametrizations, swap symmetry, torus decompositions |
| [`Example41.lean`](Papers/arxiv_2306_02905/Example41.lean) | Example 4.1: disproof of printed perturbation `ex41PrintedPoly` and verified repaired witness `ex41RepairedPoly` |
| [`SemiholoEquivalence.lean`](Papers/arxiv_2306_02905/SemiholoEquivalence.lean) | Conditions `(S-i)` and `(S-ii)` and Proposition 4.2 |
| [`IsolatedEquivalence.lean`](Papers/arxiv_2306_02905/IsolatedEquivalence.lean) | Conditions `(M-i)`, `(M-ii)` ($j \in \{2,3\}$ vs printed $j \in \{1,2\}$), `(M-iii)`, Proposition 4.3, Corollary 4.4 |
| [`IsolatedCounterexamples.lean`](Papers/arxiv_2306_02905/IsolatedCounterexamples.lean) | Witness `condMiiiWitnessPoly` separating printed vs proof `(M-iii)`, `errataProp43Poly` refuting printed `(M-ii)`, and `errataCor44Poly` refuting printed Corollary 4.4 |
| [`MilnorLemmas.lean`](Papers/arxiv_2306_02905/MilnorLemmas.lean) | Bridge to `MilnorFibration`, `SatisfiesSMC`, `milnorSetArg`, `sigmaArg`, Lemma 5.1 (extreme-vertex `SND`), auxiliary polynomials $(w_1, w_2)$ and $(\widetilde{w_1}, \widetilde{w_2})$ (Lemmas 5.2, 5.4, 5.5, 5.6) |
| [`StrongMilnorCondition.lean`](Papers/arxiv_2306_02905/StrongMilnorCondition.lean) | Real-analytic curve order $d_z(f)$ and leading coefficient $a_z(f)$, Lemmas 5.7–5.8, Theorem 1.4, Proposition 5.9, Proposition 1.5 |

## Main Results Inventory

- **Theorem 1.1**: `isPND_of_isIND`, `isSPND_of_isSIND` ([`PartialNonDegeneracy.lean`](Papers/arxiv_2306_02905/PartialNonDegeneracy.lean))
- **Theorem 1.2**: `hasWeaklyIsolatedSingularity_of_isPND`, `hasIsolatedSingularity_of_isSPND` (and punctured versions) ([`PartialNonDegeneracy.lean`](Papers/arxiv_2306_02905/PartialNonDegeneracy.lean))
- **Theorem 1.3**: `theorem_1_3_diagram_irreversible` ([`Counterexamples.lean`](Papers/arxiv_2306_02905/Counterexamples.lean))
- **Theorem 1.4**: `theorem_1_4_satisfiesSMC_of_isSIND` ([`StrongMilnorCondition.lean`](Papers/arxiv_2306_02905/StrongMilnorCondition.lean))
- **Proposition 1.5**: `prop_1_5_radiallyHomogeneous_tfae`, `prop_1_5_radiallyHomogeneous_tfae_punctured` ([`StrongMilnorCondition.lean`](Papers/arxiv_2306_02905/StrongMilnorCondition.lean))
- **Definitions 3.1–3.2**: `IsPND`, `IsSPND` ([`NonDegeneracy.lean`](Papers/arxiv_2306_02905/NonDegeneracy.lean))
- **Example 3.3**: `ex33Poly_isPND`, `ex33Poly_not_isIND`, `ex33Poly_hasWeaklyIsolatedSingularity` ([`Counterexamples.lean`](Papers/arxiv_2306_02905/Counterexamples.lean))
- **Lemma 3.4**: `s1_s2_s3_face_eq_zero_iff_of_face_isUSemiholomorphic` (repaired part (i)), `counterexample_lemma_3_4_i_unguarded` (Note 1), `s1_s2_s3_face_eq_zero_iff_of_isUSemiholomorphic` (part (ii)) ([`PartialNonDegeneracy.lean`](Papers/arxiv_2306_02905/PartialNonDegeneracy.lean))
- **Example 3.5**: `ex35Poly_not_isSIND`, `ex35Poly_not_isSPND` (Note 2), and `spndNotSindPoly_*` ([`Counterexamples.lean`](Papers/arxiv_2306_02905/Counterexamples.lean))
- **Corollary 3.6**: `IsRadiallyWeightedHomogeneous.tfae_weak`, `IsRadiallyWeightedHomogeneous.tfae_strong` ([`PartialNonDegeneracy.lean`](Papers/arxiv_2306_02905/PartialNonDegeneracy.lean))
- **Example 4.1**: `ex41PrintedPoly_not_isolatedSingularity` (Note 3), `ex41RepairedPoly_properties` ([`Example41.lean`](Papers/arxiv_2306_02905/Example41.lean))
- **Proposition 4.2**: `isolatedSingularity_iff_isSPND_of_condS` ([`SemiholoEquivalence.lean`](Papers/arxiv_2306_02905/SemiholoEquivalence.lean))
- **Proposition 4.3**: `isolatedSingularity_iff_isSPND_of_condM`, `satisfiesCondMiii_imp_satisfiesCondMiiiPrinted`, `satisfiesCondMiiiPrinted_not_imp_satisfiesCondMiii`, `counterexample_prop_4_3_printed_j12` (Note 4) ([`IsolatedEquivalence.lean`](Papers/arxiv_2306_02905/IsolatedEquivalence.lean), [`IsolatedCounterexamples.lean`](Papers/arxiv_2306_02905/IsolatedCounterexamples.lean))
- **Corollary 4.4**: `not_hasIsolatedSingularity_of_condM_common_root`, `not_isPuncturedIsolatedSingularity_of_local_condM`, `counterexample_cor_4_4_printed` (Note 5) ([`IsolatedEquivalence.lean`](Papers/arxiv_2306_02905/IsolatedEquivalence.lean), [`IsolatedCounterexamples.lean`](Papers/arxiv_2306_02905/IsolatedCounterexamples.lean))
- **Section 5 Lemmas 5.1–5.8**:
  - **Lemmas 5.1, 5.2, 5.4, 5.5, 5.6**: [`MilnorLemmas.lean`](Papers/arxiv_2306_02905/MilnorLemmas.lean)
  - **Lemmas 5.7–5.8**: [`StrongMilnorCondition.lean`](Papers/arxiv_2306_02905/StrongMilnorCondition.lean)
- **Proposition 5.9**: `prop_5_9_radiallyHomogeneous_milnorSetArg`, `prop_5_9_radiallyHomogeneous_milnorSetArg_punctured` ([`StrongMilnorCondition.lean`](Papers/arxiv_2306_02905/StrongMilnorCondition.lean))

## Formalization Notes

All references below are to the compiled source `NecessaryCond_withoutsemi.tex` (`arXiv:2306.02905v1`, Benjamin Bode and Eder L. Sánchez Quiceno, *Inner and Partial non-degeneracy of mixed functions*, lines 1–1960). Each discrepancy listed below is documented with a compiling Lean counterexample under all standing and local hypotheses of the paper and a sharp repaired theorem proved under standard Lean axioms.

---

### 1. Lemma 3.4(i) (lines 919–923): Missing Non-Vanishing Condition $(f_P)_u \neq 0$

- **Compiled statement**: Assumes that $f_P$ is $u$-semiholomorphic and $d(P; (f_u)_P) + d(P; (f_{\bar{v}})_P) \neq d(P; (f_v)_P) + d(P; (f_{\bar{u}})_P)$, concluding $(s_{1,f})_P = (s_{2,f})_P = (s_{3,f})_P = 0 \iff (f_P)_u = (s_{3,f})_P = 0$.
- **Discrepancy**: In the proof (line 929), applying [Araújo–Bode–Sánchez, Lemma 3.5] to deduce $d(P; f) - p_1 = d(P; (f_u)_P) < d(P; (f_{\bar{u}})_P)$ and $(f_P)_u = (f_u)_P$ requires $(f_P)_u \not\equiv 0$. When $f_P$ depends only on $(v, \bar{v})$, $(f_P)_u = 0$ holds identically even when $d(P; (f_u)_P) > d(P; (f_{\bar{u}})_P)$, and $(s_{1,f})_P, (s_{2,f})_P$ need not vanish when $(f_P)_u = (s_{3,f})_P = 0$.
- **Counterexample (`PartialNonDegeneracy.lean`)**: `errataLemma34Poly` ($f(u, \bar{u}, v, \bar{v}) = v^2 + \bar{v}^2 + \bar{u}v^2 + u^2 v$), weight $P = (2, 1)$, and $z = (i, 1) \in (\mathbb{C}^*)^2$. Theorem `counterexample_lemma_3_4_i_unguarded` proves $f(0) = 0$, $0 \in \Sigma_f$, $f_P = v^2 + \bar{v}^2$ is $u$-semiholomorphic, and $4 \neq 3$ for the degree inequality, while $(f_P)_u(z) = (s_{3,f})_P(z) = 0$ yet $(s_{1,f})_P(z) \neq 0$ and $(s_{2,f})_P(z) \neq 0$.
- **Repaired theorem (`PartialNonDegeneracy.lean`)**: `s1_s2_s3_face_eq_zero_iff_of_face_isUSemiholomorphic` adds the explicit hypothesis `pderivU (faceFunction P f) ≠ 0`.

---

### 2. Example 3.5 (lines 981–1027): Printed Family Fails `SPND` for All $n > 1$

- **Compiled statement**: Claims that $f(u, \bar{u}, v, \bar{v}) = u^{10} + u^2 v + (v\bar{v})^n + \bar{u}v^{2n-1}$ ($n > 1$) is strongly partially Newton non-degenerate (`SPND`) while not `SIND`.
- **Discrepancy**: At weight $Q_1 = (2n - 2, 1)$ (line 1024), solving $(s_{2,f})_{Q_1} = 4|u|^2|v|^2 - |v|^{4n-2} = 0$ gives $|u| = \frac{1}{2}|v|^{2n-2}$ rather than $\frac{1}{4}|v|^{2n-2}$. With $|u| = \frac{1}{2}|v|^{2n-2}$, the two summands $2n u (v\bar{v})^n$ and $-n\bar{v}^{3n-1}v^{n-1}$ of $(s_{1,f})_{Q_1}$ have equal modulus $n|v|^{4n-2}$ and cancel along $u = \frac{1}{2}\bar{v}^{2n}$. On the circle $|v| = 1$, choosing $v = e^{i\pi/(2(4n-1))}$ makes $(s_{3,f})_{Q_1}$ vanish simultaneously.
- **Counterexample (`Counterexamples.lean`)**: `ex35Poly_not_isSPND` proves `¬ IsSPND (ex35Poly n)` for every `1 < n` by exhibiting this explicit common zero on $(\mathbb{C}^*)^2$ at weight $Q_1 = (2n - 2, 1)$.
- **Repaired witness for Theorem 1.3 (`Counterexamples.lean`)**: `spndNotSindPoly` ($f(u, \bar{u}, v, \bar{v}) = u^2 + v^2 + \bar{v}^2 + v^3 \bar{v}$) satisfies `evalMixed f 0 = 0`, `(0 : C2) ∈ singularSet f`, `IsSPND` (`spndNotSindPoly_isSPND`), `HasIsolatedSingularity` (`spndNotSindPoly_hasIsolatedSingularity`), and `¬ IsSIND` (`spndNotSindPoly_not_isSIND`), so Theorem 1.3 (`theorem_1_3_diagram_irreversible`) holds unconditionally.

---

### 3. Example 4.1 (line 1142): Printed Perturbation Has Non-Isolated Singularity

- **Compiled statement**: Takes the radially weighted homogeneous $u$-semiholomorphic polynomial $f_{\mathrm{base}}$ on lines 1133–1137 and claims that the perturbed polynomial $F(u, v, \bar{v}) = f_{\mathrm{base}}(u, v, \bar{v}) - \frac{1}{2i}(v - \bar{v})^8$ (line 1142) has an isolated singularity at the origin.
- **Discrepancy**: Evaluating $s_{3, F}(0, x + iy)$ shows that $s_{3, F}(0, x + iy)$ carries an overall factor $x y^2$, so $(s_{3, F})(0, x) = 0$ for all $x \in \mathbb{R}$ and $(s_{3, F})(0, iy) = 0$ for all $y \in \mathbb{R}$. Combined with $F_u(0, v) = 0$, the singular set $\Sigma_F$ contains both real coordinate lines in $\{u = 0\}$.
- **Counterexample (`Example41.lean`)**: `ex41PrintedPoly_not_isolatedSingularity` proves that `ex41PrintedPoly` is $u$-semiholomorphic and vanishes with a singularity at $0$, yet `mkC2 0 (x : ℂ) ∈ singularSet ex41PrintedPoly` for all $x \in \mathbb{R}$ and `mkC2 0 ((y : ℂ) * I) ∈ singularSet ex41PrintedPoly` for all $y \in \mathbb{R}$, so neither punctured nor standard isolatedness holds.
- **Repaired witness (`Example41.lean`)**: `ex41RepairedPoly` ($f_{\mathrm{base}} - \frac{1}{4}(v^2 - \bar{v}^2)(v\bar{v})^3$) is proved in `ex41RepairedPoly_properties` to be $u$-semiholomorphic, preserve the Newton principal part `ex41BasePoly`, satisfy `IsIND` and `IsPND`, fail `IsSIND` and `IsSPND`, and have an isolated singularity at the origin.

---

### 4. Proposition 4.3 (line 1251): Indexing $j = 1, 2$ vs. $j = 2, 3$ in `(M-ii)`

- **Compiled statement**: Condition `(M-ii)` (line 1251) writes $((s_{j,f})_{P_i})_i(u(\tau_0), t(\tau_0)) = 0, j = 1, 2$, and asks that $(u(\tau_0), t(\tau_0))$ not be a local extremum of $((s_{j,f})_{P_i})_i(u(\tau), t(\tau))$, $j = 1, 2$.
- **Discrepancy**: Along any root parametrization $(u(\tau), t(\tau))$ of $((s_{1,f})_{P_i})_i = 0$, the $j = 1$ map is identically zero on $(\tau_0 - \varepsilon, \tau_0 + \varepsilon)$, so every point is vacuously a local minimum and maximum of $j = 1$. Meanwhile, the proof (lines 1278–1286) applies `(M-ii)` to $s_{2,f}$ and $s_{3,f}$ ($j = 2, 3$).
- **Counterexample (`IsolatedCounterexamples.lean`)**: `errataProp43Poly` ($f(u, v) = u^2 + 4\bar{u}\bar{v} + v^2$). Theorem `counterexample_prop_4_3_printed_j12` proves that `errataProp43Poly` vanishes and is singular at $0$, has an isolated singularity at $0$, is `SPND`, and satisfies `(M-i)`, repaired `(M-ii)` ($j \in \{2, 3\}$), and `(M-iii)`, yet fails `SatisfiesCondMiiPrinted` ($j \in \{1, 2\}$) along the root curve $(e^{i\tau}, \tau)$ of $(s_{1,f})_{(1,1)} = 0$.
- **Repaired theorem (`IsolatedEquivalence.lean`)**: `isolatedSingularity_iff_isSPND_of_condM` (and `puncturedIsolatedSingularity_iff_isSPND_of_condM`) prove Proposition 4.3 using `SatisfiesCondMiiRepaired` ($j \in \{2, 3\}$ across both polar charts).

### Formalization Note on Condition `(M-iii)` (Proposition 4.3, lines 1252 vs. 1310–1326)

On line 1252, Condition `(M-iii)` prints $(f_x(u, 0))_{P_i} = 0$ and $(f_x(0, v))_{P_i} = 0$ (restricting to an axis before taking the $P_i$-face function, formalized as `SatisfiesCondMiiiPrinted`). In the proof of Case 1 (lines 1310–1326), however, the argument uses non-existence of common zeros of $((f_x)_{P_i})$ on $\mathbb{C}^2 \setminus \{0\}$, i.e., $((f_x)_{P_i})(u, 0) = 0$ and $((f_x)_{P_i})(0, v) = 0$ (formalized as `SatisfiesCondMiii`). In `IsolatedEquivalence.lean` and `IsolatedCounterexamples.lean`, we prove:
- `satisfiesCondMiii_imp_satisfiesCondMiiiPrinted`: `SatisfiesCondMiii f → SatisfiesCondMiiiPrinted f`;
- `satisfiesCondMiiiPrinted_not_imp_satisfiesCondMiii`: `condMiiiWitnessPoly` ($u^2 + i\bar{u}^2 + u(v - \bar{v}) + i\bar{u}(\bar{v} - v) + v^3 + u^3$) satisfies `SatisfiesCondMiiiPrinted` while failing `SatisfiesCondMiii` at $(0, 1)$.

---

### 5. Corollary 4.4 (lines 1415–1417): Inverted Negation in Printed Statement

- **Compiled statement**: Reads: *"If there exists a local parametrization of the roots of $(s_{1,f})_P$ around $p$, which does not satisfy (M-ii) nor (M-iii), then $f$ has a non-isolated singularity at the origin."*
- **Discrepancy**: As noted immediately before the corollary ("As a consequence of the proof of Theorem~\ref{prop:strongboundary}..."), the intended corollary is the contrapositive of the proof's local contradiction step (lines 1277–1312): if $(s_{1,f})_P(p) = (s_{2,f})_P(p) = (s_{3,f})_P(p) = 0$ with $p \in (\mathbb{C}^*)^2$ and Conditions `(M-i)`, repaired `(M-ii)`, and `(M-iii)` **hold** (rather than fail), then $f$ cannot have an isolated singularity at the origin. When both `(M-ii)` and `(M-iii)` fail along the parametrization through $p$, $f$ can still have an isolated singularity at $0$.
- **Counterexample (`IsolatedCounterexamples.lean`)**: `errataCor44Poly` ($f(u, v) = (u - v)(\bar{u} - \bar{v}) + u^2\bar{u} + iv^2\bar{v}$) with $P = (1, 1)$ and $p = (1, 1) \in (\mathbb{C}^*)^2$. Theorem `counterexample_cor_4_4_printed` proves $f(0) = 0$, $0 \in \Sigma_f$, $(s_{1,f})_P(p) = (s_{2,f})_P(p) = (s_{3,f})_P(p) = 0$, that the immersed root curve $\tau \mapsto (e^{i\tau}, \tau)$ of $(s_{1,f})_P = 0$ through $p$ violates both `(M-ii)` (via $(s_{2,f})_P \equiv (s_{3,f})_P \equiv 0$) and `(M-iii)` (all four face-derivatives vanish at $p$), and yet `HasIsolatedSingularity errataCor44Poly` holds.
- **Repaired theorems (`IsolatedEquivalence.lean`)**: `not_hasIsolatedSingularity_of_condM_common_root` and `not_isPuncturedIsolatedSingularity_of_local_condM` prove both the global and local non-isolatedness criteria under `(M-i)`, repaired `(M-ii)`, and `(M-iii)`.
