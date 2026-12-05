# Monodromy of the Radon Transform (`arXiv:2308.02379v1`)

## Formalization Notes

During formalization of Meirav Amram, Michael Dettweiler, and Stefan Reiter, *Monodromy of the Radon transform* (`arXiv:2308.02379v1`, `main.tex`), three minor discrepancies were identified in the compiled preprint and repaired with explicit Lean counterexamples and sharp corrected theorems.

---

### 1. Section 2, Equation (2): $\mathbb{P}^1$-Bundle Trivialization Coordinates

- **Source location**: `main.tex`, Section 2, lines 930–932 (`arXiv:2308.02379v1`).
- **Printed statement**: Defines the $\mathbb{P}^1$-bundle isomorphism
  $$\Lambda : \mathbf{L}_{p_0} \setminus p_2^{-1}(\tilde{y}_s) \to \mathbb{P}^1_{\mathbb{A}^1} = \mathbb{P}^1 \times \mathbb{A}^1, \qquad ([x_0:x_1:x_2], [0:1:\tilde{x}_2]) \mapsto ([x_0:x_1], \tilde{x}_2),$$
  where $p_0 = [1:0:0]$ and $\tilde{y}_s = [0:0:1]$.
- **Note**: By the incidence relation $x_0 \tilde{x}_0 + x_1 \tilde{x}_1 + x_2 \tilde{x}_2 = 0$ (line 765), membership of $([x_0:x_1:x_2], [0:1:\tilde{x}_2])$ in $H$ requires $x_1 + x_2 \tilde{x}_2 = 0$. When $\tilde{x}_2 = 0$, this forces $x_1 = 0$, so the point $([0:0:1], [0:1:0]) \in \mathbf{L}_{p_0} \setminus p_2^{-1}(\tilde{y}_s)$ has $(x_0, x_1) = (0, 0)$, where $[x_0 : x_1]$ is undefined (and the fiber over $\tilde{x}_2 = 0$ collapses to $[1:0]$ rather than $\mathbb{P}^1$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2308_02379.pencilOpen_basepoint_at_zero` (`Papers/arxiv_2308_02379/ProjectiveIncidence.lean`) constructs the point $([0:0:1], [0:1:0]) \in \mathbf{L}_{p_0} \setminus p_2^{-1}(\tilde{y}_s)$ and verifies that its first two homogeneous coordinates vanish.
  - Projecting onto $[x_0 : x_2]$ gives the globally regular $\mathbb{P}^1$-bundle isomorphism
    $$\Lambda([x_0:x_1:x_2], [0:1:\tilde{x}_2]) = ([x_0:x_2], \tilde{x}_2), \qquad \Lambda^{-1}([x_0:x_2], t) = ([x_0 : -x_2 t : x_2], [0:1:t]),$$
    which restricts to an isomorphism on every fiber and sends the $p_0$-section $([1:0:0], [0:1:t])$ to $(\infty, t) = ([1:0], t)$ as stated on line 950 (`pencilAffineIso`, `pencilAffineIso_basepointSection`).

---

### 2. Section 5 (Four-Line Arrangement): Characteristic-$3$ Degeneracy

- **Source location**: `main.tex`, Section 5, lines 1543–1558 (`arXiv:2308.02379v1`).
- **Printed statement**: Assumes "Let $k$ be a field of characteristic $\neq 2$" (line 1543), defines the four lines $L_{\tilde{x}_1}, \ldots, L_{\tilde{x}_4}$ with $\tilde{x}_1 = [2:-4:3]$, $\tilde{x}_2 = [1:-1:1]$, $\tilde{x}_3 = [1:0:0]$, $\tilde{x}_4 = [1:0:-1]$, and states that $C = \bigcup_{i=1}^4 L_{\tilde{x}_i}$ is a generic quadruple of lines whose six singularities are
  $$x_1 = [-\tfrac{1}{2}:\tfrac{1}{2}:1],\; x_2 = [0:\tfrac{3}{4}:1],\; x_3 = [0:1:1],\; x_4 = [1:\tfrac{5}{4}:1],\; x_5 = [1:2:1],\; x_6 = [0:1:0].$$
- **Note**: Over a field $k$ of characteristic $3$ (which satisfies $\operatorname{char}(k) \neq 2$), $3 = 0$ in $k$, so $\tilde{x}_1 = [2:-4:3] = [2:2:0] = [1:1:0]$ passes through $[1:2:1]$ together with $L_{\tilde{x}_2}$ and $L_{\tilde{x}_4}$. Consequently, $x_1 = [-1/2 : 1/2 : 1] = [1:2:1]$, $x_4 = [1 : 5/4 : 1] = [1:2:1]$, and $x_5 = [1:2:1]$ all coincide (and $x_2 = [0 : 3/4 : 1] = [0:0:1]$), leaving only four distinct intersection points instead of six.
- **Counterexample and formalization**:
  - `Papers.arxiv_2308_02379.ellipticArrangementSingPts_char3_collapse` (`Papers/arxiv_2308_02379/ProjectiveIncidence.lean`) proves `ellipticArrangementSingPts (ZMod 3) 0 = ellipticArrangementSingPts (ZMod 3) 3` over the characteristic-$3$ field $\mathbb{F}_3$.
  - Adding the hypothesis $\operatorname{char}(k) \neq 3$ (`[NeZero (2 : k)] [NeZero (3 : k)]`), `ellipticArrangementSingPts_injective` and `ellipticArrangementSingPts_mem_dualLine` prove that $x_1, \ldots, x_6$ are pairwise distinct and satisfy the exact two-line incidence characterization of a generic four-line arrangement.

---

### 3. Section 5, Proposition 5.1: Printed Monodromy Matrix Tuple

- **Source location**: `main.tex`, Section 5, Proposition 5.1, lines 1562–1590 (`arXiv:2308.02379v1`).
- **Printed statement**: States that with respect to standard peripheral loops $\tilde{\gamma}_1 \cdots \tilde{\gamma}_6 = 1$, the monodromy tuple of $\mathcal{R}(\mathcal{L})$ is
  $$M_{\mathrm{print}} = \left(\begin{pmatrix}1&-2\\0&1\end{pmatrix}, \begin{pmatrix}1&0\\-2&1\end{pmatrix}, \begin{pmatrix}-1&-2\\2&3\end{pmatrix}, \begin{pmatrix}-1&-2\\2&3\end{pmatrix}, \begin{pmatrix}-3&-8\\2&5\end{pmatrix}, \begin{pmatrix}1&-2\\0&1\end{pmatrix}\right).$$
- **Note**: Because $\tilde{\gamma}_1 \cdots \tilde{\gamma}_6 = 1$ in $\pi_1(S, \tilde{p}_0)$, any monodromy tuple $(\tilde{g}_1, \ldots, \tilde{g}_6)$ must satisfy $\tilde{g}_1 \tilde{g}_2 \tilde{g}_3 \tilde{g}_4 \tilde{g}_5 \tilde{g}_6 = I_2$ as well as Hurwitz invariance under the dual braid relations of Remark 5.2, Eq. (12). For the printed tuple $M_{\mathrm{print}}$, the ordered product is
  $$\prod_{j=1}^6 M_{\mathrm{print}, j} = \begin{pmatrix}9 & 16 \\ -4 & -7\end{pmatrix} \neq I_2 \quad (\operatorname{char}(k) \neq 2),$$
  and $M_{\mathrm{print}}$ is not invariant under the third braid relation $\beta_3^{-1}(\beta_1\beta_2\beta_1)^2\beta_3$ of Eq. (12).
- **Counterexample and formalization**:
  - `Papers.arxiv_2308_02379.ellipticPrintedMat_prod_ne_one` and `Papers.arxiv_2308_02379.ellipticPrintedMat_not_braid_rel3` (`Papers/arxiv_2308_02379/EllipticFibrationExample.lean`) prove that the ordered product of $M_{\mathrm{print}}$ differs from $I_2$ and violates invariance under Eq. (12) over every field $k$ of characteristic $\neq 2$.
  - Evaluating the paper's braid words $\omega_1, \ldots, \omega_6$ (lines 1601–1603) via Theorem 4.6 on the parabolic cocycle basis $e'_0 = [(0,1,1,0)]$, $e'_1 = [(-1,-1,0,0)]$ of $H_{\mathbf{g}} / E_{\mathbf{g}}$ yields the unimodular $6$-tuple
    $$M_{\mathrm{rep}} = \left(\begin{pmatrix}1&-2\\0&1\end{pmatrix}, \begin{pmatrix}3&-2\\2&-1\end{pmatrix}, \begin{pmatrix}1&0\\2&1\end{pmatrix}, \begin{pmatrix}1&0\\2&1\end{pmatrix}, \begin{pmatrix}-1&-2\\2&3\end{pmatrix}, \begin{pmatrix}1&-2\\0&1\end{pmatrix}\right),$$
    which satisfies $\prod_{j=1}^6 M_{\mathrm{rep}, j} = I_2$ (`ellipticRadonMat_prod_eq_one`), acts irreducibly (`isSimpleTuple_ellipticRadonTuple`), and satisfies all three dual braid relations of Eq. (12) (`ellipticRadonTuple_hurwitz_dualRels`).

## Source & Attribution

- **Title**: *Monodromy of the Radon transform*
- **Author(s)**: Meirav Amram, Michael Dettweiler, Stefan Reiter
- **Copyright**: Copyright © 2023 Meirav Amram, Michael Dettweiler, Stefan Reiter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.02379 (`arXiv:2308.02379v1`); arXiv math.AG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, lemmas, remarks, theorems, and explicit geometric/group-theoretic examples of Amram, Dettweiler, and Reiter (`arXiv:2308.02379v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Projective Plane Incidence Geometry & $\mathbb{P}^1$-Bundle Trivialization (Sections 1–2)**:
   - Formalizes projective duality on $\mathbb{P}^2(k) = \mathbb{P}(k^3)$ and $\tilde{\mathbb{P}}^2(k)$, the incidence variety $H = \{(x, \tilde{x}) \in \mathbb{P}^2(k) \times \tilde{\mathbb{P}}^2(k) \mid x \in L_{\tilde{x}}\}$, canonical projections $p_1, p_2$, the pencil $\mathbf{L}_{p_0}$, the globally regular $\mathbb{P}^1$-bundle isomorphism $\Lambda : \mathbf{L}_{p_0} \setminus p_2^{-1}(\tilde{y}_s) \xrightarrow{\sim} \mathbb{P}^1(k) \times k$ of Eq. (2), and the $p_0$-section at $\infty$.
   - Formalizes the four-line arrangement $C = \bigcup_{i=1}^4 L_{\tilde{x}_i}$ of Section 5 (the elliptic fibration four-line arrangement) and proves pairwise distinctness and exact two-line incidence of its six intersection singularities $x_1, \ldots, x_6$ over any field of characteristic $\notin \{2, 3\}$.
2. **Perverse Sheaves with Property `P` & Simplicity of $\mathcal{R}(K)$ (Section 1)**:
   - Formalizes hypercohomological vanishing $\mathcal{K}^i = 0$ for $i \neq 0$ (`HasPropertyP`, Definition 1.2), reduced perverse objects admitting no nontrivial constant subobject (`IsReducedPerverse`, Kiehl–Weissauer p. 211), the exact-sequence vanishing criterion combining Artin vanishing on $\mathbb{A}^2$ with trivial local monodromy along $L$ (Remark 1.3), and perversity and simplicity of $\mathcal{R}(K)$ for simple objects with property `P` (Proposition 1.4).
   - Instantiates both positive and negative cases explicitly in `ModuleCat ℚ` on the Section 5 four-line arrangement (Proposition 5.1) and Theorem 5.3 / Remark 5.4(1).
3. **Braid Cocycles & Algorithmic Radon Monodromy (Sections 2–4)**:
   - Formalizes braid word evaluation in `TauCeti.BraidGroup r`, the sequential ambient linear and block-matrix operators $M(\mathbf{g}, \omega)$ acting on $W_{\mathbf{g}} = H_{\mathbf{g}} / E_{\mathbf{g}}$ (Proposition 3.1), the Ogg–Shafarevich stalk dimension formula $\dim W_{\mathbf{g}} = n(r-2) - \sum_{i=1}^r \dim V^{g_i}$ (Proposition 4.1), the parabolic cohomology evaluation isomorphism $H^1_{\mathrm{par}}(\Pi_r, V) \xrightarrow{\sim} W_{\mathbf{g}}$ (Lemmas 4.4–4.5), and the algorithmic Radon monodromy theorem (Theorem 4.6).
4. **Elliptic Fibration Four-Line Arrangement & Iterated Radon Splitting (Section 5, Proposition 5.1 & Remark 5.2)**:
   - Computes the rank-$2$ Radon monodromy tuple for $\mathbf{g} = (-1,-1,-1,-1)$ along the four-line arrangement over any field of characteristic $\neq 2$, proves irreducibility (Proposition 5.1), verifies Hurwitz invariance under the dual braid relations of Eq. (12), and proves that the rank-$2$ iterated Radon transform decomposes as a $1 \oplus 1$ direct sum into trivial and quadratic summands (Remark 5.2).
5. **Classical Zariski Pair of Six-Cuspidal Plane Sextics (Section 5, Theorem 5.3 & Remark 5.4)**:
   - For the six-cuspidal sextic $C$ with cusps on a conic and $\mathbf{g} = (\zeta_6, \ldots, \zeta_6)$, proves the $3 \oplus 1$ splitting of $\mathcal{R}(\mathcal{L})$ (failure of property `P`, Remark 5.4(1)), irreducibility of the $3$-dimensional summand, and that the monodromy group is finite solvable of order $648$ in characteristic zero.
   - For the six-cuspidal sextic $C'$ with cusps not on a conic, constructs reduction modulo $(2\zeta_6 - 1)$ onto $\mathrm{Sp}_4(\mathbb{F}_3)$ via symplectic transvection generation, identifies the kernel with the central scalar subgroup $C_3 = \{1, \zeta_6^2 I_4, \zeta_6^4 I_4\}$, and proves the isomorphism $G' \simeq^* C_3 \times \mathrm{Sp}_4(3)$ of order $155520$ in characteristic zero, instantiated over $\mathbb{C}$ at $\zeta_6 = \exp(2\pi i / 6)$.

*Scope note*: Foundational sheaf-theoretic results cited from Brylinski (1986), Kiehl–Weissauer (2001), Dimca (1992, 2004), and Lee–Rudolph / Artal Bartolo et al. (Radon inversion, Lefschetz sequences, Artin vanishing, and topological extraction of braid monodromy words from plane curve wiring diagrams) are formalized at their cohomological and group-theoretic interfaces rather than re-proving six-functor constructible sheaf theory or real braid-isotopy topology from scratch. All declarations in `Papers.arxiv_2308_02379` are proved unconditionally under standard Lean axioms.

## Module Structure

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1–2 (Eq. (2)), Section 5 (four-line arrangement) | `Papers/arxiv_2308_02379/ProjectiveIncidence.lean` | `dualLine`, `dualPencilLine`, `IncidenceVariety`, `pencilSubvariety`, `pencilOpen`, `pencilAffineIso`, `ellipticArrangementSingPts` |
| Section 1 (Def. 1.2, Rem. 1.3, Prop. 1.4) | `Papers/arxiv_2308_02379/PerversePropertyP.lean` | `HasPropertyP`, `IsReducedPerverse`, `hasPropertyP_of_vanishing_criterion`, `isZero_radon_ne_zero_of_hasPropertyP`, `simple_radon_of_simple_hasPropertyP` |
| Sections 2–4 (Prop. 3.1, Prop. 4.1, Lem. 4.5, Thm. 4.6) | `Papers/arxiv_2308_02379/BraidCocycleMonodromy.lean` | `evalBraidWord`, `ambientBraidWordMap`, `parabolicBraidWordEquiv`, `finrank_radonStalk_of_isSimpleTuple`, `radonEvalIso`, `radonMonodromyTuple_apply_mk_of_word` |
| Section 5 (four-line arrangement), Prop. 5.1 | `Papers/arxiv_2308_02379/EllipticFibrationExample.lean` | `ellipticSeedTuple`, `ellipticQuotientBasis`, `ellipticBraidWords`, `ellipticRadonMat`, `ellipticRadonTuple_matrix`, `isSimpleTuple_ellipticRadonTuple` |
| Section 5 (four-line arrangement), Rem. 5.2 (Eq. (12)) | `Papers/arxiv_2308_02379/EllipticIteratedRadon.lean` | `dualBraidRel1`, `dualBraidRel2`, `dualBraidRel3`, `ellipticRadonTuple_hurwitz_dualRels`, `iteratedEllipticRadonTuple`, `not_isSimpleTuple_iteratedEllipticRadon` |
| Section 5, Theorem 5.3 (part 1) & Rem. 5.4(1) | `Papers/arxiv_2308_02379/ZariskiPairConic.lean` | `CyclotomicSixInt`, `zariskiSeedTuple`, `zariskiConicBraidWords`, `zariskiConicMat`, `zariskiTrivSummand`, `zariskiIrrSummand`, `zariskiConic_irrSummand_irreducible` |
| Section 5, Theorem 5.3 (part 1, group order) | `Papers/arxiv_2308_02379/ZariskiPairConicGroup.lean` | `zariskiConicMonodromyGroup`, `zariskiConicMonodromyGroup_isSolvable`, `zariskiConicMonodromyGroup_natCard`, `zariskiConic_complex_theorem` |
| Section 5, Theorem 5.3 (part 2, $\mathrm{Sp}_4(3)$) | `Papers/arxiv_2308_02379/ZariskiPairNonConic.lean` | `NonConicCyclotomicSixInt`, `zariskiNonConicBraidWords`, `zariskiNonConicMat`, `zariskiNonConicReduceSp4`, `zariskiNonConicReduceSp4_surjective` |
| Section 5, Theorem 5.3 (part 2, $C_3 \times \mathrm{Sp}_4(3)$) | `Papers/arxiv_2308_02379/ZariskiPairNonConicGroup.lean` | `zariskiNonConicCentralScalar`, `zariskiNonConicMonodromyGroupIso`, `zariskiNonConicMonodromyGroup_natCard`, `zariskiNonConic_complex_theorem` |
| Umbrella module | `Papers/arxiv_2308_02379.lean` | Publicly re-exports all nine modules above |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2308_02379
```

See `## Formalization Notes` for three minor typographical/characteristic discrepancies noted during formalization (Equation (2) $\mathbb{P}^1$-bundle projection coordinates, characteristic-$3$ degeneracy in the Section 5 four-line arrangement, and matrix entries in Proposition 5.1).
