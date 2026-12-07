# Bergman Kernels of Two Dimensional Monomial Polyhedra (`arXiv:2303.14268v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rasha Almughrabi's paper *Bergman Kernels of Two Dimensional Monomial Polyhedra* (`arXiv:2303.14268v1`, compiled source `paperv3.tex`, figure `twodom.JPG`).

## Source & Attribution

- **Title**: *Bergman Kernels of Two Dimensional Monomial Polyhedra*
- **Author(s)**: Rasha Almughrabi
- **Copyright**: Copyright © 2023 Rasha Almughrabi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.14268 (`arXiv:2303.14268`, formalized version `arXiv:2303.14268v1`); arXiv math.CV
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All original definitions, intermediate matrix and complex-analytic lemmas (Lemmas 1–2), propositions (Propositions 1–2), main theorems (Theorems 1–2), and worked examples (Examples 1–2) from `paperv3.tex` are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems. Cited external Theorem 3 (Bender–Chakrabarti–Edholm–Mainkar 2022, Theorem 3.12) is intentionally bypassed rather than formalized as a standalone Lean theorem: the two-dimensional quotient reduction is proved directly via the punctured biholomorphism `monomialMap (hermiteL A)` between $\mathcal{U} \setminus \{z_1 z_2 = 0\}$ and the punctured quotient model `quotientModelDomain k₁ k₂ \ {w | w 0 = 0}`, together with $L^2$-removability of complex coordinate hyperplanes and Bell's transformation formula for holomorphic covering quotients.

Three minor mathematical discrepancies in `paperv3.tex` (the $0$- vs $1$-based $\mathbb{N}$ indexing convention, the $k_2 = 0$ boundary of Proposition 2, and unpunctured domain claims for $\phi_C$, $\phi_A$, and $\phi_{L^{-1}}$) are repaired in the formalized statements and proofs and accompanied by explicit counterexamples in `Papers.arxiv_2303_14268.Examples`; see [Formalization Notes](#formalization-notes).

## Canonical Mathematical Setting & Upstream Library Modules

- **Ambient space & measure**: `EuclideanSpace ℂ (Fin 2)` (`PiLp 2 (fun _ : Fin 2 ↦ ℂ)`) equipped with `piLpMeasure2 := Complex.piLpMeasure (fun _ : Fin 2 ↦ (volume : Measure ℂ))`.
- **Canonical Bergman kernel & Reinhardt foundations**:
  - `PaperLib.Analysis.SeveralComplexVariables.Reinhardt` (`Complex.IsReinhardt`, `Complex.isReinhardt_iff`)
  - `PaperLib.Geometry.BoundedSymmetricDomain.BergmanKernel` (`Complex.bergmanKernel`, `Complex.piLpMeasure`, `Complex.re_bergmanKernel_self_pos`)
  - `PaperLib.Analysis.SeveralComplexVariables.BergmanTransformation` (biholomorphic transformation law `Complex.bergmanKernel_of_isBiholomorphicOn` and Bell's covering-quotient formula `Complex.bergmanKernel_of_coveringQuotient`)
  - `PaperLib.Analysis.SeveralComplexVariables.BergmanRemovability` ($L^2$-removability of complex hyperplanes and invariance `Complex.bergmanKernel_sdiff_hyperplane`, `Complex.bergmanKernel_sdiff_iUnion_hyperplanes`)
  - `PaperLib.Analysis.SeveralComplexVariables.PuncturedPolydiscKernel` (unit polydisc and partially punctured polydisc Bergman kernels `Complex.bergmanKernel_piLpUnitPolydisc`, `Complex.bergmanKernel_piLpPuncturedPolydisc`)

## Module & Source Correspondence (`Papers.arxiv_2303_14268`)

| Module | Source items (`paperv3.tex`) | Key Lean declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Definition 1 and Eq. (1), Reinhardt shadow, $\det B \neq 0$, row swap, `A` (Eq. (3)), $D_k(r)$ (Eq. (5)), Lemma 1 (Eq. (6)), `N(P,\gamma)` (Eq. (7)), `R` (Eq. (8)), `g(t_1,t_2)`, $\mathcal{H}(k_1,-k_2)$ | `monomialPolyhedron`, `IsMonomialPolyhedron`, `reinhardtShadow`, `isReinhardt_monomialPolyhedron`, `det_ne_zero_of_isBounded_monomialPolyhedron`, `reducedMatrix`, `polyDegCoeff`, `lemma1_event`, `exponentShift`, `monomialPolyNumerator`, `generalizedHartogsTriangle` |
| `MatrixDecomposition.lean` | Section 2 Lemma 2, Proposition 1 (Eq. (11)) | `gcd_mulVec_of_det_eq_one`, `existsUnique_hermiteDecomposition`, `hermiteL`, `hermiteQuotH`, `hermiteH` |
| `HartogsTriangle.lean` | Section 3 Proposition 2, covering branches (Eqs. (15)–(19)) | `quotientModelDomain`, `quotientModelMap`, `quotientBranch`, `det_fderiv_quotientModelMap`, `det_fderiv_quotientBranch`, `bergmanKernel_generalizedHartogsTriangle`, `bergmanKernel_quotientModelDomain` |
| `MonomialPolyhedron.lean` | Section 4 & Theorems 1–2 (Eqs. (4), (9), (10)) | `monomialMap`, `isBiholomorphicOn_monomialMap_hermiteL`, `monomialPolyNumerator_support_range2`, `monomialPolyNumerator_support_range1`, `hasSum_monomialPolyNumerator`, `bergmanKernel_monomialPolyhedron_eq`, `bergmanKernel_monomialPolyhedron_of_det_ne_zero`, `bergmanKernel_isMonomialPolyhedron` |
| `Examples.lean` | Section 1.1 Example 1, Example 2, Fig. 1 (`twodom.JPG`), errata witnesses | `example1Domain`, `example1Poly`, `example1_bergmanKernel`, `example2Domain`, `example2Poly`, `example2_bergmanKernel`, `counterexample_nat_positive_bidisc`, `counterexample_hartogsTriangle_one_zero`, `counterexample_phiC_not_into_example1` |

## Formalization Notes

All references below are to the compiled source `paperv3.tex` (`arXiv:2303.14268v1`) of Rasha Almughrabi, *Bergman Kernels of Two Dimensional Monomial Polyhedra*. Each substantive discrepancy is verified by an explicit counterexample theorem in `Papers.arxiv_2303_14268.Examples` proved under standard Lean axioms.

### 1. Convention for $\mathbb{N}$ ($0$-based vs. $1$-based indexing)

- **Location**: `paperv3.tex:234` vs. `paperv3.tex:248, 254–255, 450, 465, 468, 642, 753, 813, 895, 927` and Examples 1–2 (`paperv3.tex:140–143, 161`).
- **Discrepancy**: Line 234 states *"(In this paper, $\mathbb{N}$ is the set of positive integers)"*. However, Theorem 2 (line 248) sums over $\gamma \in \mathbb{N}^2$ while asserting the bounds $0 \le \gamma_1 \le 2a_1^2 + 2a_2^2 - 2$ and $0 \le \gamma_2 \le 2a_1^1 + 2a_2^1 - 2$ (Eq. (9), lines 254–255); Example 1 contains terms with $\gamma_1 = 0$ ($7t_2^5$, $6t_2^6$) and $\gamma_2 = 0$ ($8t_1^6$, $10t_1^7$, $6t_1^8$); Example 2 contains $t_2^8$ ($\gamma_1 = 0$); Proposition 2 (lines 465, 468) sums over $\beta \in \mathbb{N}^2$ with $0 \le \beta_1, \beta_2$; and Proposition 1 (line 450) partitions $\mathbb{N}$ into intervals $[n\det A, (n+1)\det A)$ including $h = 0$ (which occurs whenever $\det A = 1$, e.g., the bidisc $B = I_2$).
- **Counterexample**: `Papers.arxiv_2303_14268.counterexample_nat_positive_bidisc` shows that on the open unit bidisc `monomialPolyhedron (1 : Matrix (Fin 2) (Fin 2) ℤ) = Complex.piLpUnitPolydisc 2`, the Bergman kernel at $(0, 0)$ is $\pi^{-2} \neq 0$, whereas restricting the Theorem 2 sum to $\gamma_1, \gamma_2 \ge 1$ yields $0$ at $(0, 0)$.
- **Formalization repair**: All formalized numerator sums (`monomialPolyNumerator`, `hasSum_monomialPolyNumerator`, `bergmanKernel_quotientModelDomain`, and `bergmanKernel_monomialPolyhedron_eq`) use standard $0$-based natural numbers $\mathbb{N} = \{0, 1, 2, \dots\}$.

### 2. Boundary case $k_2 = 0$ in Proposition 2

- **Location**: `paperv3.tex:457, 462–469, 485, 745–755`.
- **Discrepancy**: Proposition 2 (line 463) opens with *"Let $k_1, k_2$ be positive integers such that $\gcd(k_1, k_2) = 1$ and $0 \le k_2 < k_1$"*, mixing positivity of $k_2$ with $0 \le k_2$, and Section 4 (line 747) invokes Proposition 2 with $k_1 = \det(A)$ and $k_2 = h \in \{0, \dots, \det(A) - 1\}$. When $k_2 = 0$ (which occurs whenever $\det(A) = 1$, including the unit bidisc $B = I_2$), the defining condition $|z_1|^{k_1} < |z_2|^{0} < 1$ (`paperv3.tex:457`) makes $\mathcal{H}(k_1, 0) = \emptyset$, whereas the actual quotient image $\phi_H(\mathbb{D} \times \mathbb{D}^*)$ (`paperv3.tex:485, 743`) is the partially punctured bidisc $\mathbb{D} \times \mathbb{D}^* = \{(z_1, z_2) \in \mathbb{C}^2 : |z_1| < 1 \text{ and } 0 < |z_2| < 1\}$, on which the stated formula holds.
- **Counterexample**: `Papers.arxiv_2303_14268.counterexample_hartogsTriangle_one_zero` shows that for $k_1 = 1, k_2 = 0$, `generalizedHartogsTriangle 1 0 = ∅` (so its Bergman kernel is identically $0$), whereas `quotientModelDomain 1 0 = Complex.piLpPuncturedPolydisc {1}` contains $p_0 = (0, 1/2)$ with Bergman kernel $16 / (9\pi^2) \neq 0$, matching `bergmanKernel_quotientModelDomain`.
- **Formalization repair**: `bergmanKernel_generalizedHartogsTriangle` formalizes Proposition 2 for $0 < k_1$ and $0 < k_2$, while `bergmanKernel_quotientModelDomain` proves the formula on the unified quotient model `quotientModelDomain k₁ k₂ = {z | ‖z 0‖^k₁ < ‖z 1‖^k₂ ∧ 0 < ‖z 1‖ < 1}` for all $k_1 > 0$ and $k_2 \ge 0$ with $\gcd(k_1, k_2) = 1$, covering $h = 0$ uniformly in Theorem 1.

### 3. Domain of the quotient maps $\phi_C$, $\phi_A$, $\phi_{L^{-1}}$ and quotation of Bender et al.

- **Location**: `paperv3.tex:658–672, 735–745, 762–764`.
- **Discrepancy**:
  1. Lines 735–745 state that $\phi_C : \mathbb{D} \times \mathbb{D}^* \to \mathcal{U}$, $\phi_A : \mathbb{D} \times \mathbb{D}^* \to \mathcal{U}$, and $\phi_{L^{-1}} : \phi_H(\mathbb{D} \times \mathbb{D}^*) \to \mathcal{U}$ map into $\mathcal{U}$ for every bounded 2D monomial polyhedron. However, whenever both entries of a column of $C = \mathrm{adj}(B)$ are strictly positive (i.e., both columns of $B$ have a negative off-diagonal entry, as in Examples 1 and 2), $\phi_C(0, w_2) = (0, 0) \notin \mathcal{U}$ for $(0, w_2) \in \mathbb{D} \times \mathbb{D}^*$ (in Theorem 3.12 of Bender–Chakrabarti–Edholm–Mainkar, *Canad. J. Math.* 74(3), 2022, the punctured index set $L(B)$ is $\{1, 2\}$, giving $\mathbb{D}^* \times \mathbb{D}^*$ rather than $\mathbb{D} \times \mathbb{D}^*$, and $\phi_C$ maps $\mathbb{D}^* \times \mathbb{D}^*$ onto $\mathcal{U}^* = \mathcal{U} \setminus \{z_1 z_2 = 0\}$). Similarly, $\phi_{L^{-1}}$ is biholomorphic between $\phi_H(\mathbb{D}^* \times \mathbb{D}^*) = \phi_H(\mathbb{D} \times \mathbb{D}^*) \setminus \{w_1 = 0\}$ and $\mathcal{U} \setminus \{z_1 z_2 = 0\}$, rather than all of $\mathcal{U}$.
  2. In quoting Bender et al. (Theorem 3, `paperv3.tex:669, 671`), the automorphism formula prints $\sigma_v(z) = \exp(2\pi i C^{-1}) \odot v$ instead of $\exp(2\pi i C^{-1} v) \odot z$, and line 671 writes $\det(C)$ rather than $|\det(C)|$ (though $\det(C) = \det(B) > 0$ under the section's standing assumption).
- **Counterexample**: `Papers.arxiv_2303_14268.counterexample_phiC_not_into_example1` shows that for Example 1 ($B = \begin{bsmallmatrix} 4 & -1 \\ -1 & 3 \end{bsmallmatrix}$), $p = (0, 1/2) \in \mathbb{D} \times \mathbb{D}^*$ satisfies $\phi_C(p) = (0, 0) \notin \mathcal{U}$.
- **Formalization repair**: `MonomialPolyhedron.lean` establishes directly that `monomialMap (hermiteL A)` is a biholomorphism between the punctured domains $\mathcal{U} \setminus \{z \mid z_0 = 0 \vee z_1 = 0\}$ and `quotientModelDomain k₁ k₂ \ {w | w 0 = 0}` (`isBiholomorphicOn_monomialMap_hermiteL`), applies `Complex.bergmanKernel_of_isBiholomorphicOn` together with hyperplane $L^2$-removability (`Complex.bergmanKernel_sdiff_iUnion_hyperplanes`, `Complex.bergmanKernel_sdiff_hyperplane`), and extends to all $(z, w) \in \mathcal{U} \times \mathcal{U}$ by continuity (`bergmanKernel_monomialPolyhedron_eq`).

### 4. Minor Typographical Notes in `paperv3.tex`

- `paperv3.tex:161` (Example 2): writes $K_{\mathcal{U}}(p, q)$ instead of $K_{\mathcal{V}}(z, w)$ (the algebraic kernel expression itself is exact).
- `paperv3.tex:510, 524`: omits the branch index $j$ in $\det \Phi'(q_1, q_2)$ and $\overline{\det \Phi'(q)}$.
- `paperv3.tex:563`: writes that $h_{\alpha_1, \alpha_2}$ depends on $\zeta, k_2$ and $j$ (the summed coefficients depend on $k_1, k_2, \zeta$, not on the summation index $j$).
- `paperv3.tex:606`: writes $= K_{\mathcal{H}(k_1,-k_2)}(p_1 p_2^{k_2}, p_2^{k_1}, q_1, q_2)$ at the end of the derivation of $K_{\mathcal{H}(k_1,-k_2)}(\phi(p), q)$.
- `paperv3.tex:745`: writes *"with $H = A$ using Proposition 2"* instead of applying Proposition 2 with $k_1 = \det(A), k_2 = h$ to $\phi_H$.
- `paperv3.tex:753`: writes $K_{\phi(\mathbb{D} \times \mathbb{D}^*)}$ (missing subscript $H$) and uses $u_1^{\beta_1} u_2^{\beta_2}$ in the numerator with $u_j = z_j \overline{w_j}$.
