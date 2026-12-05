# On Riemann Type Relations for Theta Functions on Bounded Symmetric Domains of Type $\mathrm{I}$

Formalization in Lean 4 of Atsuhira Nagano, *On Riemann type relations for theta functions on bounded symmetric domains of type $I$*, `arXiv:2301.09243` (DOI: `10.1016/j.laa.2023.05.003`).

## Formalization Notes

Source: Atsuhira Nagano, *On Riemann type relations for theta functions on bounded symmetric domains of type $I$*, `arXiv:2301.09243` (DOI: `10.1016/j.laa.2023.05.003`), compiled TeX `main.tex` (lines 1–1633).

The notes below record five statement discrepancies identified during formalization in Lean 4, together with the compiling counterexamples on genuine carriers and the sharp amended statements proved in `Papers/arxiv_2301_09243/`.

---

### 1. Dual Scaling $\widehat{B}$ in Lemma 1.1 (lines 359–366, 463–506)

- **Compiled source statement**: For an imaginary quadratic field $K = \mathbb{Q}(\sqrt{-d})$ ($d > 0$ squarefree) with ring of integers $\mathfrak{O}_K = \mathbb{Z} + \delta \mathbb{Z}$ ($\delta = \sqrt{-d}$ if $-d \not\equiv 1 \pmod{4}$ and $\delta = \frac{1+\sqrt{-d}}{2}$ if $-d \equiv 1 \pmod{4}$), the source defines
  $$\widehat{B} = \begin{cases} B & (-d \not\equiv 1 \pmod{4}), \\ 2B & (-d \equiv 1 \pmod{4}), \end{cases}$$
  and states in Lemma 1.1 that for $M \in \mathrm{Mat}(g, h; K)$ and $T \in \mathrm{GL}_h(K)$,
  $$\mathrm{Re}\,\mathrm{Tr}({}^t\overline{M}\,\widehat{B}) \in \mathbb{Z} \quad \forall B \in \mathrm{Mat}(g, h; \mathfrak{O}_K) T^{-1} \iff M \in \mathrm{Mat}(g, h; \mathfrak{O}_K)\,{}^t\overline{T}.$$
- **Note**: Writing $S = M({}^t\overline{T})^{-1} = (s_{ab})$ and $B = \ell E_{ab} T^{-1}$ ($\ell \in \mathfrak{O}_K$), the trace $\mathrm{Re}\,\mathrm{Tr}({}^t\overline{M}\,\widehat{B})$ evaluates to $\mathrm{Re}(\ell \overline{s_{ab}})$ (or $2\,\mathrm{Re}(\ell \overline{s_{ab}})$ when $-d \equiv 1 \pmod{4}$), which places $s_{ab}$ in the inverse different $\mathfrak{D}_{K/\mathbb{Q}}^{-1} = (\sqrt{-d})^{-1} \mathfrak{O}_K$ rather than $\mathfrak{O}_K$. The literal statement holds when $d = 1$ (`lemRingInt_literal_one`, since $\sqrt{-1} \in \mathbb{Z}[\sqrt{-1}]^\times$), whereas for every $d > 1$ the condition $\mathrm{Re}\,\mathrm{Tr}({}^t\overline{M}\,\widehat{B}) \in \mathbb{Z}$ holds iff $M \in (\sqrt{-d})^{-1}\mathrm{Mat}(g, h; \mathfrak{O}_K)\,{}^t\overline{T}$ (`lemRingInt_hatMat_iff`).
- **Lean counterexamples (`Papers/arxiv_2301_09243/ImaginaryQuadratic.lean`)**:
  - `not_lemRingInt_literal_two`: at $d = 2$ ($-d \not\equiv 1 \pmod{4}$), $g = h = 1$, $T = (1)$, and $M = (\sqrt{-2}/2)$, $\mathrm{Re}\,\mathrm{Tr}(M^H \widehat{B}) \in \mathbb{Z}$ for all $B \in \mathrm{Mat}(1, 1; \mathfrak{O}_K) T^{-1}$, yet $M \notin \mathrm{Mat}(1, 1; \mathfrak{O}_K)\,{}^t\overline{T}$.
  - `not_lemRingInt_literal_three`: at $d = 3$ ($-d \equiv 1 \pmod{4}$), $g = h = 1$, $T = (1)$, and $M = (\sqrt{-3}/3)$, $\mathrm{Re}\,\mathrm{Tr}(M^H \widehat{B}) \in \mathbb{Z}$ for all $B \in \mathrm{Mat}(1, 1; \mathfrak{O}_K) T^{-1}$, yet $M \notin \mathrm{Mat}(1, 1; \mathfrak{O}_K)\,{}^t\overline{T}$.
- **Sharp amended statement (`Papers/arxiv_2301_09243/ImaginaryQuadratic.lean`)**: Replacing $\widehat{B}$ by $\widetilde{B} \coloneqq (\sqrt{-d})^{-1}\widehat{B}$ (`tildeMat d B`) gives the exact equivalence
  $$\mathrm{Re}\,\mathrm{Tr}({}^t\overline{M}\,\widetilde{B}) \in \mathbb{Z} \quad \forall B \in \mathrm{Mat}(g, h; \mathfrak{O}_K) T^{-1} \iff M \in \mathrm{Mat}(g, h; \mathfrak{O}_K)\,{}^t\overline{T}$$
  for every positive squarefree $d$ (`lemRingInt_repaired`).

---

### 2. Dual Scaling in Theorem 1.1 (eq. (1.3), lines 372–395)

- **Compiled source statement**: Theorem 1.1 states the Riemann-type theta relation
  $$\Theta^{Q}\begin{bmatrix} A_0\,{}^t\overline{T}^{-1} \\ B_0 T \end{bmatrix}(W) = \frac{1}{{}^\sharp G_2} \sum_{B \in G_2} \sum_{A \in G_1} \exp\bigl(-2\pi\sqrt{-1}\,\mathrm{Re}\,\mathrm{Tr}({}^t\overline{A_0}\,\widehat{B})\bigr)\,\Theta^P\begin{bmatrix} A_0 + A \\ B_0 + \widehat{B} \end{bmatrix}(W)$$
  for an arbitrary imaginary quadratic field $K$, $T \in \mathrm{GL}_h(K)$, positive-definite Hermitian $P$, $Q = {}^t\overline{T} P T$, and $W \in \mathbb{H}_{\mathrm{I}}^{(g)}$.
- **Note**: Because Lemma 1.1 requires $\widetilde{B} = (\sqrt{-d})^{-1}\widehat{B}$ when $d > 1$, using $\widehat{B}$ in eq. (1.3) fails to define a character of $G_2$ in general and filters the sum over $M$ to $(\sqrt{-d})^{-1}\mathrm{Mat}(g, h; \mathfrak{O}_K)\,{}^t\overline{T}$ rather than $\mathrm{Mat}(g, h; \mathfrak{O}_K)\,{}^t\overline{T}$. When $d = 1$ ($K = \mathbb{Q}(\sqrt{-1})$), multiplication by $\sqrt{-1} \in \mathbb{Z}[\sqrt{-1}]^\times$ permutes $G_2$ and recovers the literal formula (`hermitianThetaChar_riemannRel_literal_one`).
- **Lean counterexample (`Papers/arxiv_2301_09243/RiemannRelation.lean`)**:
  - `not_hermitianThetaChar_riemannRel_literal_two`: at $d = 2$ ($K = \mathbb{Q}(\sqrt{-2})$), $g = h = 1$, $T = (2)$, $P = (1)$, $A_0 = B_0 = (0)$, and $W = i I_1 \in \mathbb{H}_{\mathrm{I}}^{(1)}$, the left-hand side of literal eq. (1.3) equals $\Theta(4 i I_1)$ whereas the right-hand side equals $\Theta(2 i I_1)$, which are distinct by strict radial monotonicity (`re_hermitianThetaVec_zero_zero_ofReal_smul_I_smul_one_strictAnti`).
- **Sharp amended statement (`Papers/arxiv_2301_09243/RiemannRelation.lean`)**: Replacing $\widehat{B}$ by $\widetilde{B} = (\sqrt{-d})^{-1}\widehat{B}$ (`tildeMat d B`) establishes the identity for every positive squarefree $d$ (`hermitianThetaChar_riemannRel_repaired`). Moreover, whenever $T^{-1} \in \mathrm{Mat}(h, h; \mathfrak{O}_K)$, the group $G_2$ is trivial and both versions coincide (`hermitianThetaChar_riemannRel_of_inv_mem_intMat`).

---

### 3. Coefficient Field $\mathbb{C}$ vs $\mathbb{Q}$ in Theorem 1.2 (lines 640–652, 696–710)

- **Compiled source statement**: Theorem 1.2 states that for any imaginary quadratic field $K$, positive-definite symmetric rational matrix $P \in \mathrm{Mat}(h, h; \mathbb{Q})$, and arbitrary characteristics $A_0, B_0 \in \mathrm{Mat}(g, h; K)$, $\Theta^P\begin{bmatrix} A_0 \\ B_0 \end{bmatrix}(W)$ is expressed as a homogeneous polynomial of degree $h$ over $\mathbb{Q}$ in $\Theta\begin{bmatrix} a \\ b \end{bmatrix}(\lambda_j W)$ ($\lambda_j \in \mathbb{Q}_{> 0}$).
- **Note**: In the inductive application of Theorem 1.1 (lines 696–710), each summand is weighted by the $G_2$-character factor $\exp\bigl(-2\pi\sqrt{-1}\,\mathrm{Re}\,\mathrm{Tr}({}^t\overline{A_0}\,\widetilde{B})\bigr)$. When $A_0 = 0$, every character factor equals $1$ and the homogeneous polynomial coefficients lie strictly in $\mathbb{Q}$; however, for general $A_0 \ne 0$, the character factor is a nontrivial root of unity in $\mathbb{C} \setminus \mathbb{R}$.
- **Lean counterexample (`Papers/arxiv_2301_09243/RationalForm.lean`)**:
  - `not_rat_phase_general_left_char`: at $d = 1$ ($K = \mathbb{Q}(\sqrt{-1})$), $g = 1$, $h = 2$, $P = \begin{pmatrix} 1 & 1/3 \\ 1/3 & 1 \end{pmatrix}$, and $A_0 = (1/3, 0)$, the nontrivial $G_2$ element $B' = (0, -i) T^{-1}$ carries the character phase $\exp(-2\pi i / 9)$, whose imaginary part $-\sin(2\pi/9)$ is nonzero, so the coefficient does not lie in $\mathbb{R}$ (and hence not in $\mathbb{Q}$).
- **Sharp amended statements (`Papers/arxiv_2301_09243/RationalForm.lean`)**:
  - `hermitianThetaChar_ratPosDef_eq_mvPolynomial_complex` proves that for arbitrary $A_0, B_0 \in \mathrm{Mat}(g, h; K)$, $\Theta^P\begin{bmatrix} A_0 \\ B_0 \end{bmatrix}(W)$ is a homogeneous polynomial of degree $h$ with coefficients in $\mathbb{C}$ (`MvPolynomial (Fin m) ℂ`).
  - `hermitianThetaChar_ratPosDef_zero_left_eq_mvPolynomial_rat` proves that when $A_0 = 0$ (for arbitrary $B_0 \in \mathrm{Mat}(g, h; K)$), the homogeneous polynomial of degree $h$ has coefficients strictly in $\mathbb{Q}$ (`MvPolynomial (Fin m) ℚ`).

---

### 4. Characteristic and Phase Factors in Matsumoto's Relation (eq. (2.2), lines 769–776)

- **Compiled source statement**: In Section 2 (lines 768–790), Matsumoto's relation (eq. (2.2) in the compiled TeX, with $K = \mathbb{Q}(\sqrt{-1})$, $P = Q = I_2$, $T = \frac{1 - \sqrt{-1}}{2}\bigl(\begin{smallmatrix} 1 & 1 \\ 1 & -1 \end{smallmatrix}\bigr)$, $A_0 = (a_1 + a_2, a_1 - a_2)$, and $B_0 = (b_1 + b_2, b_1 - b_2)$) states
  $$2^g \widecheck{\Theta}\begin{bmatrix} a_1 + a_2 \\ b_1 + b_2 \end{bmatrix}(W)\,\widecheck{\Theta}\begin{bmatrix} a_1 - a_2 \\ b_1 - b_2 \end{bmatrix}(W) = \sum_{e, f \in (\frac{1}{1+\sqrt{-1}}\mathfrak{O}_K/\mathfrak{O}_K)^g} \exp\bigl(2\pi\sqrt{-1}\,\mathrm{Re}((1+\sqrt{-1})\,{}^t(b_1+b_2)\overline{f})\bigr)\,\widecheck{\Theta}\begin{bmatrix} e + (1+\sqrt{-1})a_1 \\ f + (1+\sqrt{-1})b_1 \end{bmatrix}(W)\,\widecheck{\Theta}\begin{bmatrix} e + (1+\sqrt{-1})a_2 \\ f + (1+\sqrt{-1})b_2 \end{bmatrix}(W).$$
- **Note**: With $T = \frac{1 - i}{2}\bigl(\begin{smallmatrix} 1 & 1 \\ 1 & -1 \end{smallmatrix}\bigr)$, one has ${}^t\overline{T}^{-1} = T = \frac{1 - i}{2}\bigl(\begin{smallmatrix} 1 & 1 \\ 1 & -1 \end{smallmatrix}\bigr)$, so $A_0\,{}^t\overline{T}^{-1} = ((1 - i)a_1, (1 - i)a_2)$ and $B_0 T = ((1 - i)b_1, (1 - i)b_2)$ carry the factor $1 - i$ rather than $1$. On the right-hand side, $A_0 = (a_1 + a_2, a_1 - a_2)$ and $B_0 = (b_1 + b_2, b_1 - b_2)$ do not carry a factor of $1 + i$, and converting between $\Theta$ and $\widecheck{\Theta}$ via Remark 1.2 combines the Riemann-relation character phase with the characteristic-shift exponential factors to give $\exp(4\pi i\,\mathrm{Re}({}^t\overline{e}(f + b_1)))$ rather than $\exp(2\pi i\,\mathrm{Re}((1 + i)\,{}^t(b_1 + b_2)\overline{f}))$.
- **Lean counterexample (`Papers/arxiv_2301_09243/MatsumotoRelation.lean`)**:
  - `not_matsumotoTheta_rel_literal`: at $g = 1$, $a_1 = a_2 = b_2 = 0$, $b_1 = (1/2)$, and $W = i I_1 \in \mathbb{H}_{\mathrm{I}}^{(1)}$, the left-hand side of literal eq. (2.2) equals $2\,\widecheck{\Theta}\bigl[\begin{smallmatrix} 0 \\ 1/2 \end{smallmatrix}\bigr](i I_1)^2 \ne 0$, whereas the right-hand side vanishes identically by phase cancellation across $f \in \{0, \frac{1+i}{2}\}$.
- **Sharp amended statement (`Papers/arxiv_2301_09243/MatsumotoRelation.lean`)**: `matsumotoTheta_gaussian_rel_repaired` proves the exact identity for all $g \in \mathbb{N}$, $a_1, a_2, b_1, b_2 \in K^g$, and $W \in \mathbb{H}_{\mathrm{I}}^{(g)}$:
  $$2^g \widecheck{\Theta}\begin{bmatrix} (1 - i)a_1 \\ (1 - i)b_1 \end{bmatrix}(W)\,\widecheck{\Theta}\begin{bmatrix} (1 - i)a_2 \\ (1 - i)b_2 \end{bmatrix}(W) = \sum_{e, f \in (\frac{1}{1+i}\mathfrak{O}_K/\mathfrak{O}_K)^g} \exp\bigl(4\pi i\,\mathrm{Re}({}^t\overline{e}(f + b_1))\bigr)\,\widecheck{\Theta}\begin{bmatrix} e + a_1 + a_2 \\ f + b_1 + b_2 \end{bmatrix}(W)\,\widecheck{\Theta}\begin{bmatrix} e + a_1 - a_2 \\ f + b_1 - b_2 \end{bmatrix}(W).$$

---

### 5. Summation Domain and Sign in Proposition 2.1 (lines 897–946)

- **Compiled source statement**: Proposition 2.1 states that for $\alpha_1, \alpha_2 \in K^g$,
  $$\Theta\begin{bmatrix} \alpha_1 \\ 0 \end{bmatrix}(|\delta|^2 W) \cdot \Theta\begin{bmatrix} \alpha_2 \\ 0 \end{bmatrix}(W) = \sum_{\substack{u \in (\mathbb{Z}/2|\delta|^2\mathbb{Z})^g \\ v \in (\mathbb{Z}/2\mathbb{Z})^g \\ w \in (\mathbb{Z}/|\delta|^2\mathbb{Z})^g}} \Theta\begin{bmatrix} \frac{1}{2\delta}(\alpha_1 \delta + \alpha_2 + u + v\delta + 2w) \\ 0 \end{bmatrix}(2|\delta|^2 W) \cdot \Theta\begin{bmatrix} \frac{1}{2\delta}(\alpha_1 \delta - \alpha_2 + u + v\delta) \\ 0 \end{bmatrix}(2|\delta|^2 W).$$
- **Note**: In the proof (lines 935–941), $(m_1, m_2)\,{}^t\overline{T} = \bigl(\frac{m_1\delta + m_2}{2\delta}, \frac{m_1\delta - m_2}{2\delta}\bigr)$ is rewritten with $r = m_1\delta - m_2$, so $m_1\delta + m_2 = r + 2m_2$. However, $r$ and $m_2$ are coupled by $r + m_2 = m_1\delta \in \delta\mathfrak{O}_K^g$, and ${}^\sharp G_1 = |\mathrm{Norm}_{K/\mathbb{Q}}(\det T^{-1})|^g = (4|\delta|^2)^g$ rather than $(4|\delta|^4)^g$. Writing $m_1\delta - m_2 = -u + v\delta + 2\delta\nu$ gives $m_1\delta + m_2 = 2m_1\delta - (m_1\delta - m_2) \equiv u + v\delta \pmod{2\delta\mathfrak{O}_K^g}$, eliminating the redundant $w$ sum and flipping the sign of $u$ in the second numerator. When $|\delta|^2 = 1$ ($d \in \{1, 3\}$), $(\mathbb{Z}/|\delta|^2\mathbb{Z})^g$ is trivial and $-u \equiv u \pmod{2\delta\mathfrak{O}_K^g}$, so the literal formula holds (`hermitianThetaVec_mul_deltaNormSq_left_literal_of_deltaNormSq_eq_one`).
- **Lean counterexample (`Papers/arxiv_2301_09243/QuadraticTheta.lean`)**:
  - `not_hermitianThetaVec_mul_deltaNormSq_left_literal_two`: at $d = 2$ ($|\delta|^2 = 2$), $g = 1$, $\alpha_1 = \alpha_2 = 0$, and $W = i I_1 \in \mathbb{H}_{\mathrm{I}}^{(1)}$, the literal right-hand side sums over $w \in (\mathbb{Z}/2\mathbb{Z})^1$ and strictly exceeds the left-hand side by a sum of strictly positive real theta products.
- **Sharp amended statement (`Papers/arxiv_2301_09243/QuadraticTheta.lean`)**: `hermitianThetaVec_mul_deltaNormSq_left` proves the exact formula for all positive squarefree $d$, $g \in \mathbb{N}$, $\alpha_1, \alpha_2 \in K^g$, and $W \in \mathbb{H}_{\mathrm{I}}^{(g)}$:
  $$\Theta\begin{bmatrix} \alpha_1 \\ 0 \end{bmatrix}(|\delta|^2 W) \cdot \Theta\begin{bmatrix} \alpha_2 \\ 0 \end{bmatrix}(W) = \sum_{\substack{u \in (\mathbb{Z}/2|\delta|^2\mathbb{Z})^g \\ v \in (\mathbb{Z}/2\mathbb{Z})^g}} \Theta\begin{bmatrix} \frac{1}{2\delta}(\alpha_1 \delta + \alpha_2 - u + v\delta) \\ 0 \end{bmatrix}(2|\delta|^2 W) \cdot \Theta\begin{bmatrix} \frac{1}{2\delta}(\alpha_1 \delta - \alpha_2 + u + v\delta) \\ 0 \end{bmatrix}(2|\delta|^2 W).$$

## Source & Attribution

- **Title**: *On Riemann type relations for theta functions on bounded symmetric domains of type $I$*
- **Author(s)**: Atsuhira Nagano
- **Copyright**: Copyright © 2023 Atsuhira Nagano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.09243 (`arXiv:2301.09243`); DOI: https://doi.org/10.1016/j.laa.2023.05.003; Linear Algebra and its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All formalizable definitions, lemmas, propositions, and theorems in `main.tex` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Type $\mathrm{I}_{n,n}$ Hermitian Upper Half-Space (`PaperLib.Geometry.BoundedSymmetricDomain.HermitianHalfSpace`)**: Cartesian Hermitian decomposition $W = \mathrm{Re}_{\mathrm{H}}(W) + i\,\mathrm{Im}_{\mathrm{H}}(W)$, tube domain $\mathbb{H}_{\mathrm{I}}^{(g)} = \{W \in \mathrm{Mat}_{g \times g}(\mathbb{C}) \mid \mathrm{Im}_{\mathrm{H}}(W) > 0\}$, strict containment $\mathfrak{S}_g \subsetneq \mathbb{H}_{\mathrm{I}}^{(g)}$ for $g \ge 2$, Cayley biholomorphism onto the contractive square matrix ball, and the fractional linear action of $\mathrm{U}(g, g)$.
- **Classical Jacobi & Riemann Theta Relations (`ClassicalTheta.lean`)**: Genus-$1$ Jacobi theta functions with characteristics $\vartheta_{ab}(z, \tau)$, orthogonal matrix $T_0$, classical quartic Riemann relation, Jacobi's four-power identity $\vartheta_{00}^4 = \vartheta_{10}^4 + \vartheta_{01}^4$, genus-$g$ quadratic Riemann relation on $\mathfrak{S}_g$, and Jacobi half-angle and Gauss double-angle theta constant identities.
- **Imaginary Quadratic Fields & Trace Duality (`ImaginaryQuadratic.lean`)**: Canonical quadratic field $K = \mathbb{Q}(\sqrt{-d})$ ($d > 0$ squarefree), ring of integers $\mathfrak{O}_K = \mathbb{Z} + \delta\mathbb{Z}$, finite quotient groups $G_1$ and $G_2$, counterexamples to literal Lemma 1.1 for $d = 2, 3$, literal Lemma 1.1 for $d = 1$, and the sharp repaired trace-duality equivalence (`lemRingInt_repaired`).
- **Hermitian Theta Series (`ThetaSeries.lean`)**: Holomorphic Hermitian theta series with characteristics $\Theta^P\begin{bmatrix} A_0 \\ B_0 \end{bmatrix}(W)$ and $\Theta\begin{bmatrix} a \\ b \end{bmatrix}(W)$ on $\mathbb{H}_{\mathrm{I}}^{(g)}$, Gaussian lattice majorants, absolute and locally uniform convergence on compact sets, characteristic periodicity and unit invariance, Matsumoto's convention $\widecheck{\Theta}$, diagonal/block-diagonal product factorizations, and strict radial monotonicity along $W = t i I_g$.
- **Main Riemann-Type Theta Relation (`RiemannRelation.lean`)**: Theorem 1.1 (`hermitianThetaChar_riemannRel_repaired`) via character orthogonality on $G_2$, recovery of the literal $\widehat{B}$ formula for $d = 1$ (`hermitianThetaChar_riemannRel_literal_one`), and explicit counterexample at $d = 2$ (`not_hermitianThetaChar_riemannRel_literal_two`).
- **Matsumoto's Gaussian-Integer Relation (`MatsumotoRelation.lean`)**: Specialization of Theorem 1.1 at $d = 1$ to Matsumoto's relation (`matsumotoTheta_gaussian_rel_repaired`) together with an explicit counterexample (`not_matsumotoTheta_rel_literal`) to the literal eq. (2.2).
- **Rational Homogeneous Polynomial Representation (`RationalForm.lean`)**: Theorem 1.2 via Schur-complement induction over $h$ for positive-definite symmetric $P \in \mathrm{Mat}(h, h; \mathbb{Q})$ (`hermitianThetaChar_ratPosDef_zero_left_eq_mvPolynomial_rat` and `hermitianThetaChar_ratPosDef_eq_mvPolynomial_complex`).
- **Applications (`QuadraticTheta.lean`, `RootSystemTheta.lean`, `CubicTheta.lean`, `QuarticTheta.lean`)**: Quadratic theta product relations (Propositions 2.1 and 2.2, including the $d = 2$ counterexample and adjusted formulation for Proposition 2.1), root-system $A_h$ Cartan matrix theta expansion, cubic theta relations over $\mathbb{Q}(\sqrt{-3})$ (Proposition 2.4, corollaries, and brace theta identities), and quartic theta relations over $\mathbb{Q}(\sqrt{-1})$ (Proposition 2.5 and quartic brace theta identity).

Five statement discrepancies in the source preprint are documented in `## Formalization Notes`, each accompanied by a compiling counterexample on genuine carriers and a sharp amended theorem.

## Section-to-Module Mapping

| Source Section | Compiled TeX Items | Lean Module(s) |
|:--- |:--- |:--- |
| Introduction | Eqs. (0.1)–(0.6), Jacobi identity `[a]`, half-angle `[b]`, $\mathbb{H}_{\mathrm{I}}^{(g)}$ | [HermitianHalfSpace.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/BoundedSymmetricDomain/HermitianHalfSpace.lean), [ClassicalTheta.lean](Papers/arxiv_2301_09243/ClassicalTheta.lean), [ThetaSeries.lean](Papers/arxiv_2301_09243/ThetaSeries.lean) |
| Section 1.1 | Setup $\mathfrak{O}_K = \mathbb{Z} + \delta\mathbb{Z}$, eqs. (1.1)–(1.8), Theorem 1.1, Lemma 1.1 | [ImaginaryQuadratic.lean](Papers/arxiv_2301_09243/ImaginaryQuadratic.lean), [ThetaSeries.lean](Papers/arxiv_2301_09243/ThetaSeries.lean), [RiemannRelation.lean](Papers/arxiv_2301_09243/RiemannRelation.lean) |
| Section 1.2 | Eqs. (1.9)–(1.14), Remark 1.2, product factorizations | [ThetaSeries.lean](Papers/arxiv_2301_09243/ThetaSeries.lean), [ClassicalTheta.lean](Papers/arxiv_2301_09243/ClassicalTheta.lean) |
| Section 1.3 | Theorem 1.2, eqs. (1.15)–(1.16) | [RationalForm.lean](Papers/arxiv_2301_09243/RationalForm.lean) |
| Section 2 (intro) | Eq. (2.2) (Matsumoto's relation) | [MatsumotoRelation.lean](Papers/arxiv_2301_09243/MatsumotoRelation.lean) |
| Section 2.1 | Eqs. (2.3)–(2.6), Proposition 2.1, Proposition 2.2 | [ClassicalTheta.lean](Papers/arxiv_2301_09243/ClassicalTheta.lean), [QuadraticTheta.lean](Papers/arxiv_2301_09243/QuadraticTheta.lean) |
| Section 2.2 | Cartan matrix $A_h$, Proposition 2.3 | [RootSystemTheta.lean](Papers/arxiv_2301_09243/RootSystemTheta.lean) |
| Section 2.3 | Proposition 2.4, eqs. (2.7)–(2.10), brace theta (eq. (2.10)) | [CubicTheta.lean](Papers/arxiv_2301_09243/CubicTheta.lean) |
| Section 2.4 | Proposition 2.5, eq. (2.11), brace theta (eq. (2.11)) | [QuarticTheta.lean](Papers/arxiv_2301_09243/QuarticTheta.lean) |
