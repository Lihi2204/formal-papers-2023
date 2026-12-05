# Formalization of `arXiv:2312.05093v1`: *Potentials for solenoidal fields using the three-dimensional $\varphi$-harmonic cyclic algebra*

## Formalization Notes

The notes below record mathematical discrepancies found in the compiled text of `main.tex` (`arXiv:2312.05093v1`) during formalization in Lean 4. Every discrepancy below is backed by compiling counterexamples and amended statements in `namespace Papers.arxiv_2312_05093`.

1. **Literal basis vector typo in the unit normal (Equation (15), `main.tex`, Section 1.1, line 462)**
   - **Printed text**: Writes $\mathbf{n} = \frac{1}{\sqrt{3}}(e + e_1 + e_2)$ where $e = e_1$ (line 452), which equals $\frac{1}{\sqrt{3}}(2e_1 + e_2)$ rather than $\frac{1}{\sqrt{3}}(e_1 + e_2 + e_3)$.
   - **Counterexample and formalization**: Formalized in [`CyclicAlgebra.lean`](Papers/arxiv_2312_05093/CyclicAlgebra.lean) (`literalUnitNormal_inner_ne_zero`, `literalUnitNormal_not_mem_trisectorLine`), showing $\langle \frac{1}{\sqrt{3}}(2e_1 + e_2), e_1 - e_3 \rangle \neq 0$ with $e_1 - e_3 \in \Pi$ and $\frac{1}{\sqrt{3}}(2e_1 + e_2) \notin \mathsf{t}$. The intended unit normal $\mathbf{n} = \frac{1}{\sqrt{3}}(e_1 + e_2 + e_3)$ is formalized as `unitNormal`.

2. **Sign of $w_2 = V(v_2)$ and intersection basis vector in Lemma 1.2 (`main.tex`, Section 1.1, lines 774–775 and 783)**
   - **Printed text**: States $w_2 = V(v_2) = e_2 + e_3$ (omitting the minus sign) for $v_2 = \frac{2}{3}e_1 - \frac{1}{3}e_2 - \frac{1}{3}e_3$, and therefore states $V(\Pi) \cap \Pi = \langle V(v_2 + \sqrt{3}v_3) \rangle$.
   - **Exact calculation**: $V(v_2) = -e_2 - e_3 = -(e_2 + e_3)$ and $V(v_2 + \sqrt{3}v_3) = -2(e_1 + e_2) \notin \Pi$, whereas $V(\Pi) \cap \Pi = \langle V(v_2 - \sqrt{3}v_3) \rangle = \langle e_1 - e_3 \rangle$.
   - **Counterexample and formalization**: Formalized in [`CyclicLamellarMap.lean`](Papers/arxiv_2312_05093/CyclicLamellarMap.lean) (`lamellarMap_cyclicBasisV2`, `lamellarMap_v2_add_sqrt3_v3_eq`, `lamellarMap_v2_add_sqrt3_v3_not_mem_nodalPlane`, `span_lamellarMap_v2_add_sqrt3_v3_ne_inter`, and `map_nodalPlane_lamellarMap_inf_nodalPlane`).

3. **Typo $\varphi_x^2$ instead of $\varphi_y^2$ in Equation (25) (`main.tex`, Subsection 1.2, lines 914–915)**
   - **Printed text**: Prints $\mathbf{F}_{yy} = \varphi_x^2\,\mathbf{F}''(q)$ instead of $\varphi_y^2\,\mathbf{F}''(q)$ in Equation (25).
   - **Counterexample and formalization**: Amended in [`PreTwistedCalculus.lean`](Papers/arxiv_2312_05093/PreTwistedCalculus.lean) (`vecPartialDeriv_one_one_of_const_fderiv`, `second_vecPartialDeriv_system_of_const_fderiv`, and `vecPartialDeriv_one_one_of_affine`); see [`PhiHarmonicAlgebra.lean`](Papers/arxiv_2312_05093/PhiHarmonicAlgebra.lean) (`isPhiHarmonicAlg1_cyclicHarmonicMap`) for concrete $\varphi$ with $\varphi_x^2 \neq \varphi_y^2$ where $\mathbf{F}(q) = \varphi(q)^2$ gives $\mathbf{F}_{yy} = 2\varphi_y^2 \neq 2\varphi_x^2$.

4. **Missing mixed-product terms in Equations (27) and (30) (`main.tex`, Subsection 1.3, lines 934 and 955–959)**
   - **Printed text**: Prints $2a_1a_2 + 2a_2a_3 + a_2^2 p_1 + a_3^2 p_5$ in the $e_2$-coordinate of $\varphi_x^2$ (line 934, omitting $2a_1a_3 p_4$ etc.) and miswrites several $p_k$ coefficients in the $e_1$-coordinate of $\varphi_x\varphi_y$ (lines 955–959).
   - **Counterexample and formalization**: Exact algebraic expansions are proved in `coord_vecPartialDeriv_sq_affineVecField` and `coord_vecPartialDeriv_mul_affineVecField` in [`PhiHarmonicAlgebra.lean`](Papers/arxiv_2312_05093/PhiHarmonicAlgebra.lean), and the printed expressions are refuted at $p = (0,0,2,0,0,0)$ in `erratum_dvarphi_sq_and_cross_counterexample`.

5. **Converse of Lemma 2.2 (`main.tex`, Section 2, lines 1131–1142)**
   - **Printed text**: Asserts that $\mathbf{F}$ is $\varphi\mathbb{A}$-differentiable if and only if Equation (39) (`SatisfiesCyclicCR4 F q`) holds.
   - **Why not holding as written**: Multiplication by $\varphi_x = -e_1 + e_2 \in \Pi$ forces all partial derivatives $\mathbf{F}_x, \mathbf{F}_y, \mathbf{F}_z$ of a $\varphi\mathbb{A}$-differentiable map to lie in $\Pi$. The trisector-valued map $\mathbf{F}(x,y,z) = x(e_1 + e_2 + e_3)$ satisfies both `SatisfiesCyclicCR9` and `SatisfiesCyclicCR4` everywhere, yet is not $\varphi\mathbb{A}$-differentiable at any point.
   - **Counterexample and formalization**: Formalized in [`PhiHarmonicAlgebra.lean`](Papers/arxiv_2312_05093/PhiHarmonicAlgebra.lean) (`erratum_cyclicCR4_without_nodalPlane_counterexample`, `exists_hasPreTwistedDerivAt_cyclicHarmonic_iff`, and `exists_hasPreTwistedDerivAt_cyclicHarmonic_of_mem_nodalPlane_iff`).

6. **Component formulas in Example 3.1 (`main.tex`, Section 3, lines 1559 and 1561)**
   - **Printed text**: For $\mathbf{F}(q) = \varphi(q)^2$ and $\mathbf{V} = (F^3 - F^2)e_1 + (F^3 - F^1)e_2 + (F^2 - F^1)e_3$, line 1559 copies $F^3 - F^2$ into the $e_2$-component instead of $F^3 - F^1$, and line 1561 writes $(y-z)$ instead of $(y+z)$ in the $e_3$-component.
   - **Counterexample and formalization**: Formalized in [`SolenoidalCurlDiv.lean`](Papers/arxiv_2312_05093/SolenoidalCurlDiv.lean) (`erratum_example31_V2_V3_counterexample`), evaluating at $q = (0,0,1)$ where $V^2(0,0,1) = V^3(0,0,1) = 3$, whereas the literal printed formulas give $0$ and $-1$.

7. **Signs of $3\mathrm{v}_\eta$ in $F^2_z$ and $F^3_z$ (Equation (47), `main.tex`, Section 3, lines 1417 and 1426)**
   - **Printed text**: Line 1417 prints $F^2_z = (-2\mathrm{u}_\zeta + 2\sqrt{3}\mathrm{v}_\zeta + \mathrm{u}_\xi - \sqrt{3}\mathrm{v}_\xi + \sqrt{3}\mathrm{u}_\eta + 3\mathrm{v}_\eta)/6$, and line 1426 prints $F^3_z = (-2\mathrm{u}_\zeta - 2\sqrt{3}\mathrm{v}_\zeta + \mathrm{u}_\xi + \sqrt{3}\mathrm{v}_\xi + \sqrt{3}\mathrm{u}_\eta - 3\mathrm{v}_\eta)/6$.
   - **Counterexample and formalization**: The exact coefficients of $\mathrm{v}_\eta$ are $-3$ in $F^2_z$ and $+3$ in $F^3_z$ (`vecPartialDeriv_nodalFieldOfUV_coords` in [`NodalPlaneSystem.lean`](Papers/arxiv_2312_05093/NodalPlaneSystem.lean)); `erratum_F2z_sign_counterexample` and `erratum_F3z_sign_counterexample` verify that for $u = 0$, $v(\zeta,\xi,\eta) = \eta$, the true values are $F^2_z(0) = -1/2$ and $F^3_z(0) = +1/2$ while the literal expressions equal $+1/2$ and $-1/2$.

8. **Coefficients in the induced CR system (Equation (48), `main.tex`, Section 3, lines 1434–1453)**
   - **Printed text**: Substitutes Equation (47) into Equation (39) with coefficient/sign discrepancies (e.g., $2\mathrm{u}_\zeta - \frac{1}{2}\mathrm{u}_\xi - \frac{\sqrt{3}}{2}\mathrm{u}_\eta + \frac{\sqrt{3}}{2}\mathrm{v}_\xi - \frac{1}{2}\mathrm{v}_\eta = 0$ in line 1435 and $-\frac{2}{3}\mathrm{v}_\zeta$ instead of $-\frac{2}{\sqrt{3}}\mathrm{v}_\zeta$ in line 1450).
   - **Counterexample and formalization**: The exact equivalent system `SatisfiesNodalUVCR` is proved in `satisfiesCyclicCR4_nodalFieldOfUV_iff` ([`NodalPlaneSystem.lean`](Papers/arxiv_2312_05093/NodalPlaneSystem.lean)), and `erratum_CR_uv_counterexample` refutes the printed first equation on $u(\zeta,\xi,\eta) = \zeta + 4\xi$, $v = 0$.

9. **Sign of $w_2 = V(v_2)$ in the $V(\Pi)$-parallel expansion and Equation (51) (`main.tex`, Section 3, lines 1592–1611)**
   - **Printed text**: Propagating the missing minus sign on $w_2 = V(v_2) = -(e_2 + e_3)$ from Lemma 1.2, lines 1592–1594 write $+\mathrm{u}$ in the $e_2, e_3$ components of $\mathbf{V} = \mathrm{u}w_2 + \mathrm{v}w_3$ and write $+\mathrm{u}_x, +\mathrm{u}_y, +\mathrm{u}_z$ in Equation (51).
   - **Counterexample and formalization**: Using $w_2 = -(e_2 + e_3)$ gives $\mathbf{V} = -\frac{2}{\sqrt{3}}\mathrm{v}e_1 + (-\mathrm{u} - \frac{1}{\sqrt{3}}\mathrm{v})e_2 + (-\mathrm{u} + \frac{1}{\sqrt{3}}\mathrm{v})e_3$ (`lamellarPlaneFieldOfUV_eq_linear_comb`, `lamellarPlaneFieldOfUV_apply_zero`/`one`/`two`) and the exact equivalent system `SatisfiesDesgloseSystem` (`isSolenoidalLamellarAt_lamellarPlaneFieldOfUV_iff` in [`NodalPlaneSystem.lean`](Papers/arxiv_2312_05093/NodalPlaneSystem.lean)).

10. **Factor $1/3$ in the 2D Cauchy–Riemann equations (Equation (52), `main.tex`, Section 3, line 1621)**
    - **Printed text**: States $D_{w_2}\mathrm{u} = -D_{w_3}\mathrm{v}$ and $D_{w_3}\mathrm{u} = \frac{1}{3} D_{w_2}\mathrm{v}$.
    - **Counterexample and formalization**: Eliminating $\mathrm{u}_x, \mathrm{u}_y, \mathrm{u}_z, \mathrm{v}_x$ from the exact system in Equation (51) yields $D_{w_3}\mathrm{u} = D_{w_2}\mathrm{v}$ (factor $1$, not $1/3$), proved in `directionalDeriv_w2_w3_cr_of_satisfiesDesgloseSystem` and refuted for factor $1/3$ in `erratum_2D_CR_factor_third_counterexample` ([`NodalPlaneSystem.lean`](Papers/arxiv_2312_05093/NodalPlaneSystem.lean)).

## Source & Attribution

- **Title**: *Potentials for solenoidal fields using the three-dimensional $\varphi$-harmonic cyclic algebra*
- **Author(s)**: Homero G. Díaz-Marín, Elifalet López-González, Osvaldo Osuna
- **Copyright**: Copyright © 2023 Homero G. Díaz-Marín, Elifalet López-González, Osvaldo Osuna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.05093 (`arXiv:2312.05093v1`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

This directory contains a complete, `sorry`-free Lean 4 formalization of every definition, proposition, lemma, theorem, corollary, remark, and explicit example in `main.tex` (`arXiv:2312.05093v1`), strictly inside `namespace Papers.arxiv_2312_05093` and built under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` only).

- [`Papers/arxiv_2312_05093.lean`](Papers/arxiv_2312_05093/) — root export module importing all seven leaf modules.
- [`ThreeDimCommAlg.lean`](Papers/arxiv_2312_05093/ThreeDimCommAlg.lean) — commutative associative three-dimensional algebras $\mathbb{A}^3_r(p_1,\dots,p_6)$, the associativity polynomial relations on $(p_7, p_8, p_9)$, the first fundamental matrix representation, isomorphism/conjugacy classes, and non-equivalence of distinct unital classes (Section 1.1).
- [`CyclicAlgebra.lean`](Papers/arxiv_2312_05093/CyclicAlgebra.lean) — the unital cyclic algebra $\mathbb{A} = \mathbb{A}^3_1(0,0,1,0,0,1)$ with basis multiplication $e_1^2 = e_3, e_2^2 = e_1, e_3^2 = e_2$, the tricomplex norm and multiplicative inverse characterization, the nodal plane $\Pi = \ker(u^1 + u^2 + u^3)$, the trisector line $L = \mathbb{R}\mathbf{1}$, Proposition 1.1, and Corollary 1.1 (Section 1.1).
- [`CyclicLamellarMap.lean`](Papers/arxiv_2312_05093/CyclicLamellarMap.lean) — the lamellar linear map $V(u) = (u^3 - u^2)e_1 + (u^3 - u^1)e_2 + (u^2 - u^1)e_3$, orthogonal adapted basis $\{v_1, v_2, v_3\}$, complex field isomorphism on $\Pi$, Remark 1.1, Proposition 1.2, Remark 1.2, Lemma 1.1, and Lemma 1.2 (Section 1.1).
- [`PreTwistedCalculus.lean`](Papers/arxiv_2312_05093/PreTwistedCalculus.lean) — vector gradient, curl, solenoidal/lamellar characterization, Poincaré scalar potential and its harmonicity on convex domains, $\varphi\mathbb{A}$-differentiability (`HasPreTwistedDerivAt`/`On`), polynomials/rational functions/exponential and trigonometric series in $\mathbb{A}$, failure of the naïve chain rule, the 9-equation pre-twisted Cauchy–Riemann characterization, and second-order elliptic PDE consequences (Subsection 1.2).
- [`PhiHarmonicAlgebra.lean`](Papers/arxiv_2312_05093/PhiHarmonicAlgebra.lean) — affine vector fields $\varphi(q) = A q + k$, $\varphi$-harmonicity (`IsPhiHarmonicAlg1`), the Beckh–Widmanstetter non-existence theorem for standard harmonic algebras in dimension 3, Proposition 2.1, the orthonormal obstruction, Corollary 2.1, Lemma 2.1, the reduced 4-equation cyclic CR system (Lemma 2.2), Theorem 2.1 ($\Delta \mathbf{F} = \mathbf{0}$), and Example 2.1 ($\mathbf{F}(q) = \varphi(q)^2$) (Subsection 1.3 and Section 2).
- [`SolenoidalCurlDiv.lean`](Papers/arxiv_2312_05093/SolenoidalCurlDiv.lean) — the lamellar image vector field $\mathbf{V} = V(\mathbf{F})$, Theorem 3.1 ($\mathrm{div}\,\mathbf{V} = 0$, $\mathrm{curl}\,\mathbf{V} = \mathbf{0}$, $\Delta\mathbf{V} = \mathbf{0}$), Remark 3.1 (non-differentiability of $\mathbf{V}$ in general, dependence on $\mathbf{F}^\top$, and harmonic scalar potential along $V(\Pi)$), Example 3.1, and the linear first integrals $H(x,y,z) = x + y + z$ and $H_1(x,y,z) = x - y + z$ (Section 3).
- [`NodalPlaneSystem.lean`](Papers/arxiv_2312_05093/NodalPlaneSystem.lean) — adapted coordinate transformation $(\zeta,\xi,\eta) \leftrightarrow (x,y,z)$, Cartesian partial derivatives of $\mathbf{F} = \mathrm{u}v_2 + \mathrm{v}v_3$, the induced CR system, Corollary 3.1 ($\Delta \mathrm{u} = \Delta \mathrm{v} = 0$ and vanishing third-order sums), $V(\Pi)$-parallel expansion $\mathbf{V} = \mathrm{u}w_2 + \mathrm{v}w_3$, the 4-equation solenoidal-lamellar system, and the 2D Cauchy–Riemann equations along $\{w_2, w_3\}$ (Section 3).

## Verification Scope

Every theorem, proposition, lemma, corollary, and counterexample compiles with zero `sorry`s and depends strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Several sign, index, and coefficient slips in intermediate printed formulas and one missing domain hypothesis in `arXiv:2312.05093v1` were identified and repaired; each discrepancy is documented with a compiling counterexample or exact proof in `## Formalization Notes`.
