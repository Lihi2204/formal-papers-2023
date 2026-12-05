# Comments on the Negative Grade KdV Hierarchy (`arXiv:2312.14349v1`)

This directory contains the Lean 4 formalization of the paper:

- **Title**: *Comments on the negative grade KdV hierarchy*
- **Authors**: Y. F. Adans, Jose F. Gomes, G. V. Lobo, A. H. Zimerman
- **Preprint**: `arXiv:2312.14349v1` (https://arxiv.org/abs/2312.14349)
- **Publication**: 34th International Colloquium on Group Theoretical Methods in Physics (Strasbourg, 18–22 July 2022), *SciPost Physics Proceedings* **14**, 014 (2023), DOI: https://doi.org/10.21468/SciPostPhysProc.14.014

## Source & Attribution

- **Title**: *Comments on the negative grade KdV hierarchy*
- **Author(s)**: Y. F. Adans, Jose F. Gomes, G. V. Lobo, A. H. Zimerman
- **Copyright**: Copyright © 2023 Y. F. Adans, Jose F. Gomes, G. V. Lobo, A. H. Zimerman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.14349 (`arXiv:2312.14349v1`); DOI: https://doi.org/10.21468/SciPostPhysProc.14.014; SciPost Phys. Proc., 014, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, algebraic decompositions, zero-curvature equivalences, vacuum selection theorems, Miura-gauge transformations, and one-soliton verifications in Sections 1–5 of `arXiv:2312.14349v1` are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero external megatheorems.

## Module Map

All declarations live inside `namespace Papers.arxiv_2312_14349` and are re-exported by `Papers/arxiv_2312_14349.lean`:

1. **`Papers/arxiv_2312_14349/AffineSl2.lean`** (Section 2.1, lines 171–200, equations (1)–(7)):
   - Centerless affine Kac–Moody loop algebra $\mathcal{G} = \hat{\mathfrak{sl}}(2)$ realized on `LoopMat R := Matrix (Fin 2) (Fin 2) R[T;T⁻¹]` and its traceless Lie subalgebra `sl2LoopSubalgebra R`.
   - Loop generators $h^{(m)} = \lambda^m h^{(0)}$ (`hGen`), $E_\alpha^{(m)} = \lambda^m E_\alpha^{(0)}$ (`ePosGen`), and $E_{-\alpha}^{(m)} = \lambda^m E_{-\alpha}^{(0)}$ (`eNegGen`) and their commutation relations (`lie_hGen_ePosGen`, `lie_hGen_eNegGen`, `lie_ePosGen_eNegGen`).
   - Principal grading operator $Q_p = 2\lambda \frac{d}{d\lambda} + \frac{1}{2}\mathrm{ad}(h^{(0)})$ (`principalGradingOp`), graded subspaces $\mathcal{G}_a$ (`principalGradeSubmodule`), eigenvalue equation $Q_p(X) = a X$ (`principalGradingOp_eq_smul_of_mem`), graded Lie bracket inclusion $[\mathcal{G}_a, \mathcal{G}_b] \subseteq \mathcal{G}_{a+b}$ (`lie_mem_principalGradeSubmodule`), and direct-sum projections (`gradeProj`, `sum_eq_zero_iff_of_mem_principalGradeSubmodule`).
   - Constant grade-one generator $E^{(1)} = E_\alpha^{(0)} + E_{-\alpha}^{(1)}$ (`eOne`), abelian kernel generators $E^{(2n+1)} = E_\alpha^{(n)} + E_{-\alpha}^{(n+1)}$ (`eOddKernelGen`), complement generators (`eOddComplGen`), and homogeneous centralizer characterizations for $E^{(1)}$, $h^{(0)}$, and $E_{-\alpha}^{(0)}$ (`lie_eOne_eq_zero_of_mem_principalGradeSubmodule_iff`, `lie_smul_hGen_zero_eq_zero_iff`, `lie_smul_eNegGen_zero_eq_zero_iff`).
   - Spectral evaluation `evalSpectral u` at an invertible spectral parameter $\lambda = u \in R^\times$ via `TauCeti.laurentEval u`.

2. **`Papers/arxiv_2312_14349/MkdVHierarchy.lean`** (Section 2.2, lines 201–281, equations (8)–(23)):
   - Spatial Lax operator $A_x^{\mathrm{mKdV}}(\phi) = E^{(1)} + \partial_x\phi \, h^{(0)}$ (`mkdvSpatialLax`, `evalSpectral_mkdvSpatialLax`), negative temporal Lax operator $A_{t_{-N}}^{\mathrm{mKdV}} = \sum_{i=-N}^{-1} D^{(i)}$ (`mkdvTemporalLax`), and the grade-by-grade zero-curvature equivalence (`mkdvZeroCurvature_eq_zero_iff_graded`).
   - $N = 1$ negative mKdV flow (`mkdvNegOneTemporalLax`), derivation of the sinh-Gordon equation $\phi_{x,t_{-1}} = e^{2\phi} - e^{-2\phi}$ (`SinhGordonEq`, `mkdvNegOne_zeroCurvature_eq_zero_iff`, `isZeroCurvatureAt_evalSpectral_mkdvNegOne_iff`), and proof that constant-field vacua $v = \partial_x\phi = v_0$ require $v_0 = 0$ (`sinhGordonEq_vacuum_forall_iff`).
   - $N = 2$ negative mKdV flow (`mkdvNegTwoTemporalLax`), derivation of the nonlocal equation of motion $\phi_{x,t_{-2}} = -2(e^{-2\phi} d^{-1}(e^{2\phi}) + e^{2\phi} d^{-1}(e^{-2\phi}))$ (`MkdVNegTwoEq`, `mkdvNegTwo_zeroCurvature_eq_zero_iff`), non-zero vacuum identity and characterization (`mkdvVacuum_nonlocal_cancel`, `mkdvNegTwoEq_vacuum`, `exists_mkdvNegTwoEq_vacuum_iff`), and definite-integral lower-limit analysis (`mkdvVacuum_definiteIntegral_sum_ne_zero`).
   - General vacuum parity theorem (`mkdv_nonzero_vacuum_lowest_grade_iff`, `mkdv_zero_vacuum_lowest_grade_iff`) showing that non-zero vacua ($v_0 \neq 0$) occur strictly for even flows $N = 2n$ and zero vacua ($v_0 = 0$) occur strictly for odd flows $N = 2n + 1$ with $D_{\mathrm{vac}}^{(-N)} \in \mathcal{K}_E$.
   - Odd and even one-soliton solutions (`mkdvOddSolitonPhi`, `mkdvOddSolitonV`, `mkdvEvenSolitonPhi`, `mkdvEvenSolitonV`) and verification of the equations of motion for $n = 1$ (`sinhGordonEq_mkdvOddSoliton_one`, `mkdvNegTwoEq_mkdvEvenSoliton_one`).

3. **`Papers/arxiv_2312_14349/KdVHierarchy.lean`** (Section 3, lines 290–372, equations (24)–(37)):
   - Spatial Lax operator $A_x^{\mathrm{KdV}}(J) = E^{(1)} + J E_{-\alpha}^{(0)}$ (`kdvSpatialLax`, `evalSpectral_kdvSpatialLax`), negative temporal Lax operator $A_{\tau_{-N}}^{\mathrm{KdV}} = \sum_{i=-N-2}^{-1} \mathcal{D}^{(i)}$ (`kdvTemporalLax`), and grade-by-grade zero-curvature equivalence (`kdvZeroCurvature_iff_graded`).
   - Odd-flow selection theorem (`kdvLowestGrade_eq_zero_iff_odd`, `kdvLowestGrade_oddFlow_iff`) proving that $[A^{(-1)}, \mathcal{D}^{(-N-2)}] = 0$ for non-zero $J$ and $\mathcal{D}^{(-N-2)} \in \mathcal{G}_{-N-2}$ forces $\mathcal{D}^{(-N-2)} \propto E_{-\alpha}^{(-m)}$ and $N = 2m - 1$ odd.
   - $N = 1$ negative KdV flow (`kdvNegOneTemporalLax`, `evalSpectral_kdvNegOneTemporalLax`) and derivation of the equation of motion $4\eta_x\eta_{x,\tau_{-1}} + 2\eta_{2x}\eta_{\tau_{-1}} - \eta_{3x,\tau_{-1}} = 0$ (`KdVNegOneEq`, `kdvNegOne_zeroCurvature_iff`, `isZeroCurvatureAt_evalSpectral_kdvNegOne_iff`).
   - $N = 3$ negative KdV flow (`kdvNegThreeTemporalLax`, `KdVNegThreeEq`, `kdvNegThree_zeroCurvature_iff`), together with the analysis of the printed coefficients in equations (33) and (35).
   - Vacuum coalescence theorems (`kdvNegOneEq_vacuum`, `kdvNegThreeEq_vacuum`, `kdvVacuum_lowestGrade_lie_eq_zero`, `exists_kdvVacuum_temporalLax_zeroCurvature`) proving that odd negative KdV flows admit both zero ($\eta_0 = 0$) and non-zero ($\eta_0 \neq 0$) constant vacuum solutions.

4. **`Papers/arxiv_2312_14349/MiuraTransformation.lean`** (Section 4, lines 381–470, equations (38)–(51)):
   - Miura-gauge transformation $S_1 = e^{\phi_x E_{-\alpha}^{(0)}} = 1 + \phi_x E_{-\alpha}^{(0)}$ (`miuraGaugeS1`, `miuraConj`, `miuraGaugeTransform`) and mapping of $A_x^{\mathrm{mKdV}}(\phi)$ to $A_x^{\mathrm{KdV}}(J)$ under the Miura transformation $J = \eta_x = \phi_x^2 - \phi_{2x}$ (`miuraFieldJ`, `miuraGaugeTransform_mkdvSpatialLax`).
   - Local gauge action on even-grade and odd-grade negative elements (`miuraGaugeTransform_evenGrade`, `miuraGaugeTransform_oddGrade`) and the graded collapse theorem proving that both $A_{t_{-2n}}^{\mathrm{mKdV}}$ and $A_{t_{-2n+1}}^{\mathrm{mKdV}}$ transform into the graded subspace $\bigoplus_{i=-2n-1}^{-1} \mathcal{G}_i$ of $A_{\tau_{-2n+1}}^{\mathrm{KdV}}$.
   - Explicit Miura-gauge reduction of $t_{-1}^{\mathrm{mKdV}} \mapsto \tau_{-1}^{\mathrm{KdV}}$ via $\eta_{\tau_{-1}} = 2 e^{-2\phi}$ (`miuraGaugeTransform_mkdvNegOneTemporalLax`, `miuraGaugeTransform_mkdvNegOne_eq_kdvNegOneTemporalLax`, `kdvNegOneEq_of_sinhGordonEq`) and of $t_{-2}^{\mathrm{mKdV}} \mapsto \tau_{-1}^{\mathrm{KdV}}$ via $\eta_{\tau_{-1}} = 4 e^{-2\phi} d^{-1}(e^{2\phi})$ (`miuraGaugeTransform_mkdvNegTwoTemporalLax`, `miuraGaugeTransform_mkdvNegTwo_eq_kdvNegOneTemporalLax`, `kdvNegOneEq_of_mkdvNegTwoEq`).
   - Explicit verification that the $n = 1$ odd and even mKdV one-soliton solutions map via the Miura transformation to zero-vacuum and non-zero-vacuum solutions of the $\tau_{-1}^{\mathrm{KdV}}$ equation (`kdvNegOneEq_miura_mkdvOddSoliton_one`, `kdvNegOneEq_miura_mkdvEvenSoliton_one`).

## Formalization Notes

- **Paper**: Y. F. Adans, J. F. Gomes, G. V. Lobo, and A. H. Zimerman, *"Comments on the negative grade KdV hierarchy"*, `arXiv:2312.14349v1`, 34th International Colloquium on Group Theoretical Methods in Physics (Strasbourg, 2022), *SciPost Physics Proceedings* **14**, 014 (2023), DOI: `10.21468/SciPostPhysProc.14.014`.

All mathematical arguments and structural results of `arXiv:2312.14349v1` hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). During formalization of the explicit formulas in Sections 2, 3, and 4, three minor typographical or integration-constant discrepancies were identified in the compiled LaTeX source (`group34-JFG-2bis.tex`). For each item below, the Lean formalization includes both a compiling counterexample to the literal printed formula and a complete proof of the repaired statement.

---

### 1. Definite-Integral Lower Limit in the $N = 2$ Negative mKdV Vacuum Identity (Section 2, line 246 and eq. (18), lines 251–253)

### Source statement
In Section 2 (line 246), following the $N = 2$ negative mKdV temporal Lax operator (eq. (16)) and nonlocal equation of motion (eq. (17)),
$$\phi_{x, t_{-2}} = -2 \left(e^{-2\phi} d^{-1}(e^{2\phi}) + e^{2\phi} d^{-1}(e^{-2\phi})\right),$$
the text writes $d^{-1} f = \int_0^x f \, dx'$ with lower limit $0$, and then states (lines 250–255) that for the linear vacuum profile $\phi = \phi_0 = v_0 x$ ($v_0 \neq 0$), the identity
$$e^{-2 v_0 x} d^{-1}(e^{2 v_0 x}) + e^{2 v_0 x} d^{-1}(e^{-2 v_0 x}) = 0 \qquad \text{(eq. (18))}$$
holds for $v_0 \neq 0$.

### Discrepancy and counterexample
If $d^{-1} f$ is evaluated literally as the definite integral $\int_0^x f(x')\,dx'$ with lower integration limit $x' = 0$, then for $v_0 \neq 0$,
$$\int_0^x e^{2 v_0 x'}\,dx' = \frac{e^{2 v_0 x} - 1}{2 v_0}, \qquad \int_0^x e^{-2 v_0 x'}\,dx' = \frac{1 - e^{-2 v_0 x}}{2 v_0},$$
and the boundary contributions at $x' = 0$ do not cancel:
$$e^{-2 v_0 x} \int_0^x e^{2 v_0 x'}\,dx' + e^{2 v_0 x} \int_0^x e^{-2 v_0 x'}\,dx' = \frac{e^{2 v_0 x} - e^{-2 v_0 x}}{2 v_0},$$
which is non-zero whenever $v_0 \neq 0$ and $x \neq 0$ (for example, at $v_0 = 1$ and $x = 1$).

- **Lean counterexample**: `Papers.arxiv_2312_14349.mkdvVacuum_definiteIntegral_sum`, `Papers.arxiv_2312_14349.mkdvVacuum_definiteIntegral_sum_ne_zero`, and `Papers.arxiv_2312_14349.not_mkdvNegTwoEq_vacuum_definiteIntegral_one_one` in `Papers/arxiv_2312_14349/MkdVHierarchy.lean`.

### Repaired statement
In the graded zero-curvature equation at grade $-1$ for $N = 2$, $d^{-1}(e^{\pm 2\phi})$ denotes any spatial antiderivatives $I_\pm$ satisfying $\partial_x I_\pm = e^{\pm 2\phi}$. For the vacuum profile $\phi_0(x) = v_0 x$ ($v_0 \neq 0$), choosing the constant-free exponential antiderivatives
$$I_+(x) = \frac{e^{2 v_0 x}}{2 v_0}, \qquad I_-(x) = -\frac{e^{-2 v_0 x}}{2 v_0}$$
(corresponding to the stationary vacuum Lax component $D_{\mathrm{vac}}^{(-1)} = \frac{1}{v_0}(E_\alpha^{(-1)} + E_{-\alpha}^{(0)})$ in eq. (19)) satisfies $\partial_x I_\pm(x) = e^{\pm 2 v_0 x}$ and makes eq. (18) and the $N = 2$ vacuum equation of motion hold identically for every $v_0 \neq 0$.

- **Lean repair**: `Papers.arxiv_2312_14349.hasDerivAt_mkdvVacuumIpos`, `Papers.arxiv_2312_14349.hasDerivAt_mkdvVacuumIneg`, `Papers.arxiv_2312_14349.mkdvVacuum_nonlocal_cancel`, and `Papers.arxiv_2312_14349.mkdvNegTwoEq_vacuum` in `Papers/arxiv_2312_14349/MkdVHierarchy.lean`.

---

### 2. Numerical Denominators in $A_{\tau_{-3}}^{\mathrm{KdV}}$ and Sign of $\eta_{2x}\mathcal{B}$ in the $N = 3$ Negative KdV Flow (Section 3, eqs. (33) and (35), lines 337–355)

### Source statement
In Section 3 (lines 337–345, eq. (33)), the temporal Lax operator $A_{\tau_{-3}}^{\mathrm{KdV}}$ for $N = 3$ is printed with grade $-3$ and grade $-5$ components
$$\mathcal{D}_{\mathrm{printed}}^{(-3)} = -\frac{\mathcal{B}}{8}\left(E_\alpha^{(-2)} + E_{-\alpha}^{(-1)}\right) + \frac{2 \eta_{\tau_{-3}}\eta_x - \eta_{2x,\tau_{-3}}}{8} E_{-\alpha}^{(-1)}, \qquad \mathcal{D}_{\mathrm{printed}}^{(-5)} = \frac{\mathcal{B}_{2x} - \eta_x \mathcal{B}}{8} E_{-\alpha}^{(-2)},$$
where $\mathcal{B} = d^{-1}(4 \eta_x \eta_{x,\tau_{-3}} + 2 \eta_{2x}\eta_{\tau_{-3}} - \eta_{3x,\tau_{-3}})$ (eq. (34)), and the resulting equation of motion (eq. (35)) is printed with $+\eta_{2x}\mathcal{B}$ as its final term:
$$-\frac{1}{2}\eta_{5x,\tau_{-3}} + 4\eta_x\left(-2\eta_{x,\tau_{-3}}\eta_x + \eta_{3x,\tau_{-3}} - \eta_{2x}\eta_{\tau_{-3}}\right) + 5\eta_{2x}\eta_{2x,\tau_{-3}} + 4\eta_{x,\tau_{-3}}\eta_{3x} + \eta_{4x}\eta_{\tau_{-3}} + \eta_{2x}\mathcal{B} = 0.$$

### Discrepancy and counterexample
In the graded zero-curvature decomposition for $N = 3$ (eqs. (26)–(30)):
1. At grade $-2$, $\partial_x \mathcal{D}^{(-2)} + [E^{(1)}, \mathcal{D}^{(-3)}] + [A^{(-1)}, \mathcal{D}^{(-1)}] = 0$ with $\mathcal{D}^{(-2)} = \frac{\eta_{x,\tau_{-3}}}{4} h^{(-1)}$ and $\mathcal{D}^{(-1)} = \frac{\eta_{\tau_{-3}}}{2}(E_\alpha^{(-1)} + E_{-\alpha}^{(0)})$ requires the $E_{-\alpha}^{(-1)}$ term in $\mathcal{D}^{(-3)}$ to have denominator $4$ (matching $N = 1$ in eq. (31)) rather than $8$; with the printed denominator $8$, grade $-2$ evaluates to $-\frac{2\eta_x\eta_{\tau_{-3}} - \eta_{2x,\tau_{-3}}}{8} h^{(-1)} \neq 0$, and grade $-3$ does not cancel against $\mathcal{B}_x$.
2. At grade $-4$, $\partial_x \mathcal{D}^{(-4)} + [E^{(1)}, \mathcal{D}^{(-5)}] + [A^{(-1)}, \mathcal{D}^{(-3)}] = 0$ with $\mathcal{D}^{(-4)} = -\frac{\mathcal{B}_x}{16} h^{(-2)}$ yields $\mathcal{D}^{(-5)} = \frac{\mathcal{B}_{2x} - 2\eta_x \mathcal{B}}{16} E_{-\alpha}^{(-2)}$; with the printed $\mathcal{D}_{\mathrm{printed}}^{(-5)} = \frac{\mathcal{B}_{2x} - \eta_x \mathcal{B}}{8} E_{-\alpha}^{(-2)}$, grade $-4$ evaluates to $\frac{\mathcal{B}_{2x}}{16} h^{(-2)} \neq 0$.
3. Substituting $\mathcal{D}^{(-5)} = \frac{\mathcal{B}_{2x} - 2\eta_x \mathcal{B}}{16} E_{-\alpha}^{(-2)}$ into the grade $-5$ equation $\partial_x \mathcal{D}^{(-5)} + [A^{(-1)}, \mathcal{D}^{(-4)}] = 0$ produces $\frac{1}{8}\left(\frac{1}{2}\mathcal{B}_{3x} - 2\eta_x \mathcal{B}_x - \eta_{2x}\mathcal{B}\right) E_{-\alpha}^{(-2)} = 0$, which expands to eq. (35) with $-\eta_{2x}\mathcal{B}$ rather than $+\eta_{2x}\mathcal{B}$.

- **Lean counterexample**: `Papers.arxiv_2312_14349.kdvNegThreePrinted_grade_neg_two_eq`, `Papers.arxiv_2312_14349.kdvNegThreePrinted_grade_neg_two_ne_zero`, `Papers.arxiv_2312_14349.kdvNegThreePrinted_grade_neg_four_eq`, and `Papers.arxiv_2312_14349.kdvNegThreePrinted_grade_neg_four_ne_zero` in `Papers/arxiv_2312_14349/KdVHierarchy.lean`.

### Repaired statement
With the repaired grade $-3$ and grade $-5$ components
$$\mathcal{D}^{(-3)} = -\frac{\mathcal{B}}{8}\left(E_\alpha^{(-2)} + E_{-\alpha}^{(-1)}\right) + \frac{2\eta_{\tau_{-3}}\eta_x - \eta_{2x,\tau_{-3}}}{4} E_{-\alpha}^{(-1)}, \qquad \mathcal{D}^{(-5)} = \frac{\mathcal{B}_{2x} - 2\eta_x \mathcal{B}}{16} E_{-\alpha}^{(-2)},$$
grades $0, -1, -2, -3, -4, -6$ of the $N = 3$ zero-curvature system vanish identically for $\mathcal{B}_x = 4\eta_x\eta_{x,\tau_{-3}} + 2\eta_{2x}\eta_{\tau_{-3}} - \eta_{3x,\tau_{-3}}$, and grade $-5$ vanishes if and only if the repaired $N = 3$ negative KdV equation of motion holds:
$$-\frac{1}{2}\eta_{5x,\tau_{-3}} + 4\eta_x\left(-2\eta_{x,\tau_{-3}}\eta_x + \eta_{3x,\tau_{-3}} - \eta_{2x}\eta_{\tau_{-3}}\right) + 5\eta_{2x}\eta_{2x,\tau_{-3}} + 4\eta_{x,\tau_{-3}}\eta_{3x} + \eta_{4x}\eta_{\tau_{-3}} - \eta_{2x}\mathcal{B} = 0.$$

- **Lean repair**: `Papers.arxiv_2312_14349.kdvNegThree_grade_neg_two`, `Papers.arxiv_2312_14349.kdvNegThree_grade_neg_three`, `Papers.arxiv_2312_14349.kdvNegThree_grade_neg_four`, `Papers.arxiv_2312_14349.kdvNegThree_grade_neg_five_eq`, and `Papers.arxiv_2312_14349.kdvNegThree_zeroCurvature_iff` in `Papers/arxiv_2312_14349/KdVHierarchy.lean`.

---

### 3. Coefficient of $E_{-\alpha}^{(-1)}$ in the Miura-Gauge Transform of $A_{t_{-2}}^{\mathrm{mKdV}}$ (Section 4, eq. (50), line 460)

### Source statement
In Section 4 (lines 454–461), applying the Miura-gauge transformation $A_{\tau_{-1}}^{\mathrm{KdV}} = S_1 A_{t_{-2}}^{\mathrm{mKdV}} S_1^{-1} + S_1 \partial_{t_{-2}} S_1^{-1}$ with $S_1 = e^{\phi_x E_{-\alpha}^{(0)}}$ to $A_{t_{-2}}^{\mathrm{mKdV}}$ is printed in eq. (50) as
$$A_{\tau_{-1}}^{\mathrm{KdV}} = 2 e^{-2\phi} d^{-1}(e^{2\phi})\left(E_\alpha^{(-1)} + E_{-\alpha}^{(0)}\right) + \frac{\eta_{x,t_{-2}}}{4} h^{(-1)} + 8\left(\phi_x - \phi_x^2 e^{-2\phi} d_x^{-1} e^{2\phi}\right) E_{-\alpha}^{(-1)}.$$

### Discrepancy and counterexample
By eqs. (41)–(42), conjugation by $S_1 = e^{\phi_x E_{-\alpha}^{(0)}}$ maps $h^{(-1)} \mapsto h^{(-1)} + 2\phi_x E_{-\alpha}^{(-1)}$ and $2 e^{-2\phi} d^{-1}(e^{2\phi}) E_\alpha^{(-1)} \mapsto 2 e^{-2\phi} d^{-1}(e^{2\phi})\left(E_\alpha^{(-1)} - \phi_x h^{(-1)} - \phi_x^2 E_{-\alpha}^{(-1)}\right)$. Collecting the $E_{-\alpha}^{(-1)}$ component yields the factor $2\left(\phi_x - \phi_x^2 e^{-2\phi} d^{-1}(e^{2\phi})\right)$ rather than $8\left(\phi_x - \phi_x^2 e^{-2\phi} d^{-1}(e^{2\phi})\right)$. Consistently, under the paper's deduced relation eq. (51), $\eta_{\tau_{-1}} = 4 e^{-2\phi} d^{-1}(e^{2\phi})$, the numerator $2\eta_x\eta_{\tau_{-1}} - \eta_{2x,\tau_{-1}}$ in eq. (48) equals $8\left(\phi_x - \phi_x^2 e^{-2\phi} d^{-1}(e^{2\phi})\right)$, so dividing by the denominator $4$ in $\frac{2\eta_x\eta_{\tau_{-1}} - \eta_{2x,\tau_{-1}}}{4} E_{-\alpha}^{(-1)}$ gives the coefficient $2\left(\phi_x - \phi_x^2 e^{-2\phi} d^{-1}(e^{2\phi})\right)$.

- **Lean counterexample**: `Papers.arxiv_2312_14349.miuraGaugeTransform_mkdvNegTwo_ne_printed` in `Papers/arxiv_2312_14349/MiuraTransformation.lean`.

### Repaired statement
With the factor $2$ on the $E_{-\alpha}^{(-1)}$ term,
$$S_1 A_{t_{-2}}^{\mathrm{mKdV}} S_1^{-1} + S_1 \partial_{t_{-2}} S_1^{-1} = 2 e^{-2\phi} d^{-1}(e^{2\phi})\left(E_\alpha^{(-1)} + E_{-\alpha}^{(0)}\right) + \frac{\eta_{x,t_{-2}}}{4} h^{(-1)} + 2\left(\phi_x - \phi_x^2 e^{-2\phi} d^{-1}(e^{2\phi})\right) E_{-\alpha}^{(-1)},$$
which agrees identically in all graded components with $A_{\tau_{-1}}^{\mathrm{KdV}}$ (eq. (48)) under eq. (51), $\eta_{\tau_{-1}} = 4 e^{-2\phi} d^{-1}(e^{2\phi})$.

- **Lean repair**: `Papers.arxiv_2312_14349.miuraGaugeTransform_mkdvNegTwoTemporalLax` and `Papers.arxiv_2312_14349.miuraGaugeTransform_mkdvNegTwo_eq_kdvNegOneTemporalLax` in `Papers/arxiv_2312_14349/MiuraTransformation.lean`.
