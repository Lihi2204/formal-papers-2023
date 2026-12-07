# Geometric Properties for a Class of Deformed Trace Functions

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Frank Hansen, *"Geometric properties for a class of deformed trace functions"* (`arXiv:2307.13097v5`, *Annals of Functional Analysis* 2024).

## Formalization Notes

The following minor typographical slips appear in the compiled LaTeX source (`main.tex`, `arXiv:2307.13097v5`, submitted 2023-07-24). Each item is verified by a compiling Lean 4 counterexample on the paper's canonical objects and paired with the intended amended theorem.

---

### 1. Subscript $\exp_q$ for $\exp_p$ in Lemma 1.1

- **Source location**: Section 1.1, Lemma 1.1, `main.tex:105–108` (`arXiv:2307.13097v5`).
- **Compiled statement**:
  > *"Furthermore, take arbitrary $q \ne 0$ and set $\beta = 1 + (p - 1)/q$. For any $x \in \mathbf{R}$ in the domain of $\exp_q$, we obtain that $qx$ is in the domain of $\exp_\beta$ and that $(\exp_p x)^q = \exp_\beta(qx)$."*
- **Note**: The hypothesis *"in the domain of $\exp_q$"* writes subscript $q$ in place of $p$. In the proof (`main.tex:120–124`), the author writes $\log_\beta(\exp_p x)^q = q \log_p(\exp_p x) = qx$, which requires $x$ to lie in the domain of $\exp_p$. When $p = 3$, $q = 2$, and $x = -3/4$, we have $x(q - 1) + 1 = 1/4 > 0$, so $x$ lies in the domain of $\exp_q = \exp_2$; however, $\beta = 1 + (3 - 1)/2 = 2$ and $(qx)(\beta - 1) + 1 = (-3/2)(1) + 1 = -1/2 < 0$, so $qx$ does not lie in the domain of $\exp_\beta$.
- **Counterexample & Amended Theorem**:
  - Counterexample: `Papers.arxiv_2307_13097.not_inDeformedExpDomain_mul_of_inDeformedExpDomain_snd` in `Papers/arxiv_2307_13097/DeformedLogExp.lean`.
  - Amended statements (assuming `InDeformedExpDomain p x`, and in matrix form `InMatrixDeformedExpDomain p M`): `Papers.arxiv_2307_13097.rpow_deformedExp` (`DeformedLogExp.lean`) and `Papers.arxiv_2307_13097.rpow_matrixDeformedExp` (`Variational.lean`).

```lean
import Papers.arxiv_2307_13097

open Papers.arxiv_2307_13097

example :
    InDeformedExpDomain (2 : ℝ) (-3 / 4) ∧
      ¬ InDeformedExpDomain (1 + ((3 : ℝ) - 1) / 2) (2 * (-3 / 4)) :=
  not_inDeformedExpDomain_mul_of_inDeformedExpDomain_snd
```

---

### 2. Exponent $A^p$ for $A^{p-1}$ in Corollary 3.1

- **Source location**: Section 3, Corollary 3.1, `main.tex:351–354` (`arXiv:2307.13097v5`).
- **Compiled statement**:
  > *"Suppose $q/(p - 1) > 0$. Then $\varphi_{p,q}^L(A)$ is convex (concave) if and only if the trace function $A \to \mathrm{Tr}\bigl(H^* A^p H\bigr)^{q/(p-1)}$ is convex (concave)."*
- **Note**: Equation (3) immediately preceding Corollary 3.1 (`main.tex:345`) expands
  $$\varphi^L_{p,q}(A) = \mathrm{Tr}\bigl[I - H^* H + (p - 1)L + H^* A^{p-1} H\bigr]^{q/(p-1)},$$
  with exponent $p - 1$ on $A$ (matching `main.tex:410` in the proof of Lemma 3.2 and `main.tex:559` in Section 4.1, which notes *"By replacing $p$ with $p - 1$ and applying Corollary 3.1"*). With the literal exponent $A^p$:
  1. **Concave failure** ($p = 2, q = 1$, so $q/(p - 1) = 1 > 0$): for every dimension $m$, Hermitian $L \ge 0$, and contraction $H$, $\varphi^L_{2,1}(A) = \mathrm{Re}\,\mathrm{tr}(I - H^* H + L + H^* A H)$ is affine and hence concave on positive definite matrices, whereas $A \mapsto \mathrm{tr}(H^* A^2 H)$ at $H = I_2$ is $A \mapsto \mathrm{tr}(A^2)$, which fails concavity on $2 \times 2$ positive definite matrices.
  2. **Convex failure** ($p = 1/2, q = -1/2$, so $q/(p - 1) = 1 > 0$): for every dimension $m$, Hermitian $L \le 0$, and contraction $H$, $\varphi^L_{1/2,-1/2}(A) = \mathrm{Re}\,\mathrm{tr}(I - H^* H - \tfrac{1}{2}L + H^* A^{-1/2} H)$ is convex on positive definite matrices, whereas $A \mapsto \mathrm{tr}(H^* A^{1/2} H)$ at $H = I_2$ is $A \mapsto \mathrm{tr}(A^{1/2})$, which fails convexity on $2 \times 2$ positive definite matrices.
- **Counterexamples & Amended Theorems**:
  - Counterexamples: `Papers.arxiv_2307_13097.not_concaveOn_psiTraceFun_two_one_fin_two` and `Papers.arxiv_2307_13097.not_convexOn_psiTraceFun_half_neg_half_fin_two` in `Papers/arxiv_2307_13097/SymmetryAndConcavity.lean`.
  - Repaired equivalences (with $A^{p-1}$): `Papers.arxiv_2307_13097.forall_convexOn_phiTraceFun_iff_psiTraceFun_zero` and `Papers.arxiv_2307_13097.forall_concaveOn_phiTraceFun_iff_psiTraceFun_zero` (`SymmetryAndConcavity.lean`).

```lean
import Papers.arxiv_2307_13097

open Papers.arxiv_2307_13097
open scoped Matrix.Norms.L2Operator

example :
    (0 : ℝ) < (1 : ℝ) / (2 - 1) ∧
    (∀ (m : ℕ) (L H : Matrix (Fin m) (Fin m) ℝ),
      L.IsHermitian → (((2 : ℝ) - 1) • L).PosSemidef → ‖H‖ ≤ 1 →
      ConcaveOn ℝ {A : Matrix (Fin m) (Fin m) ℝ | A.PosDef} (phiTraceFun L H 2 1)) ∧
    ¬ ConcaveOn ℝ {A : Matrix (Fin 2) (Fin 2) ℝ | A.PosDef} (psiTraceFun 0 1 2 1) :=
  not_concaveOn_psiTraceFun_two_one_fin_two

example :
    (0 : ℝ) < (-(1 / 2 : ℝ)) / (1 / 2 - 1) ∧
    (∀ (m : ℕ) (L H : Matrix (Fin m) (Fin m) ℝ),
      L.IsHermitian → (((1 / 2 : ℝ) - 1) • L).PosSemidef → ‖H‖ ≤ 1 →
      ConvexOn ℝ {A : Matrix (Fin m) (Fin m) ℝ | A.PosDef}
        (phiTraceFun L H (1 / 2) (-(1 / 2)))) ∧
    ¬ ConvexOn ℝ {A : Matrix (Fin 2) (Fin 2) ℝ | A.PosDef} (psiTraceFun 0 1 (1 / 2) 1) :=
  not_convexOn_psiTraceFun_half_neg_half_fin_two
```

## Source & Attribution

- **Title**: *Geometric properties for a class of deformed trace functions*
- **Author(s)**: Frank Hansen
- **Copyright**: Copyright © 2023 Frank Hansen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.13097 (`arXiv:2307.13097v5`); DOI: https://doi.org/10.1007/s43034-024-00353-w; *Annals of Functional Analysis* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2307.13097v5` are formalized over an arbitrary `RCLike` scalar field `𝕜` ($\mathbb{R}$ or $\mathbb{C}$) and finite matrix index types, and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`s.

Two typographical slips in the compiled LaTeX statements (`main.tex` lines 105–108 and 351–354) are documented with formal counterexamples and amended statements in `## Formalization Notes`.

## Module Structure

| Source Location | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Section 1.1 (`main.tex:52–125`), Eq. (1), Lemma 1.1 | Scalar $p$-deformed logarithm $\log_p$ and exponential $\exp_p$, natural domain `InDeformedExpDomain`, integral and derivative formulas, $p \to 1$ convergence, and power-scaling identities (Lemma 1.1) | `Papers.arxiv_2307_13097.DeformedLogExp` (`deformedLog`, `InDeformedExpDomain`, `deformedExp`, `deformedLog_eq_integral`, `hasDerivAt_deformedLog`, `hasDerivAt_deformedExp`, `deformedLog_rpow`, `rpow_deformedExp`, `not_inDeformedExpDomain_mul_of_inDeformedExpDomain_snd`) |
| Section 1.2 (`main.tex:128–179`), Lemma 1.2 | Partial-minimization and partial-maximization convexity and concavity lemmas | `Papers.arxiv_2307_13097.DeformedLogExp` (`convexOn_sInf_snd`, `convexOn_sSup_snd`, `concaveOn_sInf_snd`, `concaveOn_sSup_snd`) |
| Section 1.3 (`main.tex:183–207`), Proposition 1.3 | Tracial Young inequalities for positive definite matrices (Proposition 1.3) | `Papers.arxiv_2307_13097.DeformedLogExp` (`re_trace_rpow_mul_rpow_le`, `le_re_trace_rpow_mul_rpow`, `re_trace_rpow_mul_rpow_self`) |
| Section 1.1 (`main.tex:52–66`) & Section 2 (`main.tex:213–320`), Proposition 2.1, Lemma 2.2 | Quantum Tsallis entropy $S_p(\rho) = -\mathrm{tr}(\rho \log_p \rho)$ and $p \to 1$ convergence to von Neumann entropy, matrix deformed logarithm and exponential (`matrixDeformedLog`, `matrixDeformedExp`), variational trace expressions (Proposition 2.1), Klein's inequality, and block-matrix reduction for $\psi_{L,H}(A) = \mathrm{tr}(L + H^* A^p H)^s$ (Lemma 2.2) plus the $s < 0$ counterexample | `Papers.arxiv_2307_13097.Variational` (`quantumTsallisEntropy`, `quantumTsallisEntropy_eq_neg_re_trace_mul_deformedLog`, `tendsto_quantumTsallisEntropy_one`, `matrixDeformedLog`, `matrixDeformedExp`, `re_trace_eq_sSup_varDeformedObj`, `re_trace_eq_sInf_varDeformedObj`, `re_trace_sub_le_relativeEntropy`, `psiTraceFun`, `forall_convexOn_psiTraceFun_iff_zero`, `forall_concaveOn_psiTraceFun_iff_zero`, `psiTraceFun_neg_s_counterexample_fin_two`) |
| Section 3 (`main.tex:322–394`), Eqs. (2)–(8) | Contraction domain membership, main deformed trace function $\varphi^L_{p,q}(A)$ (Eq. (2)), power-form and $\exp_\beta$ identities (Eqs. (3)–(5)), and variational kernels $F(X, A)$ and $G(X, A)$ (Eqs. (6)–(8)) | `Papers.arxiv_2307_13097.MainTraceFunction` (`posDef_one_sub_conjTranspose_mul_self_add_rpow`, `inMatrixDeformedExpDomain_add_conjTranspose_mul_deformedLog`, `phiTraceFun`, `phiTraceFun_eq_psiTraceFun`, `phiTraceFun_eq_re_trace_matrixDeformedExp_beta`, `phiVarF`, `phiVarG`, `phiTraceFun_eq_sSup_phiVarF`, `phiTraceFun_eq_sInf_phiVarF`, `phiVarF_eq_linear_add_phiVarG`) |
| Section 3 (`main.tex:350–466`), Corollary 3.1, Lemma 3.2, Eq. (9), Proposition 3.3 | Equivalence with $\psi_{0,H}$ (Corollary 3.1), scaling identities (Eq. (9)) and reflection symmetry $p \mapsto 2 - p$ (Lemma 3.2), and operator concavity of $(K + H^* A^p H)^s$ for $-1 \le p, s \le 0$ (Proposition 3.3) | `Papers.arxiv_2307_13097.SymmetryAndConcavity` (`mul_phiTraceFun_smul`, `forall_convexOn_phiTraceFun_iff_psiTraceFun_zero`, `forall_concaveOn_phiTraceFun_iff_psiTraceFun_zero`, `forall_convexOn_phiTraceFun_two_sub`, `forall_concaveOn_phiTraceFun_two_sub`, `concaveOn_rpow_add_conjTranspose_rpow_mul`) |
| Section 4 (`main.tex:470–609`), Theorem 4.1, Corollary 4.2 | Continuity of $\varphi^L_{p,q}$ as $p \to 1^\pm$, concavity and convexity of $\varphi^L_{p,q}(A)$ across all five parameter regimes (Theorem 4.1), kernel-projection regularization and all five concavity/convexity regimes for $\Upsilon^K_{p,s}(A) = \mathrm{tr}(K + H^* A^p H)^s$ (Corollary 4.2), $K = 0$ inversion duality, and non-commuting $2 \times 2$ witnesses | `Papers.arxiv_2307_13097.MainTheoremCases`, `Papers.arxiv_2307_13097.MainTheorem` (`concaveOn_phiTraceFun_first`, `concaveOn_phiTraceFun_second`, `convexOn_phiTraceFun_third`, `convexOn_phiTraceFun_fourth`, `convexOn_phiTraceFun_fifth`, `concaveOn_phiTraceFun_main`, `convexOn_phiTraceFun_main`, `upsilonTraceFun`, `concaveOn_upsilonTraceFun_main`, `convexOn_upsilonTraceFun_main`) |

## Shared Mathematical Infrastructure

- `PaperLib.Analysis.Matrix.AndoConvexity` — sub-unit extended Lieb power concavity (`p, q ≥ 0`, `p + q ≤ 1`) and Ando's joint convexity theorem (Ando 1979, Corollary 6.3) for $(X, Y) \mapsto \mathrm{Re}\,\mathrm{tr}(X^p K^* Y^q K)$ across all three exponent regimes (`-1 ≤ p, q ≤ 0`; `-1 ≤ p ≤ 0` with `1 - p ≤ q ≤ 2`; and `-1 ≤ q ≤ 0` with `1 - q ≤ p ≤ 2`), proved under standard Lean axioms.
