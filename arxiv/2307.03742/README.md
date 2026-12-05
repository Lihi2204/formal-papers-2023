# Fine Error Bounds for Approximate Asymmetric Saddle-Point Problems (`arXiv:2307.03742`)

Lean 4 formalization of Vitoriano Ruas, *Fine error bounds for approximate asymmetric saddle point
problems* (`arXiv:2307.03742`), verified under standard Lean axioms.

## Formalization Notes

The notes below record minor statement discrepancies identified while formalizing Vitoriano Ruas,
*Fine error bounds for approximate asymmetric saddle point problems* (`arXiv:2307.03742`,
`main.tex`) in Lean 4. Every amended statement and every
counterexample below is formalized and machine-checked under standard Lean axioms.

### 1. Continuity Constant of the Asymmetric Block Bilinear Form (`main.tex:177`, equation `(7)` at `main.tex:200`)

- **Compiled statement**: At `main.tex:177` (and equation `(7)` at `main.tex:200`), for
  $c((p; u), (q; v)) := a(p, q) + b(u, q) + d(p, v)$ on the $\ell^2$-product Hilbert spaces
  $W = P \times U$ and $Z = Q \times V$, the text sets $\|c\| := \max[\|a\|, \|b\|, \|d\|]$.
- **Note**: Because $c$ has three nonzero off-diagonal/diagonal blocks $(a, b, d)$, the
  operator norm of $c$ with respect to the $\ell^2$-product norms on $W$ and $Z$ can exceed
  $\max[\|a\|, \|b\|, \|d\|]$ by up to the golden-ratio factor $\varphi = (1 + \sqrt{5})/2$.
- **Counterexample**: Take $P = Q = U = V = \mathbb{R}$ and $a(p, q) = p q$, $b(u, q) = u q$,
  $d(p, v) = p v$, so $\|a\| = \|b\| = \|d\| = 1$ and $\max[\|a\|, \|b\|, \|d\|] = 1$. At
  $w = z = (1, 1)$ we have $\|w\|_W = \|z\|_Z = \sqrt{2}$, yet
  $$c((1, 1), (1, 1)) = 3 > 2 = \max[\|a\|, \|b\|, \|d\|] \, \|w\|_W \, \|z\|_Z$$
  (formalized in `Papers.«arxiv-2307.03742».exists_not_norm_asymmetricSaddleForm_le_max`).
- **Formalization**: For all continuous bilinear forms $a, b, d$,
  $$\|c\| \le \frac{1 + \sqrt{5}}{2} \max[\|a\|, \|b\|, \|d\|],$$
  which is attained by the block matrix $\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$
  (formalized in `Papers.«arxiv-2307.03742».abs_asymmetricSaddleForm_le` and
  `Papers.«arxiv-2307.03742».norm_asymmetricSaddleForm_le`). All downstream error estimates using
  the operator norm $\|c\|$ remain valid verbatim.

### 2. Subspace Inclusion Direction for Vanishing Subspace Gap (`main.tex:345`, equation `(22)` at `main.tex:342-343`)

- **Compiled statement**: Following Kato (1966), $\Gamma(\mathcal{W}_1, \mathcal{W}_2)$ is
  defined in `(22)` (`main.tex:342-343`) as
  $$\Gamma(\mathcal{W}_1, \mathcal{W}_2) = \sup_{w_1 \in \mathcal{W}_1,\, \|w_1\|_{\mathcal{W}} = 1} \inf_{w_2 \in \mathcal{W}_2} \|w_1 - w_2\|_{\mathcal{W}},$$
  and `main.tex:345` states that $\Gamma(\mathcal{W}_1, \mathcal{W}_2) = 0$ whenever *either* of
  the spaces $\mathcal{W}_1$ and $\mathcal{W}_2$ is a subspace of the other.
- **Note**: $\Gamma(\mathcal{W}_1, \mathcal{W}_2)$ is the nonsymmetric gap from
  $\mathcal{W}_1$ to $\mathcal{W}_2$. It vanishes whenever $\mathcal{W}_1 \subseteq \mathcal{W}_2$,
  but need not vanish when $\mathcal{W}_2 \subsetneq \mathcal{W}_1$.
- **Counterexample**: On $\mathcal{W} = \mathbb{R}$ with $\mathcal{W}_1 = \mathbb{R}$ and
  $\mathcal{W}_2 = \{0\}$, we have $\mathcal{W}_2 \subseteq \mathcal{W}_1$ yet
  $\Gamma(\mathcal{W}_1, \mathcal{W}_2) = 1 \ne 0$
  (formalized in `Papers.«arxiv-2307.03742».exists_subspaceGap_ne_zero_of_superset`).
- **Formalization**: Restrict the vanishing statement to $\mathcal{W}_1 \subseteq \mathcal{W}_2$
  (formalized in `Papers.«arxiv-2307.03742».subspaceGap_eq_zero_of_le`).

### 3. Kernel Subspace and Triangle-Inequality Factors in Componentwise Error Bounds (equations `(23)` at `main.tex:351-354` and `(24)` at `main.tex:358-360`)

- **Compiled statement**: Following Dupire (1985), `(23)` (`main.tex:352-353`)
  and `(24)` (`main.tex:359`) state
  $$\|\tilde{p} - p\|_{\tilde{P}} \le \frac{\|a\|\|d\|}{\alpha\delta} \inf_{r \in P}\|\tilde{p} - r\|_{\tilde{P}} + \frac{\|b\|}{\alpha}\Gamma(R, \tilde{R}) \inf_{y \in U}\|\tilde{u} - y\|_{\tilde{U}},$$
  $$\|\tilde{u} - u\|_{\tilde{U}} \le \frac{\|a\|^2\|d\|}{\alpha\beta\delta} \inf_{r \in P}\|\tilde{p} - r\|_{\tilde{P}} + \frac{\|b\|}{\beta}\left[1 + \frac{\|a\|}{\alpha}\Gamma(R, \tilde{R})\right] \inf_{y \in U}\|\tilde{u} - y\|_{\tilde{U}}.$$
- **Note**:
  1. In the asymmetric setting where $b : U \times Q \to \mathbb{R}$ and
     $d : P \times V \to \mathbb{R}$ are distinct bilinear forms, the first Galerkin equation
     $a(\tilde{p} - p, q) + b(\tilde{u} - u, q) = 0$ is tested against $q \in S := \ker(B_h) \subseteq Q$
     rather than $R := \ker(D_h) \subseteq P$. Consequently, the multiplier coupling term involves
     $\Gamma(S, \tilde{S})$ where $\tilde{S} := \ker(\tilde{B}) \subseteq \tilde{Q}$ (which
     coincides with $\Gamma(R, \tilde{R})$ in the symmetric case $P = Q$, $U = V$, $b = d^*$
     considered in Dupire (1985)).
  2. When applying the triangle inequality $\|\tilde{p} - p\| \le \|\tilde{p} - w_h\| + \|p - w_h\|$
     and $\|\tilde{u} - u\| \le \|\tilde{u} - y\| + \|u - y\|$, the leading approximation factors
     carry $(1 + \cdot)$ terms: $(1 + \|a\|/\alpha)(1 + \|d\|/\delta)$ in the primal bound and a
     leading $1 + \cdots$ on the multiplier best-approximation term.
- **Counterexample**: Take $\tilde{P} = \tilde{Q} = \tilde{U} = \tilde{V} = \mathbb{R}$ with
  $P = Q = \mathbb{R}$, $U = V = \{0\}$, $a(p, q) = p q$, $b(u, q) = u q$, $d(p, v) = 0$,
  $(\tilde{p}, \tilde{u}) = (0, 1)$, and $(p, u) = (1, 0)$ (with $\alpha = \beta = \delta = 1$ and
  $R = \tilde{R} = \mathbb{R}$, so $\Gamma(R, \tilde{R}) = 0$). All dimension, inf–sup, and
  Galerkin equations hold with $\|\tilde{p} - p\| = 1$, whereas the right-hand side of
  `(23)` evaluates to $0 < 1$
  (formalized in `Papers.«arxiv-2307.03742».exists_not_uncorrected_primal_error_bound`).
- **Formalization**: Formalized with $\Gamma(S, \tilde{S})$ and the $(1 + \cdot)$ triangle-inequality
  factors in `Papers.«arxiv-2307.03742».primal_asymmetricSaddle_error_bound`,
  `Papers.«arxiv-2307.03742».primal_asymmetricSaddle_error_bound_of_ker_le`, and
  `Papers.«arxiv-2307.03742».multiplier_asymmetricSaddle_error_bound`.

## Source & Attribution

- **Title**: *Fine error bounds for approximate asymmetric saddle point problems*
- **Author(s)**: Vitoriano Ruas
- **Copyright**: Copyright © 2023 Vitoriano Ruas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.03742 (`arXiv:2307.03742`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries of Sections 2–5 of
`arXiv:2307.03742` (`main.tex`) are formalized and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside namespace
`Papers.«arxiv-2307.03742»`.

## Module Structure

- `Papers/arxiv-2307.03742.lean`: Root export module importing all three formalization components.
- `Papers/arxiv-2307.03742/Preparatory.lean`: Preparatory Hilbert-space operator theory and
  Dupire's two-variable maximum inequality (Section 2).
- `Papers/arxiv-2307.03742/WeakCoercivity.lean`: Asymmetric saddle-point bilinear forms, sharp
  golden-ratio continuity bound, Riesz operators `opB` and `opD`, explicit stability constant
  `gammaConst`, weak coercivity and invertibility under three subsystem inf–sup conditions, and
  a concrete non-vacuity witness (Section 3).
- `Papers/arxiv-2307.03742/ErrorBounds.lean`: Discrete well-posedness, the Kato–Xu–Zikatanov
  Hilbert projection norm bound `‖I - Π‖ ≤ ‖Π‖`, global best-approximation error estimates,
  symmetric specialization and comparison with `γ̄`, subspace gap `subspaceGap`, componentwise
  primal and multiplier error estimates, and counterexamples for minor statement discrepancies
  (Sections 4–5).
- `## Formalization Notes`: Formalization notes and counterexamples for minor
  statement discrepancies in the source preprint.

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration (`Papers.«arxiv-2307.03742».*`) |
|:--- |:--- |
| Lemma 2.1 (`main.tex:81-85`) | `conorm_eq_opNorm_symm_inv` |
| Proposition 2.2, `(2)` (`main.tex:105-113`) | `exists_infSup_iff_isClosed_range_and_ker_eq_bot`, `exists_infSup_iff_surjective_adjoint` |
| Corollary 2.3 (`main.tex:129-132`) | `rangeEquivOfInfSup`, `isGreatest_infSup_bound` |
| Corollary 2.4, `(3)` (`main.tex:137-144`) | `adjoint_infSup_on_ker_adjoint_orth` |
| Lemma 2.5 (`main.tex:156-163`) | `dupire_max_ineq` |
| Bilinear form `(5)` (`main.tex:172-174`) | `asymmetricSaddleForm` |
| Continuity bound `(7)` (`main.tex:176-177`, `198-201`) | `abs_asymmetricSaddleForm_le`, `norm_asymmetricSaddleForm_le`, `exists_not_norm_asymmetricSaddleForm_le_max` |
| Riesz operators `(6)` (`main.tex:179-194`) | `opB`, `opD`, `norm_opB_le`, `norm_opD_le`, `norm_adjoint_opD_le` |
| Stability constants `(15)`, `(16)` (`main.tex:276-285`) | `nuConst`, `gammaConst`, `nuConst_pos`, `gammaConst_pos` |
| Theorem 3.1, `(8)`, `(9)` (`main.tex:208-293`) | `asymmetricSaddleForm_satisfiesInfSupWith`, `weak_coercivity_asymmetric_saddle`, `weak_coercivity_asymmetric_saddle_sSup`, `exists_asymmetricSaddle_nonvacuity_witness` |
| Discrete problem `(18)` (`main.tex:304-306`) | `existsUnique_discrete_asymmetricSaddle` |
| Global error bound `(19)` (`main.tex:312-314`) | `norm_id_sub_proj_le_norm_proj`, `global_asymmetricSaddle_error_bound` |
| Symmetric constants `(20)`, `(21)` (`main.tex:324-335`) | `symmetricLambdaConst`, `symmetricGammaConst`, `symmetricGammaBar`, `gammaConst_eq_symmetricGammaConst`, `symmetricGammaConst_lt_symmetricGammaBar` |
| Subspace gap `(22)` (`main.tex:342-345`) | `subspaceGap`, `subspaceGap_nonneg`, `subspaceGap_le_one`, `subspaceGap_eq_zero_of_le`, `infDist_le_subspaceGap_mul_norm`, `exists_subspaceGap_ne_zero_of_superset` |
| Primal error bound `(23)` (`main.tex:351-355`) | `primal_asymmetricSaddle_error_bound`, `primal_asymmetricSaddle_error_bound_of_ker_le`, `exists_not_uncorrected_primal_error_bound` |
| Multiplier error bound `(24)` (`main.tex:358-360`) | `multiplier_asymmetricSaddle_error_bound` |
