# Formalization of `arXiv:2309.08306v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuxia Liang and Jonathan R. Partington, *Cyclic nearly invariant subspaces
for semigroups of isometries* (`main.tex`, `arXiv:2309.08306v2`). Every numbered
definition, lemma, proposition, theorem, corollary, remark, and example in the paper is formalized
inside `namespace Papers.arxiv_2309_08306` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with five verified mathematical discrepancies in the compiled
source text formally disproved and replaced by sharp repaired characterizations (see
[Formalization Notes](#formalization-notes) below).

## Formalization Notes

Five mathematical discrepancies were discovered in Yuxia Liang and Jonathan R. Partington,
*Cyclic nearly invariant subspaces for semigroups of isometries* (`arXiv:2309.08306v2`, `main.tex`;
published in *Mathematische Zeitschrift*, 2024, DOI `10.1007/s00209-024-03534-4`). Each is
formally disproved under all standing and local hypotheses and paired with a sharp adjusted
characterization verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Theorems 2.8 & 2.9 (`main.tex:221–228`, `main.tex:231–240`) and Remark 2.10 (`main.tex:242–244`)**: Omitted the Beurling forward-invariant branch $(\varphi \circ \psi_1) H^2(\mathbb{D})$ (disproved for Theorems 2.8–2.9 by `Papers.arxiv_2309_08306.beurling_counterexample_not_modelSpace_hitt_branch` and for Remark 2.10's infinite-generator semigroup by `Papers.arxiv_2309_08306.beurling_counterexample_list_prod_not_modelSpace_hitt_branch`; repaired by the full two-branch and non-$T_{\psi_1}$-invariant single-branch characterizations).
2. **Remark 2.5(2) (`main.tex:200–202`)**: Non-model-space property of $C_\psi(K_\theta)$ for $\theta(0) \neq 0$ fails when $a = 0$ or $\theta$ is unimodular constant (disproved by `Papers.arxiv_2309_08306.map_modelSpace_eq_modelSpace_at_center_zero_counterexample` and `Papers.arxiv_2309_08306.map_modelSpace_one_eq_modelSpace_one_counterexample`; sharp iff in `Papers.arxiv_2309_08306.forall_map_modelSpace_ne_iff_of_diskFunction_zero_ne_zero`).
3. **Lemma 3.9 (`main.tex:378–379`)**: Sufficiency requires $k$ to be an outer Smirnov ratio (disproved for general $k \in H(\mathbb{D})$ by `Papers.arxiv_2309_08306.atomicSingularInner_counterexample_lem_ker`; adjusted formulation in `Papers.arxiv_2309_08306.camara_partington_ker_toeplitz_iff`).
4. **Propositions 4.6, 4.7, 4.9 and Theorems 4.8, 4.10 (`main.tex:432–454`, `main.tex:458–470`, `main.tex:473–474`, `main.tex:482–484`, `main.tex:487–489`)**: Evaluating boundary $\overline{z} = 1/z$ at $z = 0$ missed a codimension-$1$ orthogonal complement for every unit-circle zero $w \neq 1$ (and every finite imaginary-axis zero $i y_k \in i\mathbb{R}$). Formally disproved by `Papers.arxiv_2309_08306.diskSpanA_add_circle_ne_modelSpace_of_ne_one`, `Papers.arxiv_2309_08306.diskSpanA_diskCirclePoly_ne_modelSpace_of_exists_ne_one`, `Papers.arxiv_2309_08306.diskSpanA_toeplitz_mul_diskCirclePoly_ne_of_exists_ne_one`, `Papers.arxiv_2309_08306.halfPlaneSpanN_halfPlaneImagZeroRational_ne_halfPlaneModelSpace`, and `Papers.arxiv_2309_08306.halfPlaneSpanN_halfPlaneToeplitz_imagZeroRational_ne`; exact sharp characterizations proved in `DiskPolySpan.lean`, `DiskRationalOuter.lean`, and `HalfPlaneRationalOuter.lean`.
5. **Example 4.12(1)–(2) (`main.tex:498–508`)**: In (1), the invertible multiplier is $\widetilde{F}_m(s) = (1+s) F_m(s)$ rather than $F_m(s)$ (disproved for every $m \in \mathbb{N}_0$, including all $m \ge 1$, by `Papers.arxiv_2309_08306.not_isUnit_ex411FLinf` and `Papers.arxiv_2309_08306.ex411FLinf_map_ne_halfPlaneSpanN`); in (2), the cyclic generator is $H_m(s)/(1+s)$ and $H_m$ need not be invertible for $m \ge 3$ (disproved by `Papers.arxiv_2309_08306.not_memLp_two_ex411H_singleton` and `Papers.arxiv_2309_08306.exists_strictMono_three_terms_not_isUnit_ex411H`; repaired under $H_m \in H^\infty(\mathbb{C}_+)^\times$, with automatic two-term validity).

---

### 1. Missing Forward-Invariant Beurling Branch in Theorems 2.8, 2.9, and Remark 2.10

- **Source location**: `main.tex` lines 221–228
  (Theorem 2.8), lines 231–240 (Theorem 2.9), and
  lines 242–244 (Remark 2.10), `arXiv:2309.08306v2`.
- **Note**: In Hitt's characterization of closed nearly $S^*$-invariant subspaces
  $M \subseteq H^2(\mathbb{D})$ (Theorem 1.1), the $S^*$-invariant subspace $K$ can be either a
  proper model space $K_\theta$ ($\theta$ inner) or the full space $K = H^2(\mathbb{D})$ (yielding
  the Beurling-type forward-invariant subspaces $\varphi H^2(\mathbb{D})$ with $\varphi$ inner and
  $\varphi(0) \neq 0$). Theorems 2.8, 2.9, and Remark 2.10 state the classification solely in terms
  of proper model spaces $K_\theta$, omitting the Beurling branch
  $M = (\varphi \circ \psi_1) H^2(\mathbb{D})$ with $\varphi$ inner and $\varphi(0) \neq 0$,
  $\varphi(\psi_1(a_k)) \neq 0$. Because no model space $K_\theta$ contains a nonzero
  shift-invariant subspace, this Beurling branch is strictly disjoint from the model-space branch.
- **Formal counterexamples**:
  - `Papers.arxiv_2309_08306.beurling_counterexample_not_modelSpace_hitt_branch`
    (`Papers/arxiv_2309_08306/DiscreteSemigroup/ArbitrarySemigroup.lean`) constructs
    $\psi_1(z) = -z$ ($a_1 = 0$), $\psi_2(z) = (1/3 - z)/(1 - z/3)$ ($a_2 = 1/3 \neq a_1$), and
    $b(z) = (1/2 - z)/(1 - z/2)$, and proves that $M = (b \circ \psi_1) H^2(\mathbb{D})$ is
    closed, nontrivial ($M \neq \bot, \top$), and nearly $T_{\psi_1^m \psi_2^n}^{-1}$-invariant for
    all $m, n \in \mathbb{N}$ (Theorems 2.8–2.9), yet $M \neq C_{\psi_1}(\mathrm{ran}\,\Phi)$ for
    every inner $\theta$, every $u_0 \in H^2(\mathbb{D})$, and every linear multiplication map
    $\Phi : K_\theta \to H^2(\mathbb{D})$ realizing $k \mapsto u_0 k$.
  - `Papers.arxiv_2309_08306.beurling_counterexample_list_prod_not_modelSpace_hitt_branch`
    (`Papers/arxiv_2309_08306/DiscreteSemigroup/ArbitrarySemigroup.lean`) extends the same
    counterexample $M = (b \circ \psi_0) H^2(\mathbb{D})$ to the injective infinite sequence
    `Papers.arxiv_2309_08306.beurlingSeqCenters` ($a_0 = 0$, $a_{k+1} = 1/(k+3)$) and all finite
    operator words $\prod_i T_{\psi_{k_i}^{m_i}}^{-1}$ of Remark 2.10.
- **Formalization**: Both the complete two-branch characterizations
  (`Papers.arxiv_2309_08306.isClosed_and_isNearlyInvariant_single_iff`,
  `Papers.arxiv_2309_08306.isClosed_and_isNearlyInvariant_semigroup_two_iff`,
  `Papers.arxiv_2309_08306.isClosed_and_isNearlyInvariant_list_prod_iff`) and the exact
  single-branch characterizations under the hypothesis that $M$ is not a nonzero
  $T_{\psi_1}$-invariant subspace
  (`Papers.arxiv_2309_08306.isClosed_and_isNearlyInvariant_single_modelSpace_branch_iff`,
  `Papers.arxiv_2309_08306.isClosed_and_isNearlyInvariant_semigroup_two_modelSpace_branch_iff`,
  `Papers.arxiv_2309_08306.isClosed_and_isNearlyInvariant_list_prod_modelSpace_branch_iff`) are
  proved.

---

### 2. Degenerate Cases in Remark 2.5(2)

- **Source location**: `main.tex` lines 200–202 (Remark 2.5(2)),
  `arXiv:2309.08306v2`.
- **Note**: Remark 2.5(2) asserts that whenever $\theta(0) \neq 0$, $C_\psi(K_\theta)$ is not
  a model space. This fails in two degenerate cases: (a) when $\psi$ fixes the origin ($a = 0$),
  since $C_\psi$ is unitary and $C_\psi(K_\theta) = K_{\theta \circ \psi}$; and (b) when $\theta$ is
  a unimodular constant, since $K_\theta = \{0\} = K_1$ so $C_\psi(K_\theta) = \{0\}$ is trivially a
  model space.
- **Formal counterexamples**:
  - `Papers.arxiv_2309_08306.map_modelSpace_eq_modelSpace_at_center_zero_counterexample`
    (`Papers/arxiv_2309_08306/DiscreteSemigroup/ModelSpaceDichotomy.lean`) proves
    $C_\psi(K_\theta) = K_{\theta \circ \psi}$ whenever $a = 0$.
  - `Papers.arxiv_2309_08306.map_modelSpace_one_eq_modelSpace_one_counterexample`
    (`Papers/arxiv_2309_08306/DiscreteSemigroup/ModelSpaceDichotomy.lean`) proves
    $C_\psi(K_\gamma) = K_1$ for every unimodular constant $\gamma \in \mathbb{T}$.
- **Formalization**:
  `Papers.arxiv_2309_08306.forall_map_modelSpace_ne_iff_of_diskFunction_zero_ne_zero`
  proves that for inner $\theta$ with $\theta(0) \neq 0$, $C_\psi(K_\theta)$ is not a model space if
  and only if $a \neq 0$ and $\theta$ is nonconstant (equivalently $K_\theta \neq \bot$).

---

### 3. Omitted Outer-Smirnov-Ratio Hypothesis in Lemma 3.9

- **Source location**: `main.tex` lines 378–379 (Lemma 3.9,
  citing `[CaP3, Theorem 3.3]`), `arXiv:2309.08306v2`.
- **Note**: Lemma 3.9 states the equivalence for a general analytic function
  $k \in H(\mathbb{D})$, omitting the hypothesis from `[CaP3, Theorem 3.3]` that $k$ be a ratio of
  outer functions (in the Smirnov class with no inner factor). Without this hypothesis, the
  sufficiency direction ($\Leftarrow$) fails: a nonconstant inner factor in $k$ divides the
  right-hand side of $h = g (\overline{k}/k) (\overline{q}/\overline{p})$ without canceling the
  strictly smaller range $k \ker T_g \subsetneq \ker T_h$.
- **Formal counterexample**:
  `Papers.arxiv_2309_08306.atomicSingularInner_counterexample_lem_ker`
  (`Papers/arxiv_2309_08306/BoundaryMultipliers.lean`) takes the atomic singular inner function
  $k(z) = \exp(-(1 + z)/(1 - z))$, $g = \overline{z}$, $p = q = 1$ (outer), and
  $h = \overline{z}\,\overline{k}^2$: all right-hand hypotheses hold ($k \in \mathcal{C}(\ker T_g)$,
  $k^{-1} \in \mathcal{C}(\ker T_h)$, $\ker T_g \neq \bot$, $\ker T_h \neq \bot$, and
  $h = g(\overline{k}/k)(\overline{q}/\overline{p})$), yet $k \ker T_g \neq \ker T_h$ because
  $\dim(k \ker T_g) = 1$ while $\ker T_h = K_{z k^2}$ has dimension $> 1$ (in fact is
  infinite-dimensional).
- **Formalization**:
  `Papers.arxiv_2309_08306.camara_partington_ker_toeplitz_iff` (the full Câmara–Partington
  equivalence with `IsOuterSmirnovRatio k` on the right-hand side) and
  `Papers.arxiv_2309_08306.camara_partington_ker_toeplitz_iff_of_isOuterSmirnovRatio` (the
  bidirectional equivalence assuming `IsOuterSmirnovRatio k`).

---

### 4. Boundary-Zero Codimension-One Error in Propositions 4.6, 4.7, 4.9 and Theorems 4.8, 4.10

- **Source location**: `main.tex` lines 432–454
  (Proposition 4.6, specifically the evaluation at $z = 0$ in lines 451–452,
  Eq. (4.2)), lines 458–470 (Proposition 4.7),
  lines 473–474 (Theorem 4.8), lines 482–484
  (Proposition 4.9), and lines 487–489 (Theorem 4.10),
  `arXiv:2309.08306v2`.
- **Note**: In the proof of Proposition 4.6 (`main.tex:451–452`), the boundary identity
  $(\overline{z} + \overline{w}) f(z) = \alpha(-w \phi^\delta(-w)\overline{z} - \phi^\delta(z))$ on
  $\mathbb{T}$ is evaluated at "$z = 0$" by setting $\overline{z} = 0$, yielding
  $f(0) = -\alpha w e^{-\delta}$ (Eq. (4.2)). However, on $\mathbb{T}$, $\overline{z} = 1/z$ has
  a simple pole at $0$; matching the coefficient of $\overline{z}$ (equivalently multiplying by $z$
  and setting $z = 0$) gives $f(0) = -\alpha w \phi^\delta(-w)$, which agrees identically with the
  subsequent line (`main.tex:453`) and produces no contradiction. In fact, for every
  $w \in \mathbb{T} \setminus \{1\}$ and $\delta > 0$, the explicit nonzero vector
  $$v_w(z) = \frac{z^2 \phi^\delta(z) - w^2 \phi^\delta(-w)}{z + w}$$
  belongs to $K_{z^2 \phi^\delta} \cap A(z + w)^\perp$, so $A(z + w)$ has codimension $1$ in
  $K_{z^2 \phi^\delta}$ rather than equaling $K_{z^2 \phi^\delta}$. This propagates directly into
  Propositions 4.7 and 4.9 and Theorems 4.8 and 4.10: only factors with $w_j = 1$ (corresponding to
  zeros at $\infty$ on $\mathbb{C}_+$) increase the degree of the inner function, whereas every
  boundary zero $w_j \in \mathbb{T} \setminus \{1\}$ (equivalently every finite imaginary-axis zero
  $i y_k \in i\mathbb{R}$) factors out as a bounded-below outer multiplier outside the model space.
  (Proposition 4.1, $A(\widetilde{p}_n) + \phi^\delta K_{z^n} = K_{z^{n+1}\phi^\delta}$, remains
  true for all $w_j \in \mathbb{T}$.)
- **Formal disproofs of the literal compiled statements**:
  - **Proposition 4.6**:
    `Papers.arxiv_2309_08306.diskSpanA_add_circle_ne_modelSpace_of_ne_one` (for all $\delta > 0$
    and $w \in \mathbb{T} \setminus \{1\}$, $A(z + w) \neq K_{z^2 \phi^\delta}$), with explicit
    witness `Papers.arxiv_2309_08306.diskSpanA_add_neg_one_ne_modelSpace` at $\delta = 1, w = -1$
    (`Papers/arxiv_2309_08306/DiskPolySpan.lean`).
  - **Proposition 4.7**:
    `Papers.arxiv_2309_08306.diskSpanA_diskCirclePoly_ne_modelSpace_of_exists_ne_one` (for all
    $\delta > 0$, $n \in \mathbb{N}$, and $w : \mathrm{Fin}\,n \to \mathbb{T}$ with some
    $w_{j_0} \neq 1$, $A(\widetilde{p}_n) \neq K_{z^{n+1}\phi^\delta}$, witnessed by
    $1 \in K_{z^{n+1}\phi^\delta} \setminus A(\widetilde{p}_n)$ in
    `Papers.arxiv_2309_08306.hardyBasis_zero_not_mem_diskSpanA_diskCirclePoly_of_exists_ne_one`)
    (`Papers/arxiv_2309_08306/DiskRationalOuter.lean`).
  - **Theorem 4.8**:
    `Papers.arxiv_2309_08306.diskSpanA_toeplitz_mul_diskCirclePoly_ne_of_exists_ne_one` and
    concrete witness `Papers.arxiv_2309_08306.diskSpanA_toeplitz_one_mul_neg_one_ne`
    (`Papers/arxiv_2309_08306/DiskRationalOuter.lean`).
  - **Proposition 4.9**:
    `Papers.arxiv_2309_08306.halfPlaneSpanN_halfPlaneImagZeroRational_lt_halfPlaneModelSpace`,
    `Papers.arxiv_2309_08306.halfPlaneSpanN_halfPlaneImagZeroRational_ne_halfPlaneModelSpace`
    (for every $n > m \ge 1$, every $y : \mathrm{Fin}\,m \to \mathbb{R}$, and every $\delta > 0$,
    $N(\prod_{k=1}^m (s - i y_k)/(1+s)^n) \subsetneq K_{((1-s)/(1+s))^n e^{-\delta s}}$), with
    concrete witness `Papers.arxiv_2309_08306.halfPlaneSpanN_imagZeroRational_counterexample` at
    $m = 1, n = 2, y = ![0], \delta = 1$
    (`Papers/arxiv_2309_08306/HalfPlaneRationalOuter.lean`).
  - **Theorem 4.10**:
    `Papers.arxiv_2309_08306.halfPlaneSpanN_halfPlaneToeplitz_imagZeroRational_ne` (strict
    inequality for every $n > m \ge 1$, every $y : \mathrm{Fin}\,m \to \mathbb{R}$, every unit
    $G_1 \in H^\infty(\mathbb{C}_+) \cap L^\infty(\mathbb{R})^\times$, and every $\delta > 0$)
    (`Papers/arxiv_2309_08306/HalfPlaneRationalOuter.lean`).
- **Adjusted formulations (exact characterizations proved in full generality)**:
  - **Proposition 4.6**:
    `Papers.arxiv_2309_08306.diskSpanA_add_one_eq_modelSpace` ($A(z + 1) = K_{z^2\phi^\delta}$),
    `Papers.arxiv_2309_08306.diskSpanA_add_circle_eq_toeplitz_modelSpace`
    ($A(z + w) = (z + w) K_{z\phi^\delta}$ for $w \neq 1$),
    `Papers.arxiv_2309_08306.diskSpanA_add_circle_eq_modelSpace_inf_orthogonal`
    ($A(z + w) = K_{z^2\phi^\delta} \ominus \mathbb{C} v_w$), and
    `Papers.arxiv_2309_08306.finrank_modelSpace_inf_orthogonal_diskSpanA_add_circle_eq_one`.
  - **Proposition 4.7**:
    `Papers.arxiv_2309_08306.diskSpanA_diskCirclePoly_eq_toeplitz_modelSpace`
    ($A(\widetilde{p}_n) = (\prod_{w_j \neq 1} (z + w_j)) K_{z^{r+1}\phi^\delta}$ where
    $r = \#\{j : w_j = 1\}$) and
    `Papers.arxiv_2309_08306.diskSpanA_diskCirclePoly_eq_modelSpace_of_eq_one`.
  - **Theorem 4.8**:
    `Papers.arxiv_2309_08306.diskSpanA_toeplitz_mul_diskCirclePoly_eq`
    ($A(q \widetilde{p}_n) = (q \prod_{w_j \neq 1} (z + w_j)) K_{z^{r+1}\phi^\delta}$).
  - **Proposition 4.9**:
    `Papers.arxiv_2309_08306.halfPlaneSpanN_halfPlaneImagZeroRational_eq`
    ($N(\prod_{k=1}^m (s - i y_k)/(1+s)^n) = (\prod_{k=1}^m \frac{s - i y_k}{1+s})
    K_{((1-s)/(1+s))^{n-m} e^{-\delta s}}$).
  - **Theorem 4.10**:
    `Papers.arxiv_2309_08306.halfPlaneSpanN_halfPlaneToeplitz_imagZeroRational_eq` and
    `Papers.arxiv_2309_08306.exists_halfPlaneImagZeroRational_factorization` (full factorization
    and exact $N(P/Q)$ formula for rational functions $P/Q \in H^2(\mathbb{C}_+)$).

---

### 5. Multiplier Normalization and Invertibility Issues in Example 4.12(1)–(2)

- **Source location**: `main.tex` lines 498–508
  (Example 4.12(1) and (2)), `arXiv:2309.08306v2`.
- **Note**:
  1. In Example 4.12(1) (`main.tex:501–503`), the paper defines
     $F_m(s) = \sum_{k=0}^m (1 + s)^{-(k+1)}$, claims $F_m$ is invertible, and writes
     $N(F_m) = F_m K_{\frac{1-s}{1+s} e^{-\delta s}}$. Because $F_m(i y) = O(|y|^{-1}) \to 0$ as
     $|y| \to \infty$, $F_m$ is not invertible in $L^\infty(i\mathbb{R})$ (nor in
     $H^\infty(\mathbb{C}_+)$, and multiplying $K_{\frac{1-s}{1+s} e^{-\delta s}}$ by $F_m$ gives
     the wrong subspace for every $m \ge 1$ (already at $m = 1$,
     $F_1(s) = (1 + s)^{-1} + (1 + s)^{-2}$ yields
     $F_1 K_\theta \neq \widetilde{F}_1 K_\theta = N(F_1)$). The true invertible factor in
     $H^\infty(\mathbb{C}_+)^\times$ is $\widetilde{F}_m(s) = (1 + s) F_m(s) = \sum_{k=0}^m (1 + s)^{-k}$.
  2. In Example 4.12(2) (`main.tex:505–508`), the paper omits the factor $(1 + s)^{-1}$ inside
     $N(\cdot)$ (writing $N(H_m)$, whereas $H_m \notin H^2(\mathbb{C}_+)$) and asserts without
     hypothesis that $H_m(s) = \sum_{k=1}^m e^{-(\delta_k - \delta_1)} e^{-(\delta_k - \delta_1) s}$
     is invertible for arbitrary $0 < \delta_1 < \dots < \delta_m$. For $m \ge 3$, $H_m$ can vanish
     on the imaginary axis $i\mathbb{R}$ and fail to be invertible in $L^\infty(i\mathbb{R})$ (and
     hence in $H^\infty(\mathbb{C}_+)$).
- **Formal counterexamples**:
  - `Papers.arxiv_2309_08306.not_isUnit_ex411FLinf` and
    `Papers.arxiv_2309_08306.ex411FLinf_map_ne_halfPlaneSpanN`
    (`Papers/arxiv_2309_08306/HalfPlaneRationalOuter.lean`) disprove invertibility of $F_m$ and
    the literal equality $F_m K_\theta = N(F_m)$ for every $m \in \mathbb{N}_0$ (covering all
    $m \ge 1$ in the stated domain $\mathbb{N} = \{1, 2, \dots\}$, with $m = 0$ also specialized in
    `Papers.arxiv_2309_08306.not_isUnit_halfPlaneInvOneAdd` and
    `Papers.arxiv_2309_08306.ex411F_zero_map_ne_halfPlaneSpanN`).
  - `Papers.arxiv_2309_08306.not_memLp_two_ex411H_singleton` shows $H_1 \notin L^2(\mathbb{R})$
    (hence $H_m \notin H^2(\mathbb{C}_+)$).
  - `Papers.arxiv_2309_08306.exists_strictMono_three_terms_not_isUnit_ex411H` constructs explicit
    $0 < \delta_1 < \delta_2 < \delta_3$ (with $\delta_2 - \delta_1 = a$,
    $\delta_3 - \delta_1 = 3 a$, where $e^{-a} + e^{-3 a} = 1$) such that $H_3$ vanishes at
    $i \pi / a$ and is neither a unit in $L^\infty(\mathbb{R})$ nor invertible in
    $H^\infty(\mathbb{C}_+)$.
- **Adjusted formulations**:
  - Example 4.12(1): `Papers.arxiv_2309_08306.exists_inv_ex411FTilde` proves
    $\widetilde{F}_m \in H^\infty(\mathbb{C}_+)^\times$ for all $m \in \mathbb{N}$, and
    `Papers.arxiv_2309_08306.map_halfLineLaplace_cyclicShiftSubspace_ex411f` proves
    $\mathcal{L}([f_m]_s) = N_\delta(F_m) = \widetilde{F}_m K_{\frac{1-s}{1+s} e^{-\delta s}}$.
  - Example 4.12(2): `Papers.arxiv_2309_08306.map_halfLineLaplace_cyclicShiftSubspace_ex411g_of_isUnit_alg`
    proves $\mathcal{L}([g_m]_s) = N_{\delta_1}(H_m/(1+s)) = H_m K_{\frac{1-s}{1+s} e^{-\delta_1 s}}$
    whenever $H_m \in H^\infty(\mathbb{C}_+)^\times$;
    `Papers.arxiv_2309_08306.exists_inv_ex411H_of_sum_exp_lt_one` establishes the sufficient
    criterion $\sum_{k=2}^m e^{-(\delta_k - \delta_1)} < 1$, yielding the unconditional two-term
    case `Papers.arxiv_2309_08306.map_halfLineLaplace_cyclicShiftSubspace_ex411g_two_terms`.

## Source & Attribution

- **Title**: *Cyclic nearly invariant subspaces for semigroups of isometries*
- **Author(s)**: Yuxia Liang, Jonathan R. Partington
- **Copyright**: Copyright © 2023 Yuxia Liang, Jonathan R. Partington (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.08306v2 (`arXiv:2309.08306v2`, 2023); DOI: https://doi.org/10.1007/s00209-024-03534-4 (*Mathematische Zeitschrift*, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Paper Modules (`Papers/arxiv_2309_08306/`)

- `Papers/arxiv_2309_08306/Defs.lean`: Definition 1.2 (near $\{T(t)^*\}$-invariance for $C_0$-semigroups), Theorem 1.1 (Hitt's theorem), commutative shift/Laplace/Cayley diagram, and cyclic spans $[f]_s$, $N(g)$, $A(h)$.
- `Papers/arxiv_2309_08306/DiscreteSemigroup/Basic.lean`: Theorems 2.1 and 2.3, Corollaries 2.2 and 2.4 (automorphism composition operators on Toeplitz kernels and model spaces).
- `Papers/arxiv_2309_08306/DiscreteSemigroup/ModelSpaceComplement.lean`: Proposition 2.6 ($K_{z(\theta\circ\psi)} \ominus C_\psi(K_\theta)$) and strict inclusion (2.2).
- `Papers/arxiv_2309_08306/DiscreteSemigroup/ModelSpaceDichotomy.lean`: Remark 2.5(1)–(2) (including sharp characterization and degenerate counterexamples) and Example 2.7.
- `Papers/arxiv_2309_08306/DiscreteSemigroup/Classification.lean`: Theorems 2.8 and 2.9 (Hitt-like classifications for single-automorphism and two-generator discrete semigroups).
- `Papers/arxiv_2309_08306/DiscreteSemigroup/ArbitrarySemigroup.lean`: Remark 2.10 (infinitely generated discrete automorphism semigroups) and the Beurling-branch counterexample.
- `Papers/arxiv_2309_08306/CompositionKernels.lean`: Lemma 2.12 (Frostman preimage multiplicity), Theorem 2.11, Corollary 2.13, and Theorem 2.14 (near $S^*$-invariance of $C_\varphi(\ker T_F)$).
- `Papers/arxiv_2309_08306/HalfLineTruncExp.lean`: Proposition 3.1 ($[e_\delta]_s = L^2(0,\delta) + \mathbb{C} e^{-\zeta}$) and shifted Laguerre generators $f_{\delta, n}$.
- `Papers/arxiv_2309_08306/HalfPlaneMinKernels.lean`: Lemma 3.5 (minimal Toeplitz kernels on $H^2(\mathbb{D})$ and $H^2(\mathbb{C}_+)$) and Lemma 3.6 ($s g(s) e^{-st}$ in the local closed span).
- `Papers/arxiv_2309_08306/HalfPlanePowers.lean`: Corollaries 3.2 and 3.3, Theorem 3.4, Proposition 3.7, and Theorem 3.8 ($N(1/(1+s)^{n+1}) = K_{((1-s)/(1+s))^{n+1} e^{-\delta s}}$ and $A((1+z)^n) = K_{z^{n+1}\phi^\delta}$).
- `Papers/arxiv_2309_08306/BoundaryMultipliers.lean`: Lemma 3.9 (Câmara–Partington Toeplitz-kernel multiplier theorem + singular-inner counterexample), Remark 3.10 (Crofoot's theorem on $\mathbb{D}$ and $\mathbb{C}_+$), Lemmas 4.2–4.4 and Remark 4.5, and boundedness-below / closedness for boundary-zero multipliers.
- `Papers/arxiv_2309_08306/RationalExamples.lean`: Proposition 3.11 and Examples 3.12 and 3.13.
- `Papers/arxiv_2309_08306/DiskPolySpan.lean`: Proposition 4.1 ($A(\widetilde{p}_n) + \phi^\delta K_{z^n} = K_{z^{n+1}\phi^\delta}$) and Proposition 4.6 ($A(z+1) = K_{z^2\phi^\delta}$ and codimension-$1$ characterization of $A(z+w)$ for $w \neq 1$).
- `Papers/arxiv_2309_08306/DiskRationalOuter.lean`: Proposition 4.7, Theorem 4.8, and Remark 4.11(1)–(2) (sharp characterizations and literal disproofs on $H^2(\mathbb{D})$).
- `Papers/arxiv_2309_08306/HalfPlaneRationalOuter.lean`: Proposition 4.9, Theorem 4.10 (including full rational factorization on $H^2(\mathbb{C}_+)$), and Example 4.12(1)–(2) (sharp characterizations and counterexamples).

### Reusable Library Modules (`PaperLib/Analysis/Complex/HardySpace/`)

- `Frostman/{Basic,Multiplier,Preimages}.lean`: Frostman shifts of inner functions, finite Blaschke preimages, and almost-everywhere multi-preimage theorem for non-automorphic inner functions.
- `HalfPlaneHilbert/{Basic,Kernels,Multipliers,PaleyWiener}.lean`: Right-half-plane Hardy space $H^2(\mathbb{C}_+)$ via the Cayley unitary, reproducing kernels and derivative kernels, half-plane Toeplitz operators and model spaces, and the Paley–Wiener Laplace isomorphism with the shift semigroup on $L^2(0,\infty)$.
- `ModelSpace/ShiftConjugation.lean`: General inner-function model spaces $K_\theta$, conjugation $f \mapsto \overline{z f}\theta$, and compressed shift API.
- `NearlyInvariant/{Basic,Operator,Hitt}.lean`: General near-invariance for bounded operators and semigroups, Hitt's extremal operator, and Hitt's theorem on $H^2(\mathbb{D})$.
- `ToeplitzKernel/{Basic,Multiplier,Automorphism,WeightedComposition}.lean`: Minimal Toeplitz kernels, Carleson multipliers and Câmara–Partington / Crofoot theorems, disc automorphisms on $\mathbb{T}$, and weighted composition unitaries on model spaces.
