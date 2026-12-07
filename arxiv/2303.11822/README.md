# On the Distribution of Eigenvalues in Families of Cayley Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Matilde Lalín and Anwesh Ray, *On the distribution of eigenvalues in families of Cayley graphs* (`arXiv:2303.11822v2`, submitted `2023-03-21`, updated `2024-08-10`, *European J. of Mathematics* 10 (2024), article 49, compiled source `main.tex`), proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

The notes below record the statement discrepancies and proof-level adjustments encountered when formalizing Matilde Lalín and Anwesh Ray, *On the distribution of eigenvalues in families of Cayley graphs* (`arXiv:2303.11822v2`, `main.tex`). Every statement discrepancy is backed by a compiling Lean counterexample on genuine Cayley graphs or lattice sets satisfying all standing hypotheses of the paper, together with a sharp amended theorem.

---

### 1. Section 2.1 — Graph Matrix Conventions and Spectrum Multiplicity

#### 1.1 Doubled Diagonal Entries for Self-Loops (`main.tex`, L255–L257, L274, L294)
- **Source statement**: The adjacency matrix $A = (a_{i,j})$ sets $a_{i,i}$ equal to twice the number of undirected loops at $v_i$, while later stating that $\mathrm{Sp}(X_\gamma) \subseteq [-r, r]$ and $\lambda_0(\gamma) = r$ for an $r$-regular Cayley graph (in which $0 \in S$ contributes a single undirected loop and increases the degree $r = \#S$ by $1$, not $2$).
- **Counterexample**: `erratum_doubled_loop_adj_eigenvalue_gt_deg` in `CayleyGraphs.lean` (`n = 5`, $S = \{0, 1, 4\} \subset \mathbb{Z}/5\mathbb{Z}$, $r = 3$). The Cayley multigraph `cayleyGraph 5 S _` is $3$-regular, yet `cayleyDoubledLoopAdjMatrix 5 S _ ℝ` has eigenvalue $4 \notin [-3, 3]$.
- **Resolution**: `cayleyAdjMatrix` counts each undirected edge (including each self-loop at $x$, i.e., $0 \in S$) with weight $1$, matching `cayleySpectrum_eq_map` and `cayleyEig_mem_Icc` ($\mathrm{Sp}(X_\gamma) \subseteq [-r, r]$, $\lambda_0 = r$).

#### 1.2 Laplacian Identity $Q = (r - 1)\mathrm{Id}$ (`main.tex`, L259, L267)
- **Source statement**: Section 2.1 defines $Q := D - A$ as the Laplacian matrix and later writes $Q = (r - 1)\mathrm{Id}$ in the three-term Ihara determinant formula $h_X(u) = \det(I - Au + Qu^2)$ for an $r$-regular graph ($r \ge 2$).
- **Counterexample**: `erratum_laplacian_ne_sub_one_smul_id` in `CayleyGraphs.lean` (`n = 3`, $S = \{1, 2\} \subset \mathbb{Z}/3\mathbb{Z}$, complete graph $K_3$ with $r = 2$). Here $(D - A)_{0,1} = -1 \neq 0 = ((2 - 1)\mathrm{Id})_{0,1}$.
- **Resolution**: In `iharaDetPoly_eq`, the Ihara determinant polynomial uses the scalar matrix $(r - 1)\mathrm{Id}$ directly, i.e. $\det(I - u A + (r - 1)\mathrm{Id}\, u^2)$, where the standard Ihara formula $Q_{\mathrm{Ihara}} = D - \mathrm{Id}$ applies.

#### 1.3 Distinctness of Character Eigenvalues (`main.tex`, L268, L273–L274)
- **Source statement**: Section 2.1 defines $\mathrm{Sp}(X)$ as a *set* of eigenvalues and states that as $\chi$ ranges over $\widehat{G}$, the eigenvalues $\lambda_\chi(X_\gamma)$ are all distinct. (Later, in `(3.2)` on L315–L316 and L321, the paper implicitly uses the multiset cardinality $n$.)
- **Counterexample**: `erratum_cayley_eigenvalues_not_distinct` in `CayleyGraphs.lean` (`n = 3`, $S = \{1, 2\} \subset \mathbb{Z}/3\mathbb{Z}$, $r = 2$). The distinct characters $\chi_1 \neq \chi_2$ both have eigenvalue $\lambda_1 = \lambda_2 = -1$, so the set of distinct eigenvalues has cardinality $2 \neq 3$ and the set-indexed Ihara product has degree $4 \neq 6$.
- **Resolution**: `cayleySpectrum` models $\mathrm{Sp}(X)$ as a `Multiset ℝ` (roots of `charpoly` with multiplicity), giving `(cayleySpectrum n S).card = n` (`cayleySpectrum_card`) and matching `iharaDetPoly_eq` and `(3.2)` (`sum_card_cayleySpectrum_eq`).

---

### 2. Section 4 — Slice Counting and Lattice Bijections

#### 2.1 Reduction Formula for $\mathcal{S}'(n, k, m)$ (Lemma 4.5, `main.tex`, L441–L456)
- **Source statement**: Claims $\#\mathcal{S}'(n, k, m) = \left(\frac{(n,m)+1}{2}\right)^k \#\mathcal{S}'(n_1, k, m_1)$ and the same factor for $\mathcal{S}_I'(n, k, m)$, where $d = (n, m)$ and $n_1 = n/d$, $m_1 = m/d$.
- **Note**:
  1. In the proof (`main.tex`, L448), $m_1$ is written instead of $n_1$, and only nonnegative shifts $q n_1 + a_i$ ($0 \le q \le (d-1)/2$) are counted; negative shifts $q n_1 - a_i$ ($1 \le q \le (d-1)/2$) also lie in $[1, (n-1)/2]$ and reduce to $\pm a_i \pmod{n_1}$, yielding $d$ lifts per residue rather than $(d+1)/2$.
  2. Coordinates divisible by $n_1$ (forming the subset $\mathcal{S}'^0(n, k, m)$) have no representative in $\mathcal{S}'(n_1, k, m_1)$ (whose entries lie in $[1, (n_1-1)/2]$). Note also that the definition of $\mathcal{S}'(n, k, m)$ in `main.tex` (L367–L369) already admits $a_i \equiv 0 \pmod{n_1}$ whenever $d \ge 3$.
- **Counterexample**: `erratum_lemma4_5_false` in `SliceCounting.lean` ($n = 9, k = 1, m = 3, I = [-1, 1]$). Here $d = 3$, $\#\mathcal{S}'(9, 1, 3) = 4$, and $\#\mathcal{S}'(3, 1, 1) = 1$, whereas $\left(\frac{3+1}{2}\right)^1 \cdot 1 = 2 \neq 4$.
- **Amended theorems**: Splitting $\mathcal{S}'(n, k, m) = \mathcal{S}'^+(n, k, m) \sqcup \mathcal{S}'^0(n, k, m)$ (`slicePosGood`, `sliceZeroGood`), `card_slicePosGood_eq` and `card_slicePosGoodInterval_eq` prove
  $$\#\mathcal{S}'^+(n, k, m) = d^k\,\#\mathcal{S}'^+(n_1, k, m_1), \qquad \#\mathcal{S}_I'^+(n, k, m) = d^k\,\#\mathcal{S}_I'^+(n_1, k, m_1),$$
  while `card_sliceZeroGood_le` and `card_sliceZeroGoodInterval_le` bound $\#\mathcal{S}'^0(n, k, m) \le d\, n^{k-1}$.

#### 2.2 Surjection from $\Omega_{n_1}'$ onto $\mathcal{S}'(n_1, k, m_1)$ (Proposition 4.6, `main.tex`, L457–L474)
- **Source statement**: Claims a surjection $\Phi : \Omega_{n_1}' \to \mathcal{S}'(n_1, k, m_1)$ with all fibers of cardinality $k!$, restricting to $\Phi_I : \Omega_{n_1}'(I) \to \mathcal{S}_I'(n_1, k, m_1)$ with fibers of cardinality $k!$.
- **Note**: $\Omega_{n_1}'$ permits a coordinate $x_i = 0$ (corresponding to $b_i = 0$, hence $a_i' = 0 \notin [1, (n_1-1)/2]$), which has no preimage coordinate in $\mathcal{S}'(n_1, k, m_1)$.
- **Counterexample**: `erratum_prop4_6_false` in `SliceCounting.lean` ($n = 3, k = 1, m = 1$, so $n_1 = 3, m_1 = 1$). Here $\#\Omega_3' = 2$ (points $(0)$ and $(1/3)$) while $\#\mathcal{S}'(3, 1, 1) = 1$; for $I = [1/2, 1]$, $\#\Omega_3'(I) = 1$ while $\mathcal{S}_I'(3, 1, 1) = \emptyset$, so no map $\Omega_3'(I) \to \mathcal{S}_I'(3, 1, 1)$ exists.
- **Amended theorems**: Restricting to the positive-coordinate subset $\Omega_{n_1}'^+$ (`omegaPosDistinctSet`, `omegaPosDistinctIntervalSet`), `exists_surj_omegaPosDistinctSet_to_sliceGood`, `card_omegaPosDistinctSet_eq`, and `card_omegaPosDistinctIntervalSet_eq` prove the exact $k!$-to-$1$ surjection onto $\mathcal{S}'(n_1, k, m_1) = \mathcal{S}'^+(n_1, k, m_1)$ and $\mathcal{S}_I'(n_1, k, m_1)$.

#### 2.3 Cardinality Identity for $\mathcal{S}'(n, k, m)$ in Terms of $\Omega_{n_1}'$ (Lemma 4.7, `main.tex`, L476–L491)
- **Source statement**: Combines the two preceding assertions to state $\#\mathcal{S}'(n, k, m) = \left(\frac{(n,m)+1}{2}\right)^k \frac{\#\Omega_{n_1}'}{k!}$ and similarly for $\mathcal{S}_I'(n, k, m)$.
- **Counterexample**: `erratum_lemma3_7_false` in `SliceCounting.lean` witnesses the discrepancy both when $(m, n) = 1$ ($n = 3, k = 1, m = 1$: $\#\mathcal{S}' = 1 \neq 2 = \#\Omega_3'/1!$) and when $(m, n) > 1$ ($n = 15, k = 1, m = 5$: $\#\mathcal{S}' = 7 \neq 6 = 3 \cdot \#\Omega_3'/1!$).
- **Amended theorems**: `card_slicePosGood_eq_mul_omegaPosDistinctSet` and `card_slicePosGoodInterval_eq_mul_omegaPosDistinctIntervalSet` establish
  $$\#\mathcal{S}'^+(n, k, m) = d^k\,\frac{\#\Omega_{n_1}'^+}{k!}, \qquad \#\mathcal{S}_I'^+(n, k, m) = d^k\,\frac{\#\Omega_{n_1}'^+(I)}{k!}.$$

#### 2.4 Prefactor in the Asymptotic for $\#\mathcal{S}'(n, k, m)$ (Corollary 4.8, `main.tex`, L494–L510)
- **Source statement**: Claims $\#\mathcal{S}'(n, k, m) = \left(\frac{(n,m)+1}{2}\right)^k \frac{\#\Omega_{n_1}}{k!} + O_k((n, m)n^{k-1})$ and similarly for $\mathcal{S}_I'(n, k, m)$.
- **Counterexample**: `erratum_corollary4_8_unbounded` in `SliceCounting.lean` ($k = 1, m = 3, n = 3q$ with odd $q \to \infty$). Here $(n, m) n^{k-1} = 3$ is constant, whereas
  $$\left|\#\mathcal{S}'(3q, 1, 3) - \frac{3+1}{2} \cdot \frac{\#\Omega_q}{1!}\right| = \frac{q - 3}{2} \xrightarrow[q\to\infty]{} \infty.$$
- **Amended theorems**: `abs_card_sliceGood_sub_le` and `abs_card_sliceGoodInterval_sub_le` prove the sharp asymptotic with leading factor $d^k = (n, m)^k$:
  $$\left|\#\mathcal{S}'(n, k, m) - d^k\,\frac{\#\Omega_{n_1}}{k!}\right| \le k^2 d\,n^{k-1}, \qquad \left|\#\mathcal{S}_I'(n, k, m) - d^k\,\frac{\#\Omega_{n_1}(I)}{k!}\right| \le k^2 d\,n^{k-1}.$$
  Since $\#\Omega_{n_1} = \left(\frac{n_1 + 1}{2}\right)^k = 2^{-k} n_1^k + O_k(n_1^{k-1})$, downstream Propositions 5.3 and 5.4 and Theorem 5.5 hold with the main term $(d n_1 / 2)^k = (n/2)^k$ (corresponding to $d^k \cdot 2^{-k} n_1^k$ rather than $((d+1)/2)^k \cdot 2^{-k} n_1^k$).

---

### 3. Section 5 and Theorem 1.1 — Boundary Guards and Interval Containment

#### 3.1 Boundary Guard in the Shift Lemma (Lemma 5.1, `main.tex`, L516–L524)
- **Source statement**: Claims that if $(a_1/n, \dots, a_k/n) \in B_k(I)$ for $I = [c, d] \subseteq [-k, k]$, then $((a_1+1)/n, \dots, (a_k+1)/n) \in B_k([c - 2\pi k/n, d + 2\pi k/n])$.
- **Counterexample**: `erratum_lemma5_1_boundary_failure` in `MainTheorem.lean` ($n = 3, k = 1, a_1 = 1, I = [-1, 1]$). Here $(1/3) \in B_1([-1, 1])$, but $(1 + 1)/3 = 2/3 \ge 1/2$, so $(2/3) \notin B_1 = [0, 1/2)$.
- **Amended theorems**: `cos_sum_shift_mem_Icc` proves the cosine-sum shift bound unconditionally for all tuples, and `shift_mem_halfBoxInterval` restores membership in $B_k([c - 2\pi k/n, d + 2\pi k/n])$ under the interior guard $\forall i,\, 2(a_i + 1) < n$.

#### 3.2 Interval Containment $[c, d] \subseteq [-k, k]$ (Theorem 1.1 and Sec. 3, `main.tex`, L224, L305–L309)
- **Source statement**: For $J = [a, b] \subseteq [-r, r]$, claims $[c, d] \subseteq [-k, k]$ where $[c, d] = [(a-1)/2, (b-1)/2]$ when $r = 2k + 1$ is odd.
- **Counterexample**: `erratum_halfShiftInterval_not_subset` in `MainTheorem.lean` ($r = 3, k = 1, J = [-3, 3] \subseteq [-3, 3]$). Here $[c, d] = [-2, 1] \not\subseteq [-1, 1]$.
- **Resolution**: `volume_halfBoxInterval_Icc` proves $\mathrm{Vol}(B_k([c, d])) = 2^{-k} \int_c^d \delta^{(k)}(u)\,du$ for all $c \le d$ without restricting $[c, d] \subseteq [-k, k]$, so `main_theorem_A`, `main_theorem_A_cayleyFamily`, `tendsto_main_theorem_A`, and `tendsto_main_theorem_A_cayleyFamily` hold unconditionally for all $a \le b$.

#### 3.3 Non-Emptiness Guard $r \le n$ in Theorem 1.1 (`main.tex`, L214, L223–L228, L323)
- **Source statement**: Theorem 1.1 states the asymptotic "as $n \to \infty$" for $r \ge 2$ (`main.tex:224`), while Section 3 explicitly restricts to odd $n$ with $k \le \frac{n-1}{2}$ (`main.tex:323`).
- **Resolution**: `main_theorem_A` and `main_theorem_A_cayleyFamily` include the explicit guard `r ≤ n`, which for odd $n$ and $r \ge 2$ is equivalent to $n > 1$ and $k \le (n - 1) / 2$ (`odd_le_iff_two_mul_half_add_one_le`), ensuring the height-$n$ slice of $\mathcal{F}_r$ is nonempty and the spectral ratio has positive denominator (avoiding `0 / 0` totalization).

#### 3.4 $\varepsilon$-Dependence of the Implicit Constant (Theorem 1.1, Lemma 4.2, Prop. 5.4, Thm. 5.5; `main.tex`, L226–L227, L386–L395, L571, L588)
- **Source statement**: Theorem 1.1 asserts the asymptotic $\int_c^d \delta^{(k)}(u)\,du + O_r(n^{-1+\epsilon})$ and states "where the implicit constant in the error term only depends on $r$" (`main.tex:227`), inheriting `main.tex:386` which writes $d(n) = O(n^\epsilon)$ without $\epsilon$-dependence.
- **Counterexample**: `erratum_thm1_1_const_depends_on_eps` in `MainTheorem.lean` ($r = 2$, $J = [0, 2] \subseteq [-2, 2]$, $[c, d] = [0, 1] \subseteq [-1, 1]$, along $n = 5^t$). Here $\mathrm{Prob}_{[0,1]}(n, 1) - \frac{1}{2} = \frac{\sum_{m=1}^{n-1} \gcd(m, n)}{2 n (n - 1)} \ge \frac{t}{10\,n}$, so $n \cdot |\mathrm{Prob}_{[0,1]}(n, 1) - \frac{1}{2}|$ grows linearly in $t$ and no single constant $C$ independent of $\epsilon > 0$ can satisfy the bound.
- **Resolution**: `main_theorem_A`, `main_theorem_A_cayleyFamily`, `probInterval_sub_integral_le_rpow`, `abs_card_allSlicesGoodInterval_sub_le_rpow`, and `card_allSlicesBad_le_rpow` formalize the sharp $O_{r,\epsilon}(n^{-1+\epsilon})$ and $O_{k,\epsilon}(n^{k+\epsilon})$ bounds with $C = C(r, \epsilon) > 0$.

---

### 4. Proof-Level Formalization Notes (Statements Preserved)

The following two proof steps in `main.tex` are bypassed cleanly without changing the theorem statements:

1. **Unboundedness of $\delta^{(2)}$ at $u = 0$ (Proposition 5.2, `main.tex`, L531–L552)**: The proof in `main.tex` invokes the unguarded shift of Lemma 5.1 (see Note 3.1 above) and sets $M := \sup\{|\delta^{(k)}(u)| \mid u \in [c', c]\}$ on any compact subinterval of $(-k, k)$. However, at $k = 2$, $\delta^{(2)}(u)$ has an integrable logarithmic singularity at $u = 0$ and is unbounded on every neighborhood of $0$ (`deltaConvENN 2 0 = ⊤`). Moreover, `abs_card_omegaSetInterval_sub_le` establishes the sharp bound $|\#\Omega_n([c, d]) - n^k\,\mathrm{Vol}(B_k([c, d]))| \le k\,n^{k-1}$ for all $n \ge 1$ and all $c, d \in \mathbb{R}$ directly via downward-closed upper and lower coordinate-box decompositions (`downward_closed_lattice_count_bounds`, using `Set.Icc c d = Set.Ici c \ Set.Ioi d` and `Real.antitoneOn_cos` on $[0, \pi]$).
2. **Volume Computation (Lemma 3.1, `main.tex`, L345–L355)**: The displayed proof writes $u_r$ in place of $u_k$ and uses a change-of-variables Jacobian calculation near the endpoints $u_i = \pm 1$. In `ArcsineConvolution.lean`, `volume_halfBoxInterval_Icc` proves the identity for all $c \le d$ via a measure pushforward bridge relating `2 • volume.restrict [0, 1/2)` under $x \mapsto \cos(2\pi x)$ to `ProbabilityTheory.equilibriumArcsineMeasure` and Tonelli's theorem in `ℝ≥0∞`.

## Source & Attribution

- **Title**: *On the distribution of eigenvalues in families of Cayley graphs*
- **Author(s)**: Matilde Lalin, Anwesh Ray
- **Copyright**: Copyright © 2023 Matilde Lalin, Anwesh Ray (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.11822 (`arXiv:2303.11822v2`); DOI: https://doi.org/10.1007/s40879-024-00763-z; European J. of Mathematics (2024) Volume 10, article number 49
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered material**: all definitions, lemmas, propositions, corollaries, and main theorems from Sections 1.1, 3, 4, and 5, together with Section 2.1's undirected Cayley multigraph construction, regularity, adjacency-matrix spectrum, Pontryagin character diagonalization, the Ihara determinant polynomial factorization `iharaDetPoly_eq`, and its quadratic factor roots `iharaQuadFactor_eval_root`.
- **Statement discrepancies**: ten literal statement discrepancies in `main.tex` (plus the $r \le n$ non-emptiness guard and two proof-step bypasses in Lemma 3.1 and Proposition 5.2) are documented with compiling Lean counterexamples and sharp amended theorems in `## Formalization Notes`.

## Mathematical Overview

For fixed degree $r \ge 2$ and $k = \lfloor r / 2 \rfloor$, consider the family $\mathcal{F}_r$ of undirected $r$-regular Cayley multigraphs $X_\gamma$ attached to pairs $\gamma = (\mathbb{Z}/n\mathbb{Z}, S)$ with $n > 1$ odd, $\#S = r$, and $S = -S$ (including a self-loop at each vertex when $r$ is odd, i.e., $0 \in S$). Ordering $\mathcal{F}_r$ by group order $h(X_\gamma) = n$, the adjacency matrix spectrum $\mathrm{Sp}(X_\gamma)$ (counted with multiplicity) is diagonalized by the additive characters $\chi_m(x) = \exp(2\pi i m x / n)$, yielding eigenvalues
$$\lambda_m(\vec{a}) = \begin{cases} 2 \tau_m(\vec{a}) & \text{if } r \text{ is even}, \\ 1 + 2 \tau_m(\vec{a}) & \text{if } r \text{ is odd}, \end{cases} \qquad \tau_m(\vec{a}) = \sum_{i=1}^k \cos\!\left(\frac{2\pi m a_i}{n}\right),$$
indexed by strictly increasing tuples $\vec{a} \in A_k(n)$.

The empirical spectral distribution over height $n$ and interval $J = [a, b]$ reduces to counting pairs $(\vec{a}, m) \in A_k(n) \times \{0, \dots, n - 1\}$ with $\tau_m(\vec{a}) \in I$, where $I = [c, d]$ is $[a/2, b/2]$ (even $r$) or $[(a - 1)/2, (b - 1)/2]$ (odd $r$). Separating slices into good tuples $\mathcal{S}'(n, k, m)$ and bad tuples $\mathcal{S}''(n, k, m)$ yields $\#\mathcal{S}''(n, k) = O_{k,\varepsilon}(n^{k+\varepsilon})$ via Pillai's totient-divisor sum, while the good slices project $k!$-to-$1$ onto lattice points in the half-open cube $B_k = [0, 1/2)^k$. Counting lattice points in the downward-closed cosine-sum regions $B_k(I)$ gives the asymptotic
$$\frac{\#\{(X, \alpha) \mid X \in \mathcal{F}_r,\, h(X) = n,\, \alpha \in \mathrm{Sp}(X),\, \alpha \in [a, b]\}}{\#\{(X, \alpha) \mid X \in \mathcal{F}_r,\, h(X) = n,\, \alpha \in \mathrm{Sp}(X)\}} = \int_c^d \delta^{(k)}(u)\,du + O_{r,\varepsilon}(n^{-1+\varepsilon})$$
for every $\varepsilon > 0$ as odd $n \to \infty$, where $\delta^{(k)}$ is the $k$-fold convolution of the normalized arcsine density $\delta(u) = (\pi \sqrt{1 - u^2})^{-1}$ on $(-1, 1)$.

## Module Organization

All declarations live under `namespace Papers.arxiv_2303_11822` across the six modules in [Papers/arxiv_2303_11822/](Papers/arxiv_2303_11822/) (`MainTheorem` transitively imports the full dependency DAG).

| Module | Source Sections | Key Formalized Contents |
|:--- |:--- |:--- |
| [CayleyGraphs.lean](Papers/arxiv_2303_11822/CayleyGraphs.lean) | Sec. 1.1, Sec. 2.1, Sec. 3 | `cayleyGraph`, `isRegularOfDegree_cayleyGraph`, `cayleyAdjMatrix`, `cayleySpectrum`, `cayleySpectrum_eq_map`, `iharaDetPoly_eq`, `iharaQuadFactor_eval_root`, `orderedTuples`, `symmSubsets`, `bijOn_symmSubsetOfTuple`, `tauSum`, `lambdaEig`, `sliceSet`, `allSlices`, `probInterval`, `probSlice`, `sum_count_cayleySpectrum_filter_eq`, Section 2.1 formalization notes counterexamples |
| [ArcsineConvolution.lean](Papers/arxiv_2303_11822/ArcsineConvolution.lean) | Sec. 1.1, Sec. 3 (Lem. 3.1) | `halfBox`, `halfBoxInterval`, `deltaConvENN`, `deltaConv`, `integrable_deltaConv`, `integral_deltaConv_eq_one`, `volume_halfBoxInterval`, `volume_halfBoxInterval_Icc` |
| [LatticeGeometry.lean](Papers/arxiv_2303_11822/LatticeGeometry.lean) | Sec. 4 | `latticeNatTuples`, `latticeScale`, `omegaSet`, `omegaDistinctSet`, `omegaPosDistinctSet`, `kappa`, `kappaInt`, `geomPoint`, `sliceGood`, `sliceBad`, `slicePosGood`, `sliceZeroGood`, `allSlicesGood`, `allSlicesBad`, partition cardinality identities |
| [BadSliceBounds.lean](Papers/arxiv_2303_11822/BadSliceBounds.lean) | Sec. 4 (Lem. 4.1, 4.2, 4.4) | `badSliceConstPoly`, `badSliceConstPoly_eval_pos`, `card_sliceBad_lt`, `card_allSlicesBad_lt_sum_totient_lt_card_divisors`, `card_allSlicesBad_le_rpow`, `choose_sub_one_div_two_ge`, `card_allSlicesBad_div_card_allSlices_le_rpow`, `geomPoint_mem_omegaDistinctSet_and_interval_iff`, `geomPoint_mem_omegaPosDistinctSet_and_interval_iff` |
| [SliceCounting.lean](Papers/arxiv_2303_11822/SliceCounting.lean) | Sec. 4 (Lem. 4.5, Prop. 4.6, Lem. 4.7, Cor. 4.8) | `liftFiber`, `card_liftFiber`, `card_slicePosGood_eq`, `card_slicePosGoodInterval_eq`, `card_sliceZeroGood_le`, `card_omegaPosDistinctSet_eq`, `exists_surj_omegaPosDistinctSet_to_sliceGood`, `card_slicePosGood_eq_mul_omegaPosDistinctSet`, `abs_card_sliceGood_sub_le`, `abs_card_sliceGoodInterval_sub_le`, Section 4 formalization notes counterexamples |
| [MainTheorem.lean](Papers/arxiv_2303_11822/MainTheorem.lean) | Sec. 1.1, Sec. 5 (Lem. 5.1, Prop. 5.2–5.4, Thm. 5.5, Thm. 1.1) | `cos_sum_shift_mem_Icc`, `shift_mem_halfBoxInterval`, `abs_card_omegaSetInterval_sub_le`, `abs_card_sliceGoodInterval_sub_mul_le`, `abs_card_allSlicesGoodInterval_sub_le_rpow`, `probInterval_sub_integral_le_rpow`, `tendsto_probInterval`, `cayleyFamilyAtHeight`, `graphAdjMatrix`, `graphSpectrum`, `main_theorem_A`, `main_theorem_A_cayleyFamily`, `tendsto_main_theorem_A`, `tendsto_main_theorem_A_cayleyFamily`, Section 5 / Theorem 1.1 formalization notes counterexamples (`erratum_thm1_1_const_depends_on_eps`), non-vacuity witnesses |
