# Multi-parameter Fermi-Dirac and Bose-Einstein Stochastic Distributions (`arXiv:2305.18194v1`)

Lean 4 formalization of the sound mathematical framework, repaired `(p, q)`-analogues, and formal
disproofs of the refuted claims in Fridolin Melong and Mahouton Norbert Hounkonnou,
*Multi-parameter Fermi-Dirac and Bose-Einstein Stochastic Distributions*, `arXiv:2305.18194v1`.

> **Important Scope Notice — Refuted Claims:** All twelve numbered propositions and theorems in
> `arXiv:2305.18194v1` (Proposition 2.1, Theorem 2.2, Theorems 3.1–3.5, and Theorems 4.1–4.5), as
> well as Remark 2.3(a), the Section 3.2(b) and Section 4.2 specializations, and the auxiliary
> Cauchy-product identity at `main.tex:1052`, do not hold as stated under the paper's
> standing hypotheses. Every such claim is formally refuted under standard Lean axioms with
> explicit counterexamples (and a non-vacuity witness
> `Papers.«arxiv-2305.18194».nonvacuity_standing_hypotheses`). Sound definitions, the
> $\mathcal{R}(p,q)$-quantum algebra realization, and repaired `(p, q)`-hypergeometric and
> stochastic distribution theorems are proved on canonical `PMF` and `QAnalogue` carriers; verbatim
> un-amended statements depending on refuted claims are omitted rather than proved conditionally.
> See [Formalization Notes](#formalization-notes) for full mathematical details.

## Formalization Notes

This document records the compiled mathematical statements in Fridolin Melong and Mahouton Norbert
Hounkonnou, *Multi-parameter Fermi-Dirac and Bose-Einstein Stochastic Distributions*
(`arXiv:2305.18194v1`, `main.tex`), that do not hold as stated under the paper's standing and
local hypotheses, together with the corresponding Lean 4 disproofs in
`namespace Papers.arxiv_2305_18194` (verified strictly under standard Lean axioms) and the
repaired `(p, q)`-analogues proved in this formalization.

All standing hypotheses of `arXiv:2305.18194v1` — including the characteristic-scale coupling
$[n]_{\mathcal{R}(p,q)} = [n]_{\tau_1, \tau_2}$ — are jointly satisfiable, as witnessed by
`Papers.arxiv_2305_18194.nonvacuity_standing_hypotheses` (`Defs.lean`).

---

### 1. Generalized Multivariate Hypergeometric Sums (Section 2)

### 1.1 Proposition 2.1 (`main.tex:270-280`, `arXiv:2305.18194v1`)

- **Eq. `(hs1)` (`main.tex:272-275`):** Sums
  $\tau_1^{-\sum_{j=1}^k j r_j + \binom{n}{2}} \tau_2^{\sum_{j=1}^k j r_j - \binom{n}{2}}$ over
  $r_j \in \{0, 1\}$ with $\sum_{j=1}^k r_j \le n$ and equates the sum to
  $\left[\begin{smallmatrix} k + 1 \\ n \end{smallmatrix}\right]_{\mathcal{R}(p,q)}$. Two
  independent discrepancies occur: (i) the inequality $\sum r_j \le n$ includes vectors outside the
  sharp band $n - 1 \le \sum r_j \le n$, causing failure even at $p = 1$; and (ii) for $p < 1$ it
  omits the compensating homogeneous factor $\tau_1^{n(k + 1 - n)}$.
  - **Refuted by:** `Papers.arxiv_2305_18194.refute_prop_2_1_hs1` (on `charalambidesRpqSystem
    (1/2)`, $p = 1, q = 1/2, k = 2, n = 2$, yielding $15/4 \ne 7/4$) and
    `Papers.arxiv_2305_18194.refute_prop_2_1_hs1_js` (specifically on `jsRpqSystem` at
    $p = 2/3, q = 1/3, k = 1, n = 1$, where $\sum r_j \le 1$ already equals the sharp band,
    yielding $3/2 \ne 1 = \binom{2}{1}_{2/3, 1/3}$).
  - **Amended identities:** `Papers.arxiv_2305_18194.qBinom_band_sum_eq` and
    `Papers.arxiv_2305_18194.pq_hs1_band_repaired` (`HypergeometricSums.lean`).
- **Eq. `(hs2)` (`main.tex:276-280`):** Sums
  $\tau_1^{-\sum_{j=1}^k j r_j} \tau_2^{\sum_{j=1}^k j r_j}$ over $r_j \in \{0, \dots, n\}$ with
  $\sum_{j=1}^k r_j \le n$ and equates the sum to
  $\left[\begin{smallmatrix} k + n \\ n \end{smallmatrix}\right]_{\mathcal{R}(p,q)}$. While true
  at $p = 1$ (`charalambides_hs2`), it fails for $0 < q < p < 1$ because it omits the $\tau_1^{kn}$
  normalization factor.
  - **Refuted by:** `Papers.arxiv_2305_18194.refute_prop_2_1_hs2` (on `jsRpqSystem (2/3) (1/3)`
    at $k = 1, n = 1$, yielding $3/2 \ne 1 = \binom{2}{1}_{2/3, 1/3}$).
  - **Amended identities:** `Papers.arxiv_2305_18194.charalambides_hs2` and
    `Papers.arxiv_2305_18194.pq_hs2_repaired` (`HypergeometricSums.lean`).

### 1.2 Theorem 2.2 (`main.tex:283-294`, `arXiv:2305.18194v1`)

- **Eq. `(hsa)` (`main.tex:285-288`):** Sums over block count vectors $r \in \mathbb{N}^\nu$ with
  $r_j \le m_j$ and $\sum_{j=1}^\nu r_j \le n$ (under the paper's normalization
  $n_\nu = \sum_{j=1}^\nu m_j = k$ used at `main.tex:309-310, 522, 600`) and equates the sum to
  $\left[\begin{smallmatrix} k + 1 \\ n \end{smallmatrix}\right]_{\mathcal{R}(p,q)}$. Because the
  summation domain $\sum r_j \le n$ omits the lower bound $n - 1 \le \sum r_j$, extra terms with
  $\sum r_j \le n - 2$ contribute strictly positive mass at $n \ge 2$.
  - **Refuted by:** `Papers.arxiv_2305_18194.refute_thm_2_2_hsa` (on `charalambidesRpqSystem
    (1/2)` at $\nu = 2, m = (1, 1), k = 2, n = 2$: $7/4 \ne 11/4$) and
    `Papers.arxiv_2305_18194.refute_thm_2_2_hsa_js` (specifically on `jsRpqSystem` at
    $p = 2/3, q = 1/3, \nu = 2, m = (1, 1), k = 2, n = 2$: $7/9 \ne 79/81$).
  - **Amended identity:** `Papers.arxiv_2305_18194.pq_hsa_repaired` (`HypergeometricSums.lean`,
    exact equality when $\sum r_j = n$ and $\sum m_j = k + 1$).
- **Eq. `(hsb)` (`main.tex:289-294`):** Sums over block count vectors $r_j \in \{0, \dots, n\}$
  with $\sum_{j=1}^\nu r_j \le n$ ($\sum_{j=1}^\nu m_j = k$) and equates the sum to
  $\left[\begin{smallmatrix} k + n \\ n \end{smallmatrix}\right]_{\mathcal{R}(p,q)}$, using the
  $\tau_1$-exponent $\sum_{j=1}^\nu (n - s_j)(m_j - 1)$ instead of $\sum_{j=1}^\nu (n - s_j) m_j$.
  - **Refuted by:** `Papers.arxiv_2305_18194.refute_thm_2_2_hsb` (on `jsRpqSystem (2/3) (1/3)`
    at $\nu = 2, m = (1, 1), k = 2, n = 1$, where the $\tau_1$-exponent vanishes identically and
    gives $13/9 \ne 7/9 = \binom{3}{1}_{2/3, 1/3}$).
  - **Amended identity:** `Papers.arxiv_2305_18194.pq_hsb_repaired` (`HypergeometricSums.lean`).

### 1.3 Remark 2.3(a) (`main.tex:333-350`, `arXiv:2305.18194v1`)

- All four Jagannathan–Srinivasa `(p, q)`-specializations (`main.tex:335, 339, 343, 347`) inherit
  the same normalization and summation-band discrepancies from Proposition 2.1 and Theorem 2.2.
  - **Refuted by:** `Papers.arxiv_2305_18194.refute_remark_2_3_a_hs1` ($p=2/3, q=1/3, k=1, n=1$:
    $3/2 \ne 1$), `Papers.arxiv_2305_18194.refute_remark_2_3_a_hs2` ($k=1, n=1$: $3/2 \ne 1$),
    `Papers.arxiv_2305_18194.refute_remark_2_3_a_hsa` ($\nu=2, m=(1,1), k=2, n=2$:
    $7/9 \ne 79/81$), and `Papers.arxiv_2305_18194.refute_remark_2_3_a_hsb`
    ($\nu=2, m=(1,1), k=2, n=1$: $7/9 \ne 13/9$).

### 1.4 Auxiliary Cauchy-Product Identity (`main.tex:1052`, `arXiv:2305.18194v1`)

- The displayed Cauchy identity in the proof of Theorem 4.5,
  $\sum_{r=0}^n \tau_1^{(m-k)r} \tau_2^{(k-m)r} \binom{m+r}{r}_{\mathcal{R}(p,q)}
  \binom{k-m+n-r-1}{n-r}_{\mathcal{R}(p,q)} = \binom{k+n}{n}_{\mathcal{R}(p,q)}$, uses the wrong
  $\tau_1$-exponent $(m - k)r$ in place of the homogeneous $(n - r)(m + 1)$ weight.
  - **Refuted by:** `Papers.arxiv_2305_18194.refute_cauchy_l1052` (on `jsRpqSystem (2/3) (1/3)`
    at $k = 2, m = 1, n = 1$: $3/2 \ne 7/9 = \binom{3}{1}_{2/3, 1/3}$).
  - **Amended identities:** `Papers.arxiv_2305_18194.qBinom_multiset_vandermonde` and
    `Papers.arxiv_2305_18194.pq_multiset_vandermonde` (`HypergeometricSums.lean`).

---

### 2. $\mathcal{R}(p,q)$-Fermi-Dirac Stochastic Model (Section 3)

### 2.1 Theorem 3.1 (`main.tex:402-409`, `arXiv:2305.18194v1`)

- Eq. `(rpqmufk)` defines the probability function on $\{x \in \{0, 1\}^k : \sum_{j=1}^k x_j \le n\}$
  as $\tau_1^{-\sum_{j=1}^k (k - j + 1) x_j + \binom{n}{2} + kn}
  \tau_2^{\sum_{j=1}^k (k - j + 1) x_j - \binom{n}{2}} /
  \left[\begin{smallmatrix} k + 1 \\ n \end{smallmatrix}\right]_{\mathcal{R}(p,q)}$. It fails to
  sum to `1` because (i) the domain $\sum x_j \le n$ extends outside the sharp band
  $n - 1 \le \sum x_j \le n$, and (ii) the $\tau_1$-exponent contains a spurious $+kn$ shift
  rather than the required homogeneous scaling.
  - **Refuted by:** `Papers.arxiv_2305_18194.refute_thm_3_1` (on `charalambidesRpqSystem (1/2)`
    at $k = 2, n = 2$: sums to $15/7 \ne 1$) and `Papers.arxiv_2305_18194.refute_thm_3_1_js`
    (specifically on `jsRpqSystem` at $p = 2/3, q = 1/3, k = 2, n = 2$: sums to $20/21 \ne 1$).
  - **Repaired `PMF` construction:** `Papers.arxiv_2305_18194.pqFermiDiracPMF`
    (`FermiDiracModel.lean`), which satisfies exact unit normalization on the sharp band
    $n - 1 \le \sum x_j \le n$ and reduces to Charalambides' one-parameter distribution at
    $q' = q / p$.

### 2.2 Theorem 3.2 (`main.tex:427-430`, `arXiv:2305.18194v1`)

- Conditioning $k + 1$ independent Bernoulli trials with success probabilities
  $P(X_i = 1) = \theta \tau_2^{i-1} / (\tau_1^{i-1} + \theta \tau_2^{i-1})$ on
  $\sum_{i=1}^{k+1} X_i = n$ produces `pqFermiDiracPMF` at $(p^{-1}, q^{-1})$, not Eq. `(rpqmufk)`.
  - **Refuted by:** `Papers.arxiv_2305_18194.refute_thm_3_2` (on `jsRpqSystem (2/3) (1/3)` at
    $\theta = 1, k = 2, n = 1, x = (0, 0)$ inside the sharp band: true conditional mass is $1/7$
    whereas Eq. `(rpqmufk)` evaluates to $4/7$).
  - **Amended theorems:** `Papers.arxiv_2305_18194.pq_bernoulli_sum_law`,
    `Papers.arxiv_2305_18194.pq_bernoulli_cond_eq_fermiDirac`, and
    `Papers.arxiv_2305_18194.pq_bernoulli_filter_map_eq_fermiDirac` (`FermiDiracModel.lean`).

### 2.3 Theorem 3.3 (`main.tex:470-485`, `arXiv:2305.18194v1`)

- **Part (i)** (`(i1)`): The stated marginal formula for $(X_1, \dots, X_r)$ ($1 \le r < k$) fails
  to sum to `1` ($5/7 \ne 1$ on `jsRpqSystem (2/3) (1/3)` at $k = 2, r = 1, n = 1$) and disagrees
  at $x = (0)$ with the true marginal of `pqFermiDiracPMF` at both $(p, q)$ ($6/7 \ne 4/7$) and
  $(p^{-1}, q^{-1})$ ($3/7 \ne 4/7$).
  - **Refuted by:** `Papers.arxiv_2305_18194.refute_thm_3_3_i`.
- **Part (ii)** (`(ii1)`): The stated conditional law of $(X_{r+1}, \dots, X_m)$ given
  $(X_1, \dots, X_r)$ ($1 \le r < m \le k$) sums to $4/9 \ne 1$ on `jsRpqSystem (2/3) (1/3)` at
  $k = 3, r = 1, m = 2, n = 1, X_1 = 0$ and disagrees at $x_2 = 0$ with `pqFermiDiracPMF` at both
  $(p, q)$ and $(p^{-1}, q^{-1})$.
  - **Refuted by:** `Papers.arxiv_2305_18194.refute_thm_3_3_ii`.

### 2.4 Theorem 3.4 (`main.tex:518-549`, `arXiv:2305.18194v1`)

Concerns the block-sum vector $(Y_1, \dots, Y_r)$ defined by $Y_j = \sum_{i = s_{j-1} + 1}^{s_j} X_i$
for positive block sizes $m_1, \dots, m_r$ with $\sum_{j=1}^r m_j = k$ ($s_j = \sum_{i=1}^j m_i$).

- **Part (i)** (`(i)`): The stated joint distribution of $(Y_1, \dots, Y_r)$ sums to $75/28 \ne 1$
  on `jsRpqSystem (2/3) (1/3)` at $r = 2, k = 2, n = 1, m = (1, 1)$ and disagrees at $y = (0, 0)$
  with the block-sum pushforward of `pqFermiDiracPMF` at both $(p, q)$ and $(p^{-1}, q^{-1})$.
  - **Refuted by:** `Papers.arxiv_2305_18194.refute_thm_3_4_i`.
- **Part (ii)** (`(ii)`): The stated marginal distribution of $(Y_1, \dots, Y_\nu)$ ($1 \le \nu < r$,
  even after correcting the upper product limit $\prod_{j=1}^r$ to $\prod_{j=1}^\nu$) sums to
  $10/7 \ne 1$ at $r = 2, \nu = 1, k = 2, n = 1, m = (1, 1)$ and disagrees with both $(p, q)$ and
  $(p^{-1}, q^{-1})$.
  - **Refuted by:** `Papers.arxiv_2305_18194.refute_thm_3_4_ii`.
- **Part (iii)** (`(iii)`): The stated conditional distribution of $(Y_{\nu+1}, \dots, Y_l)$ given
  $(Y_1, \dots, Y_\nu)$ ($1 \le \nu < l \le r$, disambiguating the upper block index $l$ from the
  total urn count $K = \sum m_j$) sums to $45/14 \ne 1$ at $r = 3, \nu = 1, l = 2, K = 3, n = 1,
  m = (1, 1, 1), Y_1 = 0$ and disagrees with both $(p, q)$ and $(p^{-1}, q^{-1})$.
  - **Refuted by:** `Papers.arxiv_2305_18194.refute_thm_3_4_iii`.

### 2.5 Theorem 3.5 (`main.tex:626-647`, `arXiv:2305.18194v1`)

Concerns the bivariate marginal $(X_1, X_2)$ of the $k$-dimensional first-kind model ($k \ge 2$)
and its $\mathcal{R}(p^{-1}, q^{-1})$-power moments. On `jsRpqSystem (2/3) (1/3)` at $k = 3, n = 2$,
all four stated formulas disagree with the true moments of `pqFermiDiracPMF` under **both**
$(p, q)$ and $(p^{-1}, q^{-1})$ (and under both `pqNumber` and `rpqFixedDualNumber`):

- **Mean `(rpqbufka)`** (`main.tex:628-631`): At $i_1 = 1$, compiled formula gives $256/32805$,
  vs. $1/5$ / $-9/10$ at $(p, q)$ and $4/5$ / $-18/5$ at $(p^{-1}, q^{-1})$.
- **Variance `(rpqbufkb)`** (`main.tex:633-638`): Compiled formula gives
  $(256/32805)(1 - 256/32805)$, vs. $4/25$ / $81/25$ at both $(p, q)$ and $(p^{-1}, q^{-1})$.
- **Weighted second moment** (`main.tex:639-641`): For
  $\mathbb{E}(\tau_2^{-X_1} [X_2]_{\mathcal{R}(p^{-1}, q^{-1})}^{i_2})$ at $i_2 = 1$, compiled
  formula gives $64/1215$, vs. $3/7$ / $-27/14$ at $(p, q)$ and $54/35$ / $-243/35$ at
  $(p^{-1}, q^{-1})$.
- **Covariance** (`main.tex:643-646`): For
  $\mathrm{Cov}([X_1]_{\mathcal{R}(p^{-1}, q^{-1})}, \tau_2^{-X_1} [X_2]_{\mathcal{R}(p^{-1}, q^{-1})})$,
  compiled formula gives $-11008/3444525$, vs. $0$ at $(p, q)$ and $24/175$ / $486/175$ at
  $(p^{-1}, q^{-1})$.
- **Refuted by:** `Papers.arxiv_2305_18194.refute_thm_3_5_mean`,
  `Papers.arxiv_2305_18194.refute_thm_3_5_var`,
  `Papers.arxiv_2305_18194.refute_thm_3_5_weighted_snd`, and
  `Papers.arxiv_2305_18194.refute_thm_3_5_cov`.
- **Repaired moment theorems:** `Papers.arxiv_2305_18194.pq_fermiDirac_mean_fst`,
  `Papers.arxiv_2305_18194.pq_fermiDirac_mean_fst_inv`,
  `Papers.arxiv_2305_18194.pq_fermiDirac_var_fst`,
  `Papers.arxiv_2305_18194.pq_fermiDirac_weighted_snd`,
  `Papers.arxiv_2305_18194.pq_fermiDirac_cov`, and
  `Papers.arxiv_2305_18194.pq_fermiDirac_cov_nonpos` (`FermiDiracMoments.lean`).

### 2.6 Section 3.2(b) Specializations (`main.tex:737-804`, `arXiv:2305.18194v1`)

- The Jagannathan–Srinivasa `(p, q)`-specializations of the first-kind PMF (`main.tex:737-742`)
  and bivariate mean (`main.tex:787-789`) fail at $p = 2/3, q = 1/3$ (PMF sums to $20/21 \ne 1$ at
  $k = 2, n = 2$; mean gives $256/32805$ vs. $1/5$ at $(p, q)$ and $4/5$ at $(p^{-1}, q^{-1})$
  for $k = 3, n = 2, i_1 = 1$).
  - **Refuted by:** `Papers.arxiv_2305_18194.refute_sec_3_2_b_pmf` and
    `Papers.arxiv_2305_18194.refute_sec_3_2_b_mean`.

---

### 3. $\mathcal{R}(p,q)$-Bose-Einstein Stochastic Model (Section 4)

### 3.1 Theorem 4.1 (`main.tex:819-827`, `arXiv:2305.18194v1`)

- Eq. `(rpqmusk)` defines the probability function on $\{x \in \mathbb{N}^k : \sum_{j=1}^k x_j \le n\}$
  as $\tau_1^{-\sum_{j=1}^k (k - j + 1) x_j + 2kn + \binom{k+1}{2}}
  \tau_2^{\sum_{j=1}^k (k - j + 1) x_j} /
  \left[\begin{smallmatrix} k + n \\ n \end{smallmatrix}\right]_{\mathcal{R}(p^{-1}, q^{-1})}$.
  Pairing non-inverted weights and the spurious $\tau_1^{2kn + \binom{k+1}{2}}$ prefactor with the
  inverted-parameter denominator $\binom{k + n}{n}_{\mathcal{R}(p^{-1}, q^{-1})}$ breaks unit
  normalization even in the one-parameter Charalambides $p = 1$ case.
  - **Refuted by:** `Papers.arxiv_2305_18194.refute_thm_4_1` (on `jsRpqSystem (2/3) (1/3)` at
    $k = 1, n = 1$: sums to $8/81 \ne 1$) and
    `Papers.arxiv_2305_18194.refute_thm_4_1_charalambides` (specifically on
    `charalambidesRpqSystem` at $q = 1/2, k = 1, n = 1$: sums to $1/2 \ne 1$), under both
    `pqBinom S.p⁻¹ S.q⁻¹` and `rpqFixedDualBinom S`.
  - **Repaired `PMF` construction:** `Papers.arxiv_2305_18194.pqBoseEinsteinPMF`
    (`BoseEinsteinModel.lean`).

### 3.2 Theorem 4.2 (`main.tex:843-856, 880`, `arXiv:2305.18194v1`)

- Considers $k + 1$ independent geometric trials $W_1, \dots, W_{k+1}$ with success probabilities
  $P_j = 1 - \theta (\tau_2 / \tau_1)^{j-1}$ conditioned on $U_{k+1} = \sum_{i=1}^{k+1} W_i = n$
  (note the prose typo $W_1 + \cdots + W_k = n$ at `main.tex:844`, which is charitably read as the
  full sum $\sum_{i=1}^{k+1} W_i = n$ used in the proof at `main.tex:855-880`). Both the stated
  sum law (`main.tex:855`) and the conditional distribution Eq. `(rpqmusk)` fail, including in the
  Charalambides $p = 1$ specialization.
  - **Refuted by:** `Papers.arxiv_2305_18194.refute_thm_4_2_sum_law` (on `jsRpqSystem (2/3) (1/3)`
    at $\theta = 1/2, k = 1, n = 1$: $9/32 \ne 1/8$), `Papers.arxiv_2305_18194.refute_thm_4_2`
    (at $w = (0)$: $1/3 \ne 16/243$), and
    `Papers.arxiv_2305_18194.refute_thm_4_2_charalambides` (specifically on
    `charalambidesRpqSystem` at $q = 1/2, \theta = 1/2, k = 1, n = 1, w = (1)$: $2/3 \ne 1/6$).
  - **Amended theorems:** `Papers.arxiv_2305_18194.pq_geom_sum_law`,
    `Papers.arxiv_2305_18194.pq_geom_cond_eq_boseEinstein`, and
    `Papers.arxiv_2305_18194.pq_geom_filter_map_eq_boseEinstein` (`BoseEinsteinModel.lean`).

### 3.3 Theorem 4.3 (`main.tex:886-901`, `arXiv:2305.18194v1`)

- **Part (i)** (`(i1s)`): The stated marginal formula for $(X_1, \dots, X_r)$ ($1 \le r < k$) sums
  to $98415/3584 \ne 1$ on `jsRpqSystem (2/3) (1/3)` at $k = 2, r = 1, n = 1$ and disagrees with
  `pqBoseEinsteinFinPMF` at both $(p, q)$ and $(p^{-1}, q^{-1})$.
  - **Refuted by:** `Papers.arxiv_2305_18194.refute_thm_4_3_i`.
- **Part (ii)** (`(ii1s)`): The stated conditional formula for $(X_{r+1}, \dots, X_m)$ given
  $(X_1, \dots, X_r)$ ($1 \le r < m \le k$) exceeds `1` at $x_2 = 0$ on `jsRpqSystem (2/3) (1/3)`
  at $k = 3, r = 1, m = 2, n = 1, X_1 = 0$ and disagrees with `pqBoseEinsteinFinPMF` at both
  $(p, q)$ and $(p^{-1}, q^{-1})$.
  - **Refuted by:** `Papers.arxiv_2305_18194.refute_thm_4_3_ii`.

### 3.4 Theorem 4.4 (`main.tex:928-956`, `arXiv:2305.18194v1`)

Concerns the block-sum vector $(Y_1, \dots, Y_r)$ defined by $Y_j = \sum_{i = s_{j-1} + 1}^{s_j} X_i$
for positive block sizes $m_1, \dots, m_r$ with $\sum_{j=1}^r m_j = k$.

- **Part (i)** (`(ia)`): The stated joint distribution of $(Y_1, \dots, Y_r)$ sums to $13/7 \ne 1$
  on `jsRpqSystem (2/3) (1/3)` at $r = 2, k = 2, n = 1, m = (1, 1)$ and disagrees at $y = (0, 0)$
  with `pqBoseEinsteinFinPMF` at $(p, q)$ ($4/7$) and $(p^{-1}, q^{-1})$ ($1/7$).
  - **Refuted by:** `Papers.arxiv_2305_18194.refute_thm_4_4_i`.
- **Part (ii)** (`(iia)`): The stated marginal distribution of $(Y_1, \dots, Y_\nu)$ ($1 \le \nu < r$)
  sums to $10/7 \ne 1$ at $r = 2, \nu = 1, k = 2, n = 1, m = (1, 1)$ and disagrees with both
  $(p, q)$ ($6/7$) and $(p^{-1}, q^{-1})$ ($3/7$).
  - **Refuted by:** `Papers.arxiv_2305_18194.refute_thm_4_4_ii`.
- **Part (iii)** (`(iiia)`): The stated conditional distribution of $(Y_{\nu+1}, \dots, Y_l)$
  given $(Y_1, \dots, Y_\nu)$ ($1 \le \nu < l \le r$) sums to $4/3 \ne 1$ at
  $r = 2, \nu = 1, l = 2, K = 2, m = (1, 1), n = 1, Y_1 = 0$ and disagrees at $Y_2 = 0$ with both
  $(p, q)$ ($2/3$) and $(p^{-1}, q^{-1})$ ($1/3$).
  - **Refuted by:** `Papers.arxiv_2305_18194.refute_thm_4_4_iii`.

### 3.5 Theorem 4.5 (`main.tex:1019-1039`, `arXiv:2305.18194v1`)

Concerns the bivariate marginal $(X_1, X_2)$ of the $k$-dimensional second-kind model ($k \ge 2$).
On `jsRpqSystem (2/3) (1/3)` at $k = 2, n = 2$, all four stated formulas disagree with
`pqBoseEinsteinPMF` across all three interpretations (`(p, q)` with `rpqNumber`, `(p⁻¹, q⁻¹)` with
`pqNumber`, and `(p⁻¹, q⁻¹)` with `rpqFixedDualNumber`):

- **Factorial mean `(rpqbuska)`** (`main.tex:1021-1023`): At $i_1 = 1$, compiled formula gives
  $512/137781$, vs. $1/5$ at $(p, q)$ and $12/5$ / $-54/5$ at $(p^{-1}, q^{-1})$.
- **Variance** (`main.tex:1025-1027`): Contains an unbound $x_1$ in $\tau_1^{1 - x_1}$; the
  compiled RHS $(70 (3/2)^{x_1} - 8) / 735$ disagrees with the true variance for **every**
  $x_1 \in \mathbb{N}$.
- **Weighted second factorial moment** (`main.tex:1030`): At $i_2 = 1$, compiled formula gives
  $1024/137781$, vs. $13/35$ at $(p, q)$ and $24/35$ / $-108/35$ at $(p^{-1}, q^{-1})$.
- **Covariance** (`main.tex:1035-1038`): Compiled formula gives $-1/178605$, vs. $-6/175$ at
  $(p, q)$ and $-268/175$ / $-5427/175$ at $(p^{-1}, q^{-1})$.
- **Refuted by:** `Papers.arxiv_2305_18194.refute_thm_4_5_mean`,
  `Papers.arxiv_2305_18194.refute_thm_4_5_var`,
  `Papers.arxiv_2305_18194.refute_thm_4_5_weighted_snd`, and
  `Papers.arxiv_2305_18194.refute_thm_4_5_cov`.
- **Repaired moment theorems:** `Papers.arxiv_2305_18194.pq_boseEinstein_marginal_fst`,
  `Papers.arxiv_2305_18194.pq_boseEinstein_fact_moment_fst`,
  `Papers.arxiv_2305_18194.pq_boseEinstein_bivariate_marginal`,
  `Papers.arxiv_2305_18194.pq_boseEinstein_weighted_snd`,
  `Papers.arxiv_2305_18194.pq_boseEinstein_mixed_moment`, and
  `Papers.arxiv_2305_18194.pq_boseEinstein_cov` (`BoseEinsteinModel.lean`).

### 3.6 Section 4.2 Specializations (`main.tex:1116-1184`, `arXiv:2305.18194v1`)

- The Jagannathan–Srinivasa `(p, q)`-specializations of the second-kind PMF (`main.tex:1120-1122`),
  bivariate mean (`main.tex:1170`), and covariance (`main.tex:1182-1184`) fail at $p = 2/3, q = 1/3$
  (PMF sums to $8/81 \ne 1$ at $k = 1, n = 1$; mean at $k = 2, n = 2, i_1 = 1$ gives $1/7$ vs.
  $1/5$ at $(p, q)$ and $4/5$ / $12/5$ at $(p^{-1}, q^{-1})$; covariance at $k = 2, n = 2$ gives
  $-8/245$ vs. $-4/75$ at $(p, q)$ and $-64/525$ / $-776/525$ at $(p^{-1}, q^{-1})$).
  - **Refuted by:** `Papers.arxiv_2305_18194.refute_sec_4_2_pmf`,
    `Papers.arxiv_2305_18194.refute_sec_4_2_mean`, and
    `Papers.arxiv_2305_18194.refute_sec_4_2_cov`.

## Source & Attribution

- **Title:** *Multi-parameter Fermi-Dirac and Bose-Einstein Stochastic Distributions*
- **Author(s):** Fridolin Melong, Mahouton Norbert Hounkonnou
- **Copyright:** Copyright © 2023 Fridolin Melong, Mahouton Norbert Hounkonnou (retained under
  CC BY 4.0).
- **Source:** https://arxiv.org/abs/2305.18194 (`arXiv:2305.18194v1`, `math-ph`, 2023)
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** This adapted material is provided as-is without warranties of any
  kind, as stated in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** AI-generated Lean 4 mathematical formalization and
  companion documentation (`README.md`) adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

All refutation theorems below are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `namespace Papers.arxiv_2305_18194` under all standing and local hypotheses of
`arXiv:2305.18194v1`, together with the non-vacuity witness
`Papers.arxiv_2305_18194.nonvacuity_standing_hypotheses`. Detailed analysis of every discrepancy
appears in [Formalization Notes](#formalization-notes).

- **Proposition 2.1** (`main.tex:270-280`, `arXiv:2305.18194v1`): Eq. `(hs1)` refuted by `Papers.arxiv_2305_18194.refute_prop_2_1_hs1` (general $\mathcal{R}(p,q)$-deformed systems) and `Papers.arxiv_2305_18194.refute_prop_2_1_hs1_js` (Jagannathan–Srinivasa `(p, q)`-calculus); Eq. `(hs2)` refuted by `Papers.arxiv_2305_18194.refute_prop_2_1_hs2`.
- **Theorem 2.2** (`main.tex:283-294`, `arXiv:2305.18194v1`): Eq. `(hsa)` refuted by `Papers.arxiv_2305_18194.refute_thm_2_2_hsa` and `Papers.arxiv_2305_18194.refute_thm_2_2_hsa_js`; Eq. `(hsb)` refuted by `Papers.arxiv_2305_18194.refute_thm_2_2_hsb`.
- **Remark 2.3(a)** (`main.tex:333-350`, `arXiv:2305.18194v1`): Refuted by `Papers.arxiv_2305_18194.refute_remark_2_3_a_hs1`, `Papers.arxiv_2305_18194.refute_remark_2_3_a_hs2`, `Papers.arxiv_2305_18194.refute_remark_2_3_a_hsa`, and `Papers.arxiv_2305_18194.refute_remark_2_3_a_hsb`.
- **Theorem 3.1** (`main.tex:402-409`, `arXiv:2305.18194v1`): Multivariate $\mathcal{R}(p,q)$-uniform distribution of the first kind (Fermi–Dirac) does not sum to `1`; refuted by `Papers.arxiv_2305_18194.refute_thm_3_1` and `Papers.arxiv_2305_18194.refute_thm_3_1_js`.
- **Theorem 3.2** (`main.tex:427-430`, `arXiv:2305.18194v1`): Conditional law of $k + 1$ independent Bernoulli trials given $\sum_{i=1}^{k+1} X_i = n$ disagrees with Eq. `(rpqmufk)`; refuted by `Papers.arxiv_2305_18194.refute_thm_3_2`.
- **Theorem 3.3** (`main.tex:470-485`, `arXiv:2305.18194v1`): Parts (i) and (ii) (marginal of $(X_1, \dots, X_r)$ and conditional law of $(X_{r+1}, \dots, X_m)$ given $(X_1, \dots, X_r)$) refuted by `Papers.arxiv_2305_18194.refute_thm_3_3_i` and `Papers.arxiv_2305_18194.refute_thm_3_3_ii`.
- **Theorem 3.4** (`main.tex:528-549`, `arXiv:2305.18194v1`): Parts (i), (ii), and (iii) (joint law of block sums $(Y_1, \dots, Y_r)$, marginal of $(Y_1, \dots, Y_\nu)$, and conditional law of $(Y_{\nu+1}, \dots, Y_l)$ given $(Y_1, \dots, Y_\nu)$) refuted by `Papers.arxiv_2305_18194.refute_thm_3_4_i`, `Papers.arxiv_2305_18194.refute_thm_3_4_ii`, and `Papers.arxiv_2305_18194.refute_thm_3_4_iii`.
- **Theorem 3.5** (`main.tex:626-647`, `arXiv:2305.18194v1`): Bivariate marginal $(X_1, X_2)$ mean, variance, weighted second moment $\mathbb{E}(\tau_2^{-X_1} [X_2]^{i_2})$, and covariance refuted (under both $(p, q)$ and $(p^{-1}, q^{-1})$ distributions) by `Papers.arxiv_2305_18194.refute_thm_3_5_mean`, `Papers.arxiv_2305_18194.refute_thm_3_5_var`, `Papers.arxiv_2305_18194.refute_thm_3_5_weighted_snd`, and `Papers.arxiv_2305_18194.refute_thm_3_5_cov`.
- **Section 3.2(b) Specializations** (`main.tex:737-804`, `arXiv:2305.18194v1`): Refuted by `Papers.arxiv_2305_18194.refute_sec_3_2_b_pmf` and `Papers.arxiv_2305_18194.refute_sec_3_2_b_mean`.
- **Theorem 4.1** (`main.tex:819-827`, `arXiv:2305.18194v1`): Multivariate $\mathcal{R}(p,q)$-uniform distribution of the second kind (Bose–Einstein) does not sum to `1` (even specifically in the Charalambides $p = 1$ case); refuted by `Papers.arxiv_2305_18194.refute_thm_4_1` and `Papers.arxiv_2305_18194.refute_thm_4_1_charalambides`.
- **Theorem 4.2** (`main.tex:843-856`, `arXiv:2305.18194v1`): Sum law of $k + 1$ independent geometric trials and conditional distribution given $\sum_{i=1}^{k+1} W_i = n$ disagree with the stated formulas (even in the Charalambides $p = 1$ case); refuted by `Papers.arxiv_2305_18194.refute_thm_4_2_sum_law`, `Papers.arxiv_2305_18194.refute_thm_4_2`, and `Papers.arxiv_2305_18194.refute_thm_4_2_charalambides`.
- **Theorem 4.3** (`main.tex:886-901`, `arXiv:2305.18194v1`): Parts (i) and (ii) (marginal of $(X_1, \dots, X_r)$ and conditional law of $(X_{r+1}, \dots, X_m)$ given $(X_1, \dots, X_r)$) refuted by `Papers.arxiv_2305_18194.refute_thm_4_3_i` and `Papers.arxiv_2305_18194.refute_thm_4_3_ii`.
- **Theorem 4.4** (`main.tex:936-956`, `arXiv:2305.18194v1`): Parts (i), (ii), and (iii) (joint law of block sums $(Y_1, \dots, Y_r)$, marginal of $(Y_1, \dots, Y_\nu)$, and conditional law of $(Y_{\nu+1}, \dots, Y_l)$ given $(Y_1, \dots, Y_\nu)$) refuted by `Papers.arxiv_2305_18194.refute_thm_4_4_i`, `Papers.arxiv_2305_18194.refute_thm_4_4_ii`, and `Papers.arxiv_2305_18194.refute_thm_4_4_iii`.
- **Theorem 4.5** (`main.tex:1019-1039`, `arXiv:2305.18194v1`): Bivariate marginal $(X_1, X_2)$ factorial mean, variance (for every `x₁`), weighted second moment, and covariance refuted by `Papers.arxiv_2305_18194.refute_thm_4_5_mean`, `Papers.arxiv_2305_18194.refute_thm_4_5_var`, `Papers.arxiv_2305_18194.refute_thm_4_5_weighted_snd`, and `Papers.arxiv_2305_18194.refute_thm_4_5_cov`.
- **Auxiliary Cauchy-product identity** (`main.tex:1052`, `arXiv:2305.18194v1`): Refuted by `Papers.arxiv_2305_18194.refute_cauchy_l1052`.
- **Section 4.2 Specializations** (`main.tex:1116-1184`, `arXiv:2305.18194v1`): Refuted by `Papers.arxiv_2305_18194.refute_sec_4_2_pmf`, `Papers.arxiv_2305_18194.refute_sec_4_2_mean`, and `Papers.arxiv_2305_18194.refute_sec_4_2_cov`.

**Downstream results not formalized (depend on refuted Proposition 2.1, Theorem 2.2, Theorem 3.1,
and Theorem 4.1):** Verbatim un-amended versions of Theorems 3.2–3.5, Section 3.2(b), Theorems
4.2–4.5, and Section 4.2 are not proved as positive theorems (and no conditional wrappers assuming
a false proposition are introduced); instead, every verbatim claim is directly refuted above, while
mathematically sound repaired `(p, q)`-hypergeometric identities and `(p, q)`-Fermi–Dirac /
`(p, q)`-Bose–Einstein models (which reduce to Charalambides' one-parameter `q'`-distributions at
`q' = q / p` via homogeneous scaling) are proved unconditionally in the model and sum modules.

## Module Structure

- [`Papers/arxiv-2305.18194.lean`](Papers/arxiv_2305_18194/): Top-level umbrella importing all
  eight modules below.
- [`Defs.lean`](Papers/arxiv_2305_18194/Defs.lean): Section 1 $\mathcal{R}(p,q)$-deformed numbers, factorials, binomial
  coefficients, descending factorials, and fixed-dual variants; Jagannathan–Srinivasa `(p, q)`-
  numbers, factorials, and binomials bridged to `QAnalogue`; concrete systems (`jsRpqSystem`,
  `charalambidesRpqSystem`, `cjRpqSystem`, `quesneRpqSystem`); `nonvacuity_standing_hypotheses`;
  and the quantum algebra $\mathcal{A}_{\mathcal{R}(p,q)}$ realization on `Polynomial ℂ`
  (`opA_comp_opAdag`, `opAdag_comp_opA`, `comm_opN_opA`, `comm_opN_opAdag`).
- [`HypergeometricSums.lean`](Papers/arxiv_2305_18194/HypergeometricSums.lean): Sound `(p, q)`-Cauchy–Vandermonde and
  multiset-Vandermonde identities, plus repaired `(p, q)`-hypergeometric sum identities
  (`pq_hs1_band_repaired`, `charalambides_hs2`, `pq_hs2_repaired`, `pq_hsa_repaired`,
  `pq_hsb_repaired`).
- [`HypergeometricRefutations.lean`](Papers/arxiv_2305_18194/HypergeometricRefutations.lean): Formal disproofs of
  Proposition 2.1, Theorem 2.2, Remark 2.3(a), and `main.tex:1052`.
- [`FermiDiracModel.lean`](Papers/arxiv_2305_18194/FermiDiracModel.lean): Single-urn `PMF` normalization
  (`charalambides_singleUrn_hasSum`), independent Bernoulli trials on `PMF`, exact sum law
  (`pq_bernoulli_sum_law`), and conditional Fermi–Dirac law (`pqFermiDiracPMF`,
  `pq_bernoulli_cond_eq_fermiDirac`, `pq_bernoulli_filter_map_eq_fermiDirac`).
- [`FermiDiracMoments.lean`](Papers/arxiv_2305_18194/FermiDiracMoments.lean): Exact repaired univariate and bivariate
  marginals, mean, variance, weighted second moment, mixed factorial moments, and non-positive
  covariance (`pq_fermiDirac_cov_nonpos`) for `pqFermiDiracPMF`.
- [`FermiDiracRefutations.lean`](Papers/arxiv_2305_18194/FermiDiracRefutations.lean): Formal disproofs of Theorems
  3.1–3.5 and Section 3.2(b).
- [`BoseEinsteinModel.lean`](Papers/arxiv_2305_18194/BoseEinsteinModel.lean): Independent geometric trials on `PMF ℕ`,
  exact sum law (`pq_geom_sum_law`), conditional Bose–Einstein law (`pqBoseEinsteinPMF`,
  `pq_geom_cond_eq_boseEinstein`, `pq_geom_filter_map_eq_boseEinstein`), marginals, factorial
  moments, and exact covariance (`pq_boseEinstein_cov`).
- [`BoseEinsteinRefutations.lean`](Papers/arxiv_2305_18194/BoseEinsteinRefutations.lean): Formal disproofs of Theorems
  4.1–4.5 and Section 4.2.
