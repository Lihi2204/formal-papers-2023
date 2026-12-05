# Formalization of `arXiv:2303.04859v1`

Lean 4 formalization of *Agnostic PAC Learning of $k$-juntas Using $L_2$-Polynomial Regression* by
Mohsen Heidari and Wojciech Szpankowski (`arXiv:2303.04859v1`).

> **Important Scope Note (Refuted Key Result)**: All definitions, algorithms, facts, lemmas,
> corollaries, and Theorems 1, 2, and 3 of `arXiv:2303.04859v1` are formally verified under
> **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with six local statement
> discrepancies documented, shown not to hold as stated via counterexample, and amended in `## Formalization Notes`. By
> contrast, the $(1 - \delta)$ high-probability PAC bound claimed in **Theorem 4**
> (, `generalhypothesis.tex:32-38`, `arXiv:2303.04859v1`) is **formally
> refuted** under standard Lean axioms (`Papers.arxiv_2303_04859.thm_l2_polynomials_refuted` and
> `Papers.arxiv_2303_04859.thm_l2_polynomials_refuted_given_params`), accompanied by a
> standing-hypothesis non-vacuity witness
> (`Papers.arxiv_2303_04859.thm_l2_polynomials_literal_standing_nonempty`). The valid
> expected-risk theorem actually proved by the appendix argument
> (`Proofs/proof_thm_L2_polynomials.tex:1-45`) is formalized as
> `Papers.arxiv_2303_04859.thm_l2_polynomials_envelope` and
> `Papers.arxiv_2303_04859.thm_l2_polynomials_expected`.

## Formalization Notes

This document records verified mathematical discrepancies found during the Lean 4 formalization of
Mohsen Heidari and Wojciech Szpankowski, *Agnostic PAC Learning of $k$-juntas Using
$L_2$-Polynomial Regression* (`arXiv:2303.04859v1`). Every counterexample, disproof, and repaired
theorem cited below is verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `namespace Papers.arxiv_2303_04859`.

---

### 1. Theorem 4 (, `generalhypothesis.tex:32-38`) — Refuted High-Probability Claim

- **Location**: `generalhypothesis.tex:32-38`, `arXiv:2303.04859v1`;
  appendix proof in `Proofs/proof_thm_L2_polynomials.tex:1-45`.
- **Statement in source**: Theorem 4 claims that for any $\varepsilon > 0$, $k \in \mathbb{N}$,
  and $(\varepsilon, k)$-approximated concept class $\mathcal{C}$, degree-$k$ $L_2$-polynomial
  regression with threshold selection (Algorithm 3) achieves, with probability greater than
  $1 - \delta$, generalization error at most
  $$2\,\mathrm{opt} + 3\varepsilon + O\!\left(\sqrt{\frac{2\,d^{k+1}}{n}\log\frac{en}{d^{k+1}}}\right) + \sqrt{\frac{1}{2n}\log\frac{1}{\delta}}.$$
- **Note**: The high-probability claim does not hold even on compactly supported, realizable
  distributions ($\mathrm{opt} = 0$) in dimension $d = 2$ with degree $k = 1$ and arbitrary
  $\varepsilon \in (0, 1]$, and even if the hidden $O(\cdot)$ constant $C$ and sample-size
  threshold $N_0$ are allowed to depend on $(d, k, \varepsilon)$. Because $L_2$-polynomial
  regression is sensitive to high-leverage points in $\mathbb{R}^d$, a distribution supported on
  three collinear points with a rare far point at distance $M$ (chosen as a function of $n$) keeps
  the population $L_2$ approximation error below $\varepsilon^2$ while forcing the empirical
  degree-$1$ least-squares minimizer to misclassify a large-mass cluster whenever the rare point is
  sampled at least once (which happens with probability exceeding $\delta$). Moreover, the
  compiled appendix proof (`Proofs/proof_thm_L2_polynomials.tex:27-45`) only takes expectations
  over the training sample and therefore proves an expected-risk bound rather than a
  $(1 - \delta)$ high-probability guarantee.
- **Formal disproof and non-vacuity witness**:
  - `Papers.arxiv_2303_04859.thm_l2_polynomials_refuted` (`PolynomialRefutation.lean`) disproves
    the high-probability bound of Theorem 4 under all standing and local hypotheses.
  - `Papers.arxiv_2303_04859.thm_l2_polynomials_refuted_given_params`
    (`PolynomialRefutation.lean`) proves the stronger disproof allowing $C$ and $N_0$ to depend
    on $(d, k, \varepsilon)$.
  - `Papers.arxiv_2303_04859.thm_l2_polynomials_literal_standing_nonempty`
    (`PolynomialRefutation.lean`) exhibits a concrete compact two-point distribution in
    $\mathbb{R}^2$ jointly inhabiting all standing hypotheses of Theorem 4.
- **Valid expected-risk counterpart proved by the appendix argument**:
  - `Papers.arxiv_2303_04859.thm_l2_polynomials_envelope` and
    `Papers.arxiv_2303_04859.thm_l2_polynomials_expected` (`PolynomialPAC.lean`) formalize the
    expected generalization risk bound actually established by
    `Proofs/proof_thm_L2_polynomials.tex:1-45`, along with the non-vacuity witness
    `Papers.arxiv_2303_04859.thm_l2_polynomials_standing_nonempty`.

---

### 2. Algorithm 1 Subset Selection (, `main.tex:193`) — Locally Repaired

- **Location**: `main.tex:190-196`, `arXiv:2303.04859v1`; proof in
  `analysis.tex:86-94`.
- **Note**: Line 193 of `main.tex` selects the subset $\mathcal{J}$ of size $k$ whose
  empirical regression polynomial $\hat{p}_{\mathcal{J}}$ has the smallest *square* loss, whereas
  the proof in `analysis.tex:91-93` minimizes the empirical *0-1* loss of
  $\mathrm{sign}[\hat{p}_{\mathcal{J}}]$ over $|\mathcal{J}| = k$. Choosing $\mathcal{J}$ by
  minimum empirical squared loss fails to agnostically PAC learn $1$-juntas on $\{-1, 1\}^2$: a
  coordinate with smaller $L_2$ residual can have strictly larger Bayes 0-1 error than another
  coordinate.
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2303_04859.algL2SquareSelect_not_pac`
    (`L2JuntaCounterexamples.lean`) constructs an explicit 5-point distribution on
    $\{-1, 1\}^2 \times \{-1, 1\}$ where squared-loss selection (`IsAlgL2SquareSelect`) exceeds
    $\mathrm{opt} + 1/100$ with probability greater than $1/2$ for all sufficiently large $n$.
  - Repair: `Papers.arxiv_2303_04859.IsAlgL2Output` (`L2JuntaLearning.lean`) selects
    $\mathcal{J}$ minimizing the empirical 0-1 loss of $\mathrm{sign}[\hat{p}_{\mathcal{J}}]$,
    matching `analysis.tex:91-93` and achieving exact empirical $k$-junta optimality
    (`Papers.arxiv_2303_04859.empiricalZeroOneLoss_algL2Output_eq_kJuntaOpt`).

---

### 3. Theorem 1 Confidence Term (, `main.tex:251`) — Locally Repaired

- **Location**: `main.tex:247-254`, `analysis.tex:95-99`,
  `arXiv:2303.04859v1`.
- **Note**: The literal high-probability bound writes $+\sqrt{\frac{\log(1/\delta)}{2n}}$
  as the additive confidence term outside the $O(\cdot)$ complexity term. In an agnostic setting
  where two hypotheses have population error separated by $2\eta$, the excess risk of an ERM
  predictor requires a two-sided deviation bound (equivalently $\sqrt{\frac{2\log(1/\delta)}{n}}$,
  twice the literal constant); with constant $1/\sqrt{2}$, the bound fails for sufficiently small
  $\delta$ on a noisy single-point distribution.
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2303_04859.kJunta_vc_delta_literal_false`
    (`L2JuntaCounterexamples.lean`) provides a counterexample to the literal confidence term
    $\sqrt{\log(1/\delta)/(2n)}$ for every $C \ge 0$.
  - Repair: `Papers.arxiv_2303_04859.thm_l2_pac_sharp` and
    `Papers.arxiv_2303_04859.thm_l2_pac` (`L2JuntaLearning.lean`) establish the finite-sample and
    asymptotic PAC bounds with the sharp confidence term $\sqrt{2\log(1/\delta)/n}$.

---

### 4. Lemma 1 Concentration Constant (, `FourierOrth.tex:52`) — Locally Repaired

- **Location**: `FourierOrth.tex:49-71`,
  `arXiv:2303.04859v1`.
- **Note**: The bounded random variables $Y_i \chi_{\mathcal{S}}(\mathbf{X}_i)$ take values
  in $[-1, 1]$ (range width $2$), so changing one sample alters the empirical mean by at most
  $2/n$. McDiarmid's / Hoeffding's inequality therefore yields $2\exp(-n\varepsilon^2 / 2)$, which
  inverts to $\frac{1}{2^d}\sqrt{\frac{2}{n}\log\frac{2m}{\delta}}$ rather than the printed
  $\frac{1}{2^d}\sqrt{\frac{1}{2n}\log\frac{2m}{\delta}}$ (missing a factor of $4$ inside the
  square root).
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2303_04859.lem_fourier_estimation_err_literal_false`
    (`FourierLearning.lean`) provides a counterexample to the literal $\frac{1}{2n}$ constant at
    $d = 1, n = 1, m = 1, \delta = 1/2$.
  - Repair: `Papers.arxiv_2303_04859.lem_fourier_estimation_err` (`FourierLearning.lean`) proves
    the sharp simultaneous bound with $\frac{2}{n}\log\frac{2m}{\delta}$, which propagates directly
    into Theorem 2 (`Papers.arxiv_2303_04859.thm_fourier_pac`).

---

### 5. Lemma 3 Missing Square Root (, `analysis.tex:61`) — Locally Repaired

- **Location**: `analysis.tex:58-64`, `arXiv:2303.04859v1`; appendix
  proof in `Proofs/proof_lem_norm2sign.tex:1-104`.
- **Note**: In `analysis.tex:61`, the polynomial $U(x) = x^3 + \frac{3}{2}x^2 + \frac{3}{2}x$
  is applied to the *squared* $L^2$ distance $\mathbb{E}[(Y_{\mathrm{MMSE}} - h(Z))^2]$ rather
  than to the $L^2$ norm $\sqrt{\mathbb{E}[(Y_{\mathrm{MMSE}} - h(Z))^2]}$. The appendix proof
  (`Proofs/proof_lem_norm2sign.tex:100`) correctly evaluates $U(\|f - h\|_{2,D})$.
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2303_04859.lem_norm2_sign_literal_false` (`MMSEAndSign.lean`)
    refutes the unsquared main-text inequality on a single-point distribution with
    $\mathbb{E}[Y] = 1/10$ and $h \equiv -1/10$.
  - Repair: `Papers.arxiv_2303_04859.lem_norm2_sign` (`MMSEAndSign.lean`) proves the sharp
    $L^2$-norm bound with $U(\|Y_{\mathrm{MMSE}} - h(Z)\|_{2,D})$.

---

### 6. Lemma 5 Missing $2^d$ Scaling Factors (, `Fourier_Proof.tex:28`) — Locally Repaired

- **Location**: `Fourier_Proof.tex:25-31`, `arXiv:2303.04859v1`;
  appendix proof in `Proofs/proof_lem_norm2fourier.tex:54-60`.
- **Note**: Because the stochastic Fourier coefficients include a $2^{-d}$ factor
  ($a_{\mathcal{S}} = 2^{-d}\mathbb{E}[Y\chi_{\mathcal{S}}(\mathbf{X})]$), converting between the
  uniform inner product and the sum over $\{-1, 1\}^d$ introduces a factor of $2^d$. In the
  main-text statement (`Fourier_Proof.tex:28`), both the $2^d$ multiplier on
  $\|f^{\mathcal{J}}\|_{1,\mathrm{unif}}$ (making it the unnormalized sum-norm
  $\|f^{\mathcal{J}}\|_1$) and the $2^d$ factor inside $U(2^d\|f^{\mathcal{J}} - h_{\mathcal{J}}\|_{2,\mathrm{unif}})$
  were omitted, whereas the appendix proof (`Proofs/proof_lem_norm2fourier.tex:54-58`) derives the
  scaled bound.
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2303_04859.lem_fourier_framework_literal_false`
    (`FourierLearning.lean`) refutes the unscaled main-text inequality at $d = 3$,
    $\mathcal{J} = \emptyset$.
  - Repair: `Papers.arxiv_2303_04859.lem_fourier_framework` (`FourierLearning.lean`) proves the
    appendix-matching bound
    $\mathcal{L}_D(\mathrm{sign}[h_{\mathcal{J}}]) \le \frac{1}{2}(1 - 2^d\|f^{\mathcal{J}}\|_{1,\mathrm{unif}}) + U(2^d\|f^{\mathcal{J}} - h_{\mathcal{J}}\|_{2,\mathrm{unif}})$.

---

### 7. Corollary 2 Missing $2^d$ Factor (, `Fourier_Proof.tex:38`) — Locally Repaired

- **Location**: `Fourier_Proof.tex:34-40`, `arXiv:2303.04859v1`.
- **Note**: For the same normalization reason as Lemma 5, the uniform $L^1$ norm
  $\|f^{\mathcal{J}}\|_{1,\mathrm{unif}}$ equals $2^{-d}\|\Pi_Y^{\mathcal{J}}\|_{1,D}$, so the
  literal equation $\mathrm{opt} = \frac{1}{2} - \frac{1}{2}\max_{|\mathcal{J}| = k}\|f^{\mathcal{J}}\|_{1,\mathrm{unif}}$
  misses the factor $2^d$.
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2303_04859.cor_popt_fourier_literal_false`
    (`FourierLearning.lean`) refutes the unscaled equation at $d = 1, k = 1$.
  - Repair: `Papers.arxiv_2303_04859.cor_popt_fourier` (`FourierLearning.lean`) proves the exact
    identity $\mathrm{opt} = \frac{1}{2} - \frac{1}{2}\max_{|\mathcal{J}| = k}(2^d\|f^{\mathcal{J}}\|_{1,\mathrm{unif}})$,
    used directly in the proof of Theorem 2 (`Papers.arxiv_2303_04859.thm_fourier_pac`).

## Source & Attribution

- **Title**: *Agnostic PAC Learning of k-juntas Using L2-Polynomial Regression*
- **Author(s)**: Mohsen Heidari, Wojciech Szpankowski
- **Copyright**: Copyright © 2023 Mohsen Heidari, Wojciech Szpankowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.04859 (`arXiv:2303.04859v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 4 (, `generalhypothesis.tex:32-38`, `arXiv:2303.04859v1`)** — formally refuted under standard Lean axioms by `Papers.arxiv_2303_04859.thm_l2_polynomials_refuted` and `Papers.arxiv_2303_04859.thm_l2_polynomials_refuted_given_params`, with joint standing-hypothesis non-vacuity witness `Papers.arxiv_2303_04859.thm_l2_polynomials_literal_standing_nonempty` (`Papers/arxiv_2303_04859/PolynomialRefutation.lean`; see `## Formalization Notes` §1). On compactly supported realizable three-point distributions in $\mathbb{R}^2$ ($d = 2, k = 1$), a rare high-leverage point preserves the $(\varepsilon, k)$-approximation condition while forcing the empirical degree-$1$ least-squares minimizer of Algorithm 3 to incur constant excess generalization error with probability exceeding $\delta$. The valid expected-risk bound actually established by the appendix proof (`Proofs/proof_thm_L2_polynomials.tex:1-45`) is formalized as `Papers.arxiv_2303_04859.thm_l2_polynomials_envelope` and `Papers.arxiv_2303_04859.thm_l2_polynomials_expected` (`Papers/arxiv_2303_04859/PolynomialPAC.lean`).

Downstream dependents of refuted Theorem 4: None (Theorem 4 is a terminal result in Section 4; all other compiled claims in the paper are formalized).

## Scope

Note that computational-complexity remarks in `main.tex:253, 258` and
`FourierOrth.tex:105`, `Fourier_Proof.tex:89` (asymptotic runtime counts for Moore–Penrose
inversion and Fourier coefficient summation) are algorithmic complexity discussions outside the
statistical generalization bounds; the combinatorial subset counts underlying them
($\binom{d}{k} \le d^k$ and $K = |\{S \subseteq [d] : |S| \le k\}|$) are formally proved inside
`L2JuntaLearning.lean` and `FourierLearning.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2303_04859.lean` | Umbrella re-exporting all eight modules |
| `Papers/arxiv_2303_04859/Defs.lean` | Binary classification setup, 0-1 loss vector-space identity (`eq:error and inner prod`), empirical measure, MMSE predictor, $k$-juntas, stochastic/empirical Boolean Fourier coefficients, triangular density, and $(\varepsilon, k)$-approximated classes |
| `Papers/arxiv_2303_04859/MMSEAndSign.lean` | Lemma 2 (`lem:MMSE and 01`), Lemma 3 (`lem:norm2 sign`: counterexample + repair), Corollary 1 (`cor:kjunta_nonbinary`), and Theorem 3 (`thm:MMSE PAC`) |
| `Papers/arxiv_2303_04859/L2JuntaLearning.lean` | Subset polynomial regression, proof-matching Algorithm 1 (`alg:L2`), empirical $k$-junta optimality, and amended Theorem 1 (`thm:L2 PAC`) |
| `Papers/arxiv_2303_04859/L2JuntaCounterexamples.lean` | Counterexamples to literal squared-loss subset selection in Algorithm 1 (`main.tex:193`) and literal confidence term in Theorem 1 (`main.tex:251`) |
| `Papers/arxiv_2303_04859/FourierLearning.lean` | Fact 1 (`fact:Fourier`), Lemma 1 (`lem:Fourier estimation err`: counterexample + repair), Lemma 4 (`lem:Fourier and loss`), Lemma 5 (`lem:Fourier framework`: counterexample + repair), Corollary 2 (`cor:popt Fourier`: counterexample + repair), Algorithm 2 (`alg:fourier`), and Theorem 2 (`thm:Fourier PAC`) |
| `Papers/arxiv_2303_04859/PolynomialClasses.lean` | Lemma 6 (`lem:Pe of sign p-theta`), Algorithm 3 (`alg:L2 poly`), VC dimension $\le \binom{d+k}{k} \le d^{k+1}$, and uniform discrepancy bounds |
| `Papers/arxiv_2303_04859/PolynomialPAC.lean` | Jointly measurable Algorithm 3 selector and valid expected-risk theorems (`thm_l2_polynomials_envelope`, `thm_l2_polynomials_expected`) matching `Proofs/proof_thm_L2_polynomials.tex` |
| `Papers/arxiv_2303_04859/PolynomialRefutation.lean` | Formal disproof of the high-probability bound of Theorem 4 (`thm:L2 polynomials`) and standing-hypothesis non-vacuity witness |

## Correspondence with Compiled Source (`arXiv:2303.04859v1`)

| Paper Item | Source Location | Lean Declaration(s) (`Papers.arxiv_2303_04859.*`) | Status |
|:--- |:--- |:--- |:--- |
| Vector-space identity (`eq:error and inner prod`) | `analysis.tex:12-22` | `eq_error_and_inner_prod`, `empirical_eq_error_and_inner_prod` | Proved |
| Algorithm 1 (`alg:L2`) | `main.tex:181-198`, `analysis.tex:86-94` | `IsAlgL2SquareSelect`, `algL2SquareSelect_not_pac`, `IsAlgL2Output`, `exists_algL2Output`, `empiricalZeroOneLoss_algL2Output_eq_kJuntaOpt` | Discrepancy in `main.tex:193` refuted & repaired (`## Formalization Notes` §2) |
| Theorem 1 (`thm:L2 PAC`) | `main.tex:247-254`, `analysis.tex:82-100` | `kJunta_vc_delta_literal_false`, `thm_l2_pac_sharp`, `thm_l2_pac` | Confidence constant in `main.tex:251` refuted & repaired (`## Formalization Notes` §3) |
| Fact 1 (`fact:Fourier`) | `FourierOrth.tex:12-18` | `fact_boolean_fourier`, `fourierCoeff_eq_div_two_pow` | Proved |
| Lemma 1 (`lem:Fourier estimation err`) | `FourierOrth.tex:49-71` | `lem_fourier_estimation_err_literal_false`, `lem_fourier_estimation_err` | Constant in `FourierOrth.tex:52` refuted & repaired (`## Formalization Notes` §4) |
| Algorithm 2 (`alg:fourier`) | `FourierOrth.tex:78-95` | `IsAlgFourierOutput`, `exists_algFourierOutput`, `algFourierOutput` | Proved |
| Theorem 2 (`thm:Fourier PAC`) | `FourierOrth.tex:100-106`, `Fourier_Proof.tex:42-90` | `thm_fourier_pac_sharp`, `thm_fourier_pac` | Proved |
| Lemma 2 (`lem:MMSE and 01`) | `analysis.tex:43-53`, `Proofs/proof_lemmMMSE.tex:1-48` | `zeroOneLoss_eq_half_sub_half_l2Inner_mmse`, `optZ_eq_half_sub_half_l1Norm_mmse`, `zeroOneLoss_signPred_mmseFn_eq_optZ` | Proved |
| Lemma 3 (`lem:norm2 sign`) | `analysis.tex:58-64`, `Proofs/proof_lem_norm2sign.tex:1-104` | `lem_norm2_sign_literal_false`, `lem_norm2_sign` | Missing $\sqrt{\cdot}$ in `analysis.tex:61` refuted & repaired (`## Formalization Notes` §5) |
| Corollary 1 (`cor:kjunta_nonbinary`) | `analysis.tex:73-80` | `kJuntaOpt_eq_inf_optZ_projMeasure`, `cor_kjunta_nonbinary` | Proved |
| Lemma 4 (`lem:Fourier and loss`) | `Fourier_Proof.tex:5-21` | `lem_fourier_and_loss`, `lem_fourier_and_loss_pos` | Proved |
| Lemma 5 (`lem:Fourier framework`) | `Fourier_Proof.tex:25-31`, `Proofs/proof_lem_norm2fourier.tex:1-62` | `lem_fourier_framework_literal_false`, `lem_fourier_framework` | Missing $2^d$ factors in `Fourier_Proof.tex:28` refuted & repaired (`## Formalization Notes` §6) |
| Corollary 2 (`cor:popt Fourier`) | `Fourier_Proof.tex:34-40` | `cor_popt_fourier_literal_false`, `cor_popt_fourier` | Missing $2^d$ factor in `Fourier_Proof.tex:38` refuted & repaired (`## Formalization Notes` §7) |
| Theorem 3 (`thm:MMSE PAC`) | `main.tex:279-285` | `hasVCDimLe_errSets_of_posSets`, `vc_measureReal_empiricalSupDiscrepancy_exp_bound`, `thm_mmse_pac_sharp`, `thm_mmse_pac` | Proved |
| Algorithm 3 (`alg:L2 poly`) | `generalhypothesis.tex:6-17` | `IsEmpSqMinimizerDeg`, `exists_empSqMinimizerDeg`, `IsAlgL2PolyOutput`, `exists_algL2PolyOutput`, `exists_measurable_algL2PolyOutput` | Proved |
| Lemma 6 (`lem:Pe of sign p-theta`) | `generalhypothesis.tex:44-49`, `Proofs/proof_lem_Pe_theta.tex:1-25` | `lem_pe_of_sign_p_theta` | Proved |
| Theorem 4 (`thm:L2 polynomials`) | `generalhypothesis.tex:32-38`, `Proofs/proof_thm_L2_polynomials.tex:1-45` | `thm_l2_polynomials_refuted`, `thm_l2_polynomials_refuted_given_params`, `thm_l2_polynomials_literal_standing_nonempty`; valid expected-risk bound `thm_l2_polynomials_envelope`, `thm_l2_polynomials_expected` | **Refuted** (high-probability claim; `## Formalization Notes` §1); expected-risk appendix bound proved |
