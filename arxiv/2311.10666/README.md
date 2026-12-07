# Formalization of *A tight lower bound on the minimal dispersion* (`arxiv-2311.10666`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Section 2 (`main.tex`, `lines 184, 197, 213`, `arXiv:2311.10666v3`) — open test boxes at $k = 2$, $\varepsilon = 1/4$**:
  - *Compiled statement*: After defining the open test boxes $B^{A, j}$ and the family $\mathcal{B}$ in `lines 174–183`, `line 184` states that Claim 1 ($\lvert B^{A, j}\rvert \ge \varepsilon$, `lines 185–195`) implies that every point set $X \subseteq [0, 1]^d$ with $\mathrm{disp}(X) \le \varepsilon$ intersects every $B \in \mathcal{B}$, and `line 213` applies this Claim 1–to–Claim 2 reduction in the $k = 2$ ($\varepsilon \in (1/8, 1/4]$) case.
  - *Discrepancy*: For an open box $B$ and closed inequality $\mathrm{disp}(X) \le \varepsilon$, intersecting $X$ requires $\lvert B\rvert > \varepsilon$, whereas at $k = 2$ and $\varepsilon = 1 / 4$ every test box $B \in \mathcal{B}$ has volume $(1 - 1/2)^1 \cdot (1/2) = 1/4 = \varepsilon$. In dimension $d = 2$ at $\varepsilon = 1/4$, the $5$-point set
    $$X = \{(1/4, 1/2), (3/4, 1/2), (1/2, 1/4), (1/2, 3/4), (1/2, 1/2)\} \subseteq [0, 1]^2$$
    has $\mathrm{disp}(X) = 1/4 \le \varepsilon$ yet is disjoint from both open test boxes $B^{\{1\}, 0} = (0, 1/2) \times (1/2, 1)$ and $B^{\{0\}, 1} = (1/2, 1) \times (0, 1/2)$ in $\mathcal{B}$. All main results (Claim 1, Claim 2, Theorem 1, Corollary 2, and Remark (1)) remain true as stated.
  - *Counterexample & repair*:
    - `Papers.arxiv_2311_10666.testBoxFamily_two_disjoint_counterexample` (`Papers/arxiv-2311.10666/TestBoxes.lean`) verifies the $d = 2$, $k = 2$, $\varepsilon = 1/4$ counterexample $X \subseteq [0, 1]^2$ explicitly.
    - `Papers.arxiv_2311_10666.lt_volume_real_Ioo_testBox_of_three_le` and `Papers.arxiv_2311_10666.inter_testBox_nonempty_of_dispersion_le_of_three_le` establish strict inequality $\lvert B^{A, j}\rvert > \varepsilon$ and hitting of every $B \in \mathcal{B}$ for all $k \ge 3$ ($\varepsilon \le 1/8$).
    - `Papers.arxiv_2311_10666.log_div_log_two_lt_card_of_dispersion_le_one_fourth` proves $\log_2 d < \#X$ directly for all $\mathrm{disp}(X) \le 1/4$ (including $\varepsilon = 1/4$) by perturbing the $k = 2$ boxes to $(0, u)$ with $u \in (1/2, b)$ outside $\{x_j : x \in X\} \cap (1/2, 1]$ and setting $E_j := \{x \in X : x_j \le 1/2\}$.

## Source & Attribution

- **Title**: *A tight lower bound on the minimal dispersion*
- **Author(s)**: M. Trödler, J. Volec, J. Vybíral
- **Copyright**: Copyright © 2024 M. Trödler, J. Volec, J. Vybíral (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.10666v3 (`arXiv:2311.10666v3`); DOI: https://doi.org/10.1016/j.ejc.2024.103945; *European Journal of Combinatorics* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map & Source Correspondence

| Module | Source lines / labels | Key declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2311_10666.Defs` | Section 1 (`lines 48–72`) | `Papers.arxiv_2311_10666.unitCube`, `Papers.arxiv_2311_10666.IsUnitSubbox`, `Papers.arxiv_2311_10666.dispersion`, `Papers.arxiv_2311_10666.minDispersion`, `Papers.arxiv_2311_10666.exists_dispersion_eq_minDispersion`, `Papers.arxiv_2311_10666.invMinDispersion`, `Papers.arxiv_2311_10666.invMinDispersion_eq_sInf_exists`, `Papers.arxiv_2311_10666.invMinDispersion_le_iff`, `Papers.arxiv_2311_10666.lt_invMinDispersion_iff`, `Papers.arxiv_2311_10666.one_div_succ_le_minDispersion`, `Papers.arxiv_2311_10666.one_div_sub_one_le_invMinDispersion` |
| `PaperLib.Combinatorics.SetFamily.AlonAsodi` | Section 2, Theorem 3 (`lines 151–159`) | `Finset.isCoverFree_iff_card_eq`, `Finset.choose_add_two_two_succ_le_coverFreeThreshold`, `Finset.IsCoverFree.exists_size_cap_projection`, `Finset.IsCoverFree.card_le_or_card_mul_choose_le_choose`, `Finset.IsCoverFree.alon_asodi_lt_card`, `Finset.IsCoverFree.alon_asodi_lt_fintype_card` |
| `Papers.arxiv_2311_10666.TestBoxes` | Section 2 (`lines 162–213`) | `Papers.arxiv_2311_10666.dyadicExp`, `Papers.arxiv_2311_10666.existsUnique_dyadicExp_int`, `Papers.arxiv_2311_10666.testBox`, `Papers.arxiv_2311_10666.testBoxFamily`, `Papers.arxiv_2311_10666.card_testBoxFamily`, `Papers.arxiv_2311_10666.two_rpow_neg_two_mul_le_one_sub`, `Papers.arxiv_2311_10666.le_volume_real_Ioo_testBox`, `Papers.arxiv_2311_10666.lt_volume_real_Ioo_testBox_of_three_le`, `Papers.arxiv_2311_10666.inter_testBox_nonempty_of_dispersion_le_of_three_le`, `Papers.arxiv_2311_10666.smallCoordSlice`, `Papers.arxiv_2311_10666.smallCoordFamily`, `Papers.arxiv_2311_10666.card_smallCoordFamily`, `Papers.arxiv_2311_10666.isCoverFree_smallCoordFamily`, `Papers.arxiv_2311_10666.testBoxFamily_two_disjoint_counterexample`, `Papers.arxiv_2311_10666.card_gt_of_dispersion_le_of_gt_one_eighth` |
| `Papers.arxiv_2311_10666.MainTheorem` | Section 1 (Theorem 1, Corollary 2, Remark (1), `lines 103–138`) & Section 2 (`lines 214–224`) | `Papers.arxiv_2311_10666.minDispersion_one`, `Papers.arxiv_2311_10666.one_le_invMinDispersion`, `Papers.arxiv_2311_10666.isCoverFree_smallCoordFamily_dyadicExp`, `Papers.arxiv_2311_10666.log_div_three_le_log_sub_half_sqrt`, `Papers.arxiv_2311_10666.alon_asodi_dyadicExp_bounds_of_dispersion_le`, `Papers.arxiv_2311_10666.card_gt_of_dispersion_le_of_le_one_eighth`, `Papers.arxiv_2311_10666.card_gt_of_dispersion_le`, `Papers.arxiv_2311_10666.lt_invMinDispersion_of_le_one_fourth`, `Papers.arxiv_2311_10666.exists_pos_lt_invMinDispersion`, `Papers.arxiv_2311_10666.lt_minDispersion_of_two_mul_log_le`, `Papers.arxiv_2311_10666.le_minDispersion_of_two_mul_log_le`, `Papers.arxiv_2311_10666.exists_pos_le_minDispersion`, `Papers.arxiv_2311_10666.exists_main_theorem_alon_asodi_regime_witness`, `Papers.arxiv_2311_10666.exists_minDispersion_corollary_regime_witness` |

## Intended-Domain Non-Vacuity & Benchmark Verification

- **Exact benchmark values**: `Papers.arxiv_2311_10666.dispersion_empty` ($\mathrm{disp}(\emptyset) = 1$), `Papers.arxiv_2311_10666.dispersion_unitCube` ($\mathrm{disp}([0, 1]^d) = 0$), `Papers.arxiv_2311_10666.minDispersion_zero` ($\mathrm{disp}^*(0, d) = 1$ for $d \ge 1$), and `Papers.arxiv_2311_10666.minDispersion_one` ($\mathrm{disp}^*(1, d) = 1/2$ for $d \ge 1$).
- **High-dimensional $k \ge 3$ Alon–Asodi regime witness** (`Papers.arxiv_2311_10666.exists_main_theorem_alon_asodi_regime_witness`): at $d = 64$ and $\varepsilon = 1/16$, $\mathrm{dyadicExp}(1/16) = 4 \ge 3$ ($r = 4 \ge 2$), jointly satisfying $\frac{1}{4\sqrt{d}} \le \varepsilon \le \frac{1}{4}$, producing an optimal $N(1/16, 64)$-point set $X \subseteq [0, 1]^{64}$ whose $64$ small-coordinate slices form a $4$-cover-free family, and satisfying the explicit $c = 1/1920$ lower bound.
- **High-dimensional minimal dispersion corollary witness** (`Papers.arxiv_2311_10666.exists_minDispersion_corollary_regime_witness`): at $d = 2^{20}$ and $n = 64$, jointly satisfying $2 \le d$, $2 \le n$, $2 \log d \le n \le \frac{1}{4096} d$, and strict positivity of the $(c_1, c_2) = (1/4096, 1/256)$ lower bound on $\mathrm{disp}^*(n, d)$.
