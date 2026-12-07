# Maximal Line-Free Sets in $\mathbb{F}_p^n$ (`arXiv:2310.03382`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Maximal line-free sets in $\mathbb{F}_p^n$* (`arXiv:2310.03382`) by
Christian Elsholtz, Jakob Führer, Erik Füredi, Benedek Kovács, Péter Pál Pach, Dániel Gábor Simon,
and Nóra Velich.

## Source & Attribution

- **Title**: *Maximal line-free sets in $\mathbb{F}_p^n$*
- **Author(s)**: Christian Elsholtz, Jakob Führer, Erik Füredi, Benedek Kovács, Péter Pál Pach, Dániel Gábor Simon, Nóra Velich
- **Copyright**: Copyright © 2024 Christian Elsholtz, Jakob Führer, Erik Füredi, Benedek Kovács, Péter Pál Pach, Dániel Gábor Simon, Nóra Velich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.03382 (`arXiv:2310.03382v2`); DOI: https://doi.org/10.1007/s10998-024-00617-x
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all main theorems, corollaries, intermediate double-counting claims, and
  explicit finite-field configurations from `main.tex`, including the
  Jamison–Brouwer–Schrijver planar sharpness $r_p(\mathbb{F}_p^2) = (p-1)^2$, the Blokhuis–Ball
  bounds yielding $r_4(\mathbb{F}_5^2) = 11$ and $r_6(\mathbb{F}_7^2) = 29$, Fekete convergence of
  $\alpha_p = \lim_{n \to \infty} r_p(\mathbb{F}_p^n)^{1/n}$, and the 70-point configuration in
  $\mathbb{F}_5^3$ (Figure 4). Table 1 summarizes numerical evaluations of
  Theorem 1.7 and an external literature entry from Frankl–Graham–Rödl for comparison.

## Module Map & Result Correspondence

| Source Result (`main.tex`) | Lean Module | Primary Declaration(s) |
| :--- | :--- | :--- |
| $r_k(\mathbb{F}_p^n)$, line-freeness, hypercube LB, $r_p(\mathbb{F}_p^1)=p-1$, $r_p(\mathbb{F}_p^2)=(p-1)^2$ | `PaperLib.Combinatorics.AffineBlocking.{LineFree,PlaneBound}` | `AffineBlocking.IsAPFree`, `AffineBlocking.maxAPFreeCard`, `AffineBlocking.coordAvoidCubeFinset`, `AffineBlocking.maxAPFreeCard_prime_one`, `AffineBlocking.maxAPFreeCard_prime_two` |
| Cap-set & $(p-1)$-secant bridges, Aleksanyan–Papikian UB, $\alpha_p$ | `Papers.arxiv_2310_03382.Defs` | `isAPFree_three_iff_isCapSet`, `isAPFree_pred_prime_iff_forall_affineLine_ncard_le`, `maxAPFreeCard_le_sub_linePencil`, `asympBase`, `tendsto_rpow_maxAPFreeCard` |
| Multi-fold blocking & Blokhuis–Ball planar double blocking bound | `PaperLib.Combinatorics.AffineBlocking.DoubleBlocking` | `AffineBlocking.IsMultiBlockingSet`, `AffineBlocking.doubleBlocking_card_ge`, `AffineBlocking.card_le_of_inter_line_le_sub_two` |
| Theorem 1.1 | `Papers.arxiv_2310_03382.LowerBoundHighDim` | `maxAPFreeCard_three_ge_sub_two_sqrt`, `maxAPFreeCard_three_ge_expanded` |
| Theorem 1.2 & $\alpha_7 \ge 6.082$ | `Papers.arxiv_2310_03382.LowerBoundMod24` | `maxAPFreeCard_three_ge_of_mod_twentyFour`, `maxAPFreeCard_seven_three_ge`, `asympBase_seven_ge` |
| Theorem 1.3 | `Papers.arxiv_2310_03382.UpperBounds` | `hyperplanePairCount_eq`, `hyperplanePairCount_le`, `maxAPFreeCard_succ_quadratic_nonneg`, `maxAPFreeCard_succ_le` |
| Corollary 1.4 | `Papers.arxiv_2310_03382.UpperBounds` | `maxAPFreeCard_three_le_radical`, `maxAPFreeCard_three_le_sqrt_two` |
| Theorem 1.5 & Claims 1–2 | `Papers.arxiv_2310_03382.SmallPrimes` | `maxAPFreeCard_five_two`, `maxAPFreeCard_four_five_two`, `plane_sixteen_fourLines_ge_twelve`, `plane_fourteen_fifteen_fourLines_le`, `maxAPFreeCard_five_three_lt` |
| Theorem 1.6 & Claim 1 | `Papers.arxiv_2310_03382.SmallPrimes` | `maxAPFreeCard_seven_two`, `maxAPFreeCard_six_seven_two`, `plane_seven_sixLines_bounds`, `maxAPFreeCard_seven_three_lt` |
| Figure 4 & $\alpha_5 \ge 4.121$ | `Papers.arxiv_2310_03382.SmallPrimes` | `fig70Set`, `seventy_le_maxAPFreeCard_five_three`, `asympBase_five_ge` |
| Theorem 1.7 | `Papers.arxiv_2310_03382.LowerBoundHighDim` | `maxAPFreeCard_highDim_nat`, `maxAPFreeCard_ge_highDim` |

## Verification

```bash
lake build PaperLib.Combinatorics.AffineBlocking.DoubleBlocking
lake exe runLinter --no-build PaperLib.Combinatorics.AffineBlocking.DoubleBlocking
lake exe module-system 'Papers.arxiv_2310_03382' PaperLib.Combinatorics.AffineBlocking.DoubleBlocking
lake exe axioms --module 'Papers.arxiv_2310_03382'
lake exe axioms --module PaperLib.Combinatorics.AffineBlocking.DoubleBlocking
```

## Formalization Notes

All numbered theorems, corollaries, and claims in the compiled preprint (`arXiv:2310.03382`,
`main.tex`), together with the 70-point 5-progression-free
configuration in $\mathbb{F}_5^3$ (Figure 4), hold verbatim and are formalized
without modification under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Minor Notation Clarifications

- **Asymptotic base $\alpha_p$**: On line 279 of `main.tex`, the limit
  $\alpha_p := \lim_{n \to \infty} (r_p(\mathbb{F}_p^n))^{1/n}$ is used without an explicit
  proof of existence. In `Papers/arxiv_2310_03382/Defs.lean`, existence and convergence to
  $\alpha_p = \sup_{n \ge 1} r_p(\mathbb{F}_p^n)^{1/n}$ (`tendsto_rpow_maxAPFreeCard`,
  `rpow_maxAPFreeCard_le_asympBase`) are proved via Fekete's subadditivity lemma applied to
  $-\log r_p(\mathbb{F}_p^n)$, using the product supermultiplicativity $r_p(\mathbb{F}_p^{n_1})
  r_p(\mathbb{F}_p^{n_2}) \le r_p(\mathbb{F}_p^{n_1 + n_2})$.
- **Algebraic simplification in the $\sqrt{p}$ lower bound**: In `main.tex` line 801–804,
  $(p - 2)(p - 1)^2 + p^2 - p + 1 - k - t = (p - 1)^3 + p - k - t$, absorbing $+1$ into
  $(p - 1)^3$. This identity is exact and proved directly in `card_highPrimeSet` and
  `maxAPFreeCard_three_ge_sub_two_sqrt` (`Papers/arxiv_2310_03382/LowerBoundHighDim.lean`).
- **Two-point coincidence for $p = 7$ in the $p \equiv 7 \pmod{24}$ construction**: For primes
  $p \equiv 7 \pmod{24}$ with $p > 7$, $(3b/2, 3b/2, b)$ and $(b/3, b/3, b)$ are distinct for
  every quadratic non-residue $b$, whereas for $p = 7$ we have $3/2 \equiv 1/3 \pmod{7}$,
  reducing the number of removed points per non-residue layer by $1$ and increasing $|S|$ from
  $222$ to $225$ (`card_mod24Set_eq` in `Papers/arxiv_2310_03382/LowerBoundMod24.lean`).
