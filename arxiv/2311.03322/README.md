# Infinite Primes From Integer Partitions

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Anton Shakov's *"Infinite Primes From Integer Partitions"* (`arXiv:2311.03322v3`).

## Source & Attribution

- **Title**: *Infinite Primes From Integer Partitions*
- **Author(s)**: Anton Shakov
- **Copyright**: Copyright © 2023 Anton Shakov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.03322 (`arXiv:2311.03322v3`); arXiv math.GM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, example, lemma, theorem, and corollary in the compiled source (`main.tex`, `arXiv:2311.03322v3`) is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using Mathlib's `YoungDiagram` for Ferrers diagrams and `Nat.primeCounting` for $\pi(x)$.

## Module Overview

| Module | Source section | Main results |
|:--- |:--- |:--- |
| `Papers/arxiv_2311_03322/PartitionBound.lean` | Abstract, Sections 1–3 (Eq. (1), Lemma 2, Theorem 1, Eq. (2)) | 1-based prime index `primeIndex`, injective encoding `ferrers : ℕ+ → YoungDiagram`, diagram geometry (`height`, `width`, `rectangle`, `le_rectangle_iff`, `le_iff_rowLens`), rectangle subfigure count `ncard_Iic_rectangle`, exact domain characterization `div_logb_domain_iff`, prime-counting lower bound `primeCounting_ge_div_logb` ($x \ge 2$), divergence `tendsto_ferrers_primeCounting_bound` / `tendsto_primeCounting_floor_atTop`, and non-circular `infinite_primes` |
| `Papers/arxiv_2311_03322/Bijection.lean` | Sections 1–2 (Eq. (1), Table 1, Remark 1) | 1-indexed prime enumeration `nthPrime` (proved from `infinite_primes`), inverse map `ferrersInv`, bundled bijection `ferrersEquiv : ℕ+ ≃ YoungDiagram`, prime-power rectangle formulas (`ferrers_two_pow`, `ferrers_nthPrime`, `ferrers_prime_pow`), Ferrers diagrams for $1 \le n \le 10$ and partitions of $3$ |
| `Papers/arxiv_2311_03322/PrimeBound.lean` | Section 3 (Lemma 1, Theorem 1 proof) | Monotonicity `ferrersInv_mono` and strict monotonicity `ferrersInv_strictMono` (proved from `infinite_primes`), and `nthPrime_width_le` ($p_{\mathrm{width}(\mathcal{F}(n))} \le n$) |

## Formalization Notes

- **Well-defined domain of Theorem 1 / Eq. (2) (`main.tex:55`, `main.tex:274–276`, `main.tex:301–303`)**: The manuscript states Theorem 1 for all positive real numbers $x > 0$. However, for $0 < x < 2$, the right-hand side $\frac{\lfloor \lg x \rfloor}{\lg(\lfloor \lg x \rfloor + 1)}$ is not well-defined in real arithmetic: when $1 \le x < 2$, $\lfloor \lg x \rfloor = 0$ so the denominator is $\lg 1 = 0$, and when $0 < x < 1$, $\lfloor \lg x \rfloor + 1 \le 0$ lies outside the domain of $\lg$. `Papers.arxiv_2311_03322.div_logb_domain_iff` proves that for $x > 0$ both conditions $0 < \lfloor \lg x \rfloor + 1$ and $\lg(\lfloor \lg x \rfloor + 1) \ne 0$ hold if and only if $x \ge 2$. Accordingly, `Papers.arxiv_2311_03322.primeCounting_ge_div_logb` takes the sharp domain hypothesis `2 ≤ x`, which suffices for the asymptotic divergence `tendsto_primeCounting_floor_atTop` and `infinite_primes`.
- **Non-circular proof of `infinite_primes` and prime enumeration (`main.tex:88–95`, `main.tex:250–252`)**: Section 2 of the manuscript introduces the infinite sequence of primes $p_1, p_2, \dots$ to define the full bijection $\mathcal{F} : \mathbf{N} \simeq \mathcal{F}(\mathbf{N})$ and $\mathcal{F}^{-1}$ prior to proving Theorem 1 and the infinitude of primes. To avoid any circular dependence on Mathlib's `Nat.infinite_setOfPred_prime` or `Nat.prime_nth_prime`, `PartitionBound.lean` defines `primeIndex` and `ferrers` directly via `Nat.count Nat.Prime`, proves `ferrers_injective`, Lemma 2 (`ncard_Iic_rectangle`), Theorem 1 (`primeCounting_ge_div_logb`), and `infinite_primes` without invoking Mathlib's infinitude of primes; `Bijection.lean` and `PrimeBound.lean` then construct `nthPrime`, `ferrersInv`, `ferrersEquiv`, and Lemma 1 (`ferrersInv_mono`) from `infinite_primes`.
