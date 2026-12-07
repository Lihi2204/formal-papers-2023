# Spectral Properties of the Rhaly Operator on Weighted Null Sequence Spaces and Operator Ideals (`arXiv:2305.04624v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Arnab Patra, Jyoti Rani, and Sanjay Kumar Mahto, *Spectral properties of the Rhaly operator on weighted null sequence spaces and associated operator ideals* (`arXiv:2305.04624v1`, compiled source `Manuscript.tex`), together with compiling counterexamples satisfying all standing assumptions of the manuscript and the repaired Lean 4 statements.

### 1. Column-Weight Index in the `(c_0(r), c_0(s))` Matrix Criterion (Lemma 2.2)

- **Compiled statement**: Quoting Birbonshi, Patra, and Srivastava (2017, Theorem 1), Lemma 2.2 states that an infinite matrix $A = (a_{nk})$ belongs to $\mathcal{B}(c_0(r), c_0(s))$ if and only if
  1. $\sup_n s_n \sum_{k=1}^\infty |a_{nk} / r_k| < \infty$, and
  2. $\lim_{n \to \infty} s_k a_{nk} = 0$ for all $k \in \mathbb{N}$.
- **Note**: Condition (ii) prints the column weight $s_k$ rather than the row weight $s_n$. Later applications in the manuscript (in the proofs of Theorem 3.1 and Theorem 4.8) silently replace $s_k$ by $s_n$.
- **Compiling counterexamples** (`Papers/arxiv_2305_04624/WeightedC0Rhaly.lean`):
  - `icmc_literal_not_necessary` takes $r_k = 2^k$, $s_n = (n + 1)^{-1}$, and $A_{nk} = 1$ (0-indexed), proving $A \in \mathcal{B}(c_0(r), c_0(s))$ while $s_0 |A_{n,0}| = 1 \not\to 0$.
  - `icmc_literal_not_sufficient` takes $r_k = 2^k$, $s_n = n + 1$, and $A_{nk} = (n + 1)^{-1}$, proving that $A$ satisfies bounded weighted row $\ell_1$-norms and $\lim_{n \to \infty} s_k |A_{nk}| = 0$ for every $k$, yet $A \notin \mathcal{B}(c_0(r), c_0(s))$.
- **Formalization**: `SequenceSpace.memMatrixClass_weightedC0_weightedC0_iff` (`PaperLib/Analysis/SequenceSpace/WeightedC0.lean`) replaces $s_k$ by the target weight $s_n$ (`Tendsto (fun n ↦ s n * ‖A n k‖) atTop (𝓝 0)`), from which `rhaly_memMatrixClass_iff` and the resolvent matrix criterion follow.

### 2. Omitted Partial-Sum Remainder Hypothesis in Section 4 Asymptotics and Fine-Spectrum Characterizations (Lemmas 4.1–4.2, Theorems 4.3, 4.5, 4.9, and Lemma 4.7)

- **Compiled statements**: Under the standing Section 4 hypotheses that $a_n > 0$ for all $n$ and $\lim_{n \to \infty} n a_n = \chi \neq 0$,
  - Lemmas 4.1 and 4.2 assert $\prod_{k=m+1}^n |1 - a_k/\lambda| \simeq n^{-\alpha \chi}$ for $\alpha = \Re(1/\lambda)$ and $\lambda \notin S$ (respectively $\lambda \notin \{a_k : k > m\}$).
  - Relying on Lemmas 4.1 and 4.2, the manuscript deduces Theorem 4.3 / Theorem 4.9(i), Theorem 4.5(iii) / Theorem 4.9(ii), Theorem 4.9(iii), Lemma 4.7, and the upper inclusion of Theorem 4.9(v).
- **Note**: In the proof of Lemma 4.2, $n a_n \to \chi$ gives only $a_k = \chi / k + o(1/k)$, which does not prevent the partial sums $\sum_{k=1}^n (a_k - \chi / k)$ from diverging (for instance, at rate $\log \log n$). Reade (1985, Lemma 7) treated the Cesàro case $a_n = 1/n$, where $a_n - 1/n = 0$ identically; for general $a_n$ with $n a_n \to \chi \neq 0$, boundedness of the partial sums $\sum_{k < n} (a_k - \chi / (k + 1))$ is required for the $n^{-\alpha \chi}$ power-law asymptotics and for the resulting power-weight characterizations of $\sigma_p(R_a)$, $\sigma_p(R_a^*)$, $\sigma_r(R_a)$, and the upper bound on $\sigma_c(R_a)$.
- **Compiling counterexamples under all standing and local Section 4 assumptions** ($a_n > 0$, $(n+1) a_n \to 1$, positive antitone bounded $s$, and $R_a \in \mathcal{B}(c_0(s))$):
  - **Lemmas 4.1 and 4.2** (`SpectralAsymptotics.lean`): `not_seqAsymp_range_logPerturbSeq` and `not_seqAsymp_logPerturbSeq` use `logPerturbSeq n = (n + 1)⁻¹ + ((n + 1) * Real.log (n + 3))⁻¹` and $\lambda = 2$, showing the tail products fail `SeqAsymp` to $(n + 1)^{-1/2}$ for every $m \in \mathbb{N}$.
  - **Theorem 4.3 and Theorem 4.9(i)** (`FineSpectrumSharpness.lean`): `exists_pointSpectrum_counterexample_without_hpsum` takes $a = \text{logPerturbSeq}$, $s_n = (n + 1)^{1 - \alpha} (\log(n + 3))^{-\alpha/2}$ with $\alpha = a_2^{-1} > 1$, and $\lambda = a_2$, showing $\lambda \in A_1 \setminus \sigma_p(R_a)$.
  - **Theorem 4.5(iii) and Theorem 4.9(ii)–(iii)** (`FineSpectrumSharpness.lean`): `exists_precomp_and_residual_counterexample_without_hpsum` takes $a = \text{logPerturbSeq}$, $s_n = ((n + 1)\sqrt{\log(n + 3)})^{-1}$, and $\lambda = 1/4 + i/4 \notin \overline{S}$, showing $\lambda \in \sigma_p(R_a^*) \cap \sigma_r(R_a)$ while $\sum_n (s_n (n + 1)^{\Re(1/\lambda)})^{-1} = \infty$.
  - **Lemma 4.7** (`FineSpectrumSharpness.lean`): `exists_openDisk_counterexample_without_hpsum` takes unweighted $s \equiv 1$, $a_n = (n + 1)^{-1} + 2((n + 1)\log(n + 3))^{-1}$, and $\lambda = 1/2 + i/2$, showing $\lambda \in \sigma_p(R_a^*)$ even though $|\lambda - 1/2| = 1/2$ and $\lambda \notin S$.
  - **Theorem 4.9(v) upper inclusion** (`FineSpectrumSharpness.lean`): `exists_continuousSpectrum_counterexample_without_hpsum` takes $a_4(n) = (n + 1)^{-1} - ((n + 9)\log(n + 9))^{-1}$, $s_4(n) = (n + 1)^{-1} (\log(n + 9))^{3/2}$, and $\lambda = 1/4 + i/4$, showing $\lambda \in A_2 \cap \sigma_c(R_a)$, contradicting $\sigma_c(R_a) \cap (A_2 \cup S) = \emptyset$.
- **Repair and unconditional scope**: Adding `hpsum : MemLInftySeq (fun n ↦ ∑ k ∈ Finset.range n, (a k - χ / ((k : ℝ) + 1)))` yields `lemmaeq1_repaired`, `eq1_repaired`, `prod_sub_ratio_asymp`, `pointSpectrum_rhalyOp_eq`, `mem_pointSpectrum_precomp_rhalyOp_iff`, `pointSpectrum_precomp_rhalyOp_eq`, `pointSpectrum_precomp_rhalyOp_subset_openDisk_union`, `residualSpectrum_rhalyOp_eq_union`, `continuousSpectrum_rhalyOp_subset`, `main_spectrum_bounded`, and `main_spectrum_antitone`. Meanwhile, Theorem 4.8 / Theorem 4.9(iv) (`spectrum_rhalyOp_subset`), Remark 4.4(i)–(iii), Theorem 4.5(i)–(ii), the closed-disk localization `pointSpectrum_precomp_rhalyOp_subset_closedDisk_union`, `{0} ⊆ σ_c(R_a)` (`zero_mem_continuousSpectrum_rhalyOp`), and the exact tail-product criterion `mem_pointSpectrum_rhalyOp_iff_tailProd` are proved unconditionally without `hpsum`.

### 3. Omitted `{a_n} ∈ c_0(r)` Hypothesis in the Section 5 Quasi-Norm and Completeness Theorem (Theorem 5.9)

- **Compiled statement**: Theorem 5.9 states that if $\sup_i |a_i| r_i = 1$, then $Q^{(s)}(\phi) = \sup_i |a_i \sum_{j=1}^i s_j(\phi)| r_i$ is a quasi-norm on $\chi_{c_0(r)}^{(s)}$ and $\chi_{c_0(r)}^{(s)}$ is complete under $Q^{(s)}$.
- **Note**: The statement omits $\{a_n\} \in c_0(r)$ (i.e., $\lim_{i \to \infty} |a_i| r_i = 0$), which was assumed in Theorem 5.8(i) and is required for rank-one operators $x' \otimes y$ to belong to $\chi_{c_0(r)}^{(s)}$. In the proof of Theorem 5.9, $Q^{(s)}(x' \otimes y) = \|x'\|\|y\|$ is evaluated without verifying $x' \otimes y \in \chi_{c_0(r)}^{(s)}$.
- **Compiling counterexample** (`Papers/arxiv_2305_04624/RhalyOperatorIdeal.lean`): `not_memRhalyIdeal_constOne_smulRight` and `exists_sup_eq_one_not_banachOperatorIdeal` take $a_i = 1$, $r_i = 1$, and approximation numbers $s$, satisfying $r_i > 0$ and $\sup_i |a_i| r_i = 1$, yet $(x \mapsto x \cdot 1) \notin \chi_{c_0(r)}^{(s)}$, so $\chi_{c_0(r)}^{(s)}$ is not a Banach operator ideal.
- **Formalization**: `rhalyIdealQuasiNorm`, `opNorm_le_rhalyIdealQuasiNorm`, and `isCompleteBanachIdeal_rhalyIdealQuasiNorm` formalize the quasi-norm and completeness theorem under the joint hypotheses `{a_n} ∈ c_0(r)` and `⨆ i, ‖a i‖ * r i = 1`, inhabited nontrivially (with `{n a_n} ∉ c_0(r)`) by `exists_rhalyIdealQuasiNorm_witness`.

## Source & Attribution

- **Title**: *Spectral properties of the Rhaly operator on weighted null sequence spaces and associated operator ideals*
- **Author(s)**: Arnab Patra, Jyoti Rani, Sanjay Kumar Mahto
- **Copyright**: Copyright © 2023 Arnab Patra, Jyoti Rani, Sanjay Kumar Mahto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.04624 (`arXiv:2305.04624v1`); arXiv math.SP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Patra, Rani, and Mahto (`arXiv:2305.04624v1`, submitted 2023-05-08; compiled source `Manuscript.tex`, lines `1–984`, Sections 1–5). Every declaration compiles strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms.

### Truthful Scope & Statement Repairs

All definitions, lemmas, propositions, theorems, corollaries, remarks, and examples in compiled Sections 2–5 of `Manuscript.tex` are formalized on canonical shared Banach-space, sequence-space, spectral-theory, and operator-ideal carriers. Three compiled claims omit conditions required for literal validity as written (see `## Formalization Notes` for exact locations, genuine-carrier counterexamples, and full details):

1. **Weighted matrix-class column criterion (Lemma 2.2)**: condition `(ii)` prints `lim_{n → ∞} s_k a_{nk} = 0` rather than the target-weight column limit `lim_{n → ∞} s_n a_{nk} = 0` (the manuscript itself applies the `s_n` form in the proofs of Theorem 3.1 and Theorem 4.8). Both the repaired characterization and disproofs of the literal `s_k` form are formalized.
2. **Partial-sum boundedness in Section 4 asymptotics (Lemmas 4.1–4.2, Theorems 4.3, 4.5, 4.9, and Lemma 4.7)**: replacing `∑_{k} a_k` by `χ ∑_{k} k⁻¹ + O(1)` under `a_n > 0` and `n a_n → χ ≠ 0` requires boundedness of the partial-sum remainders `∑_{k < n} (a_k - χ / (k + 1))` (`MemLInftySeq`). The repaired characterizations carry this hypothesis (`hpsum`) explicitly, and five compiling counterexamples demonstrate failure without `hpsum`. By contrast, the spectrum enclosure (Theorem 4.8 / Theorem 4.9(iv)), Remark 4.4(i)–(iii) (including the unweighted Cesàro case), Theorem 4.5(i)–(ii), the closed-disk localization of `σ_p(R_a^*)`, the exact tail-product point-spectrum criterion, and `{0} ⊆ σ_c(R_a)` (Theorem 4.9(v)) are proved unconditionally without `hpsum`.
3. **Rank-one membership in Section 5 (Theorem 5.9)**: the quasi-norm and completeness theorem for `χ_{c_0(r)}^{(s)}` states only `sup_i |a_i| r_i = 1` without repeating `{a_n} ∈ c_0(r)` from Theorem 5.8(i). Both the counterexample at `a ≡ 1, r ≡ 1` and the repaired quasi-norm/completeness theorems (with a joint non-vacuity witness) are formalized.

### Indexing & Formalization Conventions

- **Zero-based indexing**: Lean indexes sequences, matrices, and `s`-numbers over `ℕ = {0, 1, 2, ...}`, so `1`-based factors `n` in `Manuscript.tex` (`n a_n`, `∑_{k=1}^n`, `s_n(T)`, prefix sums `∑_{j=1}^i s_j`) appear as `n + 1`, `Finset.range (n + 1)`, and `TauCeti.SNumbers` / `OperatorIdeal.sNumberPrefixSum s T (i + 1)`.
- **Section numbering in source**: The introduction (`Manuscript.tex:92`) refers to Sections 4 and 5 as Sections 3 and 4; this README cites the compiled `\section` headings (Sections 1–5).
- **Additive `s`-number convention**: Definition 5.1 includes mixed-index subadditivity `s_{m+n-1}(φ + ψ) ≤ s_m(φ) + s_n(ψ)` inside its definition of an `s`-number sequence; in Lean this corresponds to `OperatorIdeal.IsAdditiveSNumberSequence`.

## Module Map

### Paper Modules (`Papers/arxiv_2305_04624`)

- [`WeightedC0Rhaly.lean`](Papers/arxiv_2305_04624/WeightedC0Rhaly.lean) — Rhaly matrix `rhalyMatrix`, bounded operator `rhalyOp`, boundedness & exact norm (Theorem 3.1), compactness (Theorem 3.2), unweighted/necessary remarks (Remark 3.3), antitone-weight bounds (Corollary 3.4), non-necessity example (Example 3.5), column-weight counterexamples (Lemma 2.2), and Banach-transpose action formulas.
- [`SpectralAsymptotics.lean`](Papers/arxiv_2305_04624/SpectralAsymptotics.lean) — asymptotic equivalence `SeqAsymp`, disk-inversion equivalences (Remark 4.6), repaired tail-product asymptotics (Lemma 4.1, Lemma 4.2, estimate (4.9)), unconditional product estimates, and `logPerturbSeq` counterexamples to unguarded Lemmas 4.1–4.2.
- [`ResolventBound.lean`](Papers/arxiv_2305_04624/ResolventBound.lean) — explicit inverse matrix `rhalyResolventMatrix`, exact matrix-class resolvent characterization, and unconditional spectrum enclosure (Theorem 4.8 / Theorem 4.9(iv)).
- [`PointSpectrum.lean`](Papers/arxiv_2305_04624/PointSpectrum.lean) — spectral sets `rhalyDiagSet` (`S`), `rhalyPointSpecSet` (`A₁`), `rhalyDualPointSpecSet` (`A₂`), exact point spectrum (Theorem 4.3), unconditional Remark 4.4(i)–(iii) and Cesàro specialization, transpose point spectrum (Theorem 4.5), and open/closed disk localization (Lemma 4.7).
- [`FineSpectrum.lean`](Papers/arxiv_2305_04624/FineSpectrum.lean) — residual and continuous spectra (Theorem 4.9(iii),(v)), combined summaries `main_spectrum_bounded` and `main_spectrum_antitone`, and joint vanishing-infimum witness `exists_vanishingInf_fineSpectrum_witness` (`⨅_n s_n = 0`).
- [`FineSpectrumSharpness.lean`](Papers/arxiv_2305_04624/FineSpectrumSharpness.lean) — genuine-carrier counterexamples falsifying unguarded Theorem 4.3, Theorem 4.5(iii), Lemma 4.7, and Theorem 4.9(v) when `hpsum` is omitted.
- [`RhalyOperatorIdeal.lean`](Papers/arxiv_2305_04624/RhalyOperatorIdeal.lean) — multiplicative `s`-numbers (`IsMultiplicativeSNumberSequence`), Rhaly domain `rhalyWeightedC0Domain` (`χ_{c_0(r)}`), `s`-type ideal `rhalyBanachIdeal` (`χ_{c_0(r)}^{(s)}`), weight monotonicity (Lemma 5.7), norm-closedness (Theorem 5.8), quasi-norm `rhalyIdealQuasiNorm`, completeness `isCompleteBanachIdeal_rhalyIdealQuasiNorm` (Theorem 5.9), non-vacuity witness, and rank-one counterexample.

### Supporting `PaperLib` Modules

- `PaperLib/Analysis/SequenceSpace/WeightedC0.lean` — weighted null sequence space `SequenceSpace.WeightedC0`, diagonal isometry `toC0Equiv`, isometric dual `dualEquiv : ℓ₁(w⁻¹) ≃ₗᵢ c₀(w)^*`, BK/AK/Schauder basis structure, matrix-class characterizations `(c₀(r), ℓ_∞(s))` and `(c₀(r), c₀(s))`, operator norm, Hausdorff measure of noncompactness, and compactness criterion.
- `PaperLib/Analysis/Spectral/BanachDualSpectrum.lean` — scalar-shift identities for `ContinuousLinearMap.precomp`, Goldberg's dense-range theorem `denseRange_iff_injective_precomp` (Lemma 2.3), and dual characterizations of `residualSpectrum` and `continuousSpectrum`.
- `PaperLib/Analysis/OperatorIdeal/AdditiveSNumber.lean` — additive `s`-number sequences (`IsAdditiveSNumberSequence`) with approximation/Kolmogorov/Gelfand instances, prefix sums `sNumberPrefixSum` with factor-2 subadditivity and rank-one evaluation, Banach operator ideals (`BanachOperatorIdeal`, `IsClosedBanachIdeal`), quasi-norms (`BanachIdealQuasiNorm`), Pietsch's norm domination, and completeness (`IsCompleteBanachIdeal`).

## Source-to-Lean Correspondence

| `Manuscript.tex` item | Lean declaration(s) |
|:--- |:--- |
| Sec. 2: `c₀(r)` Banach space, `D_r`, dual `ℓ₁(r⁻¹)` | `SequenceSpace.WeightedC0`, `toC0Equiv`, `dualEquiv` (`WeightedC0.lean`) |
| Sec. 2: Lemma 2.1 | `SequenceSpace.memMatrixClass_c0_c0_iff`, `norm_matrixTransformCLM_c0` |
| Sec. 2: Lemma 2.2 (repaired) | `SequenceSpace.memMatrixClass_weightedC0_weightedC0_iff`, `icmc_literal_not_necessary`, `icmc_literal_not_sufficient` |
| Sec. 2: Lemma 2.3 | `ContinuousLinearMap.denseRange_iff_injective_precomp` (`BanachDualSpectrum.lean`) |
| Sec. 3: Theorem 3.1 | `rhaly_memMatrixClass_iff`, `rhaly_memMatrixClass_iff_bddAbove`, `norm_rhalyOp` |
| Sec. 3: Theorem 3.2 | `isCompactOperator_rhalyOp_iff`, `rhaly_compact_iff` |
| Sec. 3: Remark 3.3(a), (b) | `rhaly_memMatrixClass_unweighted_iff`, `memLInftySeq_of_rhaly_bounded`, `memC0Seq_of_rhaly_compact` |
| Sec. 3: Corollary 3.4 | `rhaly_bounded_of_antitone`, `rhaly_compact_of_antitone`, `norm_rhalyOp_antitone_bounds` |
| Sec. 3: Example 3.5 | `rhaly_compact_example` |
| Sec. 4: Lemmas 4.1–4.2 (repaired) | `eq1_repaired`, `lemmaeq1_repaired`, `not_seqAsymp_range_logPerturbSeq`, `not_seqAsymp_logPerturbSeq` |
| Sec. 4: Theorem 4.3 (repaired) | `pointSpectrum_rhalyOp_eq`, `mem_pointSpectrum_rhalyOp_iff_tailProd`, `exists_pointSpectrum_counterexample_without_hpsum` |
| Sec. 4: Remark 4.4(i)–(iii) | `rhalyDiagSet_gt_chi_subset_pointSpectrum`, `mem_pointSpectrum_rhalyOp_of_le`, `pointSpectrum_cesaro_unweighted_eq_empty` |
| Sec. 4: Theorem 4.5 ((iii) repaired) | `zero_notMem_pointSpectrum_precomp_rhalyOp`, `rhalyDiagSet_subset_pointSpectrum_precomp_rhalyOp`, `mem_pointSpectrum_precomp_rhalyOp_iff`, `exists_precomp_and_residual_counterexample_without_hpsum` |
| Sec. 4: Remark 4.6(i)–(iii) | `norm_sub_half_lt_iff_re_inv_gt`, `norm_sub_half_eq_iff_re_inv_eq`, `norm_sub_half_gt_iff_re_inv_lt` |
| Sec. 4: Lemma 4.7 (repaired) | `pointSpectrum_precomp_rhalyOp_subset_openDisk_union`, `pointSpectrum_precomp_rhalyOp_subset_closedDisk_union`, `exists_openDisk_counterexample_without_hpsum` |
| Sec. 4: Theorem 4.8 | `rhalyResolventMatrix`, `notMem_spectrum_rhalyOp_iff_memMatrixClass_resolvent`, `spectrum_rhalyOp_subset`, `spectrum_rhalyOp_subset_closedDisk_union` |
| Sec. 4: Theorem 4.9 (repaired) | `residualSpectrum_rhalyOp_eq_union`, `zero_mem_continuousSpectrum_rhalyOp`, `continuousSpectrum_rhalyOp_subset`, `main_spectrum_bounded`, `main_spectrum_antitone`, `exists_vanishingInf_fineSpectrum_witness`, `exists_continuousSpectrum_counterexample_without_hpsum` |
| Sec. 5: Definitions 5.1–5.5 & Lemma 5.6 | `OperatorIdeal.IsAdditiveSNumberSequence`, `BanachOperatorIdeal`, `BanachIdealQuasiNorm`, `IsClosedBanachIdeal`, `IsMultiplicativeSNumberSequence`, `TauCeti.SNumbers.IsSNumberSequence.abs_sub_le` |
| Sec. 5: `χ_{c_0(r)}`, `χ_{c_0(r)}^{(s)}`, Lemma 5.7 | `rhalyWeightedC0Domain`, `MemRhalyIdeal`, `memRhalyIdeal_of_le` |
| Sec. 5: Theorem 5.8 | `rhalyBanachIdeal`, `isClosedBanachIdeal_rhalyBanachIdeal` |
| Sec. 5: Theorem 5.9 (repaired) | `rhalyQuasiNormVal`, `rhalyIdealQuasiNorm`, `opNorm_le_rhalyIdealQuasiNorm`, `isCompleteBanachIdeal_rhalyIdealQuasiNorm`, `exists_rhalyIdealQuasiNorm_witness`, `exists_sup_eq_one_not_banachOperatorIdeal` |

## Verification

To build and verify axioms for the paper and its three supporting `PaperLib` modules:

```bash
lake build
lake build \
  PaperLib.Analysis.SequenceSpace.WeightedC0 \
  PaperLib.Analysis.Spectral.BanachDualSpectrum \
  PaperLib.Analysis.OperatorIdeal.AdditiveSNumber
lake exe axioms --root Papers
lake exe axioms --module PaperLib.Analysis.SequenceSpace.WeightedC0
lake exe axioms --module PaperLib.Analysis.Spectral.BanachDualSpectrum
lake exe axioms --module PaperLib.Analysis.OperatorIdeal.AdditiveSNumber
```
