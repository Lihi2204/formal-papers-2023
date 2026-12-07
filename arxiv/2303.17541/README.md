# Nonlinear Approximation with Subsampled Rank-1 Lattices (`arXiv:2303.17541v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Felix Bartel and Fabian Taubert, *"Nonlinear Approximation with Subsampled Rank-1 Lattices"* (`arXiv:2303.17541v2`, updated June 2023; initial `v1` submitted March 2023), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Nonlinear Approximation with Subsampled Rank-1 Lattices*
- **Author(s)**: Felix Bartel, Fabian Taubert
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2303.17541 (`arXiv:2303.17541v2`, updated 2023-06-05; `v1` submitted 2023-03-30); arXiv math.NA (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

All mathematical results in Sections 2–3 and Appendix A of `paper_expand.tex` (`arXiv:2303.17541v2`) are formalized inside `namespace Papers.arxiv_2303_17541` on Mathlib's canonical multivariate torus `UnitAddTorus (Fin d)` equipped with normalized Haar probability measure `AddCircle.haarAddCircle`, using the reusable concentration inequalities from `PaperLib.Probability.Concentration.MatrixChernoff` and `PaperLib.Probability.Concentration.Bennett`. In Step 2 of Theorem III.3 (`paper_expand.tex:335-355`), because the candidate set $J_{\{1,\dots,t\}} = (I_{\{1,\dots,t-1\}} \times I_{\{t\}}) \cap \mathcal{P}_{\{1,\dots,t\}}(\Gamma)$ is determined by previous steps, the step-$t$ rank-1 lattice and subsample are indexed by $J_0 \subseteq \mathcal{P}_{\{1,\dots,t\}}(\Gamma)$ (`X_step s J₀`, `idx_step s J₀`) and independent of `(I_{\{1,\dots,t-1\}}, I_{\{t\}})` (`hind_prev_step`). Section 1 (expository overview), Example II.1 (historical literature comparison), and Section 4 (MATLAB empirical timings in Figure 1) contain no original mathematical theorems to prove and are documented in the source correspondence below.

| Source Result | LaTeX Label / Location | Lean Declaration | Module |
| :--- | :--- | :--- | :--- |
| Projected Fourier coefficients | `eq:proj_fc` (L124–135) | `projFourierCoeff`, `hasSum_projFourierCoeff`, `l2NormSq_projFourierCoeff` | `Defs.lean`, `ExactProjectedDetection.lean` |
| Rank-1 lattice & reconstructing property | `eq:recon` (L155–182) | `rank1LatticePoint`, `diffSet`, `IsReconstructingOn`, `isReconstructingOn_rank1LatticePoint_iff`, `IsReconstructingOn.average_norm_sq_fourierProj_sub` | `Rank1Lattice.lean` |
| Least-squares operator & error splitting | L163–170, `eq:lkjfs` (L574–600) | `fourierMatrix`, `lsqFourierCoeff`, `lsqTrigApprox`, `lsqTrigApprox_minimizes`, `l2NormSq_sub_trigPoly`, `l2NormSq_lsqTrigApprox_le_of_loewner`, `l2NormSq_sub_lsqTrigApprox_le` | `Rank1Lattice.lean` |
| Subsampled rank-1 lattice lower singular-value bound | `eq:MZ` (L214), `eq:ldskjf` (L576–581) | `realifyComplexMatrix`, `rank1GramMatrix`, `measureReal_subsampled_gram_loewner_ge`, `measureReal_subsampled_mz_inequality` | `MatrixChernoffSubsampling.lean` |
| Least-squares $L^2$-error bound on subsampled rank-1 lattices | **Theorem II.2** `thm:err_est` (L227–239, App. A L574–653) | `measureReal_lsqTrigApprox_error_le` | `LeastSquaresError.lean` |
| Approximated projected Fourier coefficients | `eq:apprproj` (L274–277) | `approxProjFourierCoeff` | `Rank1Lattice.lean` |
| Second-moment lower tail bound | **Lemma A.1** `squared` (L655–663) | `measureReal_norm_ge_of_bdd`, `measureReal_norm_ge_supNorm` | `ExactProjectedDetection.lean` |
| Detection via exact projected Fourier coefficients | **Theorem III.1** `eq:detectproject` (L251–265, App. A L665–720) | `measureReal_projFourierCoeff_detected` | `ExactProjectedDetection.lean` |
| Single dimension-incremental detection step | **Theorem III.2** `thm:dinc` (L279–299, App. A L722–754) | `measureReal_approxProjFourierCoeff_detected`, `measureReal_approxProjFourierCoeff_detected_self`, `measureReal_approxProjFourierCoeff_detected_tsum` | `SparseFourierDetection.lean` |
| Candidate & adaptive detected frequency sets | `eq. 335`, `eq. 354` (L112–120, L313–355) | `coordSwap`, `appendFreq`, `candFreqSet`, `thresholdProjSet`, `detectedCoordSet`, `detectedPrefixSet`, `detectedFreqSet`, `detectedFreqSet_subset` | `DimIncrementalDefs.lean` |
| Dimension-incremental SFT recovery guarantee | **Theorem III.3** `thm:overall` (L305–358) | `measureReal_detectedCoordSet_subset`, `measureReal_detectedPrefixSet_step`, `measureReal_dimIncremental_recovery_pos`, `measureReal_dimIncremental_recovery`, `measureReal_dimIncremental_recovery_of_tsum` | `DimIncrementalSteps.lean`, `DimIncrementalPos.lean`, `DimIncrementalRecovery.lean` |
| Slice-$L^2$ vs. global-$L^2$ proof note witness | `thm:dinc` (L290 vs. L743) | `errataWitnessFun`, `errataWitness_global_l2Norm_lt_slice_l2Norm`, `not_slice_l2Norm_le_global_l2Norm`, `errataWitness_approxProj_zero_lt_global_threshold` | `ErrataCounterexample.lean` |
| Joint-hypothesis non-vacuity witnesses | Standing hypotheses (`d = 2`) | `exists_nondegenerate_reconstructing_rank1Lattice`, `nonvacuity_lsqTrigApprox_error_le`, `nonvacuity_norm_ge_of_bdd`, `nonvacuity_projFourierCoeff_detected`, `nonvacuity_approxProjFourierCoeff_detected`, `nonvacuity_dimIncremental_recovery` | `NonVacuityWitnesses.lean`, `NonVacuityDimIncremental.lean` |

## Formalization Notes

Three minor proof/statement details in `paper_expand.tex` (`arXiv:2303.17541v2`) were noted and resolved during formalization so that every theorem in the paper is proved as stated under standard Lean axioms:

1. **Slice-$L^2(\mathbb{T}^t)$ vs. Global-$L^2(\mathbb{T}^d)$ intermediate step in the proof of Theorem III.2 (`\label{thm:dinc}`, `paper_expand.tex:290` vs. `paper_expand.tex:740-753`)**:
   In Appendix A (`paper_expand.tex:740-753`), applying Theorem II.2 slicewise at a fixed anchor $\bm\xi^i \in \mathbb{T}^{d-t}$ introduces the slice-$L^2(\mathbb{T}^t)$ truncation remainder $\|f(\cdot, \bm\xi^i) - P_{I_{\{1,\dots,t\}}} f(\cdot, \bm\xi^i)\|_{L^2(\mathbb{T}^t)}$, which is not bounded pointwise in $\bm\xi^i$ by the global $L^2(\mathbb{T}^d)$ tail $\|f - P_{I_\delta} f\|_{L^2(\mathbb{T}^d)}$ appearing in the theorem statement (`paper_expand.tex:290`) — as verified concretely by the explicit trigonometric polynomial `errataWitnessFun` (`not_slice_l2Norm_le_global_l2Norm` and `errataWitness_global_l2Norm_lt_slice_l2Norm` in `ErrataCounterexample.lean`, where $\|f - P_{I_\delta} f\|_{L^2(\mathbb{T}^2)} = 1/20 < 1 = \|f(\cdot, 0) - P_{I_{\{1\}}} f(\cdot, 0)\|_{L^2(\mathbb{T}^1)}$). Nevertheless, **Theorem III.2 and Theorem III.3 hold unconditionally as stated**: integrating the squared slice-$L^2(\mathbb{T}^t)$ remainder over $\bm\xi \in \mathbb{T}^{d-t}$ via Fubini–Parseval (`l2NormSq_slice_tail_le_global`) and applying Cauchy–Schwarz / $L^2(\mathbb{T}^{d-t})$-Minkowski together with Lemma A.1 (`measureReal_projFourierCoeff_sub_slice_detected` in `ExactProjectedDetection.lean`) absorbs the slicewise $L^2(\mathbb{T}^t)$ remainder directly into the global $L^2(\mathbb{T}^d)$ tail $4\|f - P_{I_\delta} f\|_{L^2(\mathbb{T}^d)}$.
2. **Sign-flip and boundary case in the proof of Theorem III.1 (`\label{eq:asdpojoh}`, `paper_expand.tex:675-678`)**:
   Line 675 prints $r \le -\frac{\log|I_\delta| + \log(1/\varepsilon)}{\log(1-\overline p)}$ in place of $r \ge -\frac{\log|I_\delta| + \log(1/\varepsilon)}{\log(1-\overline p)}$, and line 678 writes $p_{\bm k} \in (0, 1)$ (which omits $p_{\bm k} \ge 1$, e.g. $p_{\bm k} = 1$ for constant functions with $\delta' = 0$, where single-anchor miss probability is $0$). Both cases ($p_{\bm k} < 1$ and $1 \le p_{\bm k}$) are handled in `measureReal_projFourierCoeff_detected`.
3. **Iteration-index typos in Theorem III.3 (`\label{thm:overall}`, `paper_expand.tex:314, 334`)**:
   Lines 314 and 334 print $t = 1, \dots, t$ and $t = 2, \dots, t$ instead of $t = 1, \dots, d$ and $t = 2, \dots, d$. The formalization iterates over `c : Fin d` (`t = 1, ..., d`) and `s : Fin (d - 1)` (`t = s + 2 = 2, ..., d`), giving $(2d - 1)(3\varepsilon) \le 6d\varepsilon$ total failure probability.
