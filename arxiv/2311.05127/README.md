# On a Radial Projection Conjecture and Pinned Directions in Finite Spaces (`arXiv:2311.05127v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **`arXiv:2311.05127v2`** (*"On a radial projection conjecture and pinned directions in finite spaces"*) by Paige Bright, Ben Lund, and Thang Pham.

## Axioms

- **Finite-field modules** (`Papers/arxiv_2311_05127/FiniteGeometry.lean`, `Papers/arxiv_2311_05127/LargeSetBound.lean`, `Papers/arxiv_2311_05127/RadialConjecture.lean`):
  All finite-field theorems, lemmas, propositions, and witnesses — including every main result proved in the paper (Theorems 1.1, 1.2, 1.3, 3.3, and 3.4, Lemmas 3.1 and 3.2, and all Section 2 finite-geometry identities) — use **only standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Continuum motivational background** (`Papers/arxiv_2311_05127/ContinuumBackground.lean`):
  The motivational continuum Euclidean radial-projection results of Orponen–Shmerkin–Wang (*Geom. Funct. Anal.* 34(1) (2024), 164–201; cited in Section 1.2 "Main ideas" as continuous analogs of Theorems 1.1 and 1.2) and Liu (*Rev. Mat. Iberoam.* 37(4) (2020), 1307–1319; listed in the bibliography) additionally depend on one `PaperLib` megatheorem:
  - `PaperLib.MeasureTheory.orponen_shmerkin_wang_radialProj_twoSet`

  The Mattila–Orponen radial visibility bound (`dimH_radialProj_hausdorffMeasure_zero_le_conti_one` and its `ℝ`-valued variants) is proved in `PaperLib` under standard Lean axioms only.

Canonical `lake exe axioms --root Papers` axiom set:

```json
["propext", "Classical.choice", "Quot.sound", "PaperLib.MeasureTheory.orponen_shmerkin_wang_radialProj_twoSet"]
```

## Formalization Notes

Formalized source: Paige Bright, Ben Lund, and Thang Pham, *"On a radial projection conjecture and pinned directions in finite spaces"*, `arXiv:2311.05127v2` (`Arxiv_2025__1_.tex`).

All theorems, lemmas, propositions, and remarks in `arXiv:2311.05127v2` are formalized faithfully in namespace `Papers.arxiv_2311_05127`. Minor boundary guards and clarifications compared to the informal manuscript are documented below:

1. **Theorem 3.4 (codimension-1 small-set bound)**: The informal statement assumes $|E| < 100^{-1} q^{d-1}$ without explicitly stating $E \ne \emptyset$ or $d \ge 2$. When $E = \emptyset$, $|\pi^y(\emptyset)| = 0 \le 10^{-1} |\emptyset|$ holds for all $q^d$ points $y \in \mathbb{F}_q^d$, exceeding $8 q^{d-1}$ whenever $q > 8$ and $d \ge 1$. Our formalization (`ncard_radialProj_le_ten_inv_le_of_le_fin`, `ncard_radialProj_le_ten_inv_le_fin`) adds the explicit `E.Nonempty` hypothesis (from which $d \ge 2$ follows automatically when $|E| \le 100^{-1} q^{d-1}$) and establishes the bound over the slightly broader upper range $|E| \le 100^{-1} q^{d-1}$.
2. **Theorem 1.1 (finite-field radial projection conjecture)**: Formalized in the exact v2 non-strict form ($q^{k-1} \le |E| \le 100^{-1} q^k$, $|\pi^y(E)| \le 50^{-1} |E|$, and exceptional set size $\le 40 q^k$) in `ncard_radialProj_le_fifty_inv_le_fin` and `ncard_radialProj_le_fifty_inv_le_of_mem_Icc_fin`. When $|E| \le 50$, a collinear set of size $50$ satisfies $|\pi^y(E)| \le 1 = 50^{-1} |E|$ on all $q$ points of its supporting line, which still obeys $|T| \le q \le q^k \le 40 q^k$; for $|E| \ge 51$, Lemma 3.2 at $C = 49$, Lemma 3.1, and Theorem 3.4 give $|T| \le 40 q^k$ (uniformly covering both $k < d - 1$ and $k = d - 1$). We also provide the full-range strict-threshold strengthening ($q^{k-1} < |E| \le q^k$, $|\pi^y(E)| < 50^{-1} |E|$, exceptional set $\le 10 q^k$) in `ncard_radialProj_lt_fifty_inv_le_fin`.
3. **Theorem 1.2 (large-set exceptional bound)**: Formalized verbatim on `Fin d → F` with $k \in \{1, \dots, d - 1\}$ and $|E| q^{-1} \le M \le 4^{-1} q^k$ in `ncard_radialProj_le_nat_lt_three_hundred_of_mem_Icc_fin`, alongside generalized positive-integer and positive-real threshold forms on `Fin n → F` (`ncard_radialProj_le_nat_lt_three_hundred_fin`, `ncard_radialProj_le_lt_three_hundred_fin`, requiring only $k < n$ and $0 < M \le 4^{-1} q^k$). Because Lemma 3.2 requires a strict threshold $|\pi^y(E)| < C^{-1}|E|$ whereas the hypothesis $M \le 4^{-1} q^k$ is non-strict, the Lean proof chooses $C = \frac{7}{2} c$ (rather than the manuscript's $4c$, where $M \le (4c)^{-1}|E|$ is non-strict at $M = 4^{-1} q^k$) so that $M < C^{-1}|E|$ holds strictly while $(C - 1)^{-1} q |E| < 3^{-1} q^{k+1}$ remains valid for $c \ge 30$.
4. **Theorem 1.3 (pinned directions)**: The manuscript's short deduction invokes Theorem 1.2 under $|E| > 30 q^k$ without stating an upper bound $|E| \le q^{k+1}$. Our formalization (`exists_mem_ncard_radialProj_ge_div_four`, `exists_mem_ncard_radialProj_ge_div_four_of_mem_Icc`) holds unconditionally for all $|E| > 30 q^k$ by handling $|E| > q^{k+1}$ via the trivial degree bound $|\pi^y(E)| \ge |E| q^{-1} > q^k \ge q^k / 4$ for every $y \in E$.
5. **Section 1 trivial lower bound and affine $k$-plane remark**: The trivial lower bound $|\pi^y(E)| \ge |E| q^{-1}$ (`div_card_le_ncard_radialProj_fin`) requires $|E| \ge 2$ (a singleton $E = \{y\}$ has $|\pi^y(E)| = 0 < q^{-1}$), which holds automatically in the paper's regime $|E| \ge 30 q^k$. For an affine $k$-plane $\Lambda$, the exact count of lines through $y \in \Lambda$ lying in $\Lambda$ is the Gaussian binomial coefficient $\binom{k}{1}_q = (q^k - 1)/(q - 1) < \frac{q}{q-1} q^{k-1} \le 2 q^{k-1}$ (`ncard_radialProj_le_qBinom_fin`, `ncard_radialProj_lt_div_mul_pow_fin`, `ncard_radialProj_affineSubspace_lt_two_mul_fin`).
6. **Section 2 quotient projections**: Linear quotient maps $\pi_\Gamma : \mathbb{F}_q^d \to \mathbb{F}_q^d / \Gamma$ are formalized via Mathlib's `Submodule.mkQ`, with fibers characterized as affine translates of $\Gamma$ (`exists_affineSubspace_preimage_mkQ_singleton`).
7. **Continuum large-set bound (`ContinuumBackground.lean`)**: For the `ℝ`-valued version of the Orponen–Shmerkin–Wang large-set bound (`toReal_dimH_radialProj_lt_le_conj12`, formalizing the continuous analog of Theorem 1.2 cited in Section 1.2), we include the explicit nonnegativity guard $0 \le d - 1 + s - \dim_H(E)$ (and separately prove in `radialProj_lt_eq_empty_of_nonpos_conj12` that the exceptional set is empty whenever $d - 1 + s - \dim_H(E) \le 0$).

## Source & Attribution

- **Title**: *On a radial projection conjecture and pinned directions in finite spaces* (`arXiv:2311.05127v2`, submitted 2025-11-27, updated 2025-12-01).
- **Authors**: Paige Bright, Ben Lund, and Thang Pham.
- **Copyright**: Copyright © 2023–2025 Paige Bright, Ben Lund, and Thang Pham (retained under the Creative Commons Attribution 4.0 International license).
- **Source**: https://arxiv.org/abs/2311.05127 (`arXiv:2311.05127v2`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Pursuant to Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode), the original preprint is provided "as-is" and "as-available" without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2311_05127/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from `arXiv:2311.05127v2` by translating its mathematical definitions, theorem statements, and proofs into Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, and remarks in `arXiv:2311.05127v2`:

1. **Finite-field theorems and proofs (`FiniteGeometry.lean`, `LargeSetBound.lean`, `RadialConjecture.lean`)**:
   Formalizes all discrete finite-field results in Sections 1–3 — including all three main theorems of the paper (Theorem 1.1 on the finite-field radial projection conjecture, Theorem 1.2 on large-set exceptional bounds, and Theorem 1.3 on pinned directions), Lemma 3.1 (Grassmannian subspace sampling), Lemma 3.2 (weak radial projection bound), Theorems 3.3 and 3.4 (codimension-1 large-set and small-set bounds of Lund, Pham, and Thu), Section 2 finite-geometry and quotient-projection identities, tightness constructions, and concrete non-vacuity witnesses.
2. **Continuum motivational background (`ContinuumBackground.lean`)**:
   Formalizes motivational continuum Euclidean radial projection theorems on `EuclideanSpace ℝ (Fin d)` and `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` — specifically the Orponen–Shmerkin–Wang (2024) continuous analogs of Theorems 1.1 and 1.2 cited in Section 1.2 ("Main ideas"), together with the earlier continuum bounds of Liu (2020, listed in the bibliography) and Mattila–Orponen (2016).

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2311_05127`.

| Paper Section (`arXiv:2311.05127v2`) | Lean Module | Key Formalized Results (`Papers.arxiv_2311_05127.*`) |
|:--- |:--- |:--- |
| Continuum background (Section 1.2 citation of Orponen–Shmerkin–Wang; related literature: Liu, Mattila–Orponen) | `Papers/arxiv_2311_05127/ContinuumBackground.lean` | `dimH_radialProj_hausdorffMeasure_zero_le_conti_one`, `dimH_radialProj_lt_self_le_conti_two`, `dimH_radialProj_lt_self_le_of_mem_Ioc`, `dimH_radialProj_lt_ofReal_le_conj12`, `exists_borel_plane_radialProj_conjec_witness`, `exists_borel_closedBall_radialProj_conj12_witness` |
| Section 1 (Discrete radial projection, trivial lower bound, affine $k$-plane remark) & Section 2 (Finite geometry and quotient projections $\pi_\Gamma$) | `Papers/arxiv_2311_05127/FiniteGeometry.lean` | `ncard_finrank_eq_fin`, `ncard_finrank_eq_fin_eq_prod_sub_pow_div`, `ncard_le_and_finrank_eq_fin`, `finrank_quotient_fin_of_finrank_eq`, `exists_affineSubspace_preimage_mkQ_singleton`, `ncard_radialProj_mkQ_le_fin`, `mkQ_image_exceptional_subset_fin`, `div_card_le_ncard_radialProj_fin`, `ncard_radialProj_le_qBinom_fin` |
| Section 1 (Theorems 1.2 & 1.3) & Section 3 (Lemma 3.1, Lemma 3.2, Theorem 3.3, proofs of Theorems 1.2 & 1.3) | `Papers/arxiv_2311_05127/LargeSetBound.lean` | `ncard_radialProj_le_lt_twelve_fin`, `ncard_projectionCondition_ge_three_fourths_fin`, `exists_subspace_ncard_mkQ_image_ge_fin`, `ncard_radialProj_lt_inv_mul_lt_fin`, `ncard_radialProj_le_lt_three_hundred_fin`, `ncard_radialProj_le_nat_lt_three_hundred_of_mem_Icc_fin`, `exists_mem_ncard_radialProj_ge_div_four`, `exists_mem_ncard_radialProj_ge_div_four_of_mem_Icc`, `exists_zmod127_fullDimLargeESC_witness`, `exists_zmod127_pinned_directions_witness` |
| Section 1 (Theorem 1.1 & tightness remarks) & Section 3 (Theorem 3.4 & proof of Theorem 1.1) | `Papers/arxiv_2311_05127/RadialConjecture.lean` | `ncard_radialProj_le_ten_inv_le_of_le_fin`, `ncard_radialProj_le_ten_inv_le_fin`, `ncard_radialProj_le_fifty_inv_le_fin`, `ncard_radialProj_le_fifty_inv_le_of_mem_Icc_fin`, `ncard_radialProj_lt_fifty_inv_le_fin`, `ncard_radialProj_affineSubspace_lt_two_mul_fin`, `exists_zmod5003_conjFF_tight_witness`, `ncard_radialProj_affineSubspace_tight_fin`, `ncard_radialProj_plane_fin_three_zmod_fifty_three`, `ncard_radialProj_plane_fin_four_zmod_fifty_three` |
