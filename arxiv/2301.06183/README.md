# Formalization of `arXiv:2301.06183`: Operator Representation of Frames in Hilbert Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jahangir Cheshmavar, Ayyaneh Dallaki, and Javad Baradaran, *On abstract results of Operator representation of frames in Hilbert spaces*, `arXiv:2301.06183` (`v1`, 15 January 2023), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On abstract results of operator representation of frames in Hilbert spaces*
- **Author(s)**: Jahangir Cheshmavar, Ayyaneh Dallaki, Javad Baradaran
- **Copyright**: Copyright © 2023 Jahangir Cheshmavar, Ayyaneh Dallaki, Javad Baradaran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.06183 (`arXiv:2301.06183v1`); arXiv math.FA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2301_06183.CheshmavarDallakiBaradaranConjecture` is defined as an explicit `Prop` predicate in `Defs.lean` and is never asserted as an axiom.

## Mathematical Scope

All compiled definitions, cited preliminaries, and main propositions/lemmas/corollaries in `main.tex` (Sections 1–2, up to `\end{document}`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), built on `Mathlib`, `TauCeti`, and `PaperLib`:

- **Generality**: Although the source manuscript states a standing separability assumption on $\mathcal{H}$, the Lean theorems hold for arbitrary complex Hilbert spaces (`[NormedAddCommGroup H] [InnerProductSpace ℂ H]`, with `[CompleteSpace H]` where completeness is used).
- **Concluding open problem**: The open direct-sum cyclic orbit decomposition conjecture posed at the end of Section 2 (`main.tex:798–807`) is formalized as the predicate `Papers.arxiv_2301_06183.CheshmavarDallakiBaradaranConjecture : Prop` without being asserted as an axiom.

## Formalization Notes

- **Proposition 2.2 (Section 2, `main.tex:301–379`, `arXiv:2301.06183v1`)**: The compiled statement asserts that if $\{T^k f_1\}_{k=0}^\infty$ is a frame for $\mathcal{H}$ with $T \in B(\mathcal{H})$, then $\mathrm{ran}(T - \lambda I)$ is dense in $\mathcal{H}$ for all $\lambda \in \mathbb{C}$. On $\mathcal{H} = \ell^2(\mathbb{N}, \mathbb{C})$, the unilateral right shift $T$ with $f_1 = e_0$ generates an orthonormal basis (hence a $(1,1)$-frame), yet for every $\lambda \in \mathbb{C}$ with $|\lambda| < 1$ the nonzero vector $(\overline{\lambda}^k)_{k=0}^\infty \in \ell^2(\mathbb{N}, \mathbb{C})$ is orthogonal to $\mathrm{ran}(T - \lambda I)$ (`Papers.arxiv_2301_06183.not_denseRange_sub_smul_id_of_unilateralShift`, specialized at $\lambda = 0$ in `Papers.arxiv_2301_06183.not_denseRange_sub_algebraMap_of_unilateralShift`). Adding the sharp hypothesis $1 \le \|\lambda\|$ yields the repaired theorem `Papers.arxiv_2301_06183.denseRange_sub_smul_id_of_isHilbertFrame_iterate`.
- **Proposition 2.3 (Section 2, `main.tex:458–470`, `arXiv:2301.06183v1`)**: `Papers.arxiv_2301_06183.isFrameSequence_iterate_iff_spectrum_subset_Ioc` omits the unused hypothesis $T \neq 0$ (the equivalence and $\sigma(U^* U) \subseteq [0, \|U\|^2]$ also hold when $T = 0$).
- **Proposition 2.4 (Section 2, `main.tex:533–547`, `arXiv:2301.06183v1`)**: `Papers.arxiv_2301_06183.isHilbertFrame_iterate_iff_tendsto_and_lyapunov` makes explicit the domain guard $f_1 \neq 0$ (`hf₁ : f₁ ≠ 0`) required for the unit vector $e = f_1 / \|f_1\|$ (`main.tex:515, 531, 545`).
- **Lemma 2.5 (Section 2, `main.tex:619–668`, `arXiv:2301.06183v1`)**: The compiled statement characterizes a frame $\{f_k\}_{k=1}^\infty$ by requiring $\{\langle f, f_k \rangle\}_{k=1}^\infty$ to be a frame for $\mathbb{C}$ for every $0 \neq f \in \mathcal{H}$, and the backward proof (`main.tex:648–660`) implicitly treats the frame bounds $A, B$ as independent of $f$. On $\mathcal{H} = \ell^2(\mathbb{N}, \mathbb{C})$, $f_k = (k + 1)^{-1} e_k$ gives a tight frame for $\mathbb{C}$ for every nonzero $x \in \mathcal{H}$ while failing to be a frame for $\mathcal{H}$ (`Papers.arxiv_2301_06183.not_isHilbertFrame_of_forall_inner_exists_frame_l2`). Requiring quadratic scaling $(A\|x\|^2, B\|x\|^2)$ (`Papers.arxiv_2301_06183.isHilbertFrame_iff_forall_inner_isHilbertFrame`) or uniform bounds $(A, B)$ on the unit sphere $\|x\| = 1$ (`Papers.arxiv_2301_06183.isHilbertFrame_iff_forall_unit_inner_isHilbertFrame`) provides the exact equivalence.
- **Corollary 2.7 (Section 2, `main.tex:692–705`, `arXiv:2301.06183v1`)**: The two-sided orbit $\{U^k g_0\}_{k \in \mathbb{Z}}$ and the proof identity $\langle f, U^k g_0 \rangle = \langle U^* f, U^{k-1} g_0 \rangle$ for all $k \in \mathbb{Z}$ require $U$ to be invertible (`eU : H ≃L[ℂ] H` in `Papers.arxiv_2301_06183.eq_of_isDualFrame_zpow_of_isTightFrame_zpow`).
- **Proposition 2.8 (Section 2, `main.tex:713–765`, `arXiv:2301.06183v1`)**: The display $\{f_k\}_{k=1}^\infty = \{T^k f_k\}_{k=0}^\infty$ at `main.tex:714` (and $\{V^n g_k\}_{n=0}^\infty$ at `main.tex:763`) is read with the intended cyclic orbits $\{T^k f_1\}_{k=0}^\infty$ and $\{V^n g_1\}_{n=0}^\infty$ (as at `main.tex:100, 180, 303, 535`), formalized in three complementary versions: the general linear shift case (`isHilbertFrame_and_linear_operator_rep_of_inner_perturbation`, without infinite-dimensionality), the bounded-operator extension on complete Hilbert spaces (`isHilbertFrame_and_operator_rep_of_inner_perturbation`), and the infinite-dimensional linear-independence corollary (`linearIndependent_of_inner_perturbation_of_infiniteDimensional`).
- **Concluding Conjecture (Section 2, `main.tex:798–807`, `arXiv:2301.06183v1`)**: `IsDirectlyDecomposableIntoFrameOrbits` explicitly guards `∀ n : ℕ, M n ≠ ⊥` to exclude trivial decompositions such as $\mathcal{H} \oplus \{0\} \oplus \{0\} \oplus \cdots$.

## Module Map

- [`Papers/arxiv_2301_06183/Defs.lean`](Papers/arxiv_2301_06183/Defs.lean) — core definitions (`IsFrameSequence`, `generatingVectors` $\mathcal{V}(T)$, `dynamicalFrameOperators` $E(\mathcal{H})$, `operatorResponse` $\Lambda_g^e$, `IsDualFrame`, `IsDirectlyDecomposableIntoFrameOrbits`, `CheshmavarDallakiBaradaranConjecture`) and a non-vacuity witness via the unilateral right shift on $\ell^2(\mathbb{N}, \mathbb{C})$.
- [`Papers/arxiv_2301_06183/Preliminaries.lean`](Papers/arxiv_2301_06183/Preliminaries.lean) — Section 1 cited background results proved from first principles:
  - Proposition 1.2 (Section 1, `main.tex:172–182`, Christensen–Hasannasab 2019): `linearIndependent_iff_exists_linearMap_iterate`.
  - Proposition 1.3 (Section 1, `main.tex:186–190`, Christensen–Hasannasab 2019): `isClosed_range_of_isHilbertFrame_iterate`.
  - Theorem 1.4 (Section 1, `main.tex:193–198`, Aldroubi–Petrosyan 2016): `tendsto_adjoint_pow_zero_of_isHilbertFrame_iterate`.
  - Theorem 1.5 (Section 1, `main.tex:201–218`, Casazza–Christensen 1997): `isHilbertFrame_of_casazzaChristensen_perturbation`.
- [`Papers/arxiv_2301_06183/SpectralRepresentation.lean`](Papers/arxiv_2301_06183/SpectralRepresentation.lean) — Section 2 spectral theorems:
  - Proposition 2.1 (Section 2, `main.tex:246–254`): `exists_unitary_multiplicationOperator_of_isSelfAdjoint` and `exists_unitary_multiplicationOperator_ae_of_isSelfAdjoint` (unitary equivalence $V : \mathcal{H} \simeqₗᵢ[\mathbb{C}] L^2(\sigma(T), \mu_\varphi)$ intertwining self-adjoint $T \in E(\mathcal{H})$ with multiplication by $\lambda \mapsto \lambda$).
  - Proposition 2.3 (Section 2, `main.tex:458–470`): `isFrameSequence_iterate_iff_spectrum_subset_Ioc` (characterization of cyclic frame sequences via $\sigma(U^* U|_{N(U)^\perp}) \subseteq (0, \|U\|^2]$).
- [`Papers/arxiv_2301_06183/OperatorCharacterization.lean`](Papers/arxiv_2301_06183/OperatorCharacterization.lean) — Section 2 operator characterizations, bilateral tight frames, and counterexamples/repairs:
  - Proposition 2.2 (Section 2, `main.tex:301–379`): sharp counterexample `not_denseRange_sub_smul_id_of_unilateralShift`, specialization `not_denseRange_sub_algebraMap_of_unilateralShift`, and repaired theorem `denseRange_sub_smul_id_of_isHilbertFrame_iterate`.
  - Proposition 2.4 (Section 2, `main.tex:533–547`): `isHilbertFrame_iterate_iff_tendsto_and_lyapunov` (characterization via $(T^*)^n \varphi \to 0$ and $T S T^* = S - \|f_1\| \Lambda_{f_1}^e$).
  - Lemma 2.5 (Section 2, `main.tex:619–668`): counterexample `not_isHilbertFrame_of_forall_inner_exists_frame_l2` and equivalences `isHilbertFrame_iff_forall_inner_isHilbertFrame` and `isHilbertFrame_iff_forall_unit_inner_isHilbertFrame`.
  - Proposition 2.6 & Corollary 2.7 (Section 2, `main.tex:673–705`): `mem_unitary_of_isTightFrame_zpow` and `eq_of_isDualFrame_zpow_of_isTightFrame_zpow`.
- [`Papers/arxiv_2301_06183/PerturbationAndWitnesses.lean`](Papers/arxiv_2301_06183/PerturbationAndWitnesses.lean) — Section 2 perturbation stability and joint intended-domain witnesses:
  - Proposition 2.8 (Section 2, `main.tex:713–765`): `isHilbertFrame_of_inner_perturbation`, `isHilbertFrame_and_linear_operator_rep_of_inner_perturbation`, `isHilbertFrame_and_operator_rep_of_inner_perturbation`, and `linearIndependent_of_inner_perturbation_of_infiniteDimensional`.
  - Non-vacuity witnesses: `exists_selfAdjoint_dynamicalFrame_witness_fin2`, `exists_intended_domain_witness_l2`, and `exists_bilateral_tightFrame_witness_l2Z`.
