# Formalization of *The propagation game: on simulatability, correlation matrices, and probing security*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vittorio Zaccaria, *"The propagation game: on simulatability, correlation matrices, and probing security"* (`arXiv:2303.00580`), under namespace `Papers.arxiv_2303_00580`.

All definitions, equations, propositions, theorems, and examples from the paper are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *The propagation game: on simulatability, correlation matrices, and probing security*
- **Author(s)**: Vittorio Zaccaria
- **Copyright**: Copyright © 2023 Vittorio Zaccaria (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.00580 (`arXiv:2303.00580v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Library Reuse

The formalization builds directly on canonical carriers from `Mathlib`, `Cslib`, and `CslibFrontier`:

- `Cslib.BitString`, `Cslib.BitString.chi`, `Cslib.BitString.fourierCoeff`, `Cslib.BitString.expect` (Boolean functions, Walsh characters, and Fourier coefficients on $\mathbb{F}_2^n$).
- `CslibFrontier.Probability.PMF.Uniform` (`Cslib.Probability.PMF.uniformOfFintype` for uniform bit-vector distributions).
- `Mathlib.Probability.ProbabilityMassFunction.Monad` (`PMF`, `PMF.pure`, `PMF.map`, `PMF.bind` for probabilistic bit-vector distributions and randomized Markov kernels).
- `Mathlib.CategoryTheory.Monoidal.Braided.Basic` and `Mathlib.Algebra.Category.FGModuleCat.Monoidal` (`SymmetricCategory`, `MonoidalCategory`, `FGModuleCat ℝ` for the symmetric monoidal PROP categories `FinProbVect` and `FinProbVectR`).
- `Mathlib.LinearAlgebra.Matrix.OrthogonalGroup`, `Mathlib.LinearAlgebra.Matrix.Kronecker`, `Mathlib.Algebra.Ring.BooleanRing`, `Mathlib.Algebra.Ring.Subring.Basic`.

## Module Structure

| Module | Paper Section | Contents |
| --- | --- | --- |
| [`Fourier.lean`](Papers/arxiv_2303_00580/Fourier.lean) | §2 (`main.tex:191–292`) | Walsh–Fourier transform, inner product, inversion, Plancherel, correlation matrices $W_f$, orthogonality/balancedness, linear maps $f(x)=Mx$, bit-vector distributions (`eq:unif`, `eq:joint`), Markov-kernel correlation matrices, 3-share encoder (`eq:example1`) and non-factorization. |
| [`FinProbVect.lean`](Papers/arxiv_2303_00580/FinProbVect.lean) | §3 & §3.1 (`main.tex:293–382`) | Vector space `DistSpace n`, tensor decomposition (`eq:prop1`), symmetric monoidal PROP `FinProbVect`, faithful functor into `FGModuleCat ℝ`, generating gates $\Sigma$, exact gate matrices, monoidal/erase laws (`eq:erase-a`, `eq:erase-b`), and `exampleEncode_decomp`. |
| [`FinProbVectR.lean`](Papers/arxiv_2303_00580/FinProbVectR.lean) | §3.2 (`main.tex:384–418`) | Randomized correlation matrices, symmetric monoidal PROP `FinProbVectR`, embeddings `finProbVectToR` / `finProbVectRToFGModule`, uniform-random gate `randomGate` ($!^\dagger = \ket{0}$), XOR cut rule (`cut_rule_left`, `cut_rule_right`), and AND counterexample (`and_random_mat`, `and_cut_rule_ne`). |
| [`StringDiagrams.lean`](Papers/arxiv_2303_00580/StringDiagrams.lean) | §3.1–3.2 (`main.tex:315–418`) | ANF Möbius inversion (`anfEval_anfCoeff`, `anfCoeff_anfEval`, `anfEval_injective`), syntactic diagrams `Diagram`/`RDiagram`, `example1Diagram`, expressive completeness (`diagram_expressive_complete`, `rDiagram_expressive_complete`), and equational soundness (`diagramEq_sound`, `rDiagramEq_sound`, `not_rDiagramEq_and_cut`). |
| [`DiagramQuot.lean`](Papers/arxiv_2303_00580/DiagramQuot.lean) | §3.1 (`main.tex:316`) | Quotient PROP `DiagramQuot n m = Quot (@DiagramEq n m)`, cast-free strictified calculus, naturality of multi-wire erasure/duplication, and finite Cartesian product universal property (`qpair_leftProj`, `qpair_rightProj`, `qpair_eta`, `qpair_ext`, `qprojWire_ext`, `qpair_swap`, `qpair_assoc`). |
| [`DiagramCompleteness.lean`](Papers/arxiv_2303_00580/DiagramCompleteness.lean) | §3.1 (`main.tex:316`) | Boolean ring structure on `DiagramQuot n 1`, ANF normal form in the quotient PROP, and full equational completeness (`diagramEq_complete`). |
| [`Simulatability.lean`](Papers/arxiv_2303_00580/Simulatability.lean) | §3.3 (`main.tex:419–468`) | Erase masks `eraseMask`, random injection `randomInject`, refactoring simulatability `SimulatableOn`/`SimulatableWith`/`CircuitSimulatable`, 4-way equivalence `simulatableOn_tfae` (refactoring $\iff$ distributional $\iff$ non-interference $\iff$ spectral vanishing), cut-rule example, and `refreshM2` analysis. |
| [`PINI.lean`](Papers/arxiv_2303_00580/PINI.lean) | §3.4 (`main.tex:470–505`) | Multi-domain gadgets `DomainGadget`, erase reception `ReceivesEraseOn`, erased-domain count $R_q(k)$ (`ErasedDomainCount`), `IsErasePINI` and `IsStrongPINI`, composability (`isErasePINI_comp`, `isStrongPINI_comp`), positive witnesses (`maskedXorGadget`, `refresh2Gadget`), and the 2-domain DOM multiplication counterexample (`domMulGadget`). |
| [`RobustSecurity.lean`](Papers/arxiv_2303_00580/RobustSecurity.lean) | §3.5 (`main.tex:506–511`) | Register-extended diagrams `RGDiagram`, timeless semantics `RGDiagram.evalTimeless`, register-guarded equations `RGDiagramEq`, timeless soundness (`rgDiagramEq_timeless_sound`), 2-track glitch Markov-kernel semantics (`RGDiagram.evalGlitch`, `rgDiagramEq_glitch_sound`), and timeless incompleteness (`rgDiagramEq_timeless_not_complete`). |

## Claim-to-Declaration Mapping

Every compiled definition, equation, proposition, theorem, and example in `main.tex` (`arXiv:2303.00580`) is mapped below under `namespace Papers.arxiv_2303_00580`:

| Paper Item (`main.tex`) | Formalized Lean Declaration(s) |
| --- | --- |
| Inner product $\braket{f\mid g}$, parities $\chi_\gamma$, Fourier expansion $T_g(\gamma)$, inversion & Plancherel (§2, `L203–212`) | `pseudoBoolInner`, `parityChar`, `parityChar_eq_chi`, `pseudoBoolInner_parityChar`, `walshFourier`, `walshFourier_inversion`, `walshFourierEquiv`, `pseudoBoolInner_eq_scale_dotProduct_walshFourier` |
| Walsh transform $\widehat{f}$ and correlation matrix $W_f = 2^{-n}\widehat{f}$ (§2.1, `L216–221`) | `walshTransform`, `corrMatrix`, `corrMatrix_apply`, `corrMatrix_row_eq_fourierCoeff`, `corrMatrix_id`, `corrMatrix_comp` |
| Orthogonal $W_f \implies$ balanced (`L223`) and orthogonal $\iff$ invertible (`L224`) | `IsBalanced`, `corrMatrix_mul_transpose_eq_one_iff_isBalanced`, `isBalanced_iff_bijective`, `corrMatrix_orthogonal_iff_isUnit`, `corrMatrix_mem_orthogonalGroup_iff_isUnit` |
| Invertible linear map $f(x)=Mx \implies W_f = [\delta_{i,(M^{-1})^\intercal j}]$ (§2.1, `L227`) | `zmodMulVec`, `corrMatrix_zmodMulVec_inv` |
| 1-bit Bernoulli, uniform (`eq:unif`), and fixed-bit distributions (§2.2, `L233–248`) | `pmfToReal`, `bernoulliDist`, `walshFourier_bernoulliDist`, `uniformBitPMF`, `walshFourier_uniformBit`, `walshFourier_uniform`, `walshFourier_pureBit` |
| Independent joint distribution expansion (`eq:joint`, §2.2, `L249–255`) | `indepProdDist`, `indepProdPMF`, `walshFourier_indepProd`, `indepProdDist_expansion` |
| Example $Q = (X, R_1, R_2)$ (§2.2.1, `L257–263`) | `exampleQ`, `walshFourier_exampleQ` |
| Action of $W_f$ on distributions $W_f T_{p_X} = T_{p_Y}$ (§2.3, `L266–267`) | `pushforwardDist`, `corrMatrix_mulVec_walshFourier`, `corrMatrix_mulVec_walshFourier_pmf`, `kernelCorrMatrix_mulVec_walshFourier` |
| 3-share encoder `eq:example1` and footnote 1 non-factorization (§2.3, `L268–291`) | `exampleEncode`, `corrMatrix_exampleEncode`, `walshFourier_exampleEncode_Q`, `exampleEncode_output_not_indepProd` |
| Tensor decomposition $\mathcal{D}(\mathbb{F}_2^n) \cong \bigotimes_n \mathcal{D}(\mathbb{F}_2)$ (`eq:prop1`, §3, `L305–308`) | `DistSpace`, `distSpaceTensorEquiv`, `distSpacePiTensorEquiv`, `distSpaceTensorEquiv_indepProdDist` |
| Category `FinProbVect` as symmetric monoidal PROP inside `FGModuleCat ℝ` (§3–3.1, `L301–315`) | `FinProbVect`, `FinProbVect.Hom`, `FinProbVect.ofFun`, `finProbVectToFGModule`, `distSpaceTensorEquiv_tensorHom` |
| ANF representation and expressive completeness of $\Sigma$ (§3.1, `L319–327`) | `anfCoeff`, `anfEval`, `anfEval_anfCoeff`, `anfCoeff_anfEval`, `anfEval_injective`, `anfDiagram_eval`, `diagram_expressive_complete` |
| Generating gates $\Sigma = \{W_\oplus, W_\wedge, W_1, W_0, W_\Delta, W_!\}$ and matrices (§3.1, `L326–341`) | `xorGate`, `andGate`, `falseGate`, `trueGate`, `dupGate`, `eraseGate`, `xorGate_mat`, `andGate_mat`, `falseGate_mat`, `trueGate_mat`, `dupGate_mat`, `eraseGate_mat` |
| Example 1 signal flow graph for `eq:example1` (§3.1, `L343–354`) | `exampleEncode_decomp`, `example1Diagram`, `example1Diagram_eval` |
| Monoidal unit laws & erase propagation `eq:erase-a`, `eq:erase-b` (§3.1, `L357–381`) | `xorGate_false_right`, `xorGate_false_left`, `andGate_true_right`, `andGate_true_left`, `dup_erase_right`, `dup_erase_left`, `xor_erase`, `and_erase` |
| Soundness and completeness of `FinProbVect` string-diagram reasoning (§3, `L316`) | `Diagram`, `Diagram.eval`, `DiagramEq`, `diagramEq_sound`, `DiagramQuot`, `diagramEq_complete` |
| Randomized PROP `FinProbVectR` and random gate $!^\dagger = \ket{0}$ (§3.2, `L384–389`) | `FinProbVectR`, `finProbVectToR`, `finProbVectRToFGModule`, `randomGate`, `randomGate_mat`, `randomGate_eq_eraseGate_transpose`, `RDiagram`, `RDiagramEq`, `rDiagramEq_sound`, `rDiagram_expressive_complete` |
| Cut rule for XOR (`L390–402`) and failure of cut rule for AND (`L404–417`) | `xor_random_mat`, `cut_rule_left`, `cut_rule_right`, `rDiagramEq_cut_right`, `and_random_mat`, `and_cut_rule_ne`, `not_rDiagramEq_and_cut` |
| Simulatability refactoring $W_{\sigma_0} W_C W_{\rho_r} = W_{\sigma_1} W_{S_r} W_{\kappa_d}$ & equivalence with probing simulatability/spectral vanishing (§3.3, `L419–448`) | `eraseMask`, `randomInject`, `SimulatableOn`, `SimulatableWith`, `CircuitSimulatable`, `DistSimulatableOn`, `NonInterferingOn`, `SpectralZeroOutside`, `simulatableOn_tfae`, `simulatableOn_of_rDiagramEq` |
| Example 1: cut rule as 0-input simulatability (§3.3, `L449–457`) | `cut_rule_zero_simulatable`, `cut_rule_rDiagram_zero_simulatable`, `and_random_not_zero_simulatable` |
| Example 2: `refreshM2` probe + $c_{2,2}$ 0-input simulatability (§3.3, `L459–468`) | `refreshM2Fun`, `refreshM2`, `refreshM2_correct`, `refreshM2_probe_c22_zero_simulatable`, `refreshM2_outputs_not_two_simulatable` |
| Erase-propagation PINI definition $p_q + o_q < t \implies R_q(t-(p_q+o_q))$ & composability (§3.4, `L470–494`) | `DomainGadget`, `ReceivesEraseOn`, `ErasedDomainCount`, `IsErasePINI`, `IsStrongPINI`, `IsStrongPINI.toIsErasePINI`, `DomainGadget.comp`, `isErasePINI_comp`, `isStrongPINI_comp`, `isStrongPINI_maskedXorGadget`, `isStrongPINI_refresh2Gadget`, `isErasePINI_refresh2_comp_maskedXor` |
| Example: 2-domain DOM multiplication is not PINI (§3.4.1, `L495–504`) | `domMulFun`, `domMulGadget`, `domMulGadget_correct`, `not_isErasePINI_domMulGadget`, `not_isStrongPINI_domMulGadget` |
| Register-extended diagrams for glitch-robust probing security (§3.5, `L506–511`) | `RGDiagram`, `RGDiagram.evalTimeless`, `RGDiagramEq`, `rgDiagramEq_timeless_sound`, `RGDiagram.evalGlitch`, `rgDiagramEq_glitch_sound`, `unguarded_cut_same_timeless`, `not_rgDiagramEq_unguarded_cut`, `reg_same_timeless_id`, `not_rgDiagramEq_reg_id`, `rgDiagramEq_timeless_not_complete` |

## Formalization Notes

1. **Terminology in Section 3.5 (`main.tex:510`, `arXiv:2303.00580`) — Soundness vs. Completeness of Register-Guarded Rewriting**:
   In Section 3.5 (`main.tex:510`), when extending `FinProbVectR` with a register morphism whose timeless correlation matrix is the identity and restricting the cut rule to occur only in the presence of a register, the prose writes *"thus the string diagram tool is no longer sound with respect to the probability distributions"*, immediately followed by the explanation *"Two string diagrams would, in fact, correspond to the same correlation matrix, but they would not be reducible to one another"*. The described phenomenon is **incompleteness** (rather than unsoundness) with respect to the timeless correlation-matrix semantics: every register-guarded rewrite still preserves the timeless correlation matrix, whereas semantically equal timeless diagrams need not be syntactically inter-derivable. Both facts are proved unconditionally in [`RobustSecurity.lean`](Papers/arxiv_2303_00580/RobustSecurity.lean):
   - Timeless soundness: `Papers.arxiv_2303_00580.rgDiagramEq_timeless_sound`.
   - Timeless incompleteness: `Papers.arxiv_2303_00580.rgDiagramEq_timeless_not_complete`, witnessed by the unguarded cut pair (`unguarded_cut_same_timeless` and `not_rgDiagramEq_unguarded_cut`) as well as the register-vs-identity pair (`reg_same_timeless_id` and `not_rgDiagramEq_reg_id`), separated via the sound 2-track glitch semantics `RGDiagram.evalGlitch` (`rgDiagramEq_glitch_sound`).

2. **Missing Figure PDFs in the arXiv Source Tarball (`main.tex:442, 465, 502`)**:
   The three PDF figures referenced in `main.tex` (`images/iacr-simulation.pdf`, `images/iacr-string-m2.pdf`, and `images/iacr-string-pini2-example.pdf`) are absent from the staged arXiv source bundle. In [`Simulatability.lean`](Papers/arxiv_2303_00580/Simulatability.lean) and [`PINI.lean`](Papers/arxiv_2303_00580/PINI.lean), we formalize the standard constructions explicitly cited by the paper — the 3-share `refreshM2` gadget of Barthe et al. (CCS 2016) in `refreshM2Fun`/`refreshM2` (verifying `refreshM2_correct`, `refreshM2_probe_c22_zero_simulatable` for every non-`c22` wire `p`, and `refreshM2_outputs_not_two_simulatable`) and the 2-domain DOM multiplication gadget of Cassiers–Standaert (2020) in `domMulFun`/`domMulGadget` (verifying `domMulGadget_correct`, `not_isErasePINI_domMulGadget`, and `not_isStrongPINI_domMulGadget`).

3. **Fourier Normalization Conventions in Section 2 (`main.tex:204–212, 236–263, 291`)**:
   The paper defines the unnormalized transform $T_g(\gamma) = \sum_{x \in \mathbb{F}_2^n} g(x)(-1)^{\gamma^\intercal x}$ and writes $g(x) \propto \sum_\gamma T_g(\gamma)\ket{\gamma}$, omitting the explicit $2^{-n}$ factor in the ket expansions (`main.tex:236, 247, 252, 261, 291`) while using the exact unnormalized vector $T_g$ in `eq:unif`, `eq:example1`, and $W_f T_{p_X} = T_{p_Y}$. In [`Fourier.lean`](Papers/arxiv_2303_00580/Fourier.lean), `walshFourier` uses the exact unnormalized sum $T_g(\gamma)$ so all vector/matrix identities match the paper verbatim, while `walshFourier_inversion` and `indepProdDist_expansion` carry the exact $2^{-n}$ and $2^{-(n+m)}$ scaling factors explicitly.

4. **Count of Erased Inputs in Section 3.3 (`main.tex:420`)**:
   The informal description in `main.tex:420` writes *"up to $d$ inputs of the circuit with the remaining $n_i - d + 1$ inputs are taken as uniformly random"*, whereas $n_i$ total inputs minus $d$ accessed inputs leaves $n_i - d$ erased/randomized inputs, consistent with the formal matrix refactoring $W_{\sigma_0} W_C W_{\rho_r} = W_{\sigma_1} W_{S_r} W_{\kappa_d}$ in `main.tex:433–438`. [`Simulatability.lean`](Papers/arxiv_2303_00580/Simulatability.lean) implements the exact complement-mask definition `eraseMask I` erasing the $n - |I|$ wires outside `I`.

5. **PROP Strictness in Dependent Type Theory (`main.tex:312–316`)**:
   Because wire-count arithmetic $(n + m) + k = n + (m + k)$ and $0 + n = n$ is propositional in Lean's `ℕ`, `FinProbVect` and `FinProbVectR` are formalized as symmetric monoidal categories whose tensor on objects is addition (`⟨n⟩ ⊗ ⟨m⟩ = ⟨n + m⟩`) with associator and unitor isomorphisms induced by `Nat.add_assoc`, `Nat.zero_add`, and `Nat.add_zero`. Likewise, `Diagram`/`RDiagram`/`RGDiagram` include an explicit wire-cast constructor, which `DiagramQuot.lean` strictifies internally to prove full equational completeness `diagramEq_complete`.
