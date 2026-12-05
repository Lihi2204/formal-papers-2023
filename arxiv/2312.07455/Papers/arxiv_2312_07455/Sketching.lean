module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Lexing Ying, "Solving
   high-dimensional Fokker-Planck equation with functional hierarchical tensor",
   arXiv:2312.07455, https://arxiv.org/abs/2312.07455. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07455.Sketching.LinearSystems
public import Papers.arxiv_2312_07455.Sketching.Recovery
public import Papers.arxiv_2312_07455.Sketching.Analysis

/-!
# Functional Hierarchical Tensor Sketching, Pseudoinverse Recovery, and Observable Contraction

Umbrella module re-exporting the Section 2.3 and Section 3 Figure 4 functional hierarchical tensor
sketching, gauge-consistent Moore–Penrose recovery, strong-law consistency, and observable
contraction formalization from Xun Tang and Lexing Ying, *Solving high-dimensional Fokker-Planck
equation with functional hierarchical tensor* (`arXiv:2312.07455`):

* `Papers.arxiv_2312_07455.Sketching.LinearSystems`: block-indexed subtree/environment factor
  matrices, unsketched and sketched linear systems, Kronecker forms, and cross-sketch
  factorizations.
* `Papers.arxiv_2312_07455.Sketching.Recovery`: `solveSketchedHTN`, unique bond-gauge recovery,
  gauge-invariant exact tensor/FHT recovery, and the Algorithm 1 root/leaf swap witness.
* `Papers.arxiv_2312_07455.Sketching.Analysis`: continuous sketch functions, `L^2` bridges,
  finite-sample unbiasedness, strong-law consistency, pseudoinverse perturbation continuity, and
  bottom-up tree overlap contraction (`htnInner`, Figure 4).

## Main declarations

* `Papers.arxiv_2312_07455.subtreeFactorMat`, `Papers.arxiv_2312_07455.envFactorMat`,
  `Papers.arxiv_2312_07455.sketchedSubtreeMat`, `Papers.arxiv_2312_07455.sketchedEnvMat`,
  `Papers.arxiv_2312_07455.crossSketchMat`,
  `Papers.arxiv_2312_07455.kronecker_mulVec_internalCore_eq_sketchedInternalRHS`,
  `Papers.arxiv_2312_07455.crossSketchMat_contractTensor_eq_mul`.
* `Papers.arxiv_2312_07455.solveSketchedHTN`,
  `Papers.arxiv_2312_07455.existsUnique_gauge_of_crossSketch_factorization`,
  `Papers.arxiv_2312_07455.solveSketchedHTN_cores_eq_gauge`,
  `Papers.arxiv_2312_07455.contractTensor_solveSketchedHTN`,
  `Papers.arxiv_2312_07455.evalFHT_solveSketchedHTN`,
  `Papers.arxiv_2312_07455.algOneSwap_witness`.
* `Papers.arxiv_2312_07455.sketchFun`,
  `Papers.arxiv_2312_07455.integral_functionalTensorEval_mul_sketchFun`,
  `Papers.arxiv_2312_07455.empiricalCrossSketch`,
  `Papers.arxiv_2312_07455.integral_empiricalCrossSketch`,
  `Papers.arxiv_2312_07455.ae_tendsto_empiricalCrossSketch`,
  `Papers.arxiv_2312_07455.continuousAt_pinv_of_injective`,
  `Papers.arxiv_2312_07455.tendsto_evalFHT_solveSketchedHTN`,
  `Papers.arxiv_2312_07455.htnInner`,
  `Papers.arxiv_2312_07455.integral_evalFHT_mul_eq_htnInner`.

## Source correspondence

* Section 2.3 and
  Section 3 of `arXiv:2312.07455`.

## Formalization Notes

* Section 2.3, Algorithm 1 (`main.tex` lines 339–348): transposed `if q is leaf node` and
  `elsif q is root node` headers relative to line 292 and lines 328–338; see
  `algOneSwap_witness`.
-/
