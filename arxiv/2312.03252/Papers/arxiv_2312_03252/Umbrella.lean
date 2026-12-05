module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhu Wang, Shuaishuai Guo, Yiqin Deng,
   Haixia Zhang, Yuguang Fang, "Privacy-Preserving Task-Oriented Semantic Communications Against
   Model Inversion Attacks", arXiv:2312.03252 (v1), https://arxiv.org/abs/2312.03252. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2312_03252.«SystemModel»
public import «Papers».arxiv_2312_03252.«VariationalIB»
public import «Papers».arxiv_2312_03252.«DynamicMGDA»
public import «Papers».arxiv_2312_03252.«AdamMoments»
public import «Papers».arxiv_2312_03252.«AdamConvergence»

/-!
# Privacy-Preserving Task-Oriented Semantic Communications Against Model Inversion Attacks

Lean 4 formalization of the mathematical definitions, variational bounds, multi-objective
optimization optimality conditions, and stochastic Adam convergence analysis in:

- Yanhu Wang, Shuaishuai Guo, Yiqin Deng, Haixia Zhang, Yuguang Fang,
  *Privacy-Preserving Task-Oriented Semantic Communications Against Model Inversion Attacks*,
  `arXiv:2312.03252v1` (`cs.IT`, 2023).

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2312_03252`.

## Modules

- `Papers.arxiv_2312_03252.SystemModel`: transceiver architecture, average transmit power
  constraint, task and attack distortion metrics (MSE, classification accuracy, PSNR, SSIM),
  information bottleneck objective (`IBAL`), and dynamic SNR-weighted objective (`IBALD`)
  (Section II & Section III.A/C, Eqs. (1)–(11), (19)–(20)).
- `Papers.arxiv_2312_03252.VariationalIB`: variational Kullback–Leibler upper and lower bounds on
  mutual information, variational information bottleneck (`VIB`) surrogate inequality, and empirical
  Monte Carlo estimator (Section III.B & Appendix A, Eqs. (15)–(17) and (28)–(34)).
- `Papers.arxiv_2312_03252.DynamicMGDA`: KKT stationarity, Pareto criticality, closed-form
  two-objective minimum-norm subproblem solver, common descent guarantee, and two-vertex
  Frank–Wolfe optimality (Section III.C & Appendix B, Eqs. (21)–(22), (35)).
- `Papers.arxiv_2312_03252.AdamMoments`: Assumptions 1–4, AMSGrad-stabilized Adam trajectory
  recursion, moment bounds, Appendix C Terms A, B, and C upper bounds, and left-hand-side
  gradient lower bound (Section III.D & Appendix C, Eqs. (23)–(25), (36), (38)–(40), and (42)).
- `Papers.arxiv_2312_03252.AdamConvergence`: virtual-sequence descent bound, repaired
  Proposition 1 convergence rate $\mathcal{O}(\log T / \sqrt{T})$, and compiling counterexamples
  for the two source discrepancies documented in `README.md#formalization-notes` (Section III.D &
  Appendix C, Eqs. (26), (37), and (41)–(44)).
-/

@[expose] public section

namespace Papers.arxiv_2312_03252

end Papers.arxiv_2312_03252
