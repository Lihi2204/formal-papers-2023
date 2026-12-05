# Weighted Anisotropic -- Isotropic Total Variation for Poisson Denoising (`arXiv:2307.00439v1`)

Lean 4 formalization of Kevin Bui, Yifei Lou, Fredrick Park, and Jack Xin,
*Weighted Anisotropic -- Isotropic Total Variation for Poisson Denoising*
([`arXiv:2307.00439v1`](https://arxiv.org/abs/2307.00439)).

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with reusable $\ell_1 - \alpha\ell_2$ proximal theory placed in
`PaperLib.Optimization.FirstOrder.L1MinusL2` and paper-specific definitions and theorems inside
`namespace Papers.arxiv_2307_00439`.

## Module Map

- [`Papers/arxiv_2307_00439.lean`](Papers/arxiv_2307_00439/) — root export importing the three paper
  modules below.
- [`Papers/arxiv_2307_00439/Model.lean`](Papers/arxiv_2307_00439/Model.lean) — finite-dimensional Euclidean image space
  $X = \mathbb{R}^{M \times N}$ (`Image2D`), discrete gradient space $Y = X \times X$ (`Grad2D`),
  mixed norms $\|\cdot\|_1$, $\|\cdot\|_2$, and $\|\cdot\|_{2,1}$, periodic discrete gradient
  $\nabla$ and its non-surjectivity on grids with $\max(M, N) \ge 2$, Poisson probability mass
  function, MAP negative log-likelihood, generalized Kullback--Leibler divergence, weighted
  anisotropic--isotropic total variation (AITV) regularizer $\|\nabla u\|_1 - \alpha \|\nabla u\|_{2,1}$,
  unconstrained variational model (Eq. 4), and equivalence to the constrained splitting problem
  (Eq. 5).
- [`Papers/arxiv_2307_00439/Subproblems.lean`](Papers/arxiv_2307_00439/Subproblems.lean) — augmented Lagrangian
  $\mathcal{L}_\beta(u, v, w, y, z)$, discrete divergence $\nabla^\top$ and periodic Laplacian
  $\Delta = -\nabla^\top \nabla$, 2D discrete Fourier diagonalization of $I - \Delta$ via
  `ZMod.dft` and closed-form $u$-update (Eq. 7--8), pixelwise quadratic root formula and global
  optimality on the Poisson domain for the $v$-update (Eq. 9), pixelwise $\ell_1 - \alpha\ell_2$
  proximal decomposition for the $w$-update (Eq. 10--12), and all three cases of Lemma 1
  (Lou--Yan proximal operator).
- [`Papers/arxiv_2307_00439/Algorithm.lean`](Papers/arxiv_2307_00439/Algorithm.lean) — ADMM iteration state and update
  (Algorithm 1, Eq. 6a--6f), relative error stopping rule $\|u_k - u_{k-1}\|_2 / \|u_k\|_2 < \varepsilon$,
  geometric penalty growth $\beta_k = \sigma^k \beta_0 \to \infty$, stepwise global subproblem
  optimality, unconditional uniform dual multiplier bounds $\|(z_{k+1})_{i,j}\|_\infty \le 1 + \alpha$
  and $\|z_{k+1}\|_2 \le (\sqrt{2} + \alpha)\sqrt{MN}$, successive iterate convergence
  $\|u_{k+1} - u_k\|_2 \to 0$ under dual boundedness, KKT fixed-point consistency, Section 3
  image-quality definitions and bounds (peak intensity rescaling, MSE, PSNR, SSIM), and a
  non-vacuous $2 \times 2$ intended-domain witness.
- [`PaperLib/Optimization/FirstOrder/L1MinusL2/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/L1MinusL2/Basic.lean)
  and [`PaperLib/Optimization/FirstOrder/L1MinusL2/Optimality.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/L1MinusL2/Optimality.lean)
  — general finite-dimensional $\ell_1 - \alpha\ell_2$ penalty coercivity, closed-form proximal
  map `Optimization.l1SubL2Prox`, full three-regime global optimality, uniqueness/multiplicity
  classification, and dual residual bounds.

## Scope

- Every mathematical definition, model equivalence, ADMM subproblem solver, three-regime proximal
  characterization (Lemma 1), dual multiplier bound, iterate convergence theorem
  ($\|u_{k+1} - u_k\|_2 \to 0$), and Section 3 quantitative metric (`peakRescale`, `mse`, `psnr`,
  `ssim`) in `arXiv:2307.00439v1` is formalized and proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
- Section 3 empirical benchmark tables (Tables 1--2) and visual figures (Figures 1--3) report
  MATLAB runtime and PSNR/SSIM measurements on five Berkeley Segmentation Dataset natural images
  rather than formal mathematical theorems.

## Source & Attribution

- **Title**: Weighted Anisotropic -- Isotropic Total Variation for Poisson Denoising
- **Authors / Creators**: Kevin Bui, Yifei Lou, Fredrick Park, Jack Xin
- **Identifier & URL**: [`arXiv:2307.00439v1`](https://arxiv.org/abs/2307.00439) (submitted
  2023-07-01, `eess.IV` / `cs.CV` / `cs.NA` / `math.NA`)
- **Copyright**: Copyright © 2023 Kevin Bui, Yifei Lou, Fredrick Park, and Jack Xin (the authors)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this adapted formalization are provided
  as-is without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 license
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation / Modification Notice**: This directory and its associated `PaperLib` modules
  contain an AI-generated Lean 4 formalization adapted from `arXiv:2307.00439v1` by translating
  the paper's mathematical definitions, algorithms, lemmas, and convergence arguments into formal
  Lean 4 code and accompanying documentation.
- **Non-Endorsement**: Neither the original authors nor their institutions endorse this Lean 4
  formalization or any derivative work.
