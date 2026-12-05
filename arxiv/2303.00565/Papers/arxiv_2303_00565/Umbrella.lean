module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Sun, Li Shen, Qihuang Zhong, Liang
   Ding, Shixiang Chen, Jingwei Sun, Jing Li, Guangzhong Sun, Dacheng Tao, "AdaSAM: Boosting
   Sharpness-Aware Minimization with Adaptive Learning Rate and Momentum for Training Deep
   Neural Networks", arXiv:2303.00565 (v1), https://arxiv.org/abs/2303.00565v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00565.CoordinateCalculus
public import Papers.arxiv_2303_00565.Algorithm
public import Papers.arxiv_2303_00565.StochasticStep
public import Papers.arxiv_2303_00565.StepBounds
public import Papers.arxiv_2303_00565.Convergence
public import Papers.arxiv_2303_00565.WitnessesAndErrata

/-!
# AdaSAM: Boosting Sharpness-Aware Minimization with Adaptive Learning Rate and Momentum

Top-level module exporting the formalization of:
Hao Sun, Li Shen, Qihuang Zhong, Liang Ding, Shixiang Chen, Jingwei Sun, Jing Li,
Guangzhong Sun, and Dacheng Tao, *"AdaSAM: Boosting Sharpness-Aware Minimization with Adaptive
Learning Rate and Momentum for Training Deep Neural Networks"*, `arXiv:2303.00565v1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
and reside strictly inside `namespace Papers.arxiv_2303_00565`.

## Modules

- `Papers.arxiv_2303_00565.CoordinateCalculus` — Coordinatewise Hadamard product `hadamard`,
  coordinatewise square root `elemSqrt`, inner-product/norm identities, Young's inequality,
  and the Hadamard squared-norm bound.
- `Papers.arxiv_2303_00565.Algorithm` — Hyperparameters `AdaSAMParams`, state `AdaSAMState`,
  transition `adaSAMStep`, trajectory `adaSAMTraj`, moment/step bounds, telescoping bounds on
  `η_t`, and filtration measurability.
- `Papers.arxiv_2303_00565.StochasticStep` — Auxiliary momentum sequence `auxSeq`,
  Carathéodory joint measurability, mini-batch unbiasedness and variance reduction, and
  conditional-expectation freezing.
- `Papers.arxiv_2303_00565.StepBounds` — One-step term bounds, including the quadratic
  auxiliary-increment bound with the corrected `L² ρ² / ε` perturbation term.
- `Papers.arxiv_2303_00565.Convergence` — One-step descent, nonconvex convergence rate, and
  mini-batch linear speedup.
- `Papers.arxiv_2303_00565.WitnessesAndErrata` — Intended-domain joint non-vacuity witness and
  compiling Lean counterexamples for compiled-source discrepancies.

See `Papers/arxiv_2303_00565/README.md` for scope and section mapping, and
`README.md#formalization-notes` for compiled-source discrepancies.
-/

public section

namespace Papers.arxiv_2303_00565

end Papers.arxiv_2303_00565

end
