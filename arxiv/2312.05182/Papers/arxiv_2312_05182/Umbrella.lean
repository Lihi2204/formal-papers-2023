module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Schoug, "Scaling properties of a
   random Yule tree embedded in $\mathbb{R}^{\mathfrak{D}}$", arXiv:2312.05182,
   https://arxiv.org/abs/2312.05182. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Papers.arxiv_2312_05182.Asymptotics
import Papers.arxiv_2312_05182.Branch
import Papers.arxiv_2312_05182.BranchCollapse
import Papers.arxiv_2312_05182.Connection
import Papers.arxiv_2312_05182.ConnectionNotes
import Papers.arxiv_2312_05182.LeavesScaling
import Papers.arxiv_2312_05182.LengthArea
import Papers.arxiv_2312_05182.LengthAreaNotes
import Papers.arxiv_2312_05182.Model
import Papers.arxiv_2312_05182.PointConnection
import Papers.arxiv_2312_05182.Radius
import Papers.arxiv_2312_05182.RadiusGrowth
import Papers.arxiv_2312_05182.ShapeConvergence

/-!
# Scaling Properties of a Random Yule Tree Embedded in $\mathbb{R}^{\mathfrak{D}}$

Formalization of Lukas Schoug, *"Scaling properties of a random Yule tree embedded in
$\mathbb{R}^{\mathfrak{D}}$"* (`arXiv:2312.05182`, `random_tree_mprf_revised.tex`, revised
2024-06-24) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2312_05182`:

- `Papers.arxiv_2312_05182.Model`: continuous-time spatial Yule tree $\mathcal{T}_\lambda(t)$
  in $\mathbb{R}^{\mathfrak{D}}$, branching points, compactness, path-connectedness, subtree
  antichain independence, and orthogonal invariance (Section 2).
- `Papers.arxiv_2312_05182.LeavesScaling`: leaf count $N_\lambda(t)$ expectation
  $\mathbb{E}[N_\lambda(t)] = e^{\lambda t}$ (Proposition 2.2) and three-way space-time scaling
  $\mathcal{T}_1(\lambda t)/\lambda \stackrel{d}{=} \mathcal{T}_\lambda(t) \stackrel{d}{=}
  t\,\mathcal{T}_{\lambda t}(1)$ (Lemma 4.1).
- `Papers.arxiv_2312_05182.LengthArea` & `Papers.arxiv_2312_05182.LengthAreaNotes`: total tree
  length $\mathcal{L}_\lambda(t)$ MGF (on its complete finiteness domain, including the
  removable singularity $x = \lambda$ when $\lambda t < 1$) and expectation
  $\mathbb{E}[\mathcal{L}_\lambda(t)] = (e^{\lambda t} - 1)/\lambda$ (Lemma 2.3),
  and two-dimensional tube area bounds $\pi r^2 \le \mathcal{A}_r^\lambda(t) \le
  2 r \mathcal{L}_\lambda(t) + (\pi r^2 / 2)(\mathcal{N}_\lambda(t) + 1)$.
- `Papers.arxiv_2312_05182.Branch` & `Papers.arxiv_2312_05182.BranchCollapse`: single-branch
  process $X_t^\lambda$, equivalence of definitions, coordinate martingales (Lemma 3.3), and
  large-$\lambda$ Hausdorff collapse $X^\lambda([0, t]) \to \{0\}$ in probability (Lemma 3.4).
- `Papers.arxiv_2312_05182.Radius` & `Papers.arxiv_2312_05182.RadiusGrowth`: tree radius
  $R_\lambda(t)$, continuity in $\lambda \ge 0$ (Lemma 4.2), independence of asymptotic speed
  bounds on $\lambda > 0$ (Corollary 4.3), exponential small-radius bounds (Proposition 4.4 and
  Lemma 4.5), $\liminf_{t \to \infty} R_\lambda(t)/t \ge 1/2$ a.s. (Corollary 4.6), and
  Theorem 1.1 (`thm_main_result`: exponential small-radius tail bound,
  $\liminf_{t \to \infty} R_\lambda(t)/t \ge 1/2$ a.s., and $\lambda$-invariance of its law).
- `Papers.arxiv_2312_05182.PointConnection` & `Papers.arxiv_2312_05182.ShapeConvergence`:
  exponential point-connection tail bound (Proposition 4.8 and its uncapped generalization),
  convergence in probability of $\mathcal{T}_\lambda(1) \cap B(0, 1/2)$ to $B(0, 1/2)$ in
  Hausdorff distance as $\lambda \to \infty$ (Proposition 4.10), large-$t$ hole-probability bound
  inside $B(0, t d)$ for all $\delta > 0$ (Lemma 4.11), and Theorem 1.3 (`thm_main_result_1`:
  large-$\lambda$ Hausdorff convergence in probability of $\mathcal{T}_\lambda(1) \cap B(0, 1/2)$
  to $B(0, 1/2)$ together with the exact large-$t$ hole-probability bound inside $B(0, t/2)$ for
  all $\delta > 0$).
- `Papers.arxiv_2312_05182.Connection` & `Papers.arxiv_2312_05182.ConnectionNotes`:
  connection and avoidance probabilities $p_r^\lambda(t, x)$ and $q_r^\lambda(t, x)$, radial
  symmetry, boundary values, monotonicity, scaling inequalities, the two-dimensional renewal
  functional equation (Section 4.2, Eq. 4.6), and the witness showing necessity of the
  $\min(t, s_0(\alpha))$ upper limit for $d - r < t < \sqrt{d^2 - r^2}$.
- `Papers.arxiv_2312_05182.Asymptotics`: geometric first-success tail estimates (Lemma A.1) and
  exponential maximum bounds (Lemma A.2).
-/

public section

namespace Papers.arxiv_2312_05182

end Papers.arxiv_2312_05182
