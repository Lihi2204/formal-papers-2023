# Transformers as Support Vector Machines

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms of:

- **Authors**: Davoud Ataee Tarzanagh, Yingcong Li, Christos Thrampoulidis, Samet Oymak
- **Title**: *Transformers as Support Vector Machines*
- **Source**: `arXiv:2308.16898v3` (https://arxiv.org/abs/2308.16898)

## Formalization Notes

### 1. Strict Negativity of $\ell'(u)$ Omitted in Assumption A

- **Source location**: `sections/inductive_bias.tex`, Assumption A (lines 4–9); invoked in Theorem 2, Theorem 3, Theorem 4, Theorem 5, Theorem 7, Theorem 9, Lemmas 10–14, and Corollaries 1–2 (`arXiv:2308.16898v3`).
- **Printed Statement**: Assumption A states that over any bounded interval $[a, b]$, (i) $\ell : \mathbb{R} \to \mathbb{R}$ is strictly decreasing, (ii) $|\ell'(u)| \le M_1$, and (iii) $\ell'$ is $M_0$-Lipschitz continuous. In the proofs (e.g., `supp/proof_convergence.tex`, the derivative lower-bound step, and `supp/reg_path_analysis.tex`, line 164), the paper infers a uniform positive lower bound $-\ell'(u) \ge c_{\mathrm{dn}} > 0$ on compact score intervals.
- **Note**: A strictly decreasing $C^{1,1}$ function can have isolated points where $\ell'(u) = 0$. For example, $\ell(u) = -u^3$ satisfies every clause of raw Assumption A (`LossAssumptionRaw`) on every bounded interval, yet $\ell'(0) = 0$. On a binary-labeled dataset where $Y_i \cdot v^\top \mathrm{attnOutput}(X_i, 0, z_i) = 0$ and all non-optimal tokens are support vectors of `(Att-SVM)` (satisfying Assumption B), we obtain $\nabla \mathcal{L}(0) = 0$, so $W = 0$ is a finite stationary point and gradient descent initialized at $W(0) = 0$ remains fixed at $0$, contradicting both conclusions of Theorem 3.
- **Formal Counterexample and Amended Statement**:
  - `Papers.arxiv_2308_16898.LossAssumptionRaw` (`Papers/arxiv_2308_16898/Defs.lean`): verbatim statement of Assumption A.
  - `Papers.arxiv_2308_16898.counterexample_lossAssumptionRaw_stationary` (`Papers/arxiv_2308_16898/MultiTokenAndErrata.lean`): explicit $n = 1, T = 2, d = 1$ binary-labeled dataset with $\ell(u) = -u^3$ satisfying `LossAssumptionRaw`, unique optimal token, and `TokenScoreAssumption` (`AllSupportTokens`), yet $\nabla \mathcal{L}(0) = 0$ and `gdIterateW ℓ v Y X z η 0 k = 0` for all $\eta \in \mathbb{R}$ and $k \in \mathbb{N}$.
  - `Papers.arxiv_2308_16898.LossAssumption` (`Papers/arxiv_2308_16898/Defs.lean`): strengthens `LossAssumptionRaw` with `∀ u : ℝ, deriv ℓ u < 0`, under which all convergence theorems (`thm_diverg_norm_w`, `thm_global_gd_conv_main`, `thm_local_gd`, `thm_global_reg_path_W`, `local_reg_path_seq`, etc.) hold as stated.

---

### 2. Linear vs. Quadratic Scaling in the Factorized Gradient Lipschitz Bounds of Lemma 4

- **Source location**: `sections/sa-gd-converge.tex`, Lemma 4 (lines 9–14) and `supp/proof_convergence.tex` (lines 68–79) (`arXiv:2308.16898v3`).
- **Printed Statement**: Using the spectral ($\ell^2 \to \ell^2$ operator) norm $\|\cdot\|$ (`Matrix.l2OpNorm`), Lemma 4 asserts that $\nabla_K \mathcal{L}(K, Q)$ is $L_K$-Lipschitz in $K$ with $L_K = \|Q\| L_W$, and $\nabla_Q \mathcal{L}(K, Q)$ is $L_Q$-Lipschitz in $Q$ with $L_Q = \|K\| L_W$.
- **Note**: Since $\nabla_K \mathcal{L}(K, Q) = \nabla_W \mathcal{L}(K Q^\top) Q$ and $\nabla_Q \mathcal{L}(K, Q) = (\nabla_W \mathcal{L}(K Q^\top))^\top K$, submultiplicativity $\|A B\|_F \le \|A\|_F \|B\|$ and the $L_W$-Lipschitz bound of $\nabla_W \mathcal{L}$ yield
  $$\|\nabla_K \mathcal{L}(K_1, Q) - \nabla_K \mathcal{L}(K_2, Q)\|_F \le L_W \|(K_1 - K_2) Q^\top\|_F \|Q\| \le L_W \|Q\|^2 \|K_1 - K_2\|_F,$$
  and symmetrically $L_Q = \|K\|^2 L_W$. The printed bounds omit one factor of $\|Q\|$ (resp. $\|K\|$) coming from the inner perturbation $(K_1 - K_2) Q^\top$. For fixed $M_1, M_0 \ge 0$, taking $Q = q I_1$ with $q = 20 L_W + 1$, $K_1 = 0$, and $K_2 = q^{-1} I_1$ makes the gradient difference scale proportionally to $q$, whereas $\|Q\| L_W \|K_1 - K_2\|_F = L_W$ remains bounded independently of $q$.
- **Formal Counterexample and Amended Statement**:
  - `Papers.arxiv_2308_16898.counterexample_factorized_lipschitz_linear` and `Papers.arxiv_2308_16898.counterexample_factorized_lipschitz_right` (`Papers/arxiv_2308_16898/MultiTokenAndErrata.lean`): explicit $n = 1, T = 2, d = 1$ dataset with $\ell(u) = -u$ ($M_1 = 1$, $M_0 = 0$) violating both $\|Q\| L_W$ and $\|K\| L_W$ (`Matrix.l2OpNorm`) for arbitrary $M_1, M_0 \ge 0$.
  - `Papers.arxiv_2308_16898.norm_gradient_empRiskKQ_left_sub_le` and `Papers.arxiv_2308_16898.norm_gradient_empRiskKQ_right_sub_le` (`Papers/arxiv_2308_16898/GradientSmoothness.lean`): repaired global Lipschitz bounds with spectral-norm constants $\|Q\|^2 L_W$ and $\|K\|^2 L_W$.

---

### 3. Empty Support-Neighbor Set in Definitions 2 & 4 and Lemmas 5 & 16

- **Source location**: `sections/sa-local-gd.tex`, Definition 2 (lines 11–13); `sections/local-reg-path.tex`, Definition 3 (lines 22–30), Lemma 5 (lines 34–35), and Theorem 7 (lines 39–44); `supp/reg_path.tex`, Definition 4 (lines 36–41); `supp/reg_path_analysis.tex`, Lemma 16 (lines 24–25) and Theorem 9 (lines 60–64) (`arXiv:2308.16898v3`).
- **Printed Statement**: Definition 4 explicitly notes that the active-margin neighbor set $\mathcal{T}_{ik} = \{t \neq \alpha_{ik} : (x_{i\alpha_{ik}} - x_{it})^\top W^{\mathrm{mm},\alpha} z_{ik} = 1\}$ may be empty, and defines $\alpha$ to be locally optimal if $\gamma_{ik\alpha_{ik}} > \gamma_{ikt}$ for all $t \in \mathcal{T}_{ik}$. Lemma 5 and Lemma 16 then state that whenever $\alpha$ is locally optimal, $W^{\mathrm{mm},\alpha} \in \mathcal{C}_{\varepsilon}(\alpha)$ for all sufficiently small $\varepsilon > 0$.
- **Note**: In a multi-sequence dataset ($n \ge 2$), the SVM constraint for sequence $i = 1$ can be strictly slack (`> 1`) because the norm of $W^{\mathrm{mm},\alpha}$ is pinned by an active constraint in sequence $i = 0$. Then $\mathcal{T}_1 = \emptyset$, so local optimality at $i = 1$ holds vacuously even when $\alpha_1$ has the strictly *lowest* score in sequence $1$ (`lowScoreTokens = ∅`, `highScoreTokens ≠ ∅`). In that case there is no token $t \in \mathrm{low}^\alpha_1$ to separate $\mathrm{high}^\alpha_1$ from below, so $W^{\mathrm{mm},\alpha} \notin \mathcal{C}_{\varepsilon}(\alpha)$ for every $\varepsilon > 0$.
- **Formal Counterexample and Amended Statement**:
  - `Papers.arxiv_2308_16898.counterexample_empty_neighbors_notMem_separatingCone` (`Papers/arxiv_2308_16898/MultiTokenAndErrata.lean`): explicit $n = 2, T = 2, d = 1$ binary-labeled dataset satisfying `IsLocallyOptimalIndices` with `neighborTokens X z α W_mm 1 = ∅` and `(highScoreTokens ... 1).Nonempty`, proving `W_mm ∉ separatingCone 1 (linearHead v) Y X z α ε` for every $\varepsilon > 0$.
  - `Papers.arxiv_2308_16898.HasNonemptyNeighborsWhenHigh` and `Papers.arxiv_2308_16898.HasNonemptySeqNeighborsWhenHigh` (`Papers/arxiv_2308_16898/Defs.lean`): require each sequence $(i, k)$ with higher-score tokens to have at least one active support neighbor. Under this hypothesis, `mem_separatingCone_of_locallyOptimal`, `mem_seqSeparatingCone_of_locallyOptimal` (`Papers/arxiv_2308_16898/RegPathBasics.lean`), `local_reg_path_single`, and `local_reg_path_seq` (`Papers/arxiv_2308_16898/RegularizationPath.lean`) hold cleanly.

---

### 4. Rank-Constrained Feasibility of `(Att-SVM_*)` in Theorem 2 when $m < d$

- **Source location**: `sections/inductive_bias.tex`, Theorem 2 (lines 17–26) and `sections/prelim.tex` (the `(Att-SVM)` and `(Att-SVM_*)` formulations) (`arXiv:2308.16898v3`).
- **Printed Statement**: Theorem 2 assumes only that unconstrained `(Att-SVM)` is feasible and concludes that the $(K, Q)$-parameterized regularization path $\bar{K}_R \bar{Q}_R^\top / R$ (with $K, Q \in \mathbb{R}^{d \times m}$) converges to the normalized solution set $\mathcal{W}^{\mathrm{mm}}_\star / C_\star$ of rank-constrained `(Att-SVM_*)` ($\mathrm{rank}(W) \le m$).
- **Note**: When $m < \min(n, d)$, feasibility of the unconstrained problem `(Att-SVM)` does not imply that a rank-$\le m$ separating matrix exists, so `(Att-SVM_*)` can be infeasible with empty solution set $\mathcal{W}^{\mathrm{mm}}_\star = \emptyset$. For instance, with $n = 4, T = 2, d = 2, m = 1$, four separating constraints can force $W_{00} \ge 1$, $W_{11} \ge 1$, $W_{01} \le -1$, and $W_{10} \ge 1$, giving $\det(W) = W_{00} W_{11} - W_{01} W_{10} \ge 2 > 0$ and hence $\mathrm{rank}(W) = 2 > 1$ for every feasible $W$. By contrast, when $m \ge \min(n, d)$, Lemma 1 ensures that unconstrained `(Att-SVM)` feasibility automatically yields rank-$\le m$ feasibility.
- **Formal Counterexample and Amended Statement**:
  - `Papers.arxiv_2308_16898.counterexample_attSVMStar_infeasible_rank_one` (`Papers/arxiv_2308_16898/MultiTokenAndErrata.lean`): explicit $n = 4, T = 2, d = 2, m = 1$ binary-labeled dataset with unique optimal tokens where `(Att-SVM)` is feasible (via a rank-2 matrix) yet no matrix of rank $\le 1$ separates the optimal tokens and `(Att-SVM_*)` has no solution.
  - `Papers.arxiv_2308_16898.thm_global_reg_path_KQ` and `Papers.arxiv_2308_16898.thm_global_reg_path_KQ_of_min_le` (`Papers/arxiv_2308_16898/RegularizationPath.lean`): prove the $(K, Q)$-regularization path convergence under rank-$\le m$ feasibility (for general $m$), and derive rank-$\le m$ feasibility automatically from unconstrained `(Att-SVM)` feasibility whenever $\min(n, d) \le m$.

---

### 5. Missing Factor $\mu$ in the Normalized Gradient Correlation Lower Bound of Lemma 11

- **Source location**: `supp/proof_convergence.tex`, Lemma 11 (line 354; contrast with the proof of Theorem 4 at line 874) (`arXiv:2308.16898v3`).
- **Printed Statement**: Lemma 11 asserts that there exist dataset-dependent positive constants $C, c > 0$ (independent of $\mu$) such that for every $\mu > 0$, sufficiently large $R$, $W \in \bar{\mathcal{C}}_{\mu, R}(W^{\mathrm{mm}})$, and $V \in \bar{\mathcal{S}}_\mu(W^{\mathrm{mm}})$ with $\|V\|_F = \|W^{\mathrm{mm}}\|_F$,
  $$\left\langle \frac{V}{\|V\|_F}, -\frac{\nabla \mathcal{L}(W)}{\|\nabla \mathcal{L}(W)\|_F} \right\rangle \ge \frac{c}{C} \cdot \frac{\Theta}{\bar{A}}.$$
- **Note**: In the proof of Lemma 11, the preceding lower-bound inequality gives $-\langle \nabla \mathcal{L}(W), V \rangle \ge c \mu \cdot \frac{1}{n} \sum_{i=1}^n (1 - s_{i,\mathrm{opt}_i})$ carrying an explicit factor of $\mu$ from the cone margin $\langle (x_{i,\mathrm{opt}_i} - x_{it}) z_i^\top, V / \|V\|_F \rangle \ge \mu / \|W^{\mathrm{mm}}\|_F$. Dividing by $\|V\|_F \|\nabla \mathcal{L}(W)\|_F$ therefore yields $(c \mu / C) \cdot (\Theta / \bar{A})$ (as actually invoked on line 874 in the proof of Appendix Theorem 8), not $(c / C) \cdot (\Theta / \bar{A})$. Without $\mu$, taking $V$ tilted by $\sqrt{1 - \mu^2}$ in an orthogonal direction makes the exact normalized inner product equal $\mu$, which falls strictly below any fixed $\mu$-independent constant $(c / C) \cdot (\Theta / \bar{A})$ as $\mu \to 0^+$.
- **Formal Counterexample and Amended Statement**:
  - `Papers.arxiv_2308_16898.counterexample_glocal_cond_missing_mu` (`Papers/arxiv_2308_16898/MultiTokenAndErrata.lean`): explicit $n = 1, T = 2, d = 2$ binary-labeled dataset with $\ell(u) = -u$, $\|W^{\mathrm{mm}}\|_F = 1$, and $\bar{A} = 1$, showing that for any $C, c > 0$ there exists $\mu \in (0, 1)$ such that for every $R > 0$ there are $W \in \bar{\mathcal{C}}_{\mu, R}(W^{\mathrm{mm}})$ and $V \in \bar{\mathcal{S}}_\mu(W^{\mathrm{mm}})$ with $\|V\|_F = \|W^{\mathrm{mm}}\|_F$ whose normalized correlation with $-\nabla \mathcal{L}(W)$ is strictly less than $(c / C) \cdot (\Theta / \bar{A})$.
  - `Papers.arxiv_2308_16898.lem_glocal_cond` (`Papers/arxiv_2308_16898/GlobalConvergence.lean`): proves Lemma 11 with the restored bound $(c \mu / C) \cdot (\Theta / \bar{A})$.

---

### 6. Non-Uniqueness of the Rank-Constrained Frobenius-Norm `(S◇-SVM)` Solution in Corollary 2 when $m < d$

- **Source location**: `supp/reg_path_analysis.tex`, Corollary 2 (lines 210–225) (`arXiv:2308.16898v3`).
- **Printed Statement**: Corollary 2 states that for general rank parameter $m$ (`W ∈ ℝ^{d × d}` with `rank(W) ≤ m`), the Frobenius-norm sequential attention SVM `(SAtt-SVM)` has a unique solution $W^{\mathrm{mm}}$ because the squared Frobenius norm is strongly convex, and concludes $\lim_{R \to \infty} \bar{W}_R / R = W^{\mathrm{mm}} / \|W^{\mathrm{mm}}\|_F$.
- **Note**: Strong convexity guarantees uniqueness only over a convex feasible set. When $m < d$, the rank constraint $\{W \in \mathbb{R}^{d \times d} : \mathrm{rank}(W) \le m\}$ is nonconvex, so the feasible region is nonconvex and the minimum Frobenius-norm solution need not be unique. For example, with $n = 2, K = 1, T = 2, d = 2, m = 1$, separating constraints $W_{00} \ge 1$ and $W_{11} \ge 1$ together with $\det(W) = W_{00} W_{11} - W_{01} W_{10} = 0$ give $\|W\|_F^2 = W_{00}^2 + W_{11}^2 + W_{01}^2 + W_{10}^2 \ge 2 + 2 |W_{01} W_{10}| \ge 4$, attained by both distinct rank-$1$ matrices $W_1 = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ and $W_2 = \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$. When $d \le m$, the rank constraint is vacuous, the feasible set is convex, and uniqueness holds unconditionally.
- **Formal Counterexample and Amended Statement**:
  - `Papers.arxiv_2308_16898.counterexample_seqAttSVM_frobenius_nonunique_rank_one` (`Papers/arxiv_2308_16898/MultiTokenAndErrata.lean`): explicit $n = 2, K = 1, T = 2, d = 2, m = 1$ binary-labeled dataset with unique optimal tokens and linear prediction head where two distinct rank-$1$ matrices $W_1 \neq W_2$ both satisfy `IsSeqAttSVM (fun A ↦ ‖A‖) 1 X Z opt`.
  - `Papers.arxiv_2308_16898.cor_global_reg_path` (`Papers/arxiv_2308_16898/RegularizationPath.lean`): formalizes Corollary 2 for general $m$ with an explicit uniqueness hypothesis `huniq`, while `cor_global_reg_path_of_le` (`Papers/arxiv_2308_16898/RegularizationPath.lean`) proves the unconditional statement when $d \le m$ (and `cor_gm` yields set-distance convergence for any $m$ without uniqueness).

## Source & Attribution

- **Title**: *Transformers as Support Vector Machines*
- **Author(s)**: Davoud Ataee Tarzanagh, Yingcong Li, Christos Thrampoulidis, Samet Oymak
- **Copyright**: Copyright © 2023 Davoud Ataee Tarzanagh, Yingcong Li, Christos Thrampoulidis, Samet Oymak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.16898 (`arXiv:2308.16898v3`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview and Mathematical Scope

This directory contains a Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all compiled mathematical definitions, assumptions, conjectures, claims, lemmas, theorems, and corollaries in `arXiv:2308.16898v3` (Sections 2–7 and Appendices A–D).

Empirical experiments, training curves, and bar/scatter plots reported in Sections 3–6 and Appendix E (Figures 1–11) are numerical experiments rather than mathematical theorems and are not formalized. The overparameterization global-convergence conjecture stated in Section 5.2 (`sections/overparam.tex`, line 34) is formalized as a named `Prop` definition (`OverparamGlobalConvergenceConjecture`) in `Papers/arxiv_2308_16898/Defs.lean`.

Supporting paper-independent matrix projection, nuclear-norm contraction, Burer–Monteiro factorization duality, and finite-constraint hard-margin conic optimization results are developed in `PaperLib/Analysis/InnerProductSpace/NuclearProjection.lean` and `PaperLib/Optimization/Conic/HardMargin.lean` under standard Lean axioms.

Six discrepancies in `arXiv:2308.16898v3` (Assumption A derivative negativity, Lemma 4 spectral-norm factorized Lipschitz scaling, Definitions 2 & 4 / Lemmas 5 & 16 empty support-neighbor sets, Theorem 2 rank-constrained feasibility for $m < d$, Lemma 11 missing factor $\mu$, and Corollary 2 rank-constrained Frobenius non-uniqueness for $m < d$) are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes` and `Papers/arxiv_2308_16898/MultiTokenAndErrata.lean`.

---

## Section-to-Module Mapping

| Paper Section | Compiled Paper Items | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| **Section 2**: Preliminaries, Softmax Attention, Token Scores & Attention SVMs | Section 2, Definition 1 (Token Score), ERM, GD, Regularization Path, `(Att-SVM)`, `(KQ-SVM)`, and `(Att-SVM_*)` formulations | `Papers/arxiv_2308_16898/Defs.lean` | `softmaxVec`, `attnLogits`, `attnProbs`, `attnOutput`, `selfAttnQuery`, `empRiskW`, `empRiskKQ`, `gdIterateW`, `gdIterateKQ`, `IsRegPathW`, `IsRegPathKQ`, `tokenScore`, `IsOptimalToken`, `IsUniqueOptimalToken`, `SeparatesTokens`, `IsAttSVM`, `IsKQSVM`, `IsAttSVMStar` |
| **Section 2 & Appendix A**: Overparameterized Separability & Low-Rank SVM Structure | Theorem 1, Lemma 1, Lemma 3 (`sections/inductive_bias.tex:39`), Theorem 6, Lemma 7, Claims 1–2 | `Papers/arxiv_2308_16898/Separability.lean` | `rank_fromRows_eq_add_of_orthProj`, `exists_sepFeatureMatrix_full_rank_selfAttn`, `exists_sepFeatureMatrix_full_rank_crossAttn`, `ae_gaussian_isAttSVM_crossAttn`, `ae_gaussian_isAttSVM_selfAttn`, `ae_gaussian_isNormRankSVM_crossAttn`, `ae_gaussian_isNormRankSVM_selfAttn`, `IsAttSVM.rows_mem_span`, `IsAttSVM.rank_le`, `IsAttSVMStar.rank_le`, `IsKQSVM.rank_le`, `isAttSVMStar_convex_eq_of_nonempty`, `isAttSVMStar_eq_convex_of_le` |
| **Section 3, Section 5.4, Section 7 & Appendix D**: Implicit Bias & Local/Global Regularization Paths | Assumption A, Lemma 2, Theorem 2, Definition 3, Lemma 5, Theorem 7, Definition 4, Lemma 15, Definition 5, Lemma 16, Assumption E, Theorem 9, Corollary 1, Corollary 2 | `Papers/arxiv_2308_16898/Defs.lean`, `RegPathBasics.lean`, `RegularizationPath.lean` | `empRiskW_gt_optRisk`, `tendsto_empRiskW_smul_atTop`, `isConicSeqRegPath_nuclearNorm_iff_kq`, `isRegPathKQ_iff_isConicRegPath_nuclearNorm`, `mem_separatingCone_of_locallyOptimal`, `notMem_separatingCone_of_not_locallyOptimal`, `mem_seqSeparatingCone_of_locallyOptimal`, `local_reg_path_seq`, `local_reg_path_single`, `cor_gm`, `cor_global_reg_path`, `cor_global_reg_path_of_le`, `thm_global_reg_path_W`, `thm_global_reg_path_KQ`, `thm_global_reg_path_KQ_of_min_le` |
| **Section 4.1 & Appendix C.1–C.2**: Softmax Jacobian, Risk Gradients, Smoothness & Descent | Lemma 4, Lemma 8, Lemma 9 | `Papers/arxiv_2308_16898/GradientSmoothness.lean` | `softmaxJacobian`, `softmaxJacobian_frobenius_norm_le_one`, `norm_softmaxVec_sub_le`, `norm_softmaxJacobian_sub_le`, `gradient_empRiskW`, `gradient_empRiskKQ_left`, `gradient_empRiskKQ_right`, `lipConstW`, `norm_gradient_empRiskW_sub_le`, `norm_gradient_empRiskKQ_left_sub_le`, `norm_gradient_empRiskKQ_right_sub_le`, `lem_q_reduce`, `empRiskW_gdIterateW_step`, `tendsto_gradient_gdIterateW_zero` |
| **Section 4 & Appendix C.3**: Global Convergence of Gradient Descent | Assumption B, Theorem 3, Assumption C, Theorem 4, Lemma 10, Lemma 11, Lemma 12, Appendix Theorem 8 | `Papers/arxiv_2308_16898/GlobalConvergence.lean`, `GlobalGDConvergence.lean` | `inner_gradient_empRiskW_svm_neg`, `gradient_empRiskW_ne_zero`, `tendsto_norm_gdIterateW_atTop`, `thm_diverg_norm_w`, `lem_glocal_cond`, `lem_glocal_corr`, `gdIterateWFromZero`, `thm_global_gd_no_stationary_main`, `thm_global_gd_conv_main`, `thm_global_gd_no_stationary`, `thm_global_gd_conv_app`, `thm_global_gd_cone_invariant` |
| **Section 5.1–5.2 & Appendix C.4**: Local Convergence of GD & Overparameterization Conjecture | Definition 2, Theorem 5, Assumption D, Conjecture (`sections/overparam.tex:34`), Lemma 13, Lemma 14 | `Papers/arxiv_2308_16898/Defs.lean`, `LocalConeBounds.lean`, `LocalConvergence.lean` | `IsLocallyOptimalIndices`, `AllOptNeighborAssumption`, `OverparamGlobalConvergenceConjecture`, `localConeMu`, `lem_local_cond`, `lem_local_corr`, `thm_local_gd` |
| **Section 6**: Nonlinear Prediction Heads, Multi-Token Selection, Formalization notes & Non-Vacuity | Generalized `(Gen-SVM)` formulation, Lemma 6 (multi-token selection) | `Papers/arxiv_2308_16898/Defs.lean`, `MultiTokenAndErrata.lean` | `IsGenSVM`, `quadHead`, `directSimplexObj`, `multitoken_selection_card_bounds`, `multitoken_selection_existsUnique_card_bounds`, `counterexample_*` (incl. `counterexample_seqAttSVM_frobenius_nonunique_rank_one`), `joint_nonvacuity_global_and_local_gd`, `joint_nonvacuity_multitoken` |
| **Section 7**: Sequential and Causal Attention Extensions | Sequential `(SAtt-SVM)` and Causal `(CAtt-SVM)` formulations | `Papers/arxiv_2308_16898/Defs.lean`, `RegularizationPath.lean` | `maskedSoftmaxVec`, `causalSoftmaxVec`, `seqEmpRiskW`, `seqEmpRiskKQ`, `causalEmpRiskW`, `IsSeqAttSVM`, `IsCausalAttSVM` |

---

## Highlighted Mathematical Results

1. **Overparameterized Separability and Low-Rank SVM Structure (`Separability.lean`)**:
   Whenever $d \ge \max(T - 1, n)$, for almost every dataset under i.i.d. Gaussian perturbation (and Lebesgue measure), in both cross-attention and self-attention ($z_i = x_{i1}$), every choice of target token indices $\alpha = (\alpha_i)_{i=1}^n$ is hard-margin separable (`ae_gaussian_isAttSVM_crossAttn`, `ae_gaussian_isAttSVM_selfAttn`, `ae_gaussian_isNormRankSVM_crossAttn`). Moreover, every solution $W^{\mathrm{mm}}$ of `(Att-SVM)` or $W^{\mathrm{mm}}_\star$ of `(Att-SVM_*)` has row space contained in $\mathrm{span}\{z_1, \dots, z_n\}$ and hence $\mathrm{rank}(W) \le \min(n, d)$ (`IsAttSVM.rank_le`, `IsAttSVMStar.rank_le`).

2. **Frobenius vs. Nuclear-Norm Implicit Bias of Regularization Paths (`RegPathBasics.lean`, `RegularizationPath.lean`)**:
   Through the Burer–Monteiro factorization equivalence (`isRegPathKQ_iff_isConicRegPath_nuclearNorm`) and the general sequence-to-sequence local regularization path theorem (`local_reg_path_seq`, Theorem 9), the normalized $\ell_2$-constrained path $\bar{W}_R / R$ converges to $W^{\mathrm{mm}} / \|W^{\mathrm{mm}}\|_F$ (`thm_global_reg_path_W`), while the factorized path $\bar{K}_R \bar{Q}_R^\top / R$ converges in Hausdorff distance to the normalized nuclear-norm `(Att-SVM_*)` solution set (`thm_global_reg_path_KQ`, `thm_global_reg_path_KQ_of_min_le`).

3. **Global and Local Convergence of Gradient Descent (`GlobalConvergence.lean`, `GlobalGDConvergence.lean`, `LocalConeBounds.lean`, `LocalConvergence.lean`)**:
   - Under Assumption B (all non-optimal tokens are support vectors of `(Att-SVM)`, or all non-optimal tokens share equal scores), $\mathcal{L}(W)$ has no finite stationary points and gradient descent iterates satisfy $\|W(k)\|_F \to \infty$ (`thm_diverg_norm_w`, Theorem 3).
   - Under Assumption C (a separating initial gradient at $W = 0$), two-stage gradient descent from zero initialization has no stationary points in the global separating cone, remains inside the cone under the cone-invariance margin condition (Appendix Theorem 8, condition (50)), and converges directionally to $W^{\mathrm{mm}} / \|W^{\mathrm{mm}}\|_F$ (`thm_global_gd_no_stationary_main`, `thm_global_gd_conv_main`, `thm_global_gd_cone_invariant`, Theorem 4 & Appendix Theorem 8).
   - Around any locally optimal direction $W^{\mathrm{mm},\alpha}$ (Definition 2), there exists a correlation cone $\mathcal{C}_{\mu, R}(W^{\mathrm{mm},\alpha})$ containing no stationary points that is invariant under gradient descent and on which $\|W(k)\|_F \to \infty$ and $W(k) / \|W(k)\|_F \to W^{\mathrm{mm},\alpha} / \|W^{\mathrm{mm},\alpha}\|_F$ (`thm_local_gd`, Theorem 5).

4. **Multi-Token Selection under Concave Quadratic Heads (`MultiTokenAndErrata.lean`)**:
   For orthonormal tokens with non-increasing linear scores $\gamma = X v$, quadratic head $h(x) = v^\top x - \lambda \|x\|_2^2$, and $\gamma_1 - \gamma_2 < \lambda < \frac{\tau}{2}(\gamma_\tau - \gamma_{\tau+1})$ ($\tau \ge 2$), the unique minimizer $s^\star$ over the probability simplex has between $2$ and $\tau$ nonzero entries (`multitoken_selection_existsUnique_card_bounds`, Lemma 6).
