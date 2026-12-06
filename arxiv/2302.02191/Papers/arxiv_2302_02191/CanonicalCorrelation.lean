module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar M. Sleem, Mohamed Salah Ibrahim,
   Akshay Malhotra, Mihaela Beluri, and Philip Pietraski, "Unsupervised Learning for
   Pilot-free Transmission in 3GPP MIMO Systems", arXiv:2302.02191 (v1),
   https://arxiv.org/abs/2302.02191. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2302_02191.SystemModel

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Canonical Correlation Analysis for Pilot-Free MIMO Signal Recovery

This module formalizes the two-view canonical correlation analysis (CCA) signal model, the
maximum-variance (MAXVAR) CCA optimization problem, full column rank properties of data views and
effective channel matrices, noiseless recovery of the repeated common layer signal up to a complex
scaling factor, vicinity combiner recovery, invariance of noiseless MAXVAR CCA optimality under
positive per-layer power allocation, and concrete non-degenerate $8 \times 2$ 3GPP MIMO witnesses
from `arXiv:2302.02191v1`.

For layer $\ell \in \{1, \dots, L\}$, repeating a length-$\bar{N}$ data vector
$\mathbf{x}_{\mathrm{c}\ell} \in \mathbb{C}^{\bar{N}}$ across two time-bandwidth coherence blocks
produces two received views $\mathbf{Y}_\ell^{(i)} \in \mathbb{C}^{N_{\mathrm{r}} \times \bar{N}}$
($i \in \{1, 2\}$):
$$\mathbf{Y}_\ell^{(i)} = \bar{\mathbf{h}}_\ell^{(i)} \mathbf{x}_{\mathrm{c}\ell}^\top
  + \sum_{j \neq \ell} \bar{\mathbf{h}}_j^{(i)} \mathbf{x}_{ij}^\top
  + \overline{\mathbf{W}}_\ell^{(i)}
  = \overline{\mathbf{H}}_i \mathbf{X}_{i\ell}^\top + \overline{\mathbf{W}}_\ell^{(i)},$$
where $\mathbf{X}_{i\ell} \in \mathbb{C}^{\bar{N} \times L}$ has $\mathbf{x}_{\mathrm{c}\ell}$ as
its $\ell$-th column and the interfering layer signals $\mathbf{x}_{ij}$ ($j \neq \ell$) as its
remaining columns. The MAXVAR CCA formulation seeks a unit-norm canonical signal
$\mathbf{g}_\ell \in \mathbb{C}^{\bar{N}}$ ($\|\mathbf{g}_\ell\|_2^2 = 1$) and spatial combiners
$\mathbf{q}_{1\ell}, \mathbf{q}_{2\ell} \in \mathbb{C}^{N_{\mathrm{r}}}$ minimizing
$$\sum_{i=1}^{2} \|\mathbf{Y}_\ell^{(i)\top} \mathbf{q}_{i\ell} - \mathbf{g}_\ell\|_2^2.$$

## Main declarations

* `Papers.arxiv_2302_02191.ccaViewDataMatrix`: the $\bar{N} \times L$ view symbol matrix
  $\mathbf{X}_{i\ell}$ whose $\ell$-th column is the repeated common signal
  $\mathbf{x}_{\mathrm{c}\ell}$ and whose columns $j \neq \ell$ are the interfering layer signals
  $\mathbf{x}_{ij}$.
* `Papers.arxiv_2302_02191.ccaViewDataMatrix_def`,
  `Papers.arxiv_2302_02191.ccaViewDataMatrix_apply_self`,
  `Papers.arxiv_2302_02191.ccaViewDataMatrix_apply_ne`,
  `Papers.arxiv_2302_02191.ccaViewDataMatrix_col_self`,
  `Papers.arxiv_2302_02191.ccaViewDataMatrix_col_ne`,
  `Papers.arxiv_2302_02191.ccaViewDataMatrix_mulVec_single_self`: entry, column, and standard-basis
  multiplication identities for `ccaViewDataMatrix`.
* `Papers.arxiv_2302_02191.ccaViewSignal`: the $N_{\mathrm{r}} \times \bar{N}$ received view signal
  matrix $\mathbf{Y}_\ell^{(i)}$.
* `Papers.arxiv_2302_02191.ccaViewSignal_def`,
  `Papers.arxiv_2302_02191.ccaViewSignal_eq_mul_transpose`,
  `Papers.arxiv_2302_02191.ccaViewSignal_noiseless_eq_mul_transpose`,
  `Papers.arxiv_2302_02191.ccaViewSignal_noiseless_transpose_mulVec`: matrix factorization and
  combiner projection identities for `ccaViewSignal`.
* `Papers.arxiv_2302_02191.maxvarObjective`: the two-view MAXVAR CCA objective
  $\sum_{i=1}^2 \|\mathbf{Y}_i^\top \mathbf{q}_i - \mathbf{g}\|_2^2$.
* `Papers.arxiv_2302_02191.maxvarObjective_def`,
  `Papers.arxiv_2302_02191.maxvarObjective_nonneg`,
  `Papers.arxiv_2302_02191.maxvarObjective_eq_zero_iff`: nonnegativity and zero-loss
  characterization of `maxvarObjective`.
* `Papers.arxiv_2302_02191.IsMaxvarOptimal`: global optimality predicate for the unit-norm
  constrained MAXVAR CCA problem.
* `Papers.arxiv_2302_02191.isMaxvarOptimal_iff`,
  `Papers.arxiv_2302_02191.isMaxvarOptimal_of_eq_zero`,
  `Papers.arxiv_2302_02191.maxvarObjective_eq_zero_of_isMaxvarOptimal`: zero-objective optimality
  criteria for `IsMaxvarOptimal`.
* `Papers.arxiv_2302_02191.HasFullColumnRank`: full column rank ($\mathbb{C}$-linear independence
  of columns) of an $m \times n$ complex matrix.
* `Papers.arxiv_2302_02191.hasFullColumnRank_iff`,
  `Papers.arxiv_2302_02191.hasFullColumnRank_iff_injective_mulVec`,
  `Papers.arxiv_2302_02191.col_ne_zero_of_hasFullColumnRank`,
  `Papers.arxiv_2302_02191.le_of_hasFullColumnRank`,
  `Papers.arxiv_2302_02191.surjective_transpose_mulVec_of_hasFullColumnRank`,
  `Papers.arxiv_2302_02191.hasFullColumnRank_of_pairwise_orthogonal_cols`: injectivity, dimension
  bound $n \le m$, transpose surjectivity, and pairwise-orthogonality criteria for
  `HasFullColumnRank`.
* `Papers.arxiv_2302_02191.noiseless_maxvar_optimal_smul_commonSignal`,
  `Papers.arxiv_2302_02191.exists_noiseless_maxvar_optimal_commonSignal`: under the verbatim
  full-column-rank hypotheses on $\mathbf{X}_{i\ell}$ and $\overline{\mathbf{H}}_i$ ($i = 1, 2$),
  any unit-norm scalar multiple $\gamma_\ell \mathbf{x}_{\mathrm{c}\ell}$ achieves zero MAXVAR
  objective and is globally optimal, and such a nonzero scalar $\gamma_\ell \in \mathbb{C}$ always
  exists.
* `Papers.arxiv_2302_02191.noiseless_maxvar_unique_up_to_phase`: under the additional cross-view
  subspace intersection condition
  $\mathrm{col}(\mathbf{X}_{1\ell}) \cap \mathrm{col}(\mathbf{X}_{2\ell}) =
  \mathrm{span}(\mathbf{x}_{\mathrm{c}\ell})$, every noiseless MAXVAR optimal target
  $\mathbf{g}_\ell^\star$ is of the form $\gamma_\ell \mathbf{x}_{\mathrm{c}\ell}$ with
  $|\gamma_\ell|^2 \|\mathbf{x}_{\mathrm{c}\ell}\|_2^2 = 1$.
* `Papers.arxiv_2302_02191.vicinity_combiner_recovers_layer_signal`: a combiner $\mathbf{q}_{i\ell}$
  satisfying $\overline{\mathbf{H}}_i^\top \mathbf{q}_{i\ell} = \gamma_\ell \mathbf{e}_\ell$
  recovers the $\ell$-th layer transmitted symbols across all resource elements in its coherence
  vicinity.
* `Papers.arxiv_2302_02191.hasFullColumnRank_dlWeightedEffectiveChannelMatrix`,
  `Papers.arxiv_2302_02191.noiseless_maxvar_invariant_under_layer_power`: positive layer power
  weights preserve full column rank of the effective channel matrix and leave noiseless MAXVAR CCA
  optimal target signals invariant (independent of interference power and SIR).
* `Papers.arxiv_2302_02191.twoLayer3gppPrecoder`,
  `Papers.arxiv_2302_02191.isUnitNormPrecoder_twoLayer3gppPrecoder`,
  `Papers.arxiv_2302_02191.twoLayer3gppChannel`,
  `Papers.arxiv_2302_02191.dlEffectiveChannelMatrix_twoLayer3gpp`,
  `Papers.arxiv_2302_02191.hasFullColumnRank_dlEffectiveChannelMatrix_twoLayer3gpp`,
  `Papers.arxiv_2302_02191.intended_domain_joint_inhabitation_3gpp`,
  `Papers.arxiv_2302_02191.noiseless_maxvar_not_unique_without_joint_independence`: concrete
  $8 \times 2$ 3GPP MIMO ($N_{\mathrm{t}} = 8$, $N_{\mathrm{r}} = 2$, $L = 2$, $\bar{N} = 4$) joint
  inhabitation witness and counterexample showing that individual full column rank of
  $\mathbf{X}_{1\ell}$ and $\mathbf{X}_{2\ell}$ with $\mathbf{X}_1 \neq \mathbf{X}_2$ does not by
  itself force uniqueness up to scalar phase without cross-view subspace disjointness.

## Source correspondence

* Section III, Equation (2) (lines 128–131 and 142 of `ICC2023.tex`):
  `Papers.arxiv_2302_02191.ccaViewDataMatrix`, `Papers.arxiv_2302_02191.ccaViewSignal`,
  `Papers.arxiv_2302_02191.ccaViewSignal_eq_mul_transpose`,
  `Papers.arxiv_2302_02191.ccaViewSignal_noiseless_eq_mul_transpose`,
  `Papers.arxiv_2302_02191.ccaViewSignal_noiseless_transpose_mulVec`.
* Section III, Equation (3) (lines 135–140 of `ICC2023.tex`):
  `Papers.arxiv_2302_02191.maxvarObjective`,
  `Papers.arxiv_2302_02191.maxvarObjective_eq_zero_iff`,
  `Papers.arxiv_2302_02191.IsMaxvarOptimal`,
  `Papers.arxiv_2302_02191.isMaxvarOptimal_of_eq_zero`,
  `Papers.arxiv_2302_02191.maxvarObjective_eq_zero_of_isMaxvarOptimal`.
* Section III, Theorem 1 (lines 143–148 of `ICC2023.tex`):
  `Papers.arxiv_2302_02191.noiseless_maxvar_optimal_smul_commonSignal`,
  `Papers.arxiv_2302_02191.exists_noiseless_maxvar_optimal_commonSignal`,
  `Papers.arxiv_2302_02191.noiseless_maxvar_unique_up_to_phase`,
  `Papers.arxiv_2302_02191.intended_domain_joint_inhabitation_3gpp`,
  `Papers.arxiv_2302_02191.noiseless_maxvar_not_unique_without_joint_independence`.
* Section III, Remark 1 (lines 149–151 of `ICC2023.tex`):
  `Papers.arxiv_2302_02191.HasFullColumnRank`, `Papers.arxiv_2302_02191.le_of_hasFullColumnRank`,
  `Papers.arxiv_2302_02191.hasFullColumnRank_of_pairwise_orthogonal_cols`.
* Section III-B (lines 165–171 of `ICC2023.tex`):
  `Papers.arxiv_2302_02191.vicinity_combiner_recovers_layer_signal`.
* Section IV (lines 194 and 214–225 of `ICC2023.tex`):
  `Papers.arxiv_2302_02191.hasFullColumnRank_dlWeightedEffectiveChannelMatrix`,
  `Papers.arxiv_2302_02191.noiseless_maxvar_invariant_under_layer_power`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2302_02191

/-! ### Two-view CCA data matrix and received signal model -/

/-- The $\bar{N} \times L$ view symbol matrix $\mathbf{X}_{i\ell}$ for target layer $\ell$, whose
$\ell$-th column is the repeated common signal
$\mathbf{x}_{\mathrm{c}\ell} \in \mathbb{C}^{\bar{N}}$ and whose $j$-th column ($j \neq \ell$) is
the interfering signal $\mathbf{x}_{ij} \in \mathbb{C}^{\bar{N}}$ of layer $j$ in view $i$. -/
@[nolint defsWithUnderscore]
def ccaViewDataMatrix {nView nLayers : ℕ} (l : Fin nLayers)
    (xCommon : Fin nView → ℂ) (xInterf : Fin nLayers → Fin nView → ℂ) :
    Matrix (Fin nView) (Fin nLayers) ℂ :=
  Matrix.of fun k j ↦ if j = l then xCommon k else xInterf j k

/-- Definitional expansion of `ccaViewDataMatrix`. -/
theorem ccaViewDataMatrix_def {nView nLayers : ℕ} (l : Fin nLayers)
    (xCommon : Fin nView → ℂ) (xInterf : Fin nLayers → Fin nView → ℂ) :
    ccaViewDataMatrix l xCommon xInterf =
      Matrix.of fun k j ↦ if j = l then xCommon k else xInterf j k := by
  rfl

/-- Evaluating `ccaViewDataMatrix` at the target layer column $\ell$ yields the common
signal entry `xCommon k`. -/
@[simp, grind =]
theorem ccaViewDataMatrix_apply_self {nView nLayers : ℕ} (l : Fin nLayers)
    (xCommon : Fin nView → ℂ) (xInterf : Fin nLayers → Fin nView → ℂ) (k : Fin nView) :
    ccaViewDataMatrix l xCommon xInterf k l = xCommon k := by
  simp [ccaViewDataMatrix]

/-- Evaluating `ccaViewDataMatrix` at an interfering layer column $j \neq \ell$ yields the
interfering signal entry `xInterf j k`. -/
@[simp, grind =]
theorem ccaViewDataMatrix_apply_ne {nView nLayers : ℕ} (l : Fin nLayers)
    (xCommon : Fin nView → ℂ) (xInterf : Fin nLayers → Fin nView → ℂ)
    (k : Fin nView) {j : Fin nLayers} (hj : j ≠ l) :
    ccaViewDataMatrix l xCommon xInterf k j = xInterf j k := by
  simp [ccaViewDataMatrix, hj]

/-- The $\ell$-th column of `ccaViewDataMatrix` is the common signal vector `xCommon`. -/
@[simp, grind =]
theorem ccaViewDataMatrix_col_self {nView nLayers : ℕ} (l : Fin nLayers)
    (xCommon : Fin nView → ℂ) (xInterf : Fin nLayers → Fin nView → ℂ) :
    (ccaViewDataMatrix l xCommon xInterf).transpose l = xCommon := by
  ext k
  simp

/-- For $j \neq \ell$, the $j$-th column of `ccaViewDataMatrix` is the interfering signal
vector `xInterf j`. -/
@[simp, grind =]
theorem ccaViewDataMatrix_col_ne {nView nLayers : ℕ} (l : Fin nLayers)
    (xCommon : Fin nView → ℂ) (xInterf : Fin nLayers → Fin nView → ℂ)
    {j : Fin nLayers} (hj : j ≠ l) :
    (ccaViewDataMatrix l xCommon xInterf).transpose j = xInterf j := by
  ext k
  simp [hj]

private theorem mulVec_single_eq_smul_col {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) (l : Fin n) (γ : ℂ) :
    M *ᵥ Pi.single l γ = fun k ↦ γ * M k l := by
  ext k
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single l]
  · simp [mul_comm]
  · intro j _ hjl
    simp [Pi.single_eq_of_ne hjl]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

/-- Multiplying `ccaViewDataMatrix` by a vector supported on coordinate $\ell$ extracts the
scaled common signal $\gamma \mathbf{x}_{\mathrm{c}\ell}$. -/
@[grind =]
theorem ccaViewDataMatrix_mulVec_single_self {nView nLayers : ℕ} (l : Fin nLayers)
    (xCommon : Fin nView → ℂ) (xInterf : Fin nLayers → Fin nView → ℂ) (γ : ℂ) :
    ccaViewDataMatrix l xCommon xInterf *ᵥ Pi.single l γ = γ • xCommon := by
  rw [mulVec_single_eq_smul_col]
  ext k
  simp

/-- The received baseband view matrix
$\mathbf{Y}_\ell^{(i)} \in \mathbb{C}^{N_{\mathrm{r}} \times \bar{N}}$ for target layer $\ell$:
$$\mathbf{Y}_\ell^{(i)} = \bar{\mathbf{h}}_\ell^{(i)} \mathbf{x}_{\mathrm{c}\ell}^\top
  + \sum_{j \neq \ell} \bar{\mathbf{h}}_j^{(i)} \mathbf{x}_{ij}^\top
  + \overline{\mathbf{W}}_\ell^{(i)}.$$ -/
@[nolint defsWithUnderscore]
def ccaViewSignal {nRx nView nLayers : ℕ}
    (HBar : Matrix (Fin nRx) (Fin nLayers) ℂ) (l : Fin nLayers)
    (xCommon : Fin nView → ℂ) (xInterf : Fin nLayers → Fin nView → ℂ)
    (W : Matrix (Fin nRx) (Fin nView) ℂ) :
    Matrix (Fin nRx) (Fin nView) ℂ :=
  Matrix.vecMulVec (HBar.transpose l) xCommon +
    (∑ j ∈ Finset.univ.erase l, Matrix.vecMulVec (HBar.transpose j) (xInterf j)) + W

/-- Definitional expansion of `ccaViewSignal`. -/
theorem ccaViewSignal_def {nRx nView nLayers : ℕ}
    (HBar : Matrix (Fin nRx) (Fin nLayers) ℂ) (l : Fin nLayers)
    (xCommon : Fin nView → ℂ) (xInterf : Fin nLayers → Fin nView → ℂ)
    (W : Matrix (Fin nRx) (Fin nView) ℂ) :
    ccaViewSignal HBar l xCommon xInterf W =
      Matrix.vecMulVec (HBar.transpose l) xCommon +
        (∑ j ∈ Finset.univ.erase l, Matrix.vecMulVec (HBar.transpose j) (xInterf j)) + W := by
  rfl

/-- The received view signal matrix factors as
$\mathbf{Y}_\ell^{(i)} = \overline{\mathbf{H}}_i \mathbf{X}_{i\ell}^\top
+ \overline{\mathbf{W}}_\ell^{(i)}$. -/
theorem ccaViewSignal_eq_mul_transpose {nRx nView nLayers : ℕ}
    (HBar : Matrix (Fin nRx) (Fin nLayers) ℂ) (l : Fin nLayers)
    (xCommon : Fin nView → ℂ) (xInterf : Fin nLayers → Fin nView → ℂ)
    (W : Matrix (Fin nRx) (Fin nView) ℂ) :
    ccaViewSignal HBar l xCommon xInterf W =
      HBar * (ccaViewDataMatrix l xCommon xInterf).transpose + W := by
  unfold ccaViewSignal
  congr 1
  ext r k
  rw [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)]
  congr 1
  · simp [Matrix.vecMulVec_apply]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjl : j ≠ l := Finset.ne_of_mem_erase hj
    simp [Matrix.vecMulVec_apply, hjl]

/-- In the noiseless case ($\overline{\mathbf{W}}_\ell^{(i)} = 0$), the received view signal equals
the matrix product $\overline{\mathbf{H}}_i \mathbf{X}_{i\ell}^\top$. -/
theorem ccaViewSignal_noiseless_eq_mul_transpose {nRx nView nLayers : ℕ}
    (HBar : Matrix (Fin nRx) (Fin nLayers) ℂ) (l : Fin nLayers)
    (xCommon : Fin nView → ℂ) (xInterf : Fin nLayers → Fin nView → ℂ) :
    ccaViewSignal HBar l xCommon xInterf 0 =
      HBar * (ccaViewDataMatrix l xCommon xInterf).transpose := by
  rw [ccaViewSignal_eq_mul_transpose, add_zero]

/-- Applying a spatial combiner $\mathbf{q} \in \mathbb{C}^{N_{\mathrm{r}}}$ to the transpose of a
noiseless view matrix gives
$\mathbf{Y}_\ell^{(i)\top} \mathbf{q} = \mathbf{X}_{i\ell} (\overline{\mathbf{H}}_i^\top
\mathbf{q})$. -/
theorem ccaViewSignal_noiseless_transpose_mulVec {nRx nView nLayers : ℕ}
    (HBar : Matrix (Fin nRx) (Fin nLayers) ℂ) (l : Fin nLayers)
    (xCommon : Fin nView → ℂ) (xInterf : Fin nLayers → Fin nView → ℂ)
    (q : Fin nRx → ℂ) :
    (ccaViewSignal HBar l xCommon xInterf 0).transpose *ᵥ q =
      ccaViewDataMatrix l xCommon xInterf *ᵥ (HBar.transpose *ᵥ q) := by
  rw [ccaViewSignal_noiseless_eq_mul_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mulVec_mulVec]

/-! ### MAXVAR CCA optimization problem -/

/-- The two-view MAXVAR CCA objective function
$$\sum_{i=1}^{2} \|\mathbf{Y}_i^\top \mathbf{q}_i - \mathbf{g}\|_2^2$$
for view matrices $\mathbf{Y}_1, \mathbf{Y}_2 \in \mathbb{C}^{N_{\mathrm{r}} \times \bar{N}}$,
target canonical vector $\mathbf{g} \in \mathbb{C}^{\bar{N}}$, and spatial combiners
$\mathbf{q}_1, \mathbf{q}_2 \in \mathbb{C}^{N_{\mathrm{r}}}$. -/
@[nolint defsWithUnderscore]
def maxvarObjective {nRx nView : ℕ}
    (Y₁ Y₂ : Matrix (Fin nRx) (Fin nView) ℂ)
    (g : Fin nView → ℂ) (q₁ q₂ : Fin nRx → ℂ) : ℝ :=
  vecNormSq (Y₁.transpose *ᵥ q₁ - g) + vecNormSq (Y₂.transpose *ᵥ q₂ - g)

/-- Definitional expansion of `maxvarObjective`. -/
theorem maxvarObjective_def {nRx nView : ℕ}
    (Y₁ Y₂ : Matrix (Fin nRx) (Fin nView) ℂ)
    (g : Fin nView → ℂ) (q₁ q₂ : Fin nRx → ℂ) :
    maxvarObjective Y₁ Y₂ g q₁ q₂ =
      vecNormSq (Y₁.transpose *ᵥ q₁ - g) + vecNormSq (Y₂.transpose *ᵥ q₂ - g) := by
  rfl

/-- The MAXVAR CCA objective function is always nonnegative. -/
theorem maxvarObjective_nonneg {nRx nView : ℕ}
    (Y₁ Y₂ : Matrix (Fin nRx) (Fin nView) ℂ)
    (g : Fin nView → ℂ) (q₁ q₂ : Fin nRx → ℂ) :
    0 ≤ maxvarObjective Y₁ Y₂ g q₁ q₂ :=
  add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)

/-- The MAXVAR CCA objective vanishes if and only if both combined views match the canonical signal
$\mathbf{g}$ exactly ($\mathbf{Y}_1^\top \mathbf{q}_1 = \mathbf{g}$ and
$\mathbf{Y}_2^\top \mathbf{q}_2 = \mathbf{g}$). -/
@[grind =]
theorem maxvarObjective_eq_zero_iff {nRx nView : ℕ}
    (Y₁ Y₂ : Matrix (Fin nRx) (Fin nView) ℂ)
    (g : Fin nView → ℂ) (q₁ q₂ : Fin nRx → ℂ) :
    maxvarObjective Y₁ Y₂ g q₁ q₂ = 0 ↔
      Y₁.transpose *ᵥ q₁ = g ∧ Y₂.transpose *ᵥ q₂ = g := by
  rw [maxvarObjective_def,
    add_eq_zero_iff_of_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _),
    vecNormSq_eq_zero_iff, vecNormSq_eq_zero_iff, sub_eq_zero, sub_eq_zero]

/-- A triple $(\mathbf{g}, \mathbf{q}_1, \mathbf{q}_2)$ is a global optimum of the two-view MAXVAR
CCA optimization problem if $\|\mathbf{g}\|_2^2 = 1$ and $(\mathbf{g}, \mathbf{q}_1, \mathbf{q}_2)$
minimizes `maxvarObjective` among all unit-norm candidates $\|\mathbf{g}'\|_2^2 = 1$ and
combiners $\mathbf{q}_1', \mathbf{q}_2'$. -/
@[nolint defsWithUnderscore]
def IsMaxvarOptimal {nRx nView : ℕ}
    (Y₁ Y₂ : Matrix (Fin nRx) (Fin nView) ℂ)
    (g : Fin nView → ℂ) (q₁ q₂ : Fin nRx → ℂ) : Prop :=
  vecNormSq g = 1 ∧
    ∀ (g' : Fin nView → ℂ) (q₁' q₂' : Fin nRx → ℂ),
      vecNormSq g' = 1 → maxvarObjective Y₁ Y₂ g q₁ q₂ ≤ maxvarObjective Y₁ Y₂ g' q₁' q₂'

/-- Unfolding characterization of `IsMaxvarOptimal`. -/
@[grind =]
theorem isMaxvarOptimal_iff {nRx nView : ℕ}
    (Y₁ Y₂ : Matrix (Fin nRx) (Fin nView) ℂ)
    (g : Fin nView → ℂ) (q₁ q₂ : Fin nRx → ℂ) :
    IsMaxvarOptimal Y₁ Y₂ g q₁ q₂ ↔
      vecNormSq g = 1 ∧
        ∀ (g' : Fin nView → ℂ) (q₁' q₂' : Fin nRx → ℂ),
          vecNormSq g' = 1 →
            maxvarObjective Y₁ Y₂ g q₁ q₂ ≤ maxvarObjective Y₁ Y₂ g' q₁' q₂' := by
  rfl

/-- Any unit-norm vector $\mathbf{g}$ and combiners $\mathbf{q}_1, \mathbf{q}_2$ achieving zero
MAXVAR objective value form a global optimum of the MAXVAR CCA problem. -/
theorem isMaxvarOptimal_of_eq_zero {nRx nView : ℕ}
    {Y₁ Y₂ : Matrix (Fin nRx) (Fin nView) ℂ}
    {g : Fin nView → ℂ} {q₁ q₂ : Fin nRx → ℂ}
    (hg : vecNormSq g = 1) (hz : maxvarObjective Y₁ Y₂ g q₁ q₂ = 0) :
    IsMaxvarOptimal Y₁ Y₂ g q₁ q₂ := by
  refine ⟨hg, fun g' q₁' q₂' _ ↦ ?_⟩
  rw [hz]
  exact maxvarObjective_nonneg Y₁ Y₂ g' q₁' q₂'

/-- If the MAXVAR CCA problem admits a feasible triple achieving zero objective value, then every
MAXVAR optimal triple $(\mathbf{g}, \mathbf{q}_1, \mathbf{q}_2)$ must also achieve zero objective
value. -/
theorem maxvarObjective_eq_zero_of_isMaxvarOptimal {nRx nView : ℕ}
    {Y₁ Y₂ : Matrix (Fin nRx) (Fin nView) ℂ}
    {g g₀ : Fin nView → ℂ} {q₁ q₂ q₁₀ q₂₀ : Fin nRx → ℂ}
    (hopt : IsMaxvarOptimal Y₁ Y₂ g q₁ q₂)
    (hg₀ : vecNormSq g₀ = 1) (hz₀ : maxvarObjective Y₁ Y₂ g₀ q₁₀ q₂₀ = 0) :
    maxvarObjective Y₁ Y₂ g q₁ q₂ = 0 := by
  have hle : maxvarObjective Y₁ Y₂ g q₁ q₂ ≤ 0 := by
    rw [← hz₀]
    exact hopt.2 g₀ q₁₀ q₂₀ hg₀
  exact le_antisymm hle (maxvarObjective_nonneg Y₁ Y₂ g q₁ q₂)

/-! ### Full column rank matrices, dimension bounds, and orthogonal columns -/

/-- An $m \times n$ complex matrix $\mathbf{M}$ has full column rank if its columns are linearly
independent over $\mathbb{C}$. -/
@[nolint defsWithUnderscore]
def HasFullColumnRank {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  LinearIndependent ℂ M.transpose

/-- Unfolding characterization of `HasFullColumnRank` as $\mathbb{C}$-linear independence of
the columns of $\mathbf{M}$. -/
@[simp, grind =]
theorem hasFullColumnRank_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    HasFullColumnRank M ↔ LinearIndependent ℂ M.transpose := by
  rfl

private theorem mulVec_eq_sum_smul_transpose {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) :
    M *ᵥ v = ∑ j : Fin n, v j • M.transpose j := by
  ext r
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- A complex matrix $\mathbf{M}$ has full column rank if and only if the matrix-vector
multiplication map $v \mapsto \mathbf{M} v$ is injective. -/
theorem hasFullColumnRank_iff_injective_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    HasFullColumnRank M ↔ Function.Injective M.mulVec := by
  refine (hasFullColumnRank_iff M).trans ((Fintype.linearIndependent_iff (R := ℂ)).trans ?_)
  constructor
  · intro hlin u v huv
    have hsub : ∑ j : Fin n, (u - v) j • M.transpose j = 0 := by
      rw [← mulVec_eq_sum_smul_transpose, Matrix.mulVec_sub, huv, sub_self]
    ext j
    exact sub_eq_zero.mp (hlin (u - v) hsub j)
  · intro hinj g hg j
    have hmul : M *ᵥ g = M *ᵥ 0 := by
      rw [mulVec_eq_sum_smul_transpose, hg, Matrix.mulVec_zero]
    exact congr_fun (hinj hmul) j

/-- Every column of a full-column-rank matrix is nonzero. -/
theorem col_ne_zero_of_hasFullColumnRank {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ}
    (hM : HasFullColumnRank M) (j : Fin n) :
    M.transpose j ≠ 0 :=
  hM.ne_zero j

/-- If an $m \times n$ complex matrix $\mathbf{M}$ has full column rank, then the number of rows is
at least the number of columns ($n \le m$). -/
theorem le_of_hasFullColumnRank {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ}
    (hM : HasFullColumnRank M) :
    n ≤ m := by
  have hcard := hM.fintype_card_le_finrank
  simpa [Module.finrank_pi] using hcard

private theorem dotProduct_star_self_eq_vecNormSq {m : ℕ} (u : Fin m → ℂ) :
    dotProduct u (star u) = (vecNormSq u : ℂ) := by
  rw [vecNormSq_def, Complex.ofReal_sum, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact Complex.mul_conj (u r)

private theorem map_star_mulVec {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) :
    M.map star *ᵥ v = star (M *ᵥ star v) := by
  ext r
  simp [Matrix.mulVec, dotProduct]

/-- If an $m \times n$ complex matrix $\mathbf{M}$ has full column rank, then left-multiplication by
its transpose $q \mapsto \mathbf{M}^\top q$ is surjective onto $\mathbb{C}^n$. -/
theorem surjective_transpose_mulVec_of_hasFullColumnRank {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℂ} (hM : HasFullColumnRank M) :
    Function.Surjective M.transpose.mulVec := by
  let A : Matrix (Fin n) (Fin n) ℂ := M.transpose * M.map star
  have hinjM : Function.Injective M.mulVec :=
    (hasFullColumnRank_iff_injective_mulVec M).mp hM
  have hinjA : Function.Injective A.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hdot : dotProduct (star v) (A *ᵥ v) = 0 := by
      change dotProduct (star v) (A.mulVecLin v) = 0
      rw [hv, dotProduct_zero]
    have hdot_eq :
        dotProduct (star v) (A *ᵥ v) = (vecNormSq (M *ᵥ star v) : ℂ) := by
      calc
        dotProduct (star v) (A *ᵥ v) =
            dotProduct (star v) (M.transpose *ᵥ (M.map star *ᵥ v)) := by
          rw [← Matrix.mulVec_mulVec]
        _ = dotProduct (Matrix.vecMul (star v) M.transpose) (M.map star *ᵥ v) :=
          Matrix.dotProduct_mulVec (star v) M.transpose (M.map star *ᵥ v)
        _ = dotProduct (M *ᵥ star v) (star (M *ᵥ star v)) := by
          rw [Matrix.vecMul_transpose, map_star_mulVec]
        _ = (vecNormSq (M *ᵥ star v) : ℂ) :=
          dotProduct_star_self_eq_vecNormSq (M *ᵥ star v)
    rw [hdot_eq, Complex.ofReal_eq_zero, vecNormSq_eq_zero_iff] at hdot
    have hstar : star v = 0 := hinjM (by rw [hdot, Matrix.mulVec_zero])
    exact star_eq_zero.mp hstar
  have hsurjA : Function.Surjective A.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinjA
  intro y
  rcases hsurjA y with ⟨v, hv⟩
  refine ⟨M.map star *ᵥ v, ?_⟩
  rw [Matrix.mulVec_mulVec]
  exact hv

/-- If the columns of an $m \times n$ complex matrix $\mathbf{M}$ are all nonzero and pairwise
orthogonal with respect to the standard Hermitian inner product on $\mathbb{C}^m$, then
$\mathbf{M}$ has full column rank. -/
theorem hasFullColumnRank_of_pairwise_orthogonal_cols {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℂ}
    (hne : ∀ j : Fin n, M.transpose j ≠ 0)
    (horth : Pairwise (fun i j : Fin n ↦ ∑ r : Fin m, star (M r i) * M r j = 0)) :
    HasFullColumnRank M := by
  rw [hasFullColumnRank_iff]
  refine (Fintype.linearIndependent_iff (R := ℂ)).mpr fun v hv i ↦ ?_
  have hsum :
      ∑ r : Fin m, star (M r i) * (∑ j : Fin n, v j * M r j) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hr : ∑ j : Fin n, v j * M r j = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hv r
    rw [hr, mul_zero]
  have hswap :
      (∑ r : Fin m, star (M r i) * (∑ j : Fin n, v j * M r j)) =
        ∑ j : Fin n, v j * (∑ r : Fin m, star (M r i) * M r j) := by
    calc
      (∑ r : Fin m, star (M r i) * (∑ j : Fin n, v j * M r j)) =
          ∑ r : Fin m, ∑ j : Fin n, v j * (star (M r i) * M r j) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      _ = ∑ j : Fin n, ∑ r : Fin m, v j * (star (M r i) * M r j) :=
        Finset.sum_comm
      _ = ∑ j : Fin n, v j * (∑ r : Fin m, star (M r i) * M r j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum]
  rw [hswap, Finset.sum_eq_single i] at hsum
  · have hnorm_eq :
        (∑ r : Fin m, star (M r i) * M r i) = (vecNormSq (M.transpose i) : ℂ) := by
      rw [vecNormSq_def, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact (mul_comm _ _).trans (Complex.mul_conj (M r i))
    rw [hnorm_eq] at hsum
    have hnorm_ne : (vecNormSq (M.transpose i) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero, vecNormSq_eq_zero_iff]
      exact hne i
    exact (mul_eq_zero.mp hsum).resolve_right hnorm_ne
  · intro j _ hji
    rw [horth hji.symm, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-! ### Noiseless MAXVAR CCA common-signal recovery and uniqueness up to phase -/

/-- In the noiseless two-view CCA model, if the view data matrices $\mathbf{X}_{1\ell},
\mathbf{X}_{2\ell}$ and effective channel matrices $\overline{\mathbf{H}}_1,
\overline{\mathbf{H}}_2$ all have full column rank, then for every scalar $\gamma \in \mathbb{C}$
satisfying $|\gamma|^2 \|\mathbf{x}_{\mathrm{c}\ell}\|_2^2 = 1$ there exist spatial combiners
$\mathbf{q}_1, \mathbf{q}_2 \in \mathbb{C}^{N_{\mathrm{r}}}$ such that
$(\gamma \mathbf{x}_{\mathrm{c}\ell}, \mathbf{q}_1, \mathbf{q}_2)$ achieves zero MAXVAR objective
value and is globally optimal for the MAXVAR CCA problem. -/
theorem noiseless_maxvar_optimal_smul_commonSignal {nRx nView nLayers : ℕ}
    (HBar₁ HBar₂ : Matrix (Fin nRx) (Fin nLayers) ℂ) (l : Fin nLayers)
    (xCommon : Fin nView → ℂ) (xInterf₁ xInterf₂ : Fin nLayers → Fin nView → ℂ)
    (hX₁ : HasFullColumnRank (ccaViewDataMatrix l xCommon xInterf₁))
    (hX₂ : HasFullColumnRank (ccaViewDataMatrix l xCommon xInterf₂))
    (hH₁ : HasFullColumnRank HBar₁) (hH₂ : HasFullColumnRank HBar₂)
    {γ : ℂ} (hγ : Complex.normSq γ * vecNormSq xCommon = 1) :
    ∃ q₁ q₂ : Fin nRx → ℂ,
      IsMaxvarOptimal
        (ccaViewSignal HBar₁ l xCommon xInterf₁ 0)
        (ccaViewSignal HBar₂ l xCommon xInterf₂ 0)
        (γ • xCommon) q₁ q₂ ∧
      maxvarObjective
        (ccaViewSignal HBar₁ l xCommon xInterf₁ 0)
        (ccaViewSignal HBar₂ l xCommon xInterf₂ 0)
        (γ • xCommon) q₁ q₂ = 0 := by
  rcases surjective_transpose_mulVec_of_hasFullColumnRank hH₁ (Pi.single l γ) with ⟨q₁, hq₁⟩
  rcases surjective_transpose_mulVec_of_hasFullColumnRank hH₂ (Pi.single l γ) with ⟨q₂, hq₂⟩
  have hY₁ :
      (ccaViewSignal HBar₁ l xCommon xInterf₁ 0).transpose *ᵥ q₁ = γ • xCommon := by
    rw [ccaViewSignal_noiseless_transpose_mulVec,
      ← ccaViewDataMatrix_mulVec_single_self l xCommon xInterf₁ γ]
    exact ((hasFullColumnRank_iff_injective_mulVec _).mp hX₁).eq_iff.mpr hq₁
  have hY₂ :
      (ccaViewSignal HBar₂ l xCommon xInterf₂ 0).transpose *ᵥ q₂ = γ • xCommon := by
    rw [ccaViewSignal_noiseless_transpose_mulVec,
      ← ccaViewDataMatrix_mulVec_single_self l xCommon xInterf₂ γ]
    exact ((hasFullColumnRank_iff_injective_mulVec _).mp hX₂).eq_iff.mpr hq₂
  have hz :
      maxvarObjective
        (ccaViewSignal HBar₁ l xCommon xInterf₁ 0)
        (ccaViewSignal HBar₂ l xCommon xInterf₂ 0)
        (γ • xCommon) q₁ q₂ = 0 :=
    (maxvarObjective_eq_zero_iff _ _ _ _ _).mpr ⟨hY₁, hY₂⟩
  have hg : vecNormSq (γ • xCommon) = 1 := by
    rw [vecNormSq_smul, hγ]
  exact ⟨q₁, q₂, isMaxvarOptimal_of_eq_zero hg hz, hz⟩

/-- Under the verbatim full-column-rank hypotheses on the view data matrices
$\mathbf{X}_{1\ell}, \mathbf{X}_{2\ell}$ and effective channel matrices
$\overline{\mathbf{H}}_1, \overline{\mathbf{H}}_2$, there exist a nonzero complex scaling factor
$\gamma \in \mathbb{C}$ and spatial combiners
$\mathbf{q}_1, \mathbf{q}_2 \in \mathbb{C}^{N_{\mathrm{r}}}$ such that
$(\gamma \mathbf{x}_{\mathrm{c}\ell}, \mathbf{q}_1, \mathbf{q}_2)$ is a global optimum of the
noiseless MAXVAR CCA problem. -/
theorem exists_noiseless_maxvar_optimal_commonSignal {nRx nView nLayers : ℕ}
    (HBar₁ HBar₂ : Matrix (Fin nRx) (Fin nLayers) ℂ) (l : Fin nLayers)
    (xCommon : Fin nView → ℂ) (xInterf₁ xInterf₂ : Fin nLayers → Fin nView → ℂ)
    (hX₁ : HasFullColumnRank (ccaViewDataMatrix l xCommon xInterf₁))
    (hX₂ : HasFullColumnRank (ccaViewDataMatrix l xCommon xInterf₂))
    (hH₁ : HasFullColumnRank HBar₁) (hH₂ : HasFullColumnRank HBar₂) :
    ∃ (γ : ℂ) (q₁ q₂ : Fin nRx → ℂ),
      γ ≠ 0 ∧
      IsMaxvarOptimal
        (ccaViewSignal HBar₁ l xCommon xInterf₁ 0)
        (ccaViewSignal HBar₂ l xCommon xInterf₂ 0)
        (γ • xCommon) q₁ q₂ := by
  have hx_ne : xCommon ≠ 0 := by
    have hcol := col_ne_zero_of_hasFullColumnRank hX₁ l
    rwa [ccaViewDataMatrix_col_self] at hcol
  have hx_pos : 0 < vecNormSq xCommon := vecNormSq_pos_iff.mpr hx_ne
  let s : ℝ := Real.sqrt (vecNormSq xCommon)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hx_pos
  let γ : ℂ := ((s⁻¹ : ℝ) : ℂ)
  have hγ_ne : γ ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, inv_eq_zero]
    exact hs_pos.ne'
  have hγ_norm : Complex.normSq γ * vecNormSq xCommon = 1 := by
    rw [Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (vecNormSq_nonneg xCommon),
      inv_mul_cancel₀ hx_pos.ne']
  rcases noiseless_maxvar_optimal_smul_commonSignal
      HBar₁ HBar₂ l xCommon xInterf₁ xInterf₂ hX₁ hX₂ hH₁ hH₂ hγ_norm with
    ⟨q₁, q₂, hopt, _⟩
  exact ⟨γ, q₁, q₂, hγ_ne, hopt⟩

/-- If the view data matrices $\mathbf{X}_{1\ell}, \mathbf{X}_{2\ell}$ and effective channel
matrices $\overline{\mathbf{H}}_1, \overline{\mathbf{H}}_2$ all have full column rank, and any
equality $\mathbf{X}_{1\ell} \mathbf{c}_1 = \mathbf{X}_{2\ell} \mathbf{c}_2$ forces the interfering
layer coefficients $c_{1j} = c_{2j} = 0$ for all $j \neq \ell$, then every global optimum
$(\mathbf{g}, \mathbf{q}_1, \mathbf{q}_2)$ of the noiseless MAXVAR CCA problem satisfies
$\mathbf{g} = \gamma \mathbf{x}_{\mathrm{c}\ell}$ for some $\gamma \in \mathbb{C}$ with
$|\gamma|^2 \|\mathbf{x}_{\mathrm{c}\ell}\|_2^2 = 1$. -/
theorem noiseless_maxvar_unique_up_to_phase {nRx nView nLayers : ℕ}
    (HBar₁ HBar₂ : Matrix (Fin nRx) (Fin nLayers) ℂ) (l : Fin nLayers)
    (xCommon : Fin nView → ℂ) (xInterf₁ xInterf₂ : Fin nLayers → Fin nView → ℂ)
    (hX₁ : HasFullColumnRank (ccaViewDataMatrix l xCommon xInterf₁))
    (hX₂ : HasFullColumnRank (ccaViewDataMatrix l xCommon xInterf₂))
    (hH₁ : HasFullColumnRank HBar₁) (hH₂ : HasFullColumnRank HBar₂)
    (hJoint : ∀ c₁ c₂ : Fin nLayers → ℂ,
      ccaViewDataMatrix l xCommon xInterf₁ *ᵥ c₁ =
        ccaViewDataMatrix l xCommon xInterf₂ *ᵥ c₂ →
      ∀ j : Fin nLayers, j ≠ l → c₁ j = 0 ∧ c₂ j = 0)
    {g : Fin nView → ℂ} {q₁ q₂ : Fin nRx → ℂ}
    (hopt : IsMaxvarOptimal
      (ccaViewSignal HBar₁ l xCommon xInterf₁ 0)
      (ccaViewSignal HBar₂ l xCommon xInterf₂ 0)
      g q₁ q₂) :
    ∃ γ : ℂ, Complex.normSq γ * vecNormSq xCommon = 1 ∧ g = γ • xCommon := by
  rcases exists_noiseless_maxvar_optimal_commonSignal
      HBar₁ HBar₂ l xCommon xInterf₁ xInterf₂ hX₁ hX₂ hH₁ hH₂ with
    ⟨γ₀, _, _, _, hopt₀⟩
  rcases noiseless_maxvar_optimal_smul_commonSignal
      HBar₁ HBar₂ l xCommon xInterf₁ xInterf₂ hX₁ hX₂ hH₁ hH₂
      (by simpa only [vecNormSq_smul] using hopt₀.1) with
    ⟨q₁₀, q₂₀, hopt₀', hz₀⟩
  have hz :
      maxvarObjective
        (ccaViewSignal HBar₁ l xCommon xInterf₁ 0)
        (ccaViewSignal HBar₂ l xCommon xInterf₂ 0)
        g q₁ q₂ = 0 :=
    maxvarObjective_eq_zero_of_isMaxvarOptimal hopt hopt₀'.1 hz₀
  rcases (maxvarObjective_eq_zero_iff _ _ _ _ _).mp hz with ⟨hY₁, hY₂⟩
  rw [ccaViewSignal_noiseless_transpose_mulVec] at hY₁ hY₂
  have hEq :
      ccaViewDataMatrix l xCommon xInterf₁ *ᵥ (HBar₁.transpose *ᵥ q₁) =
        ccaViewDataMatrix l xCommon xInterf₂ *ᵥ (HBar₂.transpose *ᵥ q₂) :=
    hY₁.trans hY₂.symm
  let γ : ℂ := (HBar₁.transpose *ᵥ q₁) l
  have hc₁ : HBar₁.transpose *ᵥ q₁ = Pi.single l γ := by
    ext j
    by_cases hjl : j = l
    · subst hjl
      simp [γ]
    · rw [Pi.single_eq_of_ne hjl]
      exact (hJoint _ _ hEq j hjl).1
  have hg_eq : g = γ • xCommon := by
    calc
      g = ccaViewDataMatrix l xCommon xInterf₁ *ᵥ (HBar₁.transpose *ᵥ q₁) := hY₁.symm
      _ = ccaViewDataMatrix l xCommon xInterf₁ *ᵥ Pi.single l γ := by rw [hc₁]
      _ = γ • xCommon := ccaViewDataMatrix_mulVec_single_self l xCommon xInterf₁ γ
  refine ⟨γ, ?_, hg_eq⟩
  have hnorm : vecNormSq g = 1 := hopt.1
  rwa [hg_eq, vecNormSq_smul] at hnorm

/-! ### Vicinity combining and invariance under per-layer power allocation -/

/-- If a spatial combiner $\mathbf{q} \in \mathbb{C}^{N_{\mathrm{r}}}$ satisfies
$\overline{\mathbf{H}}^\top \mathbf{q} = \gamma \mathbf{e}_\ell$, then applying $\mathbf{q}$ to the
noiseless received signal $\overline{\mathbf{H}} \mathbf{X}_{\mathrm{vic}}^\top$ on any coherence
vicinity block recovers the $\ell$-th layer symbol stream scaled by $\gamma$. -/
theorem vicinity_combiner_recovers_layer_signal {nRx nVic nLayers : ℕ}
    (HBar : Matrix (Fin nRx) (Fin nLayers) ℂ)
    (XVic : Matrix (Fin nVic) (Fin nLayers) ℂ)
    (l : Fin nLayers) (q : Fin nRx → ℂ) (γ : ℂ)
    (hq : HBar.transpose *ᵥ q = Pi.single l γ) :
    (HBar * XVic.transpose).transpose *ᵥ q = γ • XVic.transpose l := by
  have hmul :
      (HBar * XVic.transpose).transpose *ᵥ q = XVic *ᵥ Pi.single l γ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, hq]
  rw [hmul, mulVec_single_eq_smul_col]
  rfl

/-- Right-multiplying an unweighted full-column-rank effective channel matrix by a diagonal matrix
of strictly positive per-layer power amplitudes $\sqrt{\alpha_j}$ ($0 < \alpha_j$) preserves full
column rank. -/
theorem hasFullColumnRank_dlWeightedEffectiveChannelMatrix {nRx nTx nLayers : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) (α : Fin nLayers → ℝ)
    (f : Fin nLayers → Fin nTx → ℂ)
    (hH : HasFullColumnRank (dlEffectiveChannelMatrix H f))
    (hα : ∀ j : Fin nLayers, 0 < α j) :
    HasFullColumnRank (dlWeightedEffectiveChannelMatrix H α f) := by
  rw [hasFullColumnRank_iff_injective_mulVec]
  have hinj : Function.Injective (dlEffectiveChannelMatrix H f).mulVec :=
    (hasFullColumnRank_iff_injective_mulVec _).mp hH
  intro u v huv
  rw [dlWeightedEffectiveChannelMatrix_eq_mul_diagonal,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at huv
  have hdiag := hinj huv
  ext j
  have hj := congr_fun hdiag j
  simp only [Matrix.mulVec_diagonal] at hj
  have hsqrt_ne : ((Real.sqrt (α j) : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr (hα j)).ne'
  exact mul_left_cancel₀ hsqrt_ne hj

private theorem exists_isMaxvarOptimal_noiseless_mp_of_hasFullColumnRank
    {nRx nView nLayers : ℕ}
    {HBar₁ HBar₂ HBar₁' HBar₂' : Matrix (Fin nRx) (Fin nLayers) ℂ}
    (hH₁ : HasFullColumnRank HBar₁) (hH₂ : HasFullColumnRank HBar₂)
    (hH₁' : HasFullColumnRank HBar₁') (hH₂' : HasFullColumnRank HBar₂')
    (l : Fin nLayers) (xCommon : Fin nView → ℂ)
    (xInterf₁ xInterf₂ : Fin nLayers → Fin nView → ℂ) (g : Fin nView → ℂ)
    (h : ∃ q₁ q₂ : Fin nRx → ℂ,
      IsMaxvarOptimal
        (ccaViewSignal HBar₁ l xCommon xInterf₁ 0)
        (ccaViewSignal HBar₂ l xCommon xInterf₂ 0)
        g q₁ q₂) :
    ∃ q₁' q₂' : Fin nRx → ℂ,
      IsMaxvarOptimal
        (ccaViewSignal HBar₁' l xCommon xInterf₁ 0)
        (ccaViewSignal HBar₂' l xCommon xInterf₂ 0)
        g q₁' q₂' := by
  rcases h with ⟨q₁, q₂, hg, hle⟩
  rcases surjective_transpose_mulVec_of_hasFullColumnRank hH₁' (HBar₁.transpose *ᵥ q₁) with
    ⟨q₁', hq₁'⟩
  rcases surjective_transpose_mulVec_of_hasFullColumnRank hH₂' (HBar₂.transpose *ᵥ q₂) with
    ⟨q₂', hq₂'⟩
  refine ⟨q₁', q₂', hg, fun g' p₁' p₂' hg' ↦ ?_⟩
  rcases surjective_transpose_mulVec_of_hasFullColumnRank hH₁ (HBar₁'.transpose *ᵥ p₁') with
    ⟨p₁, hp₁⟩
  rcases surjective_transpose_mulVec_of_hasFullColumnRank hH₂ (HBar₂'.transpose *ᵥ p₂') with
    ⟨p₂, hp₂⟩
  have hobj_q :
      maxvarObjective
        (ccaViewSignal HBar₁' l xCommon xInterf₁ 0)
        (ccaViewSignal HBar₂' l xCommon xInterf₂ 0)
        g q₁' q₂' =
      maxvarObjective
        (ccaViewSignal HBar₁ l xCommon xInterf₁ 0)
        (ccaViewSignal HBar₂ l xCommon xInterf₂ 0)
        g q₁ q₂ := by
    simp only [maxvarObjective_def, ccaViewSignal_noiseless_transpose_mulVec, hq₁', hq₂']
  have hobj_p :
      maxvarObjective
        (ccaViewSignal HBar₁' l xCommon xInterf₁ 0)
        (ccaViewSignal HBar₂' l xCommon xInterf₂ 0)
        g' p₁' p₂' =
      maxvarObjective
        (ccaViewSignal HBar₁ l xCommon xInterf₁ 0)
        (ccaViewSignal HBar₂ l xCommon xInterf₂ 0)
        g' p₁ p₂ := by
    simp only [maxvarObjective_def, ccaViewSignal_noiseless_transpose_mulVec, hp₁, hp₂]
  rw [hobj_q, hobj_p]
  exact hle g' p₁ p₂ hg'

/-- When the unweighted effective channel matrices $\overline{\mathbf{H}}_1,
\overline{\mathbf{H}}_2$ have full column rank and every layer is allocated strictly positive power
($0 < \alpha_j$), a target vector $\mathbf{g}$ is part of a noiseless MAXVAR CCA optimum under the
power-weighted effective channels if and only if it is part of a noiseless MAXVAR CCA optimum under
the unweighted effective channels. In particular, noiseless MAXVAR CCA signal recovery is invariant
to the interference layer power and signal-to-interference ratio (SIR). -/
theorem noiseless_maxvar_invariant_under_layer_power {nRx nTx nView nLayers : ℕ}
    (H₁ H₂ : Matrix (Fin nRx) (Fin nTx) ℂ) (α : Fin nLayers → ℝ)
    (f₁ f₂ : Fin nLayers → Fin nTx → ℂ) (l : Fin nLayers)
    (xCommon : Fin nView → ℂ) (xInterf₁ xInterf₂ : Fin nLayers → Fin nView → ℂ)
    (hH₁ : HasFullColumnRank (dlEffectiveChannelMatrix H₁ f₁))
    (hH₂ : HasFullColumnRank (dlEffectiveChannelMatrix H₂ f₂))
    (hα : ∀ j : Fin nLayers, 0 < α j) (g : Fin nView → ℂ) :
    (∃ q₁ q₂ : Fin nRx → ℂ,
      IsMaxvarOptimal
        (ccaViewSignal (dlWeightedEffectiveChannelMatrix H₁ α f₁) l xCommon xInterf₁ 0)
        (ccaViewSignal (dlWeightedEffectiveChannelMatrix H₂ α f₂) l xCommon xInterf₂ 0)
        g q₁ q₂) ↔
    (∃ q₁ q₂ : Fin nRx → ℂ,
      IsMaxvarOptimal
        (ccaViewSignal (dlEffectiveChannelMatrix H₁ f₁) l xCommon xInterf₁ 0)
        (ccaViewSignal (dlEffectiveChannelMatrix H₂ f₂) l xCommon xInterf₂ 0)
        g q₁ q₂) := by
  have hW₁ : HasFullColumnRank (dlWeightedEffectiveChannelMatrix H₁ α f₁) :=
    hasFullColumnRank_dlWeightedEffectiveChannelMatrix H₁ α f₁ hH₁ hα
  have hW₂ : HasFullColumnRank (dlWeightedEffectiveChannelMatrix H₂ α f₂) :=
    hasFullColumnRank_dlWeightedEffectiveChannelMatrix H₂ α f₂ hH₂ hα
  exact ⟨exists_isMaxvarOptimal_noiseless_mp_of_hasFullColumnRank
      hW₁ hW₂ hH₁ hH₂ l xCommon xInterf₁ xInterf₂ g,
    exists_isMaxvarOptimal_noiseless_mp_of_hasFullColumnRank
      hH₁ hH₂ hW₁ hW₂ l xCommon xInterf₁ xInterf₂ g⟩

/-! ### Concrete $8 \times 2$ 3GPP MIMO witness and uniqueness counterexample -/

private theorem vecNormSq_single_one {n : ℕ} (i : Fin n) :
    vecNormSq (Pi.single i (1 : ℂ)) = 1 := by
  rw [vecNormSq_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Orthogonal unit-norm two-layer transmit precoding vectors
$\mathbf{f}_0, \mathbf{f}_1 \in \mathbb{C}^8$ for an $N_{\mathrm{t}} = 8$ transmit-antenna gNB. -/
@[nolint defsWithUnderscore]
def twoLayer3gppPrecoder (l : Fin 2) : Fin 8 → ℂ :=
  Pi.single (Fin.castLE (by decide) l) 1

/-- Each layer precoder in `twoLayer3gppPrecoder` satisfies the unit-norm precoder constraint
$\|\mathbf{f}_\ell\|_2^2 = 1$. -/
theorem isUnitNormPrecoder_twoLayer3gppPrecoder (l : Fin 2) :
    IsUnitNormPrecoder (twoLayer3gppPrecoder l) := by
  rw [isUnitNormPrecoder_iff]
  exact vecNormSq_single_one (Fin.castLE (by decide) l)

/-- Concrete $2 \times 8$ downlink MIMO channel matrix $\mathbf{H} \in \mathbb{C}^{2 \times 8}$ for
a gNB with $N_{\mathrm{t}} = 8$ transmit antennas and a UE with $N_{\mathrm{r}} = 2$ receive
antennas. -/
@[nolint defsWithUnderscore]
def twoLayer3gppChannel : Matrix (Fin 2) (Fin 8) ℂ :=
  Matrix.of fun r t ↦ if t.val = r.val then 1 else 0

/-- The effective $2 \times 2$ channel matrix of `twoLayer3gppChannel` under
`twoLayer3gppPrecoder` is the $2 \times 2$ identity matrix. -/
@[simp]
theorem dlEffectiveChannelMatrix_twoLayer3gpp :
    dlEffectiveChannelMatrix twoLayer3gppChannel twoLayer3gppPrecoder = 1 := by
  ext r l
  rw [dlEffectiveChannelMatrix_apply, dlEffectiveChannel_apply, twoLayer3gppPrecoder,
    Finset.sum_eq_single (Fin.castLE (by decide) l)]
  · simp [twoLayer3gppChannel, Matrix.one_apply, Fin.ext_iff, eq_comm]
  · intro t _ htl
    simp [Pi.single_eq_of_ne htl]
  · intro hl
    exact absurd (Finset.mem_univ _) hl

/-- The $2 \times 2$ effective channel matrix of the concrete $8 \times 2$ 3GPP MIMO system has full
column rank. -/
theorem hasFullColumnRank_dlEffectiveChannelMatrix_twoLayer3gpp :
    HasFullColumnRank (dlEffectiveChannelMatrix twoLayer3gppChannel twoLayer3gppPrecoder) := by
  rw [dlEffectiveChannelMatrix_twoLayer3gpp, hasFullColumnRank_iff_injective_mulVec]
  intro u v huv
  simpa only [Matrix.one_mulVec] using huv

private theorem ccaViewDataMatrix_two_mulVec_apply {nView : ℕ}
    (xCommon : Fin nView → ℂ) (xInterf : Fin 2 → Fin nView → ℂ)
    (c : Fin 2 → ℂ) (k : Fin nView) :
    (ccaViewDataMatrix (0 : Fin 2) xCommon xInterf *ᵥ c) k =
      xCommon k * c 0 + xInterf 1 k * c 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ccaViewDataMatrix]

private theorem hasFullColumnRank_ccaViewDataMatrix_two_of_coords {nView : ℕ}
    {xCommon : Fin nView → ℂ} {xInterf : Fin 2 → Fin nView → ℂ}
    (h : ∀ c : Fin 2 → ℂ,
      (∀ k : Fin nView, xCommon k * c 0 + xInterf 1 k * c 1 = 0) →
      c 0 = 0 ∧ c 1 = 0) :
    HasFullColumnRank (ccaViewDataMatrix (0 : Fin 2) xCommon xInterf) := by
  rw [hasFullColumnRank_iff_injective_mulVec]
  intro u v huv
  have hsub : ccaViewDataMatrix (0 : Fin 2) xCommon xInterf *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hcoords : ∀ k : Fin nView,
      xCommon k * (u - v) 0 + xInterf 1 k * (u - v) 1 = 0 := by
    intro k
    have hk := congr_fun hsub k
    rwa [ccaViewDataMatrix_two_mulVec_apply] at hk
  rcases h (u - v) hcoords with ⟨h0, h1⟩
  ext j
  fin_cases j
  · exact sub_eq_zero.mp h0
  · exact sub_eq_zero.mp h1

/-- Joint inhabitation witness for the noiseless two-view MAXVAR CCA recovery and uniqueness
theorems on a concrete $8 \times 2$ 3GPP MIMO system ($N_{\mathrm{t}} = 8$, $N_{\mathrm{r}} = 2$,
$L = 2$, $\bar{N} = 4$): there exist a $2 \times 8$ channel matrix, unit-norm layer precoders, a
unit-norm common signal $\mathbf{x}_{\mathrm{c}0} \in \mathbb{C}^4$, and interfering layer signals
$\mathbf{x}_{1,1} \neq \mathbf{x}_{2,1} \in \mathbb{C}^4$ simultaneously satisfying all full column
rank hypotheses and the cross-view subspace intersection hypothesis. -/
theorem intended_domain_joint_inhabitation_3gpp :
    let HBar := dlEffectiveChannelMatrix twoLayer3gppChannel twoLayer3gppPrecoder
    let xCommon : Fin 4 → ℂ := Pi.single 0 1
    let xInterf₁ : Fin 2 → Fin 4 → ℂ := fun _ ↦ Pi.single 1 1
    let xInterf₂ : Fin 2 → Fin 4 → ℂ := fun _ ↦ Pi.single 2 1
    (∀ l : Fin 2, IsUnitNormPrecoder (twoLayer3gppPrecoder l)) ∧
      vecNormSq xCommon = 1 ∧
      HasFullColumnRank HBar ∧
      HasFullColumnRank (ccaViewDataMatrix (0 : Fin 2) xCommon xInterf₁) ∧
      HasFullColumnRank (ccaViewDataMatrix (0 : Fin 2) xCommon xInterf₂) ∧
      (∀ c₁ c₂ : Fin 2 → ℂ,
        ccaViewDataMatrix (0 : Fin 2) xCommon xInterf₁ *ᵥ c₁ =
          ccaViewDataMatrix (0 : Fin 2) xCommon xInterf₂ *ᵥ c₂ →
        ∀ j : Fin 2, j ≠ 0 → c₁ j = 0 ∧ c₂ j = 0) ∧
      (∃ q₁ q₂ : Fin 2 → ℂ,
        IsMaxvarOptimal
          (ccaViewSignal HBar 0 xCommon xInterf₁ 0)
          (ccaViewSignal HBar 0 xCommon xInterf₂ 0)
          xCommon q₁ q₂) := by
  intro HBar xCommon xInterf₁ xInterf₂
  have hnorm : vecNormSq xCommon = 1 := vecNormSq_single_one 0
  have hH : HasFullColumnRank HBar := hasFullColumnRank_dlEffectiveChannelMatrix_twoLayer3gpp
  have hX₁ : HasFullColumnRank (ccaViewDataMatrix (0 : Fin 2) xCommon xInterf₁) := by
    refine hasFullColumnRank_ccaViewDataMatrix_two_of_coords fun c hc ↦
      ⟨by simpa [xCommon, xInterf₁] using hc 0, by simpa [xCommon, xInterf₁] using hc 1⟩
  have hX₂ : HasFullColumnRank (ccaViewDataMatrix (0 : Fin 2) xCommon xInterf₂) := by
    refine hasFullColumnRank_ccaViewDataMatrix_two_of_coords fun c hc ↦
      ⟨by simpa [xCommon, xInterf₂] using hc 0, by simpa [xCommon, xInterf₂] using hc 2⟩
  have hJoint :
      ∀ c₁ c₂ : Fin 2 → ℂ,
        ccaViewDataMatrix (0 : Fin 2) xCommon xInterf₁ *ᵥ c₁ =
          ccaViewDataMatrix (0 : Fin 2) xCommon xInterf₂ *ᵥ c₂ →
        ∀ j : Fin 2, j ≠ 0 → c₁ j = 0 ∧ c₂ j = 0 := by
    intro c₁ c₂ hEq j hj
    have h1 : c₁ 1 = 0 := by
      have hk := congr_fun hEq 1
      rw [ccaViewDataMatrix_two_mulVec_apply, ccaViewDataMatrix_two_mulVec_apply] at hk
      simpa [xCommon, xInterf₁, xInterf₂] using hk
    have h2 : c₂ 1 = 0 := by
      have hk := congr_fun hEq 2
      rw [ccaViewDataMatrix_two_mulVec_apply, ccaViewDataMatrix_two_mulVec_apply] at hk
      simpa [xCommon, xInterf₁, xInterf₂] using hk.symm
    fin_cases j
    · exact absurd rfl hj
    · exact ⟨h1, h2⟩
  have hγ : Complex.normSq (1 : ℂ) * vecNormSq xCommon = 1 := by
    rw [Complex.normSq_one, one_mul, hnorm]
  rcases noiseless_maxvar_optimal_smul_commonSignal
      HBar HBar 0 xCommon xInterf₁ xInterf₂ hX₁ hX₂ hH hH hγ with ⟨q₁, q₂, hopt, _⟩
  rw [one_smul] at hopt
  exact ⟨isUnitNormPrecoder_twoLayer3gppPrecoder, hnorm, hH, hX₁, hX₂, hJoint, q₁, q₂, hopt⟩

/-- Concrete $8 \times 2$ 3GPP MIMO counterexample ($N_{\mathrm{t}} = 8$, $N_{\mathrm{r}} = 2$,
$L = 2$, $\bar{N} = 4$) showing that if the view data matrices $\mathbf{X}_{1,0}$ and
$\mathbf{X}_{2,0}$ each have full column rank and distinct interfering layer signals
$\mathbf{x}_{1,1} \neq \mathbf{x}_{2,1}$, but their column spaces intersect along a direction
outside $\mathrm{span}(\mathbf{x}_{\mathrm{c}0})$, then there exists a global optimum
$(\mathbf{g}_{\mathrm{bad}}, \mathbf{q}_1, \mathbf{q}_2)$ of the noiseless MAXVAR CCA problem such
that $\mathbf{g}_{\mathrm{bad}} \neq \gamma \mathbf{x}_{\mathrm{c}0}$ for every
$\gamma \in \mathbb{C}$. -/
theorem noiseless_maxvar_not_unique_without_joint_independence :
    let HBar := dlEffectiveChannelMatrix twoLayer3gppChannel twoLayer3gppPrecoder
    let xCommon : Fin 4 → ℂ := Pi.single 0 1
    let xInterf₁ : Fin 2 → Fin 4 → ℂ := fun _ ↦ Pi.single 1 1
    let xInterf₂ : Fin 2 → Fin 4 → ℂ := fun _ ↦ Pi.single 0 1 + Pi.single 1 1
    let gBad : Fin 4 → ℂ := Pi.single 1 1
    HasFullColumnRank (ccaViewDataMatrix (0 : Fin 2) xCommon xInterf₁) ∧
      HasFullColumnRank (ccaViewDataMatrix (0 : Fin 2) xCommon xInterf₂) ∧
      HasFullColumnRank HBar ∧
      xInterf₁ 1 ≠ xInterf₂ 1 ∧
      (∃ q₁Bad q₂Bad : Fin 2 → ℂ,
        IsMaxvarOptimal
          (ccaViewSignal HBar 0 xCommon xInterf₁ 0)
          (ccaViewSignal HBar 0 xCommon xInterf₂ 0)
          gBad q₁Bad q₂Bad) ∧
      (∀ γ : ℂ, gBad ≠ γ • xCommon) := by
  intro HBar xCommon xInterf₁ xInterf₂ gBad
  have hX₁ : HasFullColumnRank (ccaViewDataMatrix (0 : Fin 2) xCommon xInterf₁) := by
    refine hasFullColumnRank_ccaViewDataMatrix_two_of_coords fun c hc ↦
      ⟨by simpa [xCommon, xInterf₁] using hc 0, by simpa [xCommon, xInterf₁] using hc 1⟩
  have hX₂ : HasFullColumnRank (ccaViewDataMatrix (0 : Fin 2) xCommon xInterf₂) := by
    refine hasFullColumnRank_ccaViewDataMatrix_two_of_coords fun c hc ↦ ?_
    have h1 : c 1 = 0 := by simpa [xCommon, xInterf₂] using hc 1
    have h01 : c 0 + c 1 = 0 := by simpa [xCommon, xInterf₂] using hc 0
    rw [h1, add_zero] at h01
    exact ⟨h01, h1⟩
  have hH : HasFullColumnRank HBar := hasFullColumnRank_dlEffectiveChannelMatrix_twoLayer3gpp
  have hHBar : HBar = 1 := dlEffectiveChannelMatrix_twoLayer3gpp
  have hne : xInterf₁ 1 ≠ xInterf₂ 1 := by
    intro hEq
    have h0 := congr_fun hEq 0
    simp [xInterf₁, xInterf₂] at h0
  let q₁Bad : Fin 2 → ℂ := Pi.single 1 1
  let q₂Bad : Fin 2 → ℂ := -Pi.single 0 1 + Pi.single 1 1
  have hY₁ : (ccaViewSignal HBar 0 xCommon xInterf₁ 0).transpose *ᵥ q₁Bad = gBad := by
    rw [ccaViewSignal_noiseless_transpose_mulVec, hHBar, Matrix.transpose_one, Matrix.one_mulVec]
    ext k
    rw [ccaViewDataMatrix_two_mulVec_apply]
    simp [xCommon, xInterf₁, gBad, q₁Bad]
  have hY₂ : (ccaViewSignal HBar 0 xCommon xInterf₂ 0).transpose *ᵥ q₂Bad = gBad := by
    rw [ccaViewSignal_noiseless_transpose_mulVec, hHBar, Matrix.transpose_one, Matrix.one_mulVec]
    ext k
    rw [ccaViewDataMatrix_two_mulVec_apply]
    simp [xCommon, xInterf₂, gBad, q₂Bad]
  have hz :
      maxvarObjective
        (ccaViewSignal HBar 0 xCommon xInterf₁ 0)
        (ccaViewSignal HBar 0 xCommon xInterf₂ 0)
        gBad q₁Bad q₂Bad = 0 :=
    (maxvarObjective_eq_zero_iff _ _ _ _ _).mpr ⟨hY₁, hY₂⟩
  have hopt :
      IsMaxvarOptimal
        (ccaViewSignal HBar 0 xCommon xInterf₁ 0)
        (ccaViewSignal HBar 0 xCommon xInterf₂ 0)
        gBad q₁Bad q₂Bad :=
    isMaxvarOptimal_of_eq_zero (vecNormSq_single_one 1) hz
  have hnot_smul : ∀ γ : ℂ, gBad ≠ γ • xCommon := by
    intro γ hEq
    have h1 := congr_fun hEq 1
    simp [gBad, xCommon] at h1
  exact ⟨hX₁, hX₂, hH, hne, ⟨q₁Bad, q₂Bad, hopt⟩, hnot_smul⟩

end Papers.arxiv_2302_02191

end
