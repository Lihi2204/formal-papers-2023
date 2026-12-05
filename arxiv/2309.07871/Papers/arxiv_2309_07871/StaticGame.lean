module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Kiran Rokade, and Francesca
   Parise, "Gradient Dynamics in Linear Quadratic Network Games with Time-Varying Connectivity
   and Population Fluctuation", arXiv:2309.07871 (v1), https://arxiv.org/abs/2309.07871. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».arxiv_2309_07871.Defs

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Static Linear Quadratic Network Games: Variational Inequalities and Gradient Play

This module formalizes Section 2 (`\label{sec:recap}`) of Al Taha, Rokade, and Parise
(`arXiv:2309.07871v1`), establishing the Lipschitz and strong monotonicity moduli of the game
Jacobian $F(\cdot, \tilde{A})$, the variational inequality characterization and uniqueness of Nash
equilibria (Lemma 2.1, `\label{lem:VI}`), and geometric convergence of the projected gradient
dynamics (Lemma 2.2, `\label{lem:static_dyn}`):

1. **Lipschitz and strong monotonicity moduli of $F(\cdot, \tilde{A})$**:
   `Papers.arxiv_2309_07871.lipschitzConstF` defines $L := \lambda_{\max}(Q) + \frac{|\alpha|}{N}
   \|\tilde{A}\|_2$ and `Papers.arxiv_2309_07871.strongMonoConstF` defines
   $\mu := \lambda_{\min}(Q) - \frac{|\alpha|}{N} \|\tilde{A}\|_2$.
   `Papers.arxiv_2309_07871.lipschitzWith_gameJacobian` and
   `isStronglyMonotoneOperatorOn_gameJacobian` prove that $F(\cdot, \tilde{A})$
   is $L$-Lipschitz and $\mu$-strongly monotone on `NetworkStrategy N n`.
2. **Lemma 2.2 $\mu$ discrepancy counterexample and repair**:
   `Papers.arxiv_2309_07871.not_isStronglyMonotoneOperatorOn_gameJacobian_paper_mu` constructs an
   explicit two-player scalar LQ game ($N = 2, n = 1, Q_1 = Q_2 = 2, \alpha = -2, \tilde{A} =
   \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr), \mathcal{S}_i = [-1, 1]$)
   satisfying all standing assumptions of the paper (loopless $[0, 1]$ adjacency matrix,
   $Q_i = Q_i^\top \succ 0$, compact convex strategy sets, and Assumption 1(ii)) for which
   $F(\cdot, \tilde{A})$ fails strong monotonicity with the expression
   $\lambda_{\min}(Q) - \frac{\alpha}{N} \|\tilde{A}\|_2 = 3$, while succeeding with the corrected
   modulus $\lambda_{\min}(Q) - \frac{|\alpha|}{N} \|\tilde{A}\|_2 = 1$.
3. **Variational inequality equivalence and equilibrium uniqueness (Lemma 2.1)**:
   `Papers.arxiv_2309_07871.isLQNashEquilibrium_iff_vi` proves that under Assumption 1(i),
   $Q_i = Q_i^\top \succ 0$, and $\tilde{A}_{ii} = 0$, $\bar{s}$ is a Nash equilibrium of
   $\mathcal{G}(Q, \theta, \alpha, \tilde{A})$ if and only if
   $\langle F(\bar{s}, \tilde{A}), s - \bar{s} \rangle \ge 0$ for all $s \in \mathcal{S}$, and
   `Papers.arxiv_2309_07871.existsUnique_isLQNashEquilibrium` establishes uniqueness under
   Assumption 1(i)–(ii).
4. **Projected gradient play convergence (Lemma 2.2)**:
   `Papers.arxiv_2309_07871.staticGradDyn` defines the projected gradient iteration
   $s^{k+1} = \Pi_{\mathcal{S}}[s^k - \tau F(s^k, \tilde{A})]$ (`\label{eq:grad_dyn}`),
   `Papers.arxiv_2309_07871.norm_staticGradDyn_step_le` proves the one-step contraction factor
   $\max(1 - \tau \mu, \tau L - 1)$, `Papers.arxiv_2309_07871.tendsto_staticGradDyn_of_lt_two_div`
   establishes geometric convergence for all $0 < \tau < 2 / L$, and
   `Papers.arxiv_2309_07871.tendsto_staticGradDyn` /
   `Papers.arxiv_2309_07871.tendsto_staticGradDyn_paper_step_bound` cover both step-size windows
   $0 < \tau < 2 \mu / L^2$ (with $\mu = \lambda_{\min}(Q) - \frac{|\alpha|}{N}\|\tilde{A}\|_2$ and
   with $\mu_{\mathrm{paper}} = \lambda_{\min}(Q) - \frac{\alpha}{N}\|\tilde{A}\|_2$).

## Main declarations

* `Papers.arxiv_2309_07871.lipschitzConstF`, `Papers.arxiv_2309_07871.strongMonoConstF`,
  `Papers.arxiv_2309_07871.paperStrongMonoConstF`: Lipschitz and strong monotonicity moduli of $F$.
* `Papers.arxiv_2309_07871.lipschitzWith_gameJacobian`,
  `Papers.arxiv_2309_07871.isStronglyMonotoneOperatorOn_gameJacobian`: global Lipschitz and strong
  monotonicity of the game Jacobian.
* `Papers.arxiv_2309_07871.not_isStronglyMonotoneOperatorOn_gameJacobian_paper_mu`: counterexample
  showing $\lambda_{\min}(Q) - \frac{\alpha}{N}\|\tilde{A}\|_2$ is not a strong monotonicity
  constant of $F$ when $\alpha < 0$.
* `Papers.arxiv_2309_07871.isLQNashEquilibrium_iff_vi`,
  `Papers.arxiv_2309_07871.existsUnique_isLQNashEquilibrium`: Lemma 2.1 (`\label{lem:VI}`).
* `Papers.arxiv_2309_07871.staticGradDyn`,
  `Papers.arxiv_2309_07871.hilbertProjection_piLpStrategySet_apply`,
  `Papers.arxiv_2309_07871.norm_staticGradDyn_step_le`,
  `Papers.arxiv_2309_07871.tendsto_staticGradDyn_of_lt_two_div`,
  `Papers.arxiv_2309_07871.tendsto_staticGradDyn`: Lemma 2.2 (`\label{lem:static_dyn}`).

## Source correspondence

Anchored to `ms.tex` (`arXiv:2309.07871v1`):

* `\label{lem:VI}`: `isLQNashEquilibrium_iff_vi`, `existsUnique_isLQNashEquilibrium`.
* `\label{eq:grad_dyn}` and Remark 1: `staticGradDyn`, `staticGradDyn_def`, `staticGradDyn_zero`,
  `staticGradDyn_succ`, `staticGradDyn_mem`, `hilbertProjection_piLpStrategySet_apply`,
  `staticGradDyn_apply`.
* `\label{lem:static_dyn}`: `lipschitzConstF`, `strongMonoConstF`, `lipschitzWith_gameJacobian`,
  `isStronglyMonotoneOperatorOn_gameJacobian`, `norm_staticGradDyn_step_le`,
  `tendsto_staticGradDyn_of_lt_two_div`, `tendsto_staticGradDyn`,
  `tendsto_staticGradDyn_paper_step_bound`.

## Formalization notes

* Lemma 2.2 (`\label{lem:static_dyn}`, `ms.tex` line 221): defines
  $\mu := \lambda_{\min}(Q) - \frac{\alpha}{N} \|\tilde{A}\|_2$ without absolute values around
  $\alpha$, whereas Assumption 1(ii) (`\label{a:unique}`, line 189) uses $|\alpha|$. When
  $\alpha < 0$ and $\|\tilde{A}\|_2 > 0$, $F(\cdot, \tilde{A})$ is not
  $(\lambda_{\min}(Q) - \frac{\alpha}{N}\|\tilde{A}\|_2)$-strongly monotone
  (`not_isStronglyMonotoneOperatorOn_gameJacobian_paper_mu`); its true strong monotonicity modulus
  is $\mu = \lambda_{\min}(Q) - \frac{|\alpha|}{N} \|\tilde{A}\|_2$
  (`isStronglyMonotoneOperatorOn_gameJacobian`). The convergence conclusion for
  $0 < \tau < 2\mu/L^2$ holds under both definitions because
  $\lambda_{\min}(Q) - \frac{\alpha}{N}\|\tilde{A}\|_2 \le L$, so $2\mu/L^2 \le 2/L$
  (`tendsto_staticGradDyn_paper_step_bound`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix Kronecker NNReal InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2309_07871

/-! ### 1. Lipschitz and Strong Monotonicity Moduli of the Game Jacobian -/

/-- Lipschitz constant $L := \lambda_{\max}(Q) + \frac{|\alpha|}{N} \|\tilde{A}\|_2$ of the game
Jacobian $F(\cdot, \tilde{A})$ (`\label{lem:static_dyn}`). -/
noncomputable def lipschitzConstF {N n : ℕ} [NeZero N] [NeZero n]
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (hQ : ∀ i, (Q i).IsHermitian) : ℝ :=
  maxEigenvalue (isHermitian_blockDiagMatrix hQ) + (|α| / (N : ℝ)) * ‖Atilde‖

/-- Definitional expansion of `lipschitzConstF`. -/
theorem lipschitzConstF_def {N n : ℕ} [NeZero N] [NeZero n]
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (hQ : ∀ i, (Q i).IsHermitian) :
    lipschitzConstF Q α Atilde hQ =
      maxEigenvalue (isHermitian_blockDiagMatrix hQ) + (|α| / (N : ℝ)) * ‖Atilde‖ :=
  rfl

/-- Strong monotonicity constant $\mu := \lambda_{\min}(Q) - \frac{|\alpha|}{N} \|\tilde{A}\|_2$ of
the game Jacobian $F(\cdot, \tilde{A})$. -/
noncomputable def strongMonoConstF {N n : ℕ} [NeZero N] [NeZero n]
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (hQ : ∀ i, (Q i).IsHermitian) : ℝ :=
  minEigenvalue (isHermitian_blockDiagMatrix hQ) - (|α| / (N : ℝ)) * ‖Atilde‖

/-- Definitional expansion of `strongMonoConstF`. -/
theorem strongMonoConstF_def {N n : ℕ} [NeZero N] [NeZero n]
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (hQ : ∀ i, (Q i).IsHermitian) :
    strongMonoConstF Q α Atilde hQ =
      minEigenvalue (isHermitian_blockDiagMatrix hQ) - (|α| / (N : ℝ)) * ‖Atilde‖ :=
  rfl

/-- The expression $\mu_{\mathrm{paper}} := \lambda_{\min}(Q) - \frac{\alpha}{N} \|\tilde{A}\|_2$
written in Lemma 2.2 (`\label{lem:static_dyn}`). -/
noncomputable def paperStrongMonoConstF {N n : ℕ} [NeZero N] [NeZero n]
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (hQ : ∀ i, (Q i).IsHermitian) : ℝ :=
  minEigenvalue (isHermitian_blockDiagMatrix hQ) - (α / (N : ℝ)) * ‖Atilde‖

/-- Definitional expansion of `paperStrongMonoConstF`. -/
theorem paperStrongMonoConstF_def {N n : ℕ} [NeZero N] [NeZero n]
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (hQ : ∀ i, (Q i).IsHermitian) :
    paperStrongMonoConstF Q α Atilde hQ =
      minEigenvalue (isHermitian_blockDiagMatrix hQ) - (α / (N : ℝ)) * ‖Atilde‖ :=
  rfl

/-- Positivity of `strongMonoConstF` is equivalent to `IsLQSpectralAssump`. -/
theorem strongMonoConstF_pos_iff {N n : ℕ} [NeZero N] [NeZero n]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} {α : ℝ} {Atilde : Matrix (Fin N) (Fin N) ℝ}
    {hQ : ∀ i, (Q i).IsHermitian} :
    0 < strongMonoConstF Q α Atilde hQ ↔ IsLQSpectralAssump Q α Atilde hQ :=
  Iff.rfl

/-- Ordering `strongMonoConstF ≤ paperStrongMonoConstF ≤ lipschitzConstF`. -/
theorem strongMonoConstF_le_paperStrongMonoConstF {N n : ℕ} [NeZero N] [NeZero n]
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (hQ : ∀ i, (Q i).IsHermitian) :
    strongMonoConstF Q α Atilde hQ ≤ paperStrongMonoConstF Q α Atilde hQ := by
  rw [strongMonoConstF_def, paperStrongMonoConstF_def]
  have h1 : (α / (N : ℝ)) * ‖Atilde‖ ≤ (|α| / (N : ℝ)) * ‖Atilde‖ := by
    gcongr
    exact le_abs_self α
  linarith

/-- Ordering `paperStrongMonoConstF ≤ lipschitzConstF`. -/
theorem paperStrongMonoConstF_le_lipschitzConstF {N n : ℕ} [NeZero N] [NeZero n]
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (hQ : ∀ i, (Q i).IsHermitian) :
    paperStrongMonoConstF Q α Atilde hQ ≤ lipschitzConstF Q α Atilde hQ := by
  rw [paperStrongMonoConstF_def, lipschitzConstF_def]
  have heig := minEigenvalue_le_maxEigenvalue (isHermitian_blockDiagMatrix hQ)
  have h1 : -(|α| / (N : ℝ)) * ‖Atilde‖ ≤ (α / (N : ℝ)) * ‖Atilde‖ := by
    have hneg : -|α| ≤ α := neg_le.mp (neg_le_abs α)
    have hdiv : -(|α| / (N : ℝ)) ≤ α / (N : ℝ) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hneg (Nat.cast_nonneg N)
    nlinarith [norm_nonneg Atilde]
  linarith

/-- Ordering `strongMonoConstF ≤ lipschitzConstF`. -/
theorem strongMonoConstF_le_lipschitzConstF {N n : ℕ} [NeZero N] [NeZero n]
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (hQ : ∀ i, (Q i).IsHermitian) :
    strongMonoConstF Q α Atilde hQ ≤ lipschitzConstF Q α Atilde hQ :=
  (strongMonoConstF_le_paperStrongMonoConstF Q α Atilde hQ).trans
    (paperStrongMonoConstF_le_lipschitzConstF Q α Atilde hQ)

/-- Under `IsLQSpectralAssump`, `lipschitzConstF` is strictly positive. -/
theorem lipschitzConstF_pos {N n : ℕ} [NeZero N] [NeZero n]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} {α : ℝ} {Atilde : Matrix (Fin N) (Fin N) ℝ}
    {hQ : ∀ i, (Q i).IsHermitian} (hspec : IsLQSpectralAssump Q α Atilde hQ) :
    0 < lipschitzConstF Q α Atilde hQ :=
  (strongMonoConstF_pos_iff.mpr hspec).trans_le
    (strongMonoConstF_le_lipschitzConstF Q α Atilde hQ)

private theorem l2_opNorm_kronecker_one_fin {N n : ℕ} [NeZero n]
    (Atilde : Matrix (Fin N) (Fin N) ℝ) :
    ‖Atilde ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)‖ = ‖Atilde‖ := by
  rw [Matrix.l2_opNorm_kronecker, Matrix.l2_opNorm_one, mul_one]

/-- Norm bound `‖F(s, \tilde{A}) - F(s', \tilde{A})‖_2 ≤ L ‖s - s'‖_2` when $Q_i \succ 0$. -/
theorem norm_gameJacobian_sub_le {N n : ℕ} [NeZero N] [NeZero n]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (Atilde : Matrix (Fin N) (Fin N) ℝ) (hQ_pos : ∀ i, (Q i).PosDef)
    (s s' : NetworkStrategy N n) :
    ‖gameJacobian Q θ α Atilde s - gameJacobian Q θ α Atilde s'‖ ≤
      lipschitzConstF Q α Atilde (fun i ↦ (hQ_pos i).1) * ‖s - s'‖ := by
  let v := prodEuclidEquiv N n (s - s')
  have hv_norm : ‖v‖ = ‖s - s'‖ := (prodEuclidEquiv N n).norm_map (s - s')
  have hdiff :
      ‖gameJacobian Q θ α Atilde s - gameJacobian Q θ α Atilde s'‖ =
        ‖(blockDiagMatrix Q -
            (α / (N : ℝ)) • (Atilde ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))).toEuclideanLin
          v‖ := by
    rw [← (prodEuclidEquiv N n).norm_map, gameJacobian_sub_eq_kronecker]
  rw [hdiff, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
  have hB_psd : (blockDiagMatrix Q).PosSemidef := (posDef_blockDiagMatrix hQ_pos).posSemidef
  have hB_norm :
      ‖(blockDiagMatrix Q).toEuclideanLin v‖ ≤
        maxEigenvalue (isHermitian_blockDiagMatrix fun i ↦ (hQ_pos i).1) * ‖v‖ :=
    hB_psd.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm v
  have hK_norm :
      ‖(α / (N : ℝ)) • (Atilde ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v‖ ≤
        (|α| / (N : ℝ)) * ‖Atilde‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast]
    calc |α| / (N : ℝ) * ‖(Atilde ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v‖
        ≤ |α| / (N : ℝ) * (‖Atilde ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)‖ * ‖v‖) := by
          gcongr
          exact (Atilde ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).l2_opNorm_mulVec v
      _ = (|α| / (N : ℝ)) * ‖Atilde‖ * ‖v‖ := by
          rw [l2_opNorm_kronecker_one_fin, mul_assoc]
  calc ‖(blockDiagMatrix Q).toEuclideanLin v -
          (α / (N : ℝ)) • (Atilde ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v‖
      ≤ ‖(blockDiagMatrix Q).toEuclideanLin v‖ +
          ‖(α / (N : ℝ)) • (Atilde ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v‖ :=
        norm_sub_le _ _
    _ ≤ maxEigenvalue (isHermitian_blockDiagMatrix fun i ↦ (hQ_pos i).1) * ‖v‖ +
          (|α| / (N : ℝ)) * ‖Atilde‖ * ‖v‖ := add_le_add hB_norm hK_norm
    _ = lipschitzConstF Q α Atilde (fun i ↦ (hQ_pos i).1) * ‖s - s'‖ := by
        rw [hv_norm, lipschitzConstF_def]
        ring

/-- Global `LipschitzWith` bound for `gameJacobian Q θ α Atilde` with constant `lipschitzConstF`
when $Q_i \succ 0$. -/
theorem lipschitzWith_gameJacobian {N n : ℕ} [NeZero N] [NeZero n]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (Atilde : Matrix (Fin N) (Fin N) ℝ) (hQ_pos : ∀ i, (Q i).PosDef) :
    LipschitzWith
      ⟨lipschitzConstF Q α Atilde (fun i ↦ (hQ_pos i).1),
        (minEigenvalue_pos_of_posDef (posDef_blockDiagMatrix hQ_pos)).le.trans
          ((minEigenvalue_le_maxEigenvalue _).trans
            (le_add_of_nonneg_right (by positivity)))⟩
      (gameJacobian Q θ α Atilde) := by
  refine LipschitzWith.of_dist_le_mul fun s s' ↦ ?_
  rw [dist_eq_norm]
  exact norm_gameJacobian_sub_le θ α Atilde hQ_pos s s'

/-- Global $\mu$-strong monotonicity of `gameJacobian Q θ α Atilde` with modulus
$\mu = \lambda_{\min}(Q) - \frac{|\alpha|}{N} \|\tilde{A}\|_2$. -/
theorem isStronglyMonotoneOperatorOn_gameJacobian {N n : ℕ} [NeZero N] [NeZero n]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (Atilde : Matrix (Fin N) (Fin N) ℝ) (hQ : ∀ i, (Q i).IsHermitian) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ
      (strongMonoConstF Q α Atilde hQ) (gameJacobian Q θ α Atilde) := by
  intro s _ s' _
  let v := prodEuclidEquiv N n (s - s')
  have hv_norm : ‖v‖ = ‖s - s'‖ := (prodEuclidEquiv N n).norm_map (s - s')
  have hinner :
      inner ℝ (gameJacobian Q θ α Atilde s - gameJacobian Q θ α Atilde s') (s - s') =
        inner ℝ v ((blockDiagMatrix Q).toEuclideanLin v) -
          (α / (N : ℝ)) * inner ℝ v
            ((Atilde ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v) := by
    rw [← inner_prodEuclidEquiv, gameJacobian_sub_eq_kronecker, map_sub, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, real_inner_comm]
    congr 1
    rw [real_inner_comm]
  have hB_low :
      minEigenvalue (isHermitian_blockDiagMatrix hQ) * ‖v‖ ^ 2 ≤
        inner ℝ v ((blockDiagMatrix Q).toEuclideanLin v) :=
    (rayleigh_sandwich (isHermitian_blockDiagMatrix hQ) v).1
  have hK_bound :
      (α / (N : ℝ)) * inner ℝ v
          ((Atilde ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v) ≤
        (|α| / (N : ℝ)) * ‖Atilde‖ * ‖v‖ ^ 2 := by
    have habs :
        |(α / (N : ℝ)) * inner ℝ v
            ((Atilde ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v)| ≤
          (|α| / (N : ℝ)) * ‖Atilde‖ * ‖v‖ ^ 2 := by
      rw [abs_mul, abs_div, Nat.abs_cast]
      calc |α| / (N : ℝ) *
            |inner ℝ v ((Atilde ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v)|
          ≤ |α| / (N : ℝ) *
              (‖v‖ * ‖(Atilde ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v‖) := by
            gcongr
            exact abs_real_inner_le_norm _ _
        _ ≤ |α| / (N : ℝ) *
              (‖v‖ * (‖Atilde ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)‖ * ‖v‖)) := by
            gcongr
            exact (Atilde ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).l2_opNorm_mulVec v
        _ = (|α| / (N : ℝ)) * ‖Atilde‖ * ‖v‖ ^ 2 := by
            rw [l2_opNorm_kronecker_one_fin]
            ring
    exact (le_abs_self _).trans habs
  rw [hinner, ← hv_norm, strongMonoConstF_def]
  linarith

/-! ### 2. Lemma 2.2 Strong Monotonicity Discrepancy Counterexample -/

/-- Counterexample cost matrices $Q_1 = Q_2 = 2 \mathbb{I}_1$ for the Lemma 2.2 $\mu$
discrepancy. -/
def counterexampleQ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- Counterexample adjacency matrix $\tilde{A} = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0
\end{smallmatrix}\bigr)$ (loopless, $[0, 1]$-valued). -/
def counterexampleA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Counterexample compact convex strategy interval $[-1, 1] \subseteq \mathbb{R}^1$. -/
def counterexampleStrategySet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x.ofLp 0 ∈ Set.Icc (-1 : ℝ) 1}

/-- Each `counterexampleQ i` is positive definite. -/
theorem posDef_counterexampleQ (i : Fin 2) : (counterexampleQ i).PosDef := by
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  simpa [counterexampleQ] using h1.smul (by norm_num : (0 : ℝ) < 2)

/-- `counterexampleA` is a loopless $[0, 1]$-valued adjacency matrix with $\|\tilde{A}\|_2 = 1$. -/
theorem l2_opNorm_counterexampleA : ‖counterexampleA‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖counterexampleA.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, counterexampleA, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
    norm_num
    linarith
  · simpa [counterexampleA] using Matrix.norm_apply_le_l2_opNorm counterexampleA 0 1

/-- The counterexample parameters ($N = 2, n = 1, Q_i = 2, \alpha = -2,
\tilde{A} = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$) satisfy
`IsNonnegNoSelfLoopMatrix` and `IsLQUniqueEqAssump`, yet `gameJacobian` fails strong monotonicity
with modulus $\mu_{\mathrm{paper}} = \lambda_{\min}(Q) - \frac{\alpha}{N}\|\tilde{A}\|_2 = 3$. -/
theorem not_isStronglyMonotoneOperatorOn_gameJacobian_paper_mu :
    IsNonnegNoSelfLoopMatrix counterexampleA ∧
      IsLQUniqueEqAssump counterexampleQ (-2 : ℝ) counterexampleA
        (fun i ↦ (posDef_counterexampleQ i).1)
        (fun _ : Fin 2 ↦ counterexampleStrategySet) counterexampleStrategySet ∧
      ¬ GameTheory.IsStronglyMonotoneOperatorOn
          (GameTheory.piLpStrategySet (fun _ : Fin 2 ↦ counterexampleStrategySet))
          (paperStrongMonoConstF counterexampleQ (-2 : ℝ) counterexampleA
            (fun i ↦ (posDef_counterexampleQ i).1))
          (gameJacobian counterexampleQ 0 (-2 : ℝ) counterexampleA) := by
  have hA_loopless : IsNonnegNoSelfLoopMatrix counterexampleA := by
    refine ⟨fun i j ↦ ?_, fun i ↦ by simp [counterexampleA]⟩
    simp only [counterexampleA, Matrix.of_apply]
    split_ifs <;> constructor <;> norm_num
  have hQeq : blockDiagMatrix counterexampleQ =
      (2 : ℝ) • (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) := by
    ext ⟨i, l⟩ ⟨j, r⟩
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases r <;>
      simp [blockDiagMatrix_apply, counterexampleQ]
  have hmin :
      minEigenvalue (isHermitian_blockDiagMatrix fun i ↦ (posDef_counterexampleQ i).1) = 2 := by
    have h1 := minEigenvalue_smul_one (ι := Fin 2 × Fin 1) 2
    convert h1 using 2
  have hS_assump : IsLQStrategySetAssump (fun _ : Fin 2 ↦ counterexampleStrategySet)
      counterexampleStrategySet := by
    have heq : counterexampleStrategySet =
        (EuclideanSpace.equiv (Fin 1) ℝ).symm ''
          Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (-1) 1) := by
      ext x
      simp only [counterexampleStrategySet, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi,
        Set.mem_univ, forall_const, Fin.forall_fin_one]
      refine ⟨fun hx ↦ ⟨fun _ ↦ x.ofLp 0, hx, ?_⟩, ?_⟩
      · ext i
        fin_cases i
        rfl
      · rintro ⟨y, hy, rfl⟩
        exact hy
    have hne : counterexampleStrategySet.Nonempty := ⟨0, by simp [counterexampleStrategySet]⟩
    have hconv : Convex ℝ counterexampleStrategySet := by
      intro x hx y hy a b ha hb hab
      simp only [counterexampleStrategySet, Set.mem_ofPred_eq, WithLp.ofLp_add, Pi.add_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      exact ⟨by nlinarith [hx.1, hy.1, hab], by nlinarith [hx.2, hy.2, hab]⟩
    have hcomp : IsCompact counterexampleStrategySet := by
      rw [heq]
      exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
        (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous
    exact ⟨fun _ ↦ ⟨hne, hconv, hcomp⟩, hcomp, fun _ ↦ Set.Subset.rfl⟩
  have huniq :
      IsLQUniqueEqAssump counterexampleQ (-2 : ℝ) counterexampleA
        (fun i ↦ (posDef_counterexampleQ i).1)
        (fun _ : Fin 2 ↦ counterexampleStrategySet) counterexampleStrategySet := by
    refine ⟨hS_assump, ?_⟩
    rw [isLQSpectralAssump_iff, hmin, l2_opNorm_counterexampleA]
    norm_num
  refine ⟨hA_loopless, huniq, fun hstrong ↦ ?_⟩
  let s₁ : NetworkStrategy 2 1 :=
    WithLp.toLp 2 fun i : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ if i = 0 then (1 : ℝ) else (-1 : ℝ)
  have hs₁ : s₁ ∈ GameTheory.piLpStrategySet (fun _ : Fin 2 ↦ counterexampleStrategySet) := by
    intro i
    fin_cases i <;> simp [s₁, counterexampleStrategySet]
  have hs₀ : (0 : NetworkStrategy 2 1) ∈
      GameTheory.piLpStrategySet (fun _ : Fin 2 ↦ counterexampleStrategySet) := by
    intro i
    simp [counterexampleStrategySet]
  have hineq := hstrong s₁ hs₁ 0 hs₀
  have hmu_paper :
      paperStrongMonoConstF counterexampleQ (-2 : ℝ) counterexampleA
        (fun i ↦ (posDef_counterexampleQ i).1) = 3 := by
    rw [paperStrongMonoConstF_def, hmin, l2_opNorm_counterexampleA]
    norm_num
  have hnorm_sq : ‖s₁ - (0 : NetworkStrategy 2 1)‖ ^ 2 = 2 := by
    rw [sub_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [s₁, EuclideanSpace.norm_sq_eq]
    norm_num
  have hF0 : gameJacobian counterexampleQ 0 (-2 : ℝ) counterexampleA 0 = 0 := by
    ext i l
    simp [gameJacobian_apply]
  have hinner_val :
      inner ℝ (gameJacobian counterexampleQ 0 (-2 : ℝ) counterexampleA s₁ -
        gameJacobian counterexampleQ 0 (-2 : ℝ) counterexampleA 0)
        (s₁ - (0 : NetworkStrategy 2 1)) = 2 := by
    rw [hF0, sub_zero, sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
    simp [s₁, PiLp.inner_apply, gameJacobian_apply, counterexampleQ, counterexampleA]
    norm_num
  rw [hmu_paper, hnorm_sq, hinner_val] at hineq
  linarith

/-! ### 3. Lemma 2.1: Variational Inequality Equivalence and Uniqueness -/

/-- Lemma 2.1 (`\label{lem:VI}`, first part): under Assumption 1(i), $Q_i = Q_i^\top \succ 0$,
and $\tilde{A}_{ii} = 0$, a strategy profile $\bar{s}$ is a Nash equilibrium of
$\mathcal{G}(Q, \theta, \alpha, \tilde{A})$ if and only if it solves the Stampacchia variational
inequality $\langle F(\bar{s}, \tilde{A}), s - \bar{s} \rangle \ge 0$ for all $s \in \mathcal{S}$.
-/
theorem isLQNashEquilibrium_iff_vi {N n : ℕ}
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {Atilde : Matrix (Fin N) (Fin N) ℝ} (hQ_pos : ∀ i, (Q i).PosDef)
    (hA_diag : ∀ i, Atilde i i = 0)
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsLQStrategySetAssump S Sbar) (sbar : NetworkStrategy N n) :
    IsLQNashEquilibrium Q θ α Atilde S sbar ↔
      GameTheory.IsVariationalInequalitySol (GameTheory.piLpStrategySet S)
        (gameJacobian Q θ α Atilde) sbar := by
  rw [isLQNashEquilibrium_iff_gameTheory,
    GameTheory.isNashEquilibriumOn_iff_isVariationalInequalitySol_pseudogradient
      (r := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
      (fun i _ _ ↦ (concaveOn_lqNegUtility θ α (fun j ↦ (hQ_pos j).posSemidef) hA_diag i _).subset
        (Set.subset_univ _) (hS.1 i).2.1)
      (fun i x _ ↦ by
        have h := hasGradientAt_lqNegUtility θ α (fun j ↦ (hQ_pos j).1.isSymm) hA_diag i
          (WithLp.toLp 2 x)
        simpa only [WithLp.ofLp_toLp, PiLp.toLp_apply] using h.differentiableAt)]
  simp only [GameTheory.isVariationalInequalitySol_iff,
    gameJacobian_eq_weightedNegPseudogradient θ α (fun j ↦ (hQ_pos j).1.isSymm) hA_diag]

/-- Lemma 2.1 (`\label{lem:VI}`, second part): under Assumption 1 (`\label{a:eq_uniq}`),
$Q_i = Q_i^\top \succ 0$, and $\tilde{A}_{ii} = 0$, the game Jacobian $F(\cdot, \tilde{A})$ is
strongly monotone and $\mathcal{G}(Q, \theta, \alpha, \tilde{A})$ admits a unique Nash
equilibrium. -/
theorem existsUnique_isLQNashEquilibrium {N n : ℕ} [NeZero N] [NeZero n]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {Atilde : Matrix (Fin N) (Fin N) ℝ} (hQ_pos : ∀ i, (Q i).PosDef)
    (hA_diag : ∀ i, Atilde i i = 0)
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hAssump : IsLQUniqueEqAssump Q α Atilde (fun i ↦ (hQ_pos i).1) S Sbar) :
    ∃! sbar : NetworkStrategy N n, IsLQNashEquilibrium Q θ α Atilde S sbar := by
  obtain ⟨hS, hspec⟩ := hAssump
  have hQ_herm : ∀ i, (Q i).IsHermitian := fun i ↦ (hQ_pos i).1
  have hmu : 0 < strongMonoConstF Q α Atilde hQ_herm := strongMonoConstF_pos_iff.mpr hspec
  have hmuL : strongMonoConstF Q α Atilde hQ_herm ≤ lipschitzConstF Q α Atilde hQ_herm :=
    strongMonoConstF_le_lipschitzConstF Q α Atilde hQ_herm
  have hstrong_S :
      GameTheory.IsStronglyMonotoneOperatorOn (GameTheory.piLpStrategySet S)
        (strongMonoConstF Q α Atilde hQ_herm) (gameJacobian Q θ α Atilde) :=
    fun s _ s' _ ↦ isStronglyMonotoneOperatorOn_gameJacobian θ α Atilde hQ_herm s trivial s' trivial
  have hlip_S :
      ∀ s ∈ GameTheory.piLpStrategySet S, ∀ s' ∈ GameTheory.piLpStrategySet S,
        ‖gameJacobian Q θ α Atilde s - gameJacobian Q θ α Atilde s'‖ ≤
          lipschitzConstF Q α Atilde hQ_herm * ‖s - s'‖ :=
    fun s _ s' _ ↦ norm_gameJacobian_sub_le θ α Atilde hQ_pos s s'
  obtain ⟨sbar, hsbar_vi, hsbar_uniq⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      (GameTheory.nonempty_piLpStrategySet fun i ↦ (hS.1 i).1)
      (GameTheory.isComplete_piLpStrategySet fun i ↦ (hS.1 i).2.2.isClosed)
      (GameTheory.convex_piLpStrategySet fun i ↦ (hS.1 i).2.1)
      hmu hmuL hstrong_S hlip_S
  refine ⟨sbar, (isLQNashEquilibrium_iff_vi θ α hQ_pos hA_diag hS sbar).mpr hsbar_vi,
    fun s' hs' ↦ hsbar_uniq s' ((isLQNashEquilibrium_iff_vi θ α hQ_pos hA_diag hS s').mp hs')⟩

/-! ### 4. Coordinatewise Projection and Lemma 2.2 (Static Projected Gradient Play) -/

/-- Orthogonal projection onto the product strategy set $\mathcal{S} = \prod_{i=1}^N
\mathcal{S}_i$ in `NetworkStrategy N n` acts coordinatewise via $\Pi_{\mathcal{S}_i}$ (Remark 1). -/
theorem hilbertProjection_piLpStrategySet_apply {N n : ℕ}
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (z : NetworkStrategy N n) (i : Fin N) :
    GameTheory.hilbertProjection (GameTheory.piLpStrategySet S)
        (GameTheory.nonempty_piLpStrategySet hne)
        (GameTheory.isComplete_piLpStrategySet fun j ↦ (hcomp j).isClosed)
        (GameTheory.convex_piLpStrategySet hconv) z i =
      GameTheory.hilbertProjection (S i) (hne i) (hcomp i) (hconv i) (z i) := by
  let p : NetworkStrategy N n := WithLp.toLp 2 fun j : Fin N ↦
    GameTheory.hilbertProjection (S j) (hne j) (hcomp j) (hconv j) (z j)
  have hp : p = GameTheory.hilbertProjection (GameTheory.piLpStrategySet S)
      (GameTheory.nonempty_piLpStrategySet hne)
      (GameTheory.isComplete_piLpStrategySet fun j ↦ (hcomp j).isClosed)
      (GameTheory.convex_piLpStrategySet hconv) z := by
    rw [GameTheory.eq_hilbertProjection_iff]
    refine ⟨fun j ↦ GameTheory.hilbertProjection_mem (S j) (hne j) (hcomp j) (hconv j) (z j),
      fun y hy ↦ ?_⟩
    rw [PiLp.inner_apply]
    exact Finset.sum_nonpos fun j _ ↦
      GameTheory.inner_hilbertProjection_le_zero (hne j) (hcomp j) (hconv j) (z j) (hy j)
  exact congrArg (fun w : NetworkStrategy N n ↦ w i) hp.symm

/-- Projected gradient dynamics $s^{k+1} = \Pi_{\mathcal{S}}[s^k - \tau F(s^k, \tilde{A})]$ over
the static network $\tilde{A}$ (`\label{eq:grad_dyn}`). -/
noncomputable def staticGradDyn {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℝ) (s₀ : NetworkStrategy N n) : ℕ → NetworkStrategy N n
  | 0 => s₀
  | k + 1 =>
    let sk := staticGradDyn Q θ α Atilde S hne hcomp hconv τ s₀ k
    GameTheory.hilbertProjection (GameTheory.piLpStrategySet S)
      (GameTheory.nonempty_piLpStrategySet hne)
      (GameTheory.isComplete_piLpStrategySet fun j ↦ (hcomp j).isClosed)
      (GameTheory.convex_piLpStrategySet hconv)
      (sk - τ • gameJacobian Q θ α Atilde sk)

/-- Definitional expansion of `staticGradDyn`. -/
theorem staticGradDyn_def {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℝ) (s₀ : NetworkStrategy N n) (k : ℕ) :
    staticGradDyn Q θ α Atilde S hne hcomp hconv τ s₀ k =
      match k with
      | 0 => s₀
      | m + 1 =>
        let sm := staticGradDyn Q θ α Atilde S hne hcomp hconv τ s₀ m
        GameTheory.hilbertProjection (GameTheory.piLpStrategySet S)
          (GameTheory.nonempty_piLpStrategySet hne)
          (GameTheory.isComplete_piLpStrategySet fun j ↦ (hcomp j).isClosed)
          (GameTheory.convex_piLpStrategySet hconv)
          (sm - τ • gameJacobian Q θ α Atilde sm) := by
  cases k <;> rfl

/-- Initial value `staticGradDyn ... 0 = s₀`. -/
@[simp, grind =]
theorem staticGradDyn_zero {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℝ) (s₀ : NetworkStrategy N n) :
    staticGradDyn Q θ α Atilde S hne hcomp hconv τ s₀ 0 = s₀ :=
  rfl

/-- One-step recursion for `staticGradDyn`. -/
@[simp, grind =]
theorem staticGradDyn_succ {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℝ) (s₀ : NetworkStrategy N n) (k : ℕ) :
    staticGradDyn Q θ α Atilde S hne hcomp hconv τ s₀ (k + 1) =
      GameTheory.hilbertProjection (GameTheory.piLpStrategySet S)
        (GameTheory.nonempty_piLpStrategySet hne)
        (GameTheory.isComplete_piLpStrategySet fun j ↦ (hcomp j).isClosed)
        (GameTheory.convex_piLpStrategySet hconv)
        (staticGradDyn Q θ α Atilde S hne hcomp hconv τ s₀ k -
          τ • gameJacobian Q θ α Atilde (staticGradDyn Q θ α Atilde S hne hcomp hconv τ s₀ k)) :=
  rfl

/-- Coordinatewise update formula of Remark 1 for `staticGradDyn`. -/
theorem staticGradDyn_apply {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℝ) (s₀ : NetworkStrategy N n) (k : ℕ) (i : Fin N) :
    staticGradDyn Q θ α Atilde S hne hcomp hconv τ s₀ (k + 1) i =
      GameTheory.hilbertProjection (S i) (hne i) (hcomp i) (hconv i)
        (staticGradDyn Q θ α Atilde S hne hcomp hconv τ s₀ k i -
          τ • ((Q i).toEuclideanLin (staticGradDyn Q θ α Atilde S hne hcomp hconv τ s₀ k i) -
            θ i - (α / (N : ℝ)) • ∑ j : Fin N,
              Atilde i j • staticGradDyn Q θ α Atilde S hne hcomp hconv τ s₀ k j)) := by
  rw [staticGradDyn_succ, hilbertProjection_piLpStrategySet_apply]
  rfl

/-- Every iterate $s^k$ of `staticGradDyn` starting in $\mathcal{S}$ remains in $\mathcal{S}$. -/
theorem staticGradDyn_mem {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℝ) {s₀ : NetworkStrategy N n}
    (hs₀ : s₀ ∈ GameTheory.piLpStrategySet S) (k : ℕ) :
    staticGradDyn Q θ α Atilde S hne hcomp hconv τ s₀ k ∈ GameTheory.piLpStrategySet S := by
  cases k with
  | zero => exact hs₀
  | succ m =>
    rw [staticGradDyn_succ]
    exact GameTheory.hilbertProjection_mem _ _ _ _ _

/-- Operator contraction estimate for the affine forward step $s \mapsto s - \tau F(s, \tilde{A})$:
for any $\tau > 0$,
$$\|(s - s') - \tau (F(s, \tilde{A}) - F(s', \tilde{A}))\|_2 \le
  \max(1 - \tau \mu, \tau L - 1) \|s - s'\|_2.$$ -/
theorem norm_sub_smul_gameJacobian_sub_le {N n : ℕ} [NeZero N] [NeZero n]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (Atilde : Matrix (Fin N) (Fin N) ℝ) (hQ : ∀ i, (Q i).IsHermitian)
    {τ : ℝ} (hτ : 0 < τ) (s s' : NetworkStrategy N n) :
    ‖(s - s') - τ • (gameJacobian Q θ α Atilde s - gameJacobian Q θ α Atilde s')‖ ≤
      max (1 - τ * strongMonoConstF Q α Atilde hQ)
        (τ * lipschitzConstF Q α Atilde hQ - 1) * ‖s - s'‖ := by
  let B := blockDiagMatrix Q
  have hB : B.IsHermitian := isHermitian_blockDiagMatrix hQ
  let E := (α / (N : ℝ)) • (Atilde ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
  let v := prodEuclidEquiv N n (s - s')
  have hv_norm : ‖v‖ = ‖s - s'‖ := (prodEuclidEquiv N n).norm_map (s - s')
  have hrew :
      prodEuclidEquiv N n
          ((s - s') - τ • (gameJacobian Q θ α Atilde s - gameJacobian Q θ α Atilde s')) =
        (v - τ • B.toEuclideanLin v) + τ • E.toEuclideanLin v := by
    rw [map_sub, map_smul, gameJacobian_sub_eq_kronecker, map_sub Matrix.toEuclideanLin,
      LinearMap.sub_apply, smul_sub]
    dsimp only [B, E, v]
    abel
  let rB := max (1 - τ * minEigenvalue hB) (τ * maxEigenvalue hB - 1)
  have hrB_nonneg : 0 ≤ rB := by
    have heig := minEigenvalue_le_maxEigenvalue hB
    have hsum : (1 - τ * minEigenvalue hB) + (τ * maxEigenvalue hB - 1) =
        τ * (maxEigenvalue hB - minEigenvalue hB) := by ring
    have hpos : 0 ≤ (1 - τ * minEigenvalue hB) + (τ * maxEigenvalue hB - 1) := by
      rw [hsum]
      exact mul_nonneg hτ.le (sub_nonneg.mpr heig)
    rcases le_or_gt 0 (1 - τ * minEigenvalue hB) with h1 | h1
    · exact h1.trans (le_max_left _ _)
    · exact (by linarith : 0 ≤ τ * maxEigenvalue hB - 1).trans (le_max_right _ _)
  have hB_step : ‖v - τ • B.toEuclideanLin v‖ ≤ rB * ‖v‖ := by
    have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
    let b := hT.eigenvectorBasis finrank_euclideanSpace
    have hparseval : ∑ k : Fin (Fintype.card (Fin N × Fin n)), ‖b.repr v k‖ ^ 2 = ‖v‖ ^ 2 := by
      simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right v
    have hrepr : ∀ k : Fin (Fintype.card (Fin N × Fin n)),
        b.repr (v - τ • B.toEuclideanLin v) k = (1 - τ * hB.eigenvalues₀ k) * b.repr v k := by
      intro k
      simp only [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        b.repr_apply_apply]
      rw [← hT (b k) v]
      have heig_vec : B.toEuclideanLin (b k) = hB.eigenvalues₀ k • b k := by
        simpa only [b, Matrix.IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, id_eq] using
          hT.apply_eigenvectorBasis finrank_euclideanSpace k
      rw [heig_vec, real_inner_smul_left]
      ring
    have hsq : ‖v - τ • B.toEuclideanLin v‖ ^ 2 ≤ (rB * ‖v‖) ^ 2 := by
      have hnorm_sum :
          ‖v - τ • B.toEuclideanLin v‖ ^ 2 =
            ∑ k : Fin (Fintype.card (Fin N × Fin n)),
              ‖b.repr (v - τ • B.toEuclideanLin v) k‖ ^ 2 := by
        simpa only [b.repr_apply_apply] using
          (b.sum_sq_norm_inner_right (v - τ • B.toEuclideanLin v)).symm
      rw [hnorm_sum, mul_pow, ← hparseval, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [hrepr k, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hk_low : minEigenvalue hB ≤ hB.eigenvalues₀ k :=
        hB.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp; have := k.isLt; omega)
      have hk_high : hB.eigenvalues₀ k ≤ maxEigenvalue hB :=
        hB.eigenvalues₀_antitone (Fin.zero_le k)
      have habs_le : |1 - τ * hB.eigenvalues₀ k| ≤ rB := by
        rw [abs_le]
        constructor
        · have : τ * hB.eigenvalues₀ k ≤ τ * maxEigenvalue hB :=
            mul_le_mul_of_nonneg_left hk_high hτ.le
          linarith [le_max_right (1 - τ * minEigenvalue hB) (τ * maxEigenvalue hB - 1)]
        · have : τ * minEigenvalue hB ≤ τ * hB.eigenvalues₀ k :=
            mul_le_mul_of_nonneg_left hk_low hτ.le
          linarith [le_max_left (1 - τ * minEigenvalue hB) (τ * maxEigenvalue hB - 1)]
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg hrB_nonneg])
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hrB_nonneg (norm_nonneg v)) hsq
  have hE_step : ‖τ • E.toEuclideanLin v‖ ≤ τ * ((|α| / (N : ℝ)) * ‖Atilde‖) * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg hτ.le]
    dsimp only [E]
    rw [map_smul, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast]
    calc τ * (|α| / (N : ℝ) * ‖(Atilde ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v‖)
        ≤ τ * (|α| / (N : ℝ) * (‖Atilde ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)‖ * ‖v‖)) := by
          gcongr
          exact (Atilde ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).l2_opNorm_mulVec v
      _ = τ * ((|α| / (N : ℝ)) * ‖Atilde‖) * ‖v‖ := by
          rw [l2_opNorm_kronecker_one_fin]
          ring
  have hmax_eq :
      rB + τ * ((|α| / (N : ℝ)) * ‖Atilde‖) =
        max (1 - τ * strongMonoConstF Q α Atilde hQ)
          (τ * lipschitzConstF Q α Atilde hQ - 1) := by
    dsimp only [rB, B]
    rw [strongMonoConstF_def, lipschitzConstF_def]
    rcases le_total (1 - τ * minEigenvalue hB) (τ * maxEigenvalue hB - 1) with hle | hge
    · rw [max_eq_right hle, max_eq_right (by linarith)]
      ring
    · rw [max_eq_left hge, max_eq_left (by linarith)]
      ring
  calc ‖(s - s') - τ • (gameJacobian Q θ α Atilde s - gameJacobian Q θ α Atilde s')‖
      = ‖prodEuclidEquiv N n
          ((s - s') - τ • (gameJacobian Q θ α Atilde s - gameJacobian Q θ α Atilde s'))‖ :=
        ((prodEuclidEquiv N n).norm_map _).symm
    _ = ‖(v - τ • B.toEuclideanLin v) + τ • E.toEuclideanLin v‖ := by rw [hrew]
    _ ≤ ‖v - τ • B.toEuclideanLin v‖ + ‖τ • E.toEuclideanLin v‖ := norm_add_le _ _
    _ ≤ rB * ‖v‖ + τ * ((|α| / (N : ℝ)) * ‖Atilde‖) * ‖v‖ := add_le_add hB_step hE_step
    _ = (rB + τ * ((|α| / (N : ℝ)) * ‖Atilde‖)) * ‖v‖ := by ring
    _ = max (1 - τ * strongMonoConstF Q α Atilde hQ)
          (τ * lipschitzConstF Q α Atilde hQ - 1) * ‖s - s'‖ := by rw [hmax_eq, hv_norm]

/-- One-step distance contraction for `staticGradDyn` around the unique Nash equilibrium
$\bar{s}$. -/
theorem norm_staticGradDyn_step_le {N n : ℕ} [NeZero N] [NeZero n]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {Atilde : Matrix (Fin N) (Fin N) ℝ} (hQ_pos : ∀ i, (Q i).PosDef)
    (hA_diag : ∀ i, Atilde i i = 0)
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsLQStrategySetAssump S Sbar)
    {τ : ℝ} (hτ : 0 < τ) {sbar : NetworkStrategy N n}
    (hsbar : IsLQNashEquilibrium Q θ α Atilde S sbar) (s₀ : NetworkStrategy N n) (k : ℕ) :
    ‖staticGradDyn Q θ α Atilde S (fun i ↦ (hS.1 i).1)
        (fun i ↦ (hS.1 i).2.2.isComplete) (fun i ↦ (hS.1 i).2.1) τ s₀ (k + 1) - sbar‖ ≤
      max (1 - τ * strongMonoConstF Q α Atilde (fun i ↦ (hQ_pos i).1))
        (τ * lipschitzConstF Q α Atilde (fun i ↦ (hQ_pos i).1) - 1) *
        ‖staticGradDyn Q θ α Atilde S (fun i ↦ (hS.1 i).1)
          (fun i ↦ (hS.1 i).2.2.isComplete) (fun i ↦ (hS.1 i).2.1) τ s₀ k - sbar‖ := by
  let hne := fun i ↦ (hS.1 i).1
  let hcomp := fun i ↦ (hS.1 i).2.2.isComplete
  let hconv := fun i ↦ (hS.1 i).2.1
  let sk := staticGradDyn Q θ α Atilde S hne hcomp hconv τ s₀ k
  have hsbar_fix :
      GameTheory.hilbertProjection (GameTheory.piLpStrategySet S)
        (GameTheory.nonempty_piLpStrategySet hne)
        (GameTheory.isComplete_piLpStrategySet fun j ↦ (hcomp j).isClosed)
        (GameTheory.convex_piLpStrategySet hconv)
        (sbar - τ • gameJacobian Q θ α Atilde sbar) = sbar :=
    (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq _ _ _ hτ).mp
      ((isLQNashEquilibrium_iff_vi θ α hQ_pos hA_diag hS sbar).mp hsbar)
  have hproj :
      ‖staticGradDyn Q θ α Atilde S hne hcomp hconv τ s₀ (k + 1) - sbar‖ ≤
        ‖(sk - sbar) - τ • (gameJacobian Q θ α Atilde sk - gameJacobian Q θ α Atilde sbar)‖ := by
    rw [staticGradDyn_succ]
    conv_lhs => rw [← hsbar_fix]
    have h1 := (GameTheory.lipschitzWith_one_hilbertProjection (GameTheory.piLpStrategySet S)
      (GameTheory.nonempty_piLpStrategySet hne)
      (GameTheory.isComplete_piLpStrategySet fun j ↦ (hcomp j).isClosed)
      (GameTheory.convex_piLpStrategySet hconv)).dist_le_mul
      (sk - τ • gameJacobian Q θ α Atilde sk) (sbar - τ • gameJacobian Q θ α Atilde sbar)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1
    have hrew : (sk - τ • gameJacobian Q θ α Atilde sk) -
        (sbar - τ • gameJacobian Q θ α Atilde sbar) =
        (sk - sbar) - τ • (gameJacobian Q θ α Atilde sk - gameJacobian Q θ α Atilde sbar) := by
      rw [smul_sub]
      abel
    rwa [hrew] at h1
  exact hproj.trans (norm_sub_smul_gameJacobian_sub_le θ α Atilde
    (fun i ↦ (hQ_pos i).1) hτ sk sbar)

/-- Geometric convergence of `staticGradDyn` to the unique Nash equilibrium for all step sizes
$0 < \tau < 2 / L$. -/
theorem tendsto_staticGradDyn_of_lt_two_div {N n : ℕ} [NeZero N] [NeZero n]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {Atilde : Matrix (Fin N) (Fin N) ℝ} (hQ_pos : ∀ i, (Q i).PosDef)
    (hA_diag : ∀ i, Atilde i i = 0)
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hAssump : IsLQUniqueEqAssump Q α Atilde (fun i ↦ (hQ_pos i).1) S Sbar)
    {τ : ℝ} (hτ_pos : 0 < τ)
    (hτ_lt : τ < 2 / lipschitzConstF Q α Atilde (fun i ↦ (hQ_pos i).1))
    (s₀ : NetworkStrategy N n) :
    ∃! sbar : NetworkStrategy N n, IsLQNashEquilibrium Q θ α Atilde S sbar ∧
      Tendsto (staticGradDyn Q θ α Atilde S (fun i ↦ (hAssump.1.1 i).1)
        (fun i ↦ (hAssump.1.1 i).2.2.isComplete) (fun i ↦ (hAssump.1.1 i).2.1) τ s₀)
        atTop (𝓝 sbar) := by
  obtain ⟨sbar, hsbar, hsbar_uniq⟩ := existsUnique_isLQNashEquilibrium θ α hQ_pos hA_diag hAssump
  refine ⟨sbar, ⟨hsbar, ?_⟩, fun s' ⟨hs', _⟩ ↦ hsbar_uniq s' hs'⟩
  have hQ_herm : ∀ i, (Q i).IsHermitian := fun i ↦ (hQ_pos i).1
  have hmu : 0 < strongMonoConstF Q α Atilde hQ_herm := strongMonoConstF_pos_iff.mpr hAssump.2
  have hL : 0 < lipschitzConstF Q α Atilde hQ_herm := lipschitzConstF_pos hAssump.2
  let c := max (1 - τ * strongMonoConstF Q α Atilde hQ_herm)
    (τ * lipschitzConstF Q α Atilde hQ_herm - 1)
  have hc_nonneg : 0 ≤ c := by
    have hmuL := strongMonoConstF_le_lipschitzConstF Q α Atilde hQ_herm
    have hsum : (1 - τ * strongMonoConstF Q α Atilde hQ_herm) +
        (τ * lipschitzConstF Q α Atilde hQ_herm - 1) =
        τ * (lipschitzConstF Q α Atilde hQ_herm - strongMonoConstF Q α Atilde hQ_herm) := by ring
    have hpos : 0 ≤ (1 - τ * strongMonoConstF Q α Atilde hQ_herm) +
        (τ * lipschitzConstF Q α Atilde hQ_herm - 1) := by
      rw [hsum]
      exact mul_nonneg hτ_pos.le (sub_nonneg.mpr hmuL)
    rcases le_or_gt 0 (1 - τ * strongMonoConstF Q α Atilde hQ_herm) with h1 | h1
    · exact h1.trans (le_max_left _ _)
    · exact (by linarith : 0 ≤ τ * lipschitzConstF Q α Atilde hQ_herm - 1).trans (le_max_right _ _)
  have hc_lt : c < 1 := by
    refine max_lt ?_ ?_
    · linarith [mul_pos hτ_pos hmu]
    · have hτL : τ * lipschitzConstF Q α Atilde hQ_herm < 2 := (lt_div_iff₀ hL).mp hτ_lt
      linarith
  let hne := fun i ↦ (hAssump.1.1 i).1
  let hcomp := fun i ↦ (hAssump.1.1 i).2.2.isComplete
  let hconv := fun i ↦ (hAssump.1.1 i).2.1
  let seq := staticGradDyn Q θ α Atilde S hne hcomp hconv τ s₀
  have hpow : ∀ k : ℕ, ‖seq k - sbar‖ ≤ c ^ k * ‖s₀ - sbar‖ := by
    intro k
    induction k with
    | zero => simp [seq]
    | succ m ih =>
      calc ‖seq (m + 1) - sbar‖
          ≤ c * ‖seq m - sbar‖ :=
            norm_staticGradDyn_step_le θ α hQ_pos hA_diag hAssump.1 hτ_pos hsbar s₀ m
        _ ≤ c * (c ^ m * ‖s₀ - sbar‖) := mul_le_mul_of_nonneg_left ih hc_nonneg
        _ = c ^ (m + 1) * ‖s₀ - sbar‖ := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg _) hpow ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nonneg hc_lt).mul_const ‖s₀ - sbar‖

/-- Lemma 2.2 (`\label{lem:static_dyn}`, repaired with $\mu = \lambda_{\min}(Q) -
\frac{|\alpha|}{N}\|\tilde{A}\|_2$): for $0 < \tau < 2 \mu / L^2$ and any $s^0 \in \mathcal{S}$,
the static projected gradient dynamics `staticGradDyn` converge to the unique Nash equilibrium of
$\mathcal{G}(Q, \theta, \alpha, \tilde{A})$. -/
theorem tendsto_staticGradDyn {N n : ℕ} [NeZero N] [NeZero n]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {Atilde : Matrix (Fin N) (Fin N) ℝ} (hQ_pos : ∀ i, (Q i).PosDef)
    (hA_diag : ∀ i, Atilde i i = 0)
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hAssump : IsLQUniqueEqAssump Q α Atilde (fun i ↦ (hQ_pos i).1) S Sbar)
    {τ : ℝ} (hτ_pos : 0 < τ)
    (hτ_lt : τ < 2 * strongMonoConstF Q α Atilde (fun i ↦ (hQ_pos i).1) /
      lipschitzConstF Q α Atilde (fun i ↦ (hQ_pos i).1) ^ 2)
    (s₀ : NetworkStrategy N n) :
    ∃! sbar : NetworkStrategy N n, IsLQNashEquilibrium Q θ α Atilde S sbar ∧
      Tendsto (staticGradDyn Q θ α Atilde S (fun i ↦ (hAssump.1.1 i).1)
        (fun i ↦ (hAssump.1.1 i).2.2.isComplete) (fun i ↦ (hAssump.1.1 i).2.1) τ s₀)
        atTop (𝓝 sbar) := by
  have hQ_herm : ∀ i, (Q i).IsHermitian := fun i ↦ (hQ_pos i).1
  have hL : 0 < lipschitzConstF Q α Atilde hQ_herm := lipschitzConstF_pos hAssump.2
  have hmuL : strongMonoConstF Q α Atilde hQ_herm ≤ lipschitzConstF Q α Atilde hQ_herm :=
    strongMonoConstF_le_lipschitzConstF Q α Atilde hQ_herm
  have hdiv_le :
      2 * strongMonoConstF Q α Atilde hQ_herm / lipschitzConstF Q α Atilde hQ_herm ^ 2 ≤
        2 / lipschitzConstF Q α Atilde hQ_herm := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hL) hL]
    nlinarith
  exact tendsto_staticGradDyn_of_lt_two_div θ α hQ_pos hA_diag hAssump hτ_pos
    (hτ_lt.trans_le hdiv_le) s₀

/-- Lemma 2.2 (`\label{lem:static_dyn}`) convergence conclusion under the paper's step-size bound
$0 < \tau < 2 \mu_{\mathrm{paper}} / L^2$ with $\mu_{\mathrm{paper}} = \lambda_{\min}(Q) -
\frac{\alpha}{N} \|\tilde{A}\|_2$. -/
theorem tendsto_staticGradDyn_paper_step_bound {N n : ℕ} [NeZero N] [NeZero n]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {Atilde : Matrix (Fin N) (Fin N) ℝ} (hQ_pos : ∀ i, (Q i).PosDef)
    (hA_diag : ∀ i, Atilde i i = 0)
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hAssump : IsLQUniqueEqAssump Q α Atilde (fun i ↦ (hQ_pos i).1) S Sbar)
    {τ : ℝ} (hτ_pos : 0 < τ)
    (hτ_lt : τ < 2 * paperStrongMonoConstF Q α Atilde (fun i ↦ (hQ_pos i).1) /
      lipschitzConstF Q α Atilde (fun i ↦ (hQ_pos i).1) ^ 2)
    (s₀ : NetworkStrategy N n) :
    ∃! sbar : NetworkStrategy N n, IsLQNashEquilibrium Q θ α Atilde S sbar ∧
      Tendsto (staticGradDyn Q θ α Atilde S (fun i ↦ (hAssump.1.1 i).1)
        (fun i ↦ (hAssump.1.1 i).2.2.isComplete) (fun i ↦ (hAssump.1.1 i).2.1) τ s₀)
        atTop (𝓝 sbar) := by
  have hQ_herm : ∀ i, (Q i).IsHermitian := fun i ↦ (hQ_pos i).1
  have hL : 0 < lipschitzConstF Q α Atilde hQ_herm := lipschitzConstF_pos hAssump.2
  have hmuL : paperStrongMonoConstF Q α Atilde hQ_herm ≤ lipschitzConstF Q α Atilde hQ_herm :=
    paperStrongMonoConstF_le_lipschitzConstF Q α Atilde hQ_herm
  have hdiv_le :
      2 * paperStrongMonoConstF Q α Atilde hQ_herm / lipschitzConstF Q α Atilde hQ_herm ^ 2 ≤
        2 / lipschitzConstF Q α Atilde hQ_herm := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hL) hL]
    nlinarith
  exact tendsto_staticGradDyn_of_lt_two_div θ α hQ_pos hA_diag hAssump hτ_pos
    (hτ_lt.trans_le hdiv_le) s₀

end Papers.arxiv_2309_07871
