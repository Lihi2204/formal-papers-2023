module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Kiran Rokade, and Francesca
   Parise, "Gradient Dynamics in Linear Quadratic Network Games with Time-Varying Connectivity
   and Population Fluctuation", arXiv:2309.07871 (v2), https://arxiv.org/abs/2309.07871. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Optimization.GameTheory.ConcaveGame
public import Mathlib.Analysis.Matrix.PosDef

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Linear Quadratic Network Games: Stage Game, Jacobian, Spectral Bounds, and Market Example

This module formalizes the one-shot linear quadratic (LQ) network game $\mathcal{G}(Q, \theta,
\alpha, \tilde{A})$ of Al Taha, Rokade, and Parise (`arXiv:2309.07871v2`, Section 2.1 and
Example 1), together with its block-diagonal matrix and extreme-eigenvalue API, equilibrium
uniqueness assumptions, and a concrete intended-domain parameter instantiation from Section 5:

1. **Joint strategy carrier and block-diagonal operators**: `NetworkStrategy`
   models joint strategy profiles $s = [s_i]_{i=1}^N \in (\mathbb{R}^n)^N$ as the $\ell^2$ direct
   sum `PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))`, connected to
   `EuclideanSpace ℝ (Fin N × Fin n)` via the isometric linear equivalence
   `Papers.arxiv_2309_07871.prodEuclidEquiv`. `Papers.arxiv_2309_07871.blockDiagMatrix` constructs
   $Q = \mathrm{diag}(Q_1, \dots, Q_N)$, and `Papers.arxiv_2309_07871.minEigenvalue` /
   `Papers.arxiv_2309_07871.maxEigenvalue` extract $\lambda_{\min}$ and $\lambda_{\max}$ from
   Mathlib's sorted Hermitian eigenvalue list.
2. **Stage LQ game, $\varepsilon$-Nash equilibria, and game Jacobian**:
   `Papers.arxiv_2309_07871.lqCost` defines the agent cost $J_i(s_i, s_{-i}, \tilde{A})$,
   `IsLQEpsNashEquilibrium` and `IsLQNashEquilibrium`
   formalize Definition 1 and bridge directly to `GameTheory.IsEpsNashEquilibriumOn` and
   `GameTheory.IsNashEquilibriumOn`, and `Papers.arxiv_2309_07871.gameJacobian` defines
   $F(s, \tilde{A}) = Q s - \theta - \frac{\alpha}{N}(\tilde{A} \otimes \mathbb{I}_n) s$,
   identifying it with the unit-weighted negative pseudogradient of the negated costs whenever
   $Q_i = Q_i^\top$ and $\tilde{A}_{ii} = 0$.
3. **Equilibrium uniqueness assumption and network structure**:
   `IsLQStrategySetAssump`, `IsLQSpectralAssump`, and
   `Papers.arxiv_2309_07871.IsLQUniqueEqAssump` formalize Assumption 1 (`\label{a:eq_uniq}`), and
   `IsNonnegNoSelfLoopMatrix` captures $[0, 1]$-valued adjacency matrices with
   zero diagonal ($\tilde{A}_{ii} = 0$).
4. **Dynamic pricing game and Section 5 witness**: `Papers.arxiv_2309_07871.marketCustomerDemand`,
   `Papers.arxiv_2309_07871.marketTotalDemand`, and `Papers.arxiv_2309_07871.marketCost` formalize
   Example 1 (`\label{ex:mkt}`), proving exact equivalence to `lqCost` and `gameJacobian`
   (`marketCost_eq_lqCost`, `gameJacobian_market_eq`), and `Papers.arxiv_2309_07871.demoMarketAbar`
   verifies that the Section 5 two-category market parameters satisfy `IsLQUniqueEqAssump` for
   both $\bar{A}$ and $\bar{A}\bar{P}$ ($\bar{P} = 0.9 \mathbb{I}_2$).

## Main declarations

* `NetworkStrategy`, `prodEuclidEquiv`: joint strategy
  carrier and isometric flattening to `EuclideanSpace ℝ (Fin N × Fin n)`.
* `Papers.arxiv_2309_07871.blockDiagMatrix`, `Papers.arxiv_2309_07871.minEigenvalue`,
  `Papers.arxiv_2309_07871.maxEigenvalue`: block-diagonal matrix construction and extreme Hermitian
  eigenvalue API.
* `Papers.arxiv_2309_07871.lqCost`, `Papers.arxiv_2309_07871.lqNegUtility`,
  `Papers.arxiv_2309_07871.IsLQEpsNashEquilibrium`, `Papers.arxiv_2309_07871.IsLQNashEquilibrium`,
  `Papers.arxiv_2309_07871.gameJacobian`: stage LQ game cost, $\varepsilon$-Nash / Nash equilibria,
  and Kronecker / pseudogradient identities for the game Jacobian.
* `Papers.arxiv_2309_07871.strategyMaxNorm`, `Papers.arxiv_2309_07871.IsLQStrategySetAssump`,
  `Papers.arxiv_2309_07871.IsLQSpectralAssump`, `Papers.arxiv_2309_07871.IsLQUniqueEqAssump`,
  `Papers.arxiv_2309_07871.IsNonnegNoSelfLoopMatrix`: Assumption 1 and loopless $[0, 1]$ network
  predicates.
* `Papers.arxiv_2309_07871.marketCustomerDemand`, `Papers.arxiv_2309_07871.marketTotalDemand`,
  `Papers.arxiv_2309_07871.marketCost`, `Papers.arxiv_2309_07871.marketCost_eq_lqCost`,
  `Papers.arxiv_2309_07871.gameJacobian_market_eq`: Example 1 dynamic pricing game reformulation.

## Source correspondence

Anchored to `ms.tex` (`arXiv:2309.07871v2`):

* `\label{sec:lq_game}`, `\label{eq:lq_cost}`: `lqCost`, `lqCost_def`, `lqCost_eq_of_diag_zero`,
  `gameJacobian`, `gameJacobian_def`, `gameJacobian_eq_kronecker`,
  `gameJacobian_eq_weightedNegPseudogradient`.
* Definition 1 (`\label{eq:eps_NE}`): `IsLQEpsNashEquilibrium`, `isLQEpsNashEquilibrium_def`,
  `isLQEpsNashEquilibrium_iff`, `isLQEpsNashEquilibrium_iff_gameTheory`, `IsLQNashEquilibrium`,
  `isLQNashEquilibrium_def`, `isLQNashEquilibrium_iff`, `isLQNashEquilibrium_iff_eps_zero`,
  `isLQNashEquilibrium_iff_gameTheory`.
* `\label{a:eq_uniq}`, `\label{a:strat_set}`, `\label{a:unique}`: `strategyMaxNorm`,
  `IsLQStrategySetAssump`, `IsLQSpectralAssump`, `IsLQUniqueEqAssump`.
* `\label{ex:mkt}`, `\label{eq:mkt_ex_cost}`, `\label{eq:grad_mkt}`: `marketCustomerDemand`,
  `marketTotalDemand`, `marketTotalDemand_eq_sum_customer`, `marketCost`, `marketCost_eq_lqCost`,
  `gameJacobian_market_eq`.
* `\label{sec:num_exp}`: `demoMarketQ`, `demoMarketTheta`, `demoMarketAbar`,
  `demoMarketStrategySet`, `demoMarket_isLQUniqueEqAssump`,
  `demoMarket_isLQUniqueEqAssump_mul_diag`.
-/

@[expose] public section

open scoped Matrix Kronecker NNReal InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2309_07871

/-! ### 1. Joint Strategy Carrier and Isometric Flattening -/

/-- Joint strategy profile space $(\mathbb{R}^n)^N$ equipped with the Euclidean $\ell^2$ norm
$\|s\|_2 = \bigl(\sum_{i=1}^N \|s_i\|_2^2\bigr)^{1/2}$. -/
abbrev NetworkStrategy (N n : ℕ) :=
  PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))

/-- Canonical isometric linear equivalence identifying `NetworkStrategy N n` with
`EuclideanSpace ℝ (Fin N × Fin n)` by stacking $s_1, \dots, s_N$ vertically. -/
noncomputable def prodEuclidEquiv (N n : ℕ) :
    NetworkStrategy N n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N × Fin n) where
  toFun s := WithLp.toLp 2 (fun p : Fin N × Fin n ↦ (s p.1).ofLp p.2)
  invFun v := WithLp.toLp 2 (fun i : Fin N ↦ WithLp.toLp 2 (fun l : Fin n ↦ v.ofLp (i, l)))
  map_add' _ _ := by ext ⟨_, _⟩; rfl
  map_smul' _ _ := by ext ⟨_, _⟩; rfl
  left_inv s := by ext _ _; rfl
  right_inv v := by ext ⟨_, _⟩; rfl
  norm_map' s := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, PiLp.norm_sq_eq_of_L2, ← Finset.univ_product_univ,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    rfl

/-- Forward coordinate evaluation of `prodEuclidEquiv`. -/
@[simp, grind =]
theorem prodEuclidEquiv_apply (N n : ℕ) (s : NetworkStrategy N n) (p : Fin N × Fin n) :
    (prodEuclidEquiv N n s).ofLp p = (s p.1).ofLp p.2 :=
  rfl

/-- Inverse coordinate evaluation of `prodEuclidEquiv`. -/
@[simp, grind =]
theorem prodEuclidEquiv_symm_apply (N n : ℕ) (v : EuclideanSpace ℝ (Fin N × Fin n))
    (i : Fin N) (l : Fin n) :
    ((prodEuclidEquiv N n).symm v i).ofLp l = v.ofLp (i, l) :=
  rfl

/-- `prodEuclidEquiv` preserves the real Euclidean inner product. -/
theorem inner_prodEuclidEquiv (N n : ℕ) (s s' : NetworkStrategy N n) :
    inner ℝ (prodEuclidEquiv N n s) (prodEuclidEquiv N n s') = inner ℝ s s' :=
  (prodEuclidEquiv N n).inner_map_map s s'

/-! ### 2. Block-Diagonal Matrices and Extreme Hermitian Eigenvalues -/

/-- Block-diagonal matrix $\mathrm{diag}(Q_1, \dots, Q_N) \in \mathbb{R}^{(N n) \times (N n)}$
formed from $N$ blocks $Q_i \in \mathbb{R}^{n \times n}$. -/
def blockDiagMatrix {N n : ℕ} (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then Q p.1 p.2 q.2 else 0

/-- Definitional expansion of `blockDiagMatrix`. -/
theorem blockDiagMatrix_apply {N n : ℕ} (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (p q : Fin N × Fin n) :
    blockDiagMatrix Q p q = if p.1 = q.1 then Q p.1 p.2 q.2 else 0 :=
  rfl

/-- If each block $Q_i$ is symmetric (`IsHermitian`), then $\mathrm{diag}(Q_1, \dots, Q_N)$ is
symmetric (`IsHermitian`). -/
theorem isHermitian_blockDiagMatrix {N n : ℕ} {Q : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hQ : ∀ i, (Q i).IsHermitian) : (blockDiagMatrix Q).IsHermitian := by
  ext ⟨i, l⟩ ⟨j, r⟩
  simp only [Matrix.conjTranspose_apply, star_trivial, blockDiagMatrix_apply]
  split_ifs with hji hij hij
  · subst hji
    exact congrFun (congrFun (hQ j) l) r
  · exact absurd hji.symm hij
  · exact absurd hij.symm hji
  · rfl

/-- Action of `(blockDiagMatrix Q).toEuclideanLin` on `prodEuclidEquiv N n s` in block $i$. -/
theorem prodEuclidEquiv_symm_blockDiagMatrix_toEuclideanLin {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (s : NetworkStrategy N n) (i : Fin N) :
    (prodEuclidEquiv N n).symm
        ((blockDiagMatrix Q).toEuclideanLin (prodEuclidEquiv N n s)) i =
      (Q i).toEuclideanLin (s i) := by
  ext l
  simp only [prodEuclidEquiv_symm_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    blockDiagMatrix_apply, prodEuclidEquiv_apply, ← Finset.univ_product_univ, Finset.sum_product]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp [Ne.symm hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Inner product of `prodEuclidEquiv N n s` with `(blockDiagMatrix Q).toEuclideanLin` applied to
`prodEuclidEquiv N n s'`. -/
theorem inner_blockDiagMatrix_toEuclideanLin {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (s s' : NetworkStrategy N n) :
    inner ℝ (prodEuclidEquiv N n s)
        ((blockDiagMatrix Q).toEuclideanLin (prodEuclidEquiv N n s')) =
      ∑ i : Fin N, inner ℝ (s i) ((Q i).toEuclideanLin (s' i)) := by
  have heq : (blockDiagMatrix Q).toEuclideanLin (prodEuclidEquiv N n s') =
      prodEuclidEquiv N n ((prodEuclidEquiv N n).symm
        ((blockDiagMatrix Q).toEuclideanLin (prodEuclidEquiv N n s'))) := by
    simp
  rw [heq, inner_prodEuclidEquiv, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm, prodEuclidEquiv_symm_blockDiagMatrix_toEuclideanLin, real_inner_comm]

/-- If each block $Q_i$ is positive definite, then $\mathrm{diag}(Q_1, \dots, Q_N)$ is positive
definite. -/
theorem posDef_blockDiagMatrix {N n : ℕ} {Q : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hQ : ∀ i, (Q i).PosDef) : (blockDiagMatrix Q).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_blockDiagMatrix fun i ↦ (hQ i).1) fun x hx ↦ ?_
  have hsum : star x ⬝ᵥ (blockDiagMatrix Q *ᵥ x) =
      ∑ i : Fin N, star (fun l : Fin n ↦ x (i, l)) ⬝ᵥ (Q i *ᵥ fun l : Fin n ↦ x (i, l)) := by
    simp only [dotProduct, Matrix.mulVec, blockDiagMatrix_apply, star_trivial,
      ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp [Ne.symm hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ star (fun l : Fin n ↦ x (i, l)) ⬝ᵥ (Q i *ᵥ fun l : Fin n ↦ x (i, l)) := by
    intro i _
    exact (hQ i).posSemidef.dotProduct_mulVec_nonneg _
  have hex : ∃ i₀ ∈ (Finset.univ : Finset (Fin N)),
      0 < star (fun l : Fin n ↦ x (i₀, l)) ⬝ᵥ (Q i₀ *ᵥ fun l : Fin n ↦ x (i₀, l)) := by
    have hne : ∃ p : Fin N × Fin n, x p ≠ 0 := Function.ne_iff.mp hx
    obtain ⟨⟨i₀, l₀⟩, hp⟩ := hne
    refine ⟨i₀, Finset.mem_univ i₀, (hQ i₀).dotProduct_mulVec_pos ?_⟩
    exact fun hzero ↦ hp (congrFun hzero l₀)
  exact Finset.sum_pos' hnonneg hex

/-- Minimum real eigenvalue $\lambda_{\min}(M)$ of a real symmetric matrix $M$ on a nonempty
finite index type. -/
noncomputable def minEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : ℝ :=
  hM.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Maximum real eigenvalue $\lambda_{\max}(M)$ of a real symmetric matrix $M$ on a nonempty
finite index type. -/
noncomputable def maxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : ℝ :=
  hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩

/-- Definitional expansion of `minEigenvalue`. -/
theorem minEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    minEigenvalue hM =
      hM.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  rfl

/-- Definitional expansion of `maxEigenvalue`. -/
theorem maxEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    maxEigenvalue hM = hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  rfl

/-- Ordering $\lambda_{\min}(M) \le \lambda_{\max}(M)$ for any real symmetric matrix on a
nonempty finite index type. -/
theorem minEigenvalue_le_maxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    minEigenvalue hM ≤ maxEigenvalue hM :=
  hM.eigenvalues₀_antitone (Fin.zero_le _)

/-- Every unsorted eigenvalue `hM.eigenvalues i` lies in $[\lambda_{\min}(M), \lambda_{\max}(M)]$.
-/
theorem eigenvalues_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (i : ι) :
    minEigenvalue hM ≤ hM.eigenvalues i ∧ hM.eigenvalues i ≤ maxEigenvalue hM := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hi : hM.eigenvalues i = hM.eigenvalues₀ (e.symm i) := by
    rw [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hM (e.symm i),
      Equiv.apply_symm_apply]
  rw [hi]
  refine ⟨hM.eigenvalues₀_antitone ?_, hM.eigenvalues₀_antitone (Fin.zero_le _)⟩
  rw [Fin.le_def]
  dsimp
  have hlt := (e.symm i).isLt
  omega

/-- Positive definiteness implies $\lambda_{\min}(M) > 0$. -/
theorem minEigenvalue_pos_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    0 < minEigenvalue hM.1 := by
  rw [minEigenvalue_def, ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hM.1]
  exact hM.eigenvalues_pos _

/-- Two-sided Rayleigh quotient sandwich
$\lambda_{\min}(M) \|x\|_2^2 \le \langle x, M x \rangle \le \lambda_{\max}(M) \|x\|_2^2$. -/
theorem rayleigh_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (x : EuclideanSpace ℝ ι) :
    minEigenvalue hM * ‖x‖ ^ 2 ≤ inner ℝ x (M.toEuclideanLin x) ∧
      inner ℝ x (M.toEuclideanLin x) ≤ maxEigenvalue hM * ‖x‖ ^ 2 :=
  hM.rayleigh_sandwich_toEuclideanLin x

/-- The Euclidean operator norm of a positive-semidefinite matrix equals $\lambda_{\max}(M)$. -/
theorem l2_opNorm_eq_maxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    ‖M‖ = maxEigenvalue hM.1 :=
  hM.l2_opNorm_eq_eigenvalues₀_zero

/-- A scalar multiple $c \cdot \mathbb{I}$ of the identity matrix is Hermitian. -/
theorem isHermitian_smul_one {ι : Type*} [DecidableEq ι] (c : ℝ) :
    (c • (1 : Matrix ι ι ℝ)).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

private theorem eigenvalues_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) (k : ι) :
    (isHermitian_smul_one (ι := ι) c).eigenvalues k = c := by
  have hM := isHermitian_smul_one (ι := ι) c
  have hspec := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  let U : Matrix ι ι ℝ := (hM.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU_star_mul : star U * U = 1 := by
    simp [U]
  have hspec' : U * Matrix.diagonal hM.eigenvalues * star U = c • (1 : Matrix ι ι ℝ) := by
    simpa [U, Function.comp_def] using hspec.symm
  have hdiag : Matrix.diagonal hM.eigenvalues = c • (1 : Matrix ι ι ℝ) := by
    calc Matrix.diagonal hM.eigenvalues
        = 1 * Matrix.diagonal hM.eigenvalues * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (star U * U) * Matrix.diagonal hM.eigenvalues * (star U * U) := by
          rw [hU_star_mul]
      _ = star U * (U * Matrix.diagonal hM.eigenvalues * star U) * U := by
          simp only [Matrix.mul_assoc]
      _ = star U * (c • (1 : Matrix ι ι ℝ)) * U := by rw [hspec']
      _ = c • (star U * U) := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = c • (1 : Matrix ι ι ℝ) := by rw [hU_star_mul]
  have hkk := congrFun (congrFun hdiag k) k
  simpa using hkk

/-- Minimum eigenvalue of $c \cdot \mathbb{I}$ is $c$. -/
theorem minEigenvalue_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : ℝ) :
    minEigenvalue (isHermitian_smul_one (ι := ι) c) = c := by
  have hM := isHermitian_smul_one (ι := ι) c
  rw [minEigenvalue_def, ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hM]
  exact eigenvalues_smul_one c _

/-- Maximum eigenvalue of $c \cdot \mathbb{I}$ is $c$. -/
theorem maxEigenvalue_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : ℝ) :
    maxEigenvalue (isHermitian_smul_one (ι := ι) c) = c := by
  have hM := isHermitian_smul_one (ι := ι) c
  rw [maxEigenvalue_def, ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hM]
  exact eigenvalues_smul_one c _

/-! ### 3. Stage LQ Game Cost, Equilibria, and Game Jacobian -/

/-- Agent $i$'s cost function $J_i(s_i, s_{-i}, \tilde{A})$ in the linear quadratic network game
$\mathcal{G}(Q, \theta, \alpha, \tilde{A})$ (`\label{eq:lq_cost}`):
$$J_i(s_i, s_{-i}, \tilde{A}) = \frac{1}{2} s_i^\top Q_i s_i - s_i^\top \Big(\theta_i +
\frac{\alpha}{N} \sum_{j=1}^N \tilde{A}_{ij} s_j\Big).$$
The sum evaluates other agents' strategies from $s$ and agent $i$'s own strategy at `si`. -/
noncomputable def lqCost {N n : ℕ} (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) (si : EuclideanSpace ℝ (Fin n)) (s : NetworkStrategy N n) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ si ((Q i).toEuclideanLin si) -
    inner ℝ si
      (θ i + (α / (N : ℝ)) • ∑ j : Fin N, Atilde i j • Function.update (WithLp.ofLp s) i si j)

/-- Definitional expansion of `lqCost`. -/
theorem lqCost_def {N n : ℕ} (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) (si : EuclideanSpace ℝ (Fin n)) (s : NetworkStrategy N n) :
    lqCost Q θ α Atilde i si s =
      (1 / 2 : ℝ) * inner ℝ si ((Q i).toEuclideanLin si) -
        inner ℝ si (θ i + (α / (N : ℝ)) •
          ∑ j : Fin N, Atilde i j • Function.update (WithLp.ofLp s) i si j) :=
  rfl

/-- Evaluating `lqCost` at $s_i = s(i)$ and $s$ simplifies `Function.update` away. -/
@[simp]
theorem lqCost_self {N n : ℕ} (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) (s : NetworkStrategy N n) :
    lqCost Q θ α Atilde i (s i) s =
      (1 / 2 : ℝ) * inner ℝ (s i) ((Q i).toEuclideanLin (s i)) -
        inner ℝ (s i) (θ i + (α / (N : ℝ)) • ∑ j : Fin N, Atilde i j • s j) := by
  simp [lqCost_def]

/-- When $\tilde{A}_{ii} = 0$ (no self-loops), `lqCost Q θ α Atilde i si s` depends on $s$ through
the full sum $\sum_j \tilde{A}_{ij} s_j$. -/
theorem lqCost_eq_of_diag_zero {N n : ℕ} (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ) {Atilde : Matrix (Fin N) (Fin N) ℝ}
    (i : Fin N) (hii : Atilde i i = 0) (si : EuclideanSpace ℝ (Fin n)) (s : NetworkStrategy N n) :
    lqCost Q θ α Atilde i si s =
      (1 / 2 : ℝ) * inner ℝ si ((Q i).toEuclideanLin si) -
        inner ℝ si (θ i + (α / (N : ℝ)) • ∑ j : Fin N, Atilde i j • s j) := by
  rw [lqCost_def]
  refine congrArg (fun v ↦ (1 / 2 : ℝ) * inner ℝ si ((Q i).toEuclideanLin si) -
    inner ℝ si (θ i + (α / (N : ℝ)) • v)) ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_ne j i with hji | hji
  · subst hji
    simp [hii]
  · simp [Function.update_of_ne hji]

/-- Unilateral replacement in the second argument of `lqCost` does not alter
`lqCost Q θ α Atilde i si`. -/
@[simp]
theorem lqCost_update_self {N n : ℕ} (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) (si : EuclideanSpace ℝ (Fin n)) (s : NetworkStrategy N n) :
    lqCost Q θ α Atilde i si (WithLp.toLp 2 (Function.update (WithLp.ofLp s) i si)) =
      lqCost Q θ α Atilde i si s := by
  simp [lqCost_def]

/-- Utility profile $u_i(s) = -J_i(s_i, s_{-i}, \tilde{A})$ associated with the cost-minimization
game $\mathcal{G}(Q, \theta, \alpha, \tilde{A})$. -/
noncomputable def lqNegUtility {N n : ℕ} (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) (x : Fin N → EuclideanSpace ℝ (Fin n)) : ℝ :=
  -lqCost Q θ α Atilde i (x i) (WithLp.toLp 2 x)

/-- Definitional expansion of `lqNegUtility`. -/
theorem lqNegUtility_def {N n : ℕ} (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    lqNegUtility Q θ α Atilde i x = -lqCost Q θ α Atilde i (x i) (WithLp.toLp 2 x) :=
  rfl

/-- Definition 1 (`\label{eq:eps_NE}`): $\bar{s}$ is an $\varepsilon$-Nash equilibrium of
$\mathcal{G}(Q, \theta, \alpha, \tilde{A})$ on $\mathcal{S} = \prod_i \mathcal{S}_i$ if
$\bar{s}_i \in \mathcal{S}_i$ for all $i$ and
$J_i(\bar{s}_i, \bar{s}_{-i}, \tilde{A}) \le J_i(s_i, \bar{s}_{-i}, \tilde{A}) + \varepsilon$
for all $s_i \in \mathcal{S}_i$. -/
def IsLQEpsNashEquilibrium {N n : ℕ} (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) (sbar : NetworkStrategy N n) : Prop :=
  (∀ i, sbar i ∈ S i) ∧
    ∀ i, ∀ si ∈ S i, lqCost Q θ α Atilde i (sbar i) sbar ≤ lqCost Q θ α Atilde i si sbar + ε

/-- Definitional expansion of `IsLQEpsNashEquilibrium`. -/
theorem isLQEpsNashEquilibrium_def {N n : ℕ} (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) (sbar : NetworkStrategy N n) :
    IsLQEpsNashEquilibrium Q θ α Atilde S ε sbar =
      ((∀ i, sbar i ∈ S i) ∧
        ∀ i, ∀ si ∈ S i, lqCost Q θ α Atilde i (sbar i) sbar ≤ lqCost Q θ α Atilde i si sbar + ε) :=
  rfl

/-- Logical characterization of `IsLQEpsNashEquilibrium`. -/
@[grind =]
theorem isLQEpsNashEquilibrium_iff {N n : ℕ} {Q : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {θ : Fin N → EuclideanSpace ℝ (Fin n)} {α : ℝ} {Atilde : Matrix (Fin N) (Fin N) ℝ}
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ} {sbar : NetworkStrategy N n} :
    IsLQEpsNashEquilibrium Q θ α Atilde S ε sbar ↔
      (∀ i, sbar i ∈ S i) ∧
        ∀ i, ∀ si ∈ S i, lqCost Q θ α Atilde i (sbar i) sbar ≤ lqCost Q θ α Atilde i si sbar + ε :=
  Iff.rfl

/-- Bridge between `IsLQEpsNashEquilibrium` and `GameTheory.IsEpsNashEquilibriumOn` for the
negated cost utilities `lqNegUtility`. -/
theorem isLQEpsNashEquilibrium_iff_gameTheory {N n : ℕ} {Q : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {θ : Fin N → EuclideanSpace ℝ (Fin n)} {α : ℝ} {Atilde : Matrix (Fin N) (Fin N) ℝ}
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ} {sbar : NetworkStrategy N n} :
    IsLQEpsNashEquilibrium Q θ α Atilde S ε sbar ↔
      GameTheory.IsEpsNashEquilibriumOn S (lqNegUtility Q θ α Atilde) ε (WithLp.ofLp sbar) := by
  rw [isLQEpsNashEquilibrium_iff, GameTheory.isEpsNashEquilibriumOn_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall₂_congr fun si _ ↦ ?_
  simp only [lqNegUtility_def, Function.update_self, lqCost_update_self, WithLp.toLp_ofLp]
  constructor <;> intro h <;> linarith

/-- Definition 1 ($\varepsilon = 0$): $\bar{s}$ is a Nash equilibrium of
$\mathcal{G}(Q, \theta, \alpha, \tilde{A})$ on $\mathcal{S} = \prod_i \mathcal{S}_i$ if
$\bar{s}_i \in \mathcal{S}_i$ for all $i$ and
$J_i(\bar{s}_i, \bar{s}_{-i}, \tilde{A}) \le J_i(s_i, \bar{s}_{-i}, \tilde{A})$
for all $s_i \in \mathcal{S}_i$. -/
def IsLQNashEquilibrium {N n : ℕ} (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n))) (sbar : NetworkStrategy N n) : Prop :=
  (∀ i, sbar i ∈ S i) ∧
    ∀ i, ∀ si ∈ S i, lqCost Q θ α Atilde i (sbar i) sbar ≤ lqCost Q θ α Atilde i si sbar

/-- Definitional expansion of `IsLQNashEquilibrium`. -/
theorem isLQNashEquilibrium_def {N n : ℕ} (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n))) (sbar : NetworkStrategy N n) :
    IsLQNashEquilibrium Q θ α Atilde S sbar =
      ((∀ i, sbar i ∈ S i) ∧
        ∀ i, ∀ si ∈ S i, lqCost Q θ α Atilde i (sbar i) sbar ≤ lqCost Q θ α Atilde i si sbar) :=
  rfl

/-- Logical characterization of `IsLQNashEquilibrium`. -/
@[grind =]
theorem isLQNashEquilibrium_iff {N n : ℕ} {Q : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {θ : Fin N → EuclideanSpace ℝ (Fin n)} {α : ℝ} {Atilde : Matrix (Fin N) (Fin N) ℝ}
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {sbar : NetworkStrategy N n} :
    IsLQNashEquilibrium Q θ α Atilde S sbar ↔
      (∀ i, sbar i ∈ S i) ∧
        ∀ i, ∀ si ∈ S i, lqCost Q θ α Atilde i (sbar i) sbar ≤ lqCost Q θ α Atilde i si sbar :=
  Iff.rfl

/-- Nash equilibrium coincides with `IsLQEpsNashEquilibrium` at $\varepsilon = 0$. -/
theorem isLQNashEquilibrium_iff_eps_zero {N n : ℕ} {Q : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {θ : Fin N → EuclideanSpace ℝ (Fin n)} {α : ℝ} {Atilde : Matrix (Fin N) (Fin N) ℝ}
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {sbar : NetworkStrategy N n} :
    IsLQNashEquilibrium Q θ α Atilde S sbar ↔
      IsLQEpsNashEquilibrium Q θ α Atilde S 0 sbar := by
  simp only [isLQNashEquilibrium_iff, isLQEpsNashEquilibrium_iff, add_zero]

/-- Bridge between `IsLQNashEquilibrium` and `GameTheory.IsNashEquilibriumOn` for the negated cost
utilities `lqNegUtility`. -/
theorem isLQNashEquilibrium_iff_gameTheory {N n : ℕ} {Q : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {θ : Fin N → EuclideanSpace ℝ (Fin n)} {α : ℝ} {Atilde : Matrix (Fin N) (Fin N) ℝ}
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {sbar : NetworkStrategy N n} :
    IsLQNashEquilibrium Q θ α Atilde S sbar ↔
      GameTheory.IsNashEquilibriumOn S (lqNegUtility Q θ α Atilde) (WithLp.ofLp sbar) := by
  rw [isLQNashEquilibrium_iff_eps_zero, isLQEpsNashEquilibrium_iff_gameTheory,
    GameTheory.isEpsNashEquilibriumOn_zero_iff]

/-- Every Nash equilibrium is an $\varepsilon$-Nash equilibrium for any $\varepsilon \ge 0$. -/
theorem IsLQNashEquilibrium.isLQEpsNashEquilibrium {N n : ℕ}
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} {θ : Fin N → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {Atilde : Matrix (Fin N) (Fin N) ℝ} {S : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    {sbar : NetworkStrategy N n} (h : IsLQNashEquilibrium Q θ α Atilde S sbar)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsLQEpsNashEquilibrium Q θ α Atilde S ε sbar :=
  ⟨h.1, fun i si hsi ↦ (h.2 i si hsi).trans (le_add_of_nonneg_right hε)⟩

/-- Game Jacobian $F(s, \tilde{A}) = \bigl[Q_i s_i - \theta_i - \frac{\alpha}{N} \sum_{j=1}^N
\tilde{A}_{ij} s_j\bigr]_{i=1}^N$ of $\mathcal{G}(Q, \theta, \alpha, \tilde{A})$. -/
noncomputable def gameJacobian {N n : ℕ} (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (s : NetworkStrategy N n) : NetworkStrategy N n :=
  WithLp.toLp 2 fun i : Fin N ↦
    (Q i).toEuclideanLin (s i) - θ i - (α / (N : ℝ)) • ∑ j : Fin N, Atilde i j • s j

/-- Definitional expansion of `gameJacobian`. -/
theorem gameJacobian_def {N n : ℕ} (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (s : NetworkStrategy N n) :
    gameJacobian Q θ α Atilde s = WithLp.toLp 2 fun i : Fin N ↦
      (Q i).toEuclideanLin (s i) - θ i - (α / (N : ℝ)) • ∑ j : Fin N, Atilde i j • s j :=
  rfl

/-- Coordinatewise evaluation of `gameJacobian`. -/
@[simp, grind =]
theorem gameJacobian_apply {N n : ℕ} (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (s : NetworkStrategy N n) (i : Fin N) :
    gameJacobian Q θ α Atilde s i =
      (Q i).toEuclideanLin (s i) - θ i - (α / (N : ℝ)) • ∑ j : Fin N, Atilde i j • s j :=
  rfl

/-- Kronecker matrix identity $F(s, \tilde{A}) = Q s - \theta - \frac{\alpha}{N}
(\tilde{A} \otimes \mathbb{I}_n) s$ under `prodEuclidEquiv`. -/
theorem gameJacobian_eq_kronecker {N n : ℕ} (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (s : NetworkStrategy N n) :
    prodEuclidEquiv N n (gameJacobian Q θ α Atilde s) =
      (blockDiagMatrix Q -
          (α / (N : ℝ)) • (Atilde ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))).toEuclideanLin
          (prodEuclidEquiv N n s) -
        prodEuclidEquiv N n (WithLp.toLp 2 θ) := by
  ext ⟨i, l⟩
  have hblock : ((blockDiagMatrix Q).toEuclideanLin (prodEuclidEquiv N n s)).ofLp (i, l) =
      ((Q i).toEuclideanLin (s i)).ofLp l := by
    rw [← prodEuclidEquiv_symm_apply, prodEuclidEquiv_symm_blockDiagMatrix_toEuclideanLin]
  have hkron : ((Atilde ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin
      (prodEuclidEquiv N n s)).ofLp (i, l) =
      (∑ j : Fin N, Atilde i j • s j).ofLp l := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
      prodEuclidEquiv_apply, ← Finset.univ_product_univ, Finset.sum_product, WithLp.ofLp_sum,
      Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single l]
    · simp
    · intro r _ hrl
      simp [Ne.symm hrl]
    · intro hl
      exact absurd (Finset.mem_univ l) hl
  simp only [prodEuclidEquiv_apply, gameJacobian_apply, WithLp.ofLp_sub, Pi.sub_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply]
  rw [hblock, hkron]
  ring

/-- Difference of `gameJacobian` at two profiles is purely linear in $s - s'$. -/
theorem gameJacobian_sub_eq_kronecker {N n : ℕ} (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (s s' : NetworkStrategy N n) :
    prodEuclidEquiv N n (gameJacobian Q θ α Atilde s - gameJacobian Q θ α Atilde s') =
      (blockDiagMatrix Q -
          (α / (N : ℝ)) • (Atilde ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))).toEuclideanLin
        (prodEuclidEquiv N n (s - s')) := by
  rw [map_sub, gameJacobian_eq_kronecker, gameJacobian_eq_kronecker, sub_sub_sub_cancel_right,
    ← LinearMap.map_sub, ← map_sub]

/-- Concavity of each player's negated cost $y \mapsto -J_i(y, s_{-i}, \tilde{A})$ when $Q_i$ is
positive semidefinite and $\tilde{A}_{ii} = 0$. -/
theorem concaveOn_lqNegUtility {N n : ℕ} {Q : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ) {Atilde : Matrix (Fin N) (Fin N) ℝ}
    (hQ_psd : ∀ i, (Q i).PosSemidef) (hA_diag : ∀ i, Atilde i i = 0)
    (i : Fin N) (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    ConcaveOn ℝ Set.univ (fun y ↦ lqNegUtility Q θ α Atilde i (Function.update x i y)) := by
  refine ⟨convex_univ, fun y _ z _ a b ha hb hab ↦ ?_⟩
  have hfun : ∀ w : EuclideanSpace ℝ (Fin n),
      lqNegUtility Q θ α Atilde i (Function.update x i w) =
        -((1 / 2 : ℝ) * inner ℝ w ((Q i).toEuclideanLin w)) +
          inner ℝ w (θ i + (α / (N : ℝ)) • ∑ j : Fin N, Atilde i j • x j) := by
    intro w
    rw [lqNegUtility_def, Function.update_self, lqCost_eq_of_diag_zero Q θ α i (hA_diag i)]
    have hsum : (∑ j : Fin N, Atilde i j • (WithLp.toLp 2 (Function.update x i w)) j) =
        ∑ j : Fin N, Atilde i j • x j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases eq_or_ne j i with hji | hji
      · subst hji
        simp [hA_diag j]
      · simp [Function.update_of_ne hji]
    rw [hsum]
    ring
  simp_rw [hfun]
  have hquad_nonneg : 0 ≤ inner ℝ (y - z) ((Q i).toEuclideanLin (y - z)) := by
    have hpsd := (hQ_psd i).dotProduct_mulVec_nonneg (WithLp.ofLp (y - z))
    simpa [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm] using hpsd
  have hsymm : inner ℝ y ((Q i).toEuclideanLin z) = inner ℝ z ((Q i).toEuclideanLin y) := by
    have hs := (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hQ_psd i).1) y z
    rw [real_inner_comm] at hs
    exact hs.symm
  have hquad_exp :
      inner ℝ (a • y + b • z) ((Q i).toEuclideanLin (a • y + b • z)) =
        a * inner ℝ y ((Q i).toEuclideanLin y) + b * inner ℝ z ((Q i).toEuclideanLin z) -
          a * b * inner ℝ (y - z) ((Q i).toEuclideanLin (y - z)) := by
    have ha_eq : a = 1 - b := by linarith
    have hab_id : a ^ 2 = a - a * b := by rw [ha_eq]; ring
    have hbb_id : b ^ 2 = b - a * b := by rw [ha_eq]; ring
    have hsub_expand : inner ℝ (y - z) ((Q i).toEuclideanLin (y - z)) =
        inner ℝ y ((Q i).toEuclideanLin y) - 2 * inner ℝ z ((Q i).toEuclideanLin y) +
          inner ℝ z ((Q i).toEuclideanLin z) := by
      rw [inner_sub_left, LinearMap.map_sub, inner_sub_right, inner_sub_right, hsymm]
      ring
    rw [hsub_expand, inner_add_left, LinearMap.map_add, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      LinearMap.map_smul, LinearMap.map_smul, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, RCLike.conj_to_real, hsymm]
    calc a * (a * inner ℝ y ((Q i).toEuclideanLin y)) +
            a * (b * inner ℝ z ((Q i).toEuclideanLin y)) +
            (b * (a * inner ℝ z ((Q i).toEuclideanLin y)) +
            b * (b * inner ℝ z ((Q i).toEuclideanLin z)))
        = a ^ 2 * inner ℝ y ((Q i).toEuclideanLin y) +
            2 * a * b * inner ℝ z ((Q i).toEuclideanLin y) +
            b ^ 2 * inner ℝ z ((Q i).toEuclideanLin z) := by ring
      _ = (a - a * b) * inner ℝ y ((Q i).toEuclideanLin y) +
            2 * a * b * inner ℝ z ((Q i).toEuclideanLin y) +
            (b - a * b) * inner ℝ z ((Q i).toEuclideanLin z) := by rw [hab_id, hbb_id]
      _ = a * inner ℝ y ((Q i).toEuclideanLin y) + b * inner ℝ z ((Q i).toEuclideanLin z) -
            a * b * (inner ℝ y ((Q i).toEuclideanLin y) -
              2 * inner ℝ z ((Q i).toEuclideanLin y) +
              inner ℝ z ((Q i).toEuclideanLin z)) := by ring
  have hlin_exp :
      inner ℝ (a • y + b • z) (θ i + (α / (N : ℝ)) • ∑ j : Fin N, Atilde i j • x j) =
        a * inner ℝ y (θ i + (α / (N : ℝ)) • ∑ j : Fin N, Atilde i j • x j) +
          b * inner ℝ z (θ i + (α / (N : ℝ)) • ∑ j : Fin N, Atilde i j • x j) := by
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  simp only [smul_eq_mul]
  rw [hquad_exp, hlin_exp]
  nlinarith [mul_nonneg (mul_nonneg ha hb) hquad_nonneg]

/-- Fréchet differentiability and Riesz gradient of $y \mapsto -J_i(y, s_{-i}, \tilde{A})$ when
$Q_i$ is symmetric and $\tilde{A}_{ii} = 0$. -/
theorem hasGradientAt_lqNegUtility {N n : ℕ} {Q : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ) {Atilde : Matrix (Fin N) (Fin N) ℝ}
    (hQ_sym : ∀ i, (Q i).IsSymm) (hA_diag : ∀ i, Atilde i i = 0)
    (i : Fin N) (s : NetworkStrategy N n) :
    HasGradientAt (fun y ↦ lqNegUtility Q θ α Atilde i (Function.update (WithLp.ofLp s) i y))
      (-gameJacobian Q θ α Atilde s i) (s i) := by
  let c : EuclideanSpace ℝ (Fin n) := θ i + (α / (N : ℝ)) • ∑ j : Fin N, Atilde i j • s j
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Q i).toEuclideanLin.toContinuousLinearMap
  have hfun : (fun y ↦ lqNegUtility Q θ α Atilde i (Function.update (WithLp.ofLp s) i y)) =
      fun y ↦ -(1 / 2 : ℝ) * inner ℝ y (T y) + inner ℝ c y := by
    ext y
    rw [lqNegUtility_def, Function.update_self, lqCost_eq_of_diag_zero Q θ α i (hA_diag i)]
    have hsum :
        (∑ j : Fin N, Atilde i j • (WithLp.toLp 2 (Function.update (WithLp.ofLp s) i y)) j) =
          ∑ j : Fin N, Atilde i j • s j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases eq_or_ne j i with hji | hji
      · subst hji
        simp [hA_diag j]
      · simp [Function.update_of_ne hji]
    rw [hsum, real_inner_comm y c]
    dsimp only [c, T, LinearMap.coe_toContinuousLinearMap']
    ring
  rw [hfun]
  have hT_sym : ∀ u v : EuclideanSpace ℝ (Fin n), inner ℝ (T u) v = inner ℝ u (T v) := by
    intro u v
    have hQi_herm : (Q i).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hQ_sym i
    exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hQi_herm) u v
  have h1 := (hasFDerivAt_id (s i)).inner ℝ T.hasFDerivAt
  have h2 := (hasFDerivAt_const c (s i)).inner ℝ (hasFDerivAt_id (s i))
  have hcomb := (h1.const_mul (-(1 / 2 : ℝ))).add h2
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomb.congr_fderiv ?_
  ext v
  rw [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, id, smul_eq_mul, gameJacobian_apply,
    inner_zero_left, add_zero, ← hT_sym (s i) v, real_inner_comm v (T (s i))]
  dsimp only [T, c, LinearMap.coe_toContinuousLinearMap']
  rw [inner_neg_left, inner_sub_left, inner_sub_left, inner_add_left,
    real_inner_comm v ((Q i).toEuclideanLin (s i))]
  ring

/-- When $Q_i = Q_i^\top$ and $\tilde{A}_{ii} = 0$, the game Jacobian $F(s, \tilde{A})$ equals the
unit-weighted negative pseudogradient of the negated costs `lqNegUtility`. -/
theorem gameJacobian_eq_weightedNegPseudogradient {N n : ℕ}
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {Atilde : Matrix (Fin N) (Fin N) ℝ} (hQ_sym : ∀ i, (Q i).IsSymm)
    (hA_diag : ∀ i, Atilde i i = 0) (s : NetworkStrategy N n) :
    gameJacobian Q θ α Atilde s =
      GameTheory.weightedNegPseudogradient (fun _ ↦ 1) (lqNegUtility Q θ α Atilde) s := by
  ext i
  rw [GameTheory.weightedNegPseudogradient_apply,
    (hasGradientAt_lqNegUtility θ α hQ_sym hA_diag i s).gradient]
  simp

/-! ### 4. Assumption 1 (Equilibrium Uniqueness) and Loopless Network Matrices -/

/-- Maximum Euclidean norm $s_{\max} := \sup_{s \in \bar{\mathcal{S}}} \|s\|_2$ over a compact
enclosing set $\bar{\mathcal{S}} \subseteq \mathbb{R}^n$. -/
noncomputable def strategyMaxNorm {n : ℕ} (Sbar : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup (norm '' Sbar)

/-- Definitional expansion of `strategyMaxNorm`. -/
theorem strategyMaxNorm_def {n : ℕ} (Sbar : Set (EuclideanSpace ℝ (Fin n))) :
    strategyMaxNorm Sbar = sSup (norm '' Sbar) :=
  rfl

/-- Every element of a compact set $\bar{\mathcal{S}}$ has Euclidean norm at most
`strategyMaxNorm Sbar`. -/
theorem norm_le_strategyMaxNorm {n : ℕ} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact Sbar) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Sbar) :
    ‖x‖ ≤ strategyMaxNorm Sbar :=
  le_csSup (hcomp.image continuous_norm).bddAbove ⟨x, hx, rfl⟩

/-- When $\bar{\mathcal{S}}$ is nonempty and compact, `strategyMaxNorm Sbar` is nonnegative. -/
theorem strategyMaxNorm_nonneg {n : ℕ} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Sbar.Nonempty) (hcomp : IsCompact Sbar) :
    0 ≤ strategyMaxNorm Sbar := by
  obtain ⟨x, hx⟩ := hne
  exact (norm_nonneg x).trans (norm_le_strategyMaxNorm hcomp hx)

/-- Assumption 1(i) (`\label{a:strat_set}`): each $\mathcal{S}_i$ is nonempty, convex, and compact,
and there exists a compact set $\bar{\mathcal{S}} \subseteq \mathbb{R}^n$ containing all
$\mathcal{S}_i$. -/
def IsLQStrategySetAssump {N n : ℕ} (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (Sbar : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ i, (S i).Nonempty ∧ Convex ℝ (S i) ∧ IsCompact (S i)) ∧ IsCompact Sbar ∧ ∀ i, S i ⊆ Sbar

/-- Definitional expansion of `IsLQStrategySetAssump`. -/
theorem isLQStrategySetAssump_def {N n : ℕ} (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (Sbar : Set (EuclideanSpace ℝ (Fin n))) :
    IsLQStrategySetAssump S Sbar =
      ((∀ i, (S i).Nonempty ∧ Convex ℝ (S i) ∧ IsCompact (S i)) ∧
        IsCompact Sbar ∧ ∀ i, S i ⊆ Sbar) :=
  rfl

/-- Logical characterization of `IsLQStrategySetAssump`. -/
@[grind =]
theorem isLQStrategySetAssump_iff {N n : ℕ} {S : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    {Sbar : Set (EuclideanSpace ℝ (Fin n))} :
    IsLQStrategySetAssump S Sbar ↔
      (∀ i, (S i).Nonempty ∧ Convex ℝ (S i) ∧ IsCompact (S i)) ∧
        IsCompact Sbar ∧ ∀ i, S i ⊆ Sbar :=
  Iff.rfl

/-- Under `IsLQStrategySetAssump S Sbar`, every $s_i \in \mathcal{S}_i$ satisfies
$\|s_i\|_2 \le s_{\max}$. -/
theorem IsLQStrategySetAssump.norm_le_strategyMaxNorm {N n : ℕ}
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsLQStrategySetAssump S Sbar) {i : Fin N} {si : EuclideanSpace ℝ (Fin n)}
    (hsi : si ∈ S i) :
    ‖si‖ ≤ strategyMaxNorm Sbar :=
  _root_.Papers.arxiv_2309_07871.norm_le_strategyMaxNorm hS.2.1 (hS.2.2 i hsi)

/-- Under `IsLQStrategySetAssump S Sbar` with $N \ge 1$, `strategyMaxNorm Sbar` is nonnegative. -/
theorem IsLQStrategySetAssump.strategyMaxNorm_nonneg {N n : ℕ} [NeZero N]
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsLQStrategySetAssump S Sbar) :
    0 ≤ strategyMaxNorm Sbar := by
  let i₀ : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  obtain ⟨x₀, hx₀⟩ := (hS.1 i₀).1
  exact _root_.Papers.arxiv_2309_07871.strategyMaxNorm_nonneg ⟨x₀, hS.2.2 i₀ hx₀⟩ hS.2.1

/-- Assumption 1(ii) (`\label{a:unique}`):
$\lambda_{\min}(Q) - \frac{|\alpha|}{N} \|\tilde{A}\|_2 > 0$. -/
def IsLQSpectralAssump {N n : ℕ} [NeZero N] [NeZero n]
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (hQ : ∀ i, (Q i).IsHermitian) : Prop :=
  0 < minEigenvalue (isHermitian_blockDiagMatrix hQ) - (|α| / (N : ℝ)) * ‖Atilde‖

/-- Definitional expansion of `IsLQSpectralAssump`. -/
theorem isLQSpectralAssump_def {N n : ℕ} [NeZero N] [NeZero n]
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (hQ : ∀ i, (Q i).IsHermitian) :
    IsLQSpectralAssump Q α Atilde hQ =
      (0 < minEigenvalue (isHermitian_blockDiagMatrix hQ) - (|α| / (N : ℝ)) * ‖Atilde‖) :=
  rfl

/-- Logical characterization of `IsLQSpectralAssump`. -/
@[grind =]
theorem isLQSpectralAssump_iff {N n : ℕ} [NeZero N] [NeZero n]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} {α : ℝ} {Atilde : Matrix (Fin N) (Fin N) ℝ}
    {hQ : ∀ i, (Q i).IsHermitian} :
    IsLQSpectralAssump Q α Atilde hQ ↔
      0 < minEigenvalue (isHermitian_blockDiagMatrix hQ) - (|α| / (N : ℝ)) * ‖Atilde‖ :=
  Iff.rfl

/-- Assumption 1 (`\label{a:eq_uniq}`): combined strategy-set compactness/convexity and spectral
uniqueness condition for $\mathcal{G}(Q, \theta, \alpha, \tilde{A})$. -/
def IsLQUniqueEqAssump {N n : ℕ} [NeZero N] [NeZero n]
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (hQ : ∀ i, (Q i).IsHermitian)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n))) (Sbar : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsLQStrategySetAssump S Sbar ∧ IsLQSpectralAssump Q α Atilde hQ

/-- Definitional expansion of `IsLQUniqueEqAssump`. -/
theorem isLQUniqueEqAssump_def {N n : ℕ} [NeZero N] [NeZero n]
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (hQ : ∀ i, (Q i).IsHermitian)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n))) (Sbar : Set (EuclideanSpace ℝ (Fin n))) :
    IsLQUniqueEqAssump Q α Atilde hQ S Sbar =
      (IsLQStrategySetAssump S Sbar ∧ IsLQSpectralAssump Q α Atilde hQ) :=
  rfl

/-- Logical characterization of `IsLQUniqueEqAssump`. -/
@[grind =]
theorem isLQUniqueEqAssump_iff {N n : ℕ} [NeZero N] [NeZero n]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} {α : ℝ} {Atilde : Matrix (Fin N) (Fin N) ℝ}
    {hQ : ∀ i, (Q i).IsHermitian}
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))} :
    IsLQUniqueEqAssump Q α Atilde hQ S Sbar ↔
      IsLQStrategySetAssump S Sbar ∧ IsLQSpectralAssump Q α Atilde hQ :=
  Iff.rfl

/-- A matrix $\tilde{A} \in \mathbb{R}^{N \times N}$ is a loopless $[0, 1]$-valued adjacency matrix
if $\tilde{A}_{ij} \in [0, 1]$ for all $i, j$ and $\tilde{A}_{ii} = 0$ for all $i$. -/
def IsNonnegNoSelfLoopMatrix {N : ℕ} (Atilde : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ i j, Atilde i j ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i, Atilde i i = 0

/-- Definitional expansion of `IsNonnegNoSelfLoopMatrix`. -/
theorem isNonnegNoSelfLoopMatrix_def {N : ℕ} (Atilde : Matrix (Fin N) (Fin N) ℝ) :
    IsNonnegNoSelfLoopMatrix Atilde =
      ((∀ i j, Atilde i j ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i, Atilde i i = 0) :=
  rfl

/-- Logical characterization of `IsNonnegNoSelfLoopMatrix`. -/
@[grind =]
theorem isNonnegNoSelfLoopMatrix_iff {N : ℕ} {Atilde : Matrix (Fin N) (Fin N) ℝ} :
    IsNonnegNoSelfLoopMatrix Atilde ↔
      (∀ i j, Atilde i j ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i, Atilde i i = 0 :=
  Iff.rfl

/-- Every $[0, 1]$-valued $N \times N$ matrix satisfies $\|\tilde{A}\|_2 \le N$. -/
theorem l2_opNorm_le_of_mem_Icc {N : ℕ} {Atilde : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i j, Atilde i j ∈ Set.Icc (0 : ℝ) 1) :
    ‖Atilde‖ ≤ (N : ℝ) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg N) fun x ↦ ?_
  change ‖Atilde.toEuclideanLin x‖ ≤ (N : ℝ) * ‖x‖
  have h := Matrix.norm_toEuclideanLin_le_of_entry_le_square (A := Atilde) (ε := 1)
    (fun i j ↦ by
      rw [Real.norm_of_nonneg (hA i j).1]
      exact (hA i j).2) x
  simpa using h

/-! ### 5. Example 1: Dynamic Pricing Game in Online Markets -/

/-- Customer $c$'s affine demand for product $i$ on day $k$ (`\label{ex:mkt}`):
$$d_i^{c,k} = \bar{d}_i - \eta \Big(s_i^k + \frac{\alpha}{N}
\sum_{j=1}^N A_{ij}^{c,k} s_j^k\Big).$$ -/
noncomputable def marketCustomerDemand {N M : ℕ} (dbar : Fin N → ℝ) (η α : ℝ)
    (A_cust : Fin M → Matrix (Fin N) (Fin N) ℝ) (c : Fin M) (i : Fin N)
    (s : Fin N → ℝ) : ℝ :=
  dbar i - η * (s i + (α / (N : ℝ)) * ∑ j : Fin N, A_cust c i j * s j)

/-- Aggregate daily demand $d_i^k = M \bigl(\bar{d}_i - \eta \bigl(s_i^k + \frac{\alpha}{N}
\sum_{j=1}^N A_{ij}^k s_j^k\bigr)\bigr)$ for product $i$. -/
noncomputable def marketTotalDemand {N : ℕ} (M : ℕ) (dbar : Fin N → ℝ) (η α : ℝ)
    (Ak : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (s : Fin N → ℝ) : ℝ :=
  (M : ℝ) * (dbar i - η * (s i + (α / (N : ℝ)) * ∑ j : Fin N, Ak i j * s j))

/-- Aggregating customer demands $d_i^{c,k}$ over $c \in \{1, \dots, M\}$ yields `marketTotalDemand`
with average co-purchasing matrix $A_{ij}^k = \frac{1}{M} \sum_{c=1}^M A_{ij}^{c,k}$ ($M \ge 1$). -/
theorem marketTotalDemand_eq_sum_customer {N M : ℕ} [NeZero M] (dbar : Fin N → ℝ) (η α : ℝ)
    (A_cust : Fin M → Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (s : Fin N → ℝ) :
    (∑ c : Fin M, marketCustomerDemand dbar η α A_cust c i s) =
      marketTotalDemand M dbar η α
        (Matrix.of fun r j ↦ (1 / (M : ℝ)) * ∑ c : Fin M, A_cust c r j) i s := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  simp only [marketCustomerDemand, marketTotalDemand, Matrix.of_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_add_distrib]
  have hdouble :
      (∑ c : Fin M, ∑ j : Fin N, A_cust c i j * s j) =
        (M : ℝ) * ∑ j : Fin N, ((1 / (M : ℝ)) * ∑ c : Fin M, A_cust c i j) * s j := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, one_div, ← mul_assoc (M : ℝ), ← mul_assoc (M : ℝ),
      mul_inv_cancel₀ hM, one_mul]
  rw [hdouble]
  ring

/-- Seller $i$'s cost function $J_i(s_i^k, s_{-i}^k, A^k) = -s_i^k d_i^k$
(`\label{eq:mkt_ex_cost}`). -/
noncomputable def marketCost {N : ℕ} (M : ℕ) (dbar : Fin N → ℝ) (η α : ℝ)
    (Ak : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (si : ℝ) (s : Fin N → ℝ) : ℝ :=
  -si * marketTotalDemand M dbar η α Ak i (Function.update s i si)

/-- Exact identification of `marketCost` with `lqCost` for $n = 1$, $Q_i = 2 M \eta \mathbb{I}_1$,
$\theta_i = M \bar{d}_i$, and $\alpha_{\mathrm{LQ}} = -M \eta \alpha$. -/
theorem marketCost_eq_lqCost {N : ℕ} (M : ℕ) (dbar : Fin N → ℝ) (η α : ℝ)
    (Ak : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (si : ℝ) (s : NetworkStrategy N 1) :
    marketCost M dbar η α Ak i si (fun j ↦ (s j).ofLp 0) =
      lqCost (fun _ ↦ (2 * (M : ℝ) * η) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (M : ℝ) * dbar r))
        (-(M : ℝ) * η * α) Ak i
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ si)) s := by
  have hsum :
      (∑ j : Fin N, Ak i j * Function.update (fun r ↦ (s r).ofLp 0) i si j) =
        ∑ j : Fin N, Ak i j * (Function.update (WithLp.ofLp s) i
          (WithLp.toLp 2 fun _ : Fin 1 ↦ si) j).ofLp 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases eq_or_ne j i with hji | hji
    · subst hji
      simp
    · simp [Function.update_of_ne hji]
  simp only [marketCost, marketTotalDemand, Function.update_self, lqCost_def,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
    WithLp.ofLp_sum, Finset.sum_apply]
  rw [hsum]
  ring

/-- Market cost gradient identity (`\label{eq:grad_mkt}`): when $A_{ii}^k = 0$, the $i$-th component
of `gameJacobian` equals $-d_i^k + \eta M s_i^k$. -/
theorem gameJacobian_market_eq {N : ℕ} (M : ℕ) (dbar : Fin N → ℝ) (η α : ℝ)
    (Ak : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (s : NetworkStrategy N 1) :
    (gameJacobian (fun _ ↦ (2 * (M : ℝ) * η) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (M : ℝ) * dbar r))
      (-(M : ℝ) * η * α) Ak s i).ofLp 0 =
      -marketTotalDemand M dbar η α Ak i (fun r ↦ (s r).ofLp 0) + η * (M : ℝ) * (s i).ofLp 0 := by
  simp only [gameJacobian_apply, marketTotalDemand, WithLp.ofLp_sub, Pi.sub_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, WithLp.ofLp_smul, Pi.smul_apply,
    WithLp.ofLp_sum, Finset.sum_apply]
  ring

/-! ### 6. Section 5 Concrete Intended-Domain Witness -/

/-- Section 5 two-seller dynamic pricing cost matrices $Q_i = 2 M \eta \mathbb{I}_1 =
200 \mathbb{I}_1$ ($M = 100, \eta = 1$). -/
def demoMarketQ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ ↦ (200 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- Section 5 two-category demand heterogeneity vector $\theta = M \bar{d} = (200, 1000)$
($\bar{d}_1 = 2, \bar{d}_2 = 10, M = 100$). -/
noncomputable def demoMarketTheta : Fin 2 → EuclideanSpace ℝ (Fin 1)
  | 0 => WithLp.toLp 2 fun _ : Fin 1 ↦ (200 : ℝ)
  | 1 => WithLp.toLp 2 fun _ : Fin 1 ↦ (1000 : ℝ)

/-- Section 5 expected co-purchasing matrix $\bar{A}$ across two product categories
($\bar{a}_{12} = \bar{a}_{21} = 0.3$, zero diagonal). -/
noncomputable def demoMarketAbar : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else (3 / 10 : ℝ)

/-- Compact convex price interval $\mathcal{S}_i = [0, 10] \subseteq \mathbb{R}^1$ for the
Section 5 market witness. -/
def demoMarketStrategySet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | (x.ofLp 0) ∈ Set.Icc (0 : ℝ) 10}

/-- Each `demoMarketQ i` is positive definite. -/
theorem posDef_demoMarketQ (i : Fin 2) : (demoMarketQ i).PosDef := by
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  simpa [demoMarketQ] using h1.smul (by norm_num : (0 : ℝ) < 200)

/-- `demoMarketAbar` is a loopless $[0, 1]$-valued adjacency matrix with $\|\bar{A}\|_2 \le 2$. -/
theorem isNonnegNoSelfLoopMatrix_demoMarketAbar :
    IsNonnegNoSelfLoopMatrix demoMarketAbar := by
  refine ⟨fun i j ↦ ?_, fun i ↦ by simp [demoMarketAbar]⟩
  simp only [demoMarketAbar, Matrix.of_apply]
  split_ifs <;> constructor <;> norm_num

/-- `demoMarketStrategySet` satisfies `IsLQStrategySetAssump` with $\bar{\mathcal{S}} =
\mathrm{demoMarketStrategySet}$. -/
theorem demoMarket_isLQStrategySetAssump :
    IsLQStrategySetAssump (fun _ : Fin 2 ↦ demoMarketStrategySet) demoMarketStrategySet := by
  have heq : demoMarketStrategySet =
      (EuclideanSpace.equiv (Fin 1) ℝ).symm '' Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc 0 10) := by
    ext x
    simp only [demoMarketStrategySet, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ,
      forall_const, Fin.forall_fin_one]
    refine ⟨fun hx ↦ ⟨fun _ ↦ x.ofLp 0, hx, ?_⟩, ?_⟩
    · ext i
      fin_cases i
      rfl
    · rintro ⟨y, hy, rfl⟩
      exact hy
  have hne : demoMarketStrategySet.Nonempty := ⟨0, by simp [demoMarketStrategySet]⟩
  have hconv : Convex ℝ demoMarketStrategySet := by
    intro x hx y hy a b ha hb hab
    simp only [demoMarketStrategySet, Set.mem_ofPred_eq, WithLp.ofLp_add, Pi.add_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2, hab]⟩
  have hcomp : IsCompact demoMarketStrategySet := by
    rw [heq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous
  exact ⟨fun _ ↦ ⟨hne, hconv, hcomp⟩, hcomp, fun _ ↦ Set.Subset.rfl⟩

/-- The Section 5 dynamic pricing game ($M = 100, \eta = 1, \alpha = 0.8$, $\alpha_{\mathrm{LQ}} =
-80$) satisfies `IsLQUniqueEqAssump` on `demoMarketAbar`. -/
theorem demoMarket_isLQUniqueEqAssump :
    IsLQUniqueEqAssump demoMarketQ (-80 : ℝ) demoMarketAbar
      (fun i ↦ (posDef_demoMarketQ i).1)
      (fun _ : Fin 2 ↦ demoMarketStrategySet) demoMarketStrategySet := by
  refine ⟨demoMarket_isLQStrategySetAssump, ?_⟩
  rw [isLQSpectralAssump_iff]
  have hQeq : blockDiagMatrix demoMarketQ =
      (200 : ℝ) • (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) := by
    ext ⟨i, l⟩ ⟨j, r⟩
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases r <;>
      simp [blockDiagMatrix_apply, demoMarketQ]
  have hmin :
      minEigenvalue (isHermitian_blockDiagMatrix fun i ↦ (posDef_demoMarketQ i).1) = 200 := by
    have h1 := minEigenvalue_smul_one (ι := Fin 2 × Fin 1) 200
    convert h1 using 2
  have hnorm : ‖demoMarketAbar‖ ≤ 2 := by
    simpa using l2_opNorm_le_of_mem_Icc isNonnegNoSelfLoopMatrix_demoMarketAbar.1
  rw [hmin]
  norm_num
  linarith

/-- The Section 5 dynamic pricing game with participation probability $\bar{p} = 0.9$
($\bar{P} = 0.9 \mathbb{I}_2$) also satisfies `IsLQUniqueEqAssump` on $\bar{A} \bar{P}$. -/
theorem demoMarket_isLQUniqueEqAssump_mul_diag :
    IsLQUniqueEqAssump demoMarketQ (-80 : ℝ)
      (demoMarketAbar * ((9 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
      (fun i ↦ (posDef_demoMarketQ i).1)
      (fun _ : Fin 2 ↦ demoMarketStrategySet) demoMarketStrategySet := by
  refine ⟨demoMarket_isLQStrategySetAssump, ?_⟩
  rw [isLQSpectralAssump_iff]
  have hQeq : blockDiagMatrix demoMarketQ =
      (200 : ℝ) • (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) := by
    ext ⟨i, l⟩ ⟨j, r⟩
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases r <;>
      simp [blockDiagMatrix_apply, demoMarketQ]
  have hmin :
      minEigenvalue (isHermitian_blockDiagMatrix fun i ↦ (posDef_demoMarketQ i).1) = 200 := by
    have h1 := minEigenvalue_smul_one (ι := Fin 2 × Fin 1) 200
    convert h1 using 2
  have hmem : ∀ i j,
      (demoMarketAbar * ((9 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) i j ∈
        Set.Icc (0 : ℝ) 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [demoMarketAbar, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] <;> norm_num
  have hnorm : ‖(9 / 10 : ℝ) • demoMarketAbar‖ ≤ 2 := by
    have h0 := l2_opNorm_le_of_mem_Icc hmem
    simpa [Matrix.mul_smul, Matrix.mul_one] using h0
  rw [hmin]
  norm_num
  linarith

end Papers.arxiv_2309_07871
