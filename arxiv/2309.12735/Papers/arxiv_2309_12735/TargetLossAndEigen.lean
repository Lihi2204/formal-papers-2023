module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Crapis, Ciamac C. Moallemi, Shouqiao
   Wang, "Optimal Dynamic Fees for Blockchain Resources", arXiv:2309.12735v1,
   https://arxiv.org/abs/2309.12735v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12735.Model

/-!
# Target-Loss Optimal Pricing Policy and Separable Eigenresource Decomposition

Formalization of the single-stage and finite-horizon building blocks for the target-loss optimal
dynamic fee update policy under Assumption 1 ($\lambda = 0$, Theorem 1) and the principal-component
eigenresource decomposition and coordinatewise separable optimal pricing rule under Assumption 3
(Theorem 3), together with the Appendix A algebraic and quadratic-optimality calculations of
Crapis, Moallemi, and Wang (2023), *Optimal Dynamic Fees for Blockchain Resources*. The
single-stage and finite-horizon optimality theorems proved here serve as building blocks for the
full filtration/`condExp`/$\lim_{K \to \infty}$ Theorem 1 and Theorem 3 proofs in
`Papers.arxiv_2309_12735.StochasticTargetLoss`.

## Main declarations

- `Papers.arxiv_2309_12735.condGramMatrix`, `Papers.arxiv_2309_12735.condTargetCross`,
  `Papers.arxiv_2309_12735.optimalTargetLossPrice`,
  `Papers.arxiv_2309_12735.condGramMatrix_mulVec_optimalTargetLossPrice`: expected sensitivity
  Gram matrix $\mathbf{E}[B_{k+1}^\intercal B_{k+1} \mid I_k]$, expected target-deviation cross
  vector $\mathbf{E}[B_{k+1}^\intercal (t - d_{k+1}) \mid I_k]$, and the Theorem 1 optimal
  target-loss pricing rule
  $p_{k+1}^* = [\mathbf{E}(B_{k+1}^\intercal B_{k+1} \mid I_k)]^{-1}
    \mathbf{E}(B_{k+1}^\intercal (t - d_{k+1}) \mid I_k)$.
- `Papers.arxiv_2309_12735.expectedTargetStageLoss`,
  `Papers.arxiv_2309_12735.expectedTargetStageLoss_eq_quadratic`,
  `Papers.arxiv_2309_12735.expectedTargetStageLoss_sub_optimalTargetLossPrice`,
  `Papers.arxiv_2309_12735.expectedTargetStageLoss_optimalTargetLossPrice_le`,
  `Papers.arxiv_2309_12735.expectedTargetStageLoss_eq_optimal_iff`,
  `Papers.arxiv_2309_12735.sum_expectedTargetStageLoss_optimalTargetLossPrice_le`,
  `Papers.arxiv_2309_12735.avg_expectedTargetStageLoss_optimalTargetLossPrice_le`: expected
  one-step target deviation loss, its quadratic expansion and completion of squares around
  `optimalTargetLossPrice`, single-stage and finite-horizon optimality building blocks for the
  full filtration/`condExp`/$\lim_{K \to \infty}$ Theorem 1 proof in
  `Papers.arxiv_2309_12735.StochasticTargetLoss`, uniqueness under positive definiteness, and
  horizon-independence of the step-$k$ minimizer.
- `Papers.arxiv_2309_12735.eigenSensitivityMatrix`,
  `Papers.arxiv_2309_12735.eigenSensitivityStep`, `Papers.arxiv_2309_12735.eigenDemand`,
  `Papers.arxiv_2309_12735.eigenPrice`, `Papers.arxiv_2309_12735.eigenTarget`,
  `Papers.arxiv_2309_12735.targetStageLoss_eigenDemand`,
  `Papers.arxiv_2309_12735.priceFluctStageLoss_eigenPrice`,
  `Papers.arxiv_2309_12735.eigenDemand_observedDemand`,
  `Papers.arxiv_2309_12735.transpose_mul_eigenSensitivityMatrix`: Section 4 principal-component
  sensitivity factorization $B_k = U\,\mathrm{diag}(\delta_k)\,V^\intercal$, mean-reverting
  eigenprice-sensitivity transition, orthogonal basis transforms
  $(\tilde{y}_k, \tilde{p}_k, \tilde{t})$, $\ell_2$-loss invariance, transformed observation
  equation $\tilde{y}_k = \tilde{d}_k + \mathrm{diag}(\delta_k)\tilde{p}_k + \tilde{\epsilon}_k^y$,
  and Gram matrix diagonalization.
- `Papers.arxiv_2309_12735.optimalEigenPrice`,
  `Papers.arxiv_2309_12735.condGramMatrix_eigenSensitivityMatrix`,
  `Papers.arxiv_2309_12735.condTargetCross_eigenSensitivityMatrix`,
  `Papers.arxiv_2309_12735.optimalTargetLossPrice_eigenSensitivityMatrix`,
  `Papers.arxiv_2309_12735.eigenPrice_optimalTargetLossPrice_eigenSensitivityMatrix`,
  `Papers.arxiv_2309_12735.exists_eigenresource_optimal_policy_witness_fin_two`: single-stage
  building blocks for the Theorem 3 separable eigenprice formula
  $\tilde{p}_{k+1, i}^* =
    \frac{\mathbf{E}[\delta_{k+1, i}(\tilde{t}_i - \tilde{d}_{k+1, i}) \mid I_k]}
      {\mathbf{E}[\delta_{k+1, i}^2 \mid I_k]}$,
  its equivalence with $p_{k+1}^* = V \tilde{p}_{k+1}^*$, and a two-resource non-vacuity witness
  (used in the full filtration/`condExp`/$\lim_{K \to \infty}$ Theorem 3 proof in
  `Papers.arxiv_2309_12735.StochasticTargetLoss`).

## Source correspondence

- Section 3.1 (`optimal-policy.tex`, lines 72–107):
  - Assumption 1 and Theorem 1 (, line 99):
    `condGramMatrix`, `condTargetCross`, `optimalTargetLossPrice`,
    `condGramMatrix_mulVec_optimalTargetLossPrice`, `optimalTargetLossPrice_const_matrix`.
- Section 4 (`resource-design.tex`, lines 1–98):
  - Assumption 3 (, line 18) and Eq. (9)
    (, line 21): `eigenSensitivityMatrix`, `eigenSensitivityStep`,
    `eigenSensitivityStep_sub_mean`.
  - Coordinate change and loss invariance (lines 27–53): `eigenDemand`, `eigenPrice`,
    `eigenTarget`, `vecNormSq_mulVec_orthogonal`, `targetStageLoss_eigenDemand`,
    `priceFluctStageLoss_eigenPrice`, `eigenDemand_observedDemand`.
  - Theorem 3 (, lines 57–75): `optimalEigenPrice`,
    `optimalTargetLossPrice_eigenSensitivityMatrix`,
    `eigenPrice_optimalTargetLossPrice_eigenSensitivityMatrix`.
- Appendix A (`appendix-a-proofs.tex`):
  - Proof of Theorem 1 (lines 3–18): `expectedTargetStageLoss`,
    `expectedTargetStageLoss_eq_quadratic`,
    `expectedTargetStageLoss_sub_optimalTargetLossPrice`,
    `expectedTargetStageLoss_optimalTargetLossPrice_le`,
    `expectedTargetStageLoss_eq_optimal_iff`,
    `sum_expectedTargetStageLoss_optimalTargetLossPrice_le`,
    `avg_expectedTargetStageLoss_optimalTargetLossPrice_le`.
  - Proof of Theorem 3 (lines 90–98): `transpose_mul_eigenSensitivityMatrix`,
    `condGramMatrix_eigenSensitivityMatrix`, `condTargetCross_eigenSensitivityMatrix`,
    `inv_condGramMatrix_eigenSensitivityMatrix`,
    `optimalTargetLossPrice_eigenSensitivityMatrix`,
    `eigenPrice_optimalTargetLossPrice_eigenSensitivityMatrix`.
-/

public section

namespace Papers.arxiv_2309_12735

open Matrix MeasureTheory ProbabilityTheory

/-! ### Section 3.1: Target Loss Optimal Pricing Policy (Theorem 1) -/

section TargetLossOptimalPolicy
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Expected sensitivity Gram matrix $\mathbf{E}[B_{k+1}^\intercal B_{k+1} \mid I_k]$ under a
conditional probability measure $P$ (`optimal-policy.tex` Theorem 1, line 99). -/
noncomputable def condGramMatrix (P : Measure Ω) (B : Ω → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ ∫ ω, ((B ω)ᵀ * B ω) i j ∂P

/-- Definitional unfolding of `condGramMatrix P B`. -/
lemma condGramMatrix_def (P : Measure Ω) (B : Ω → Matrix ι ι ℝ) :
    condGramMatrix P B = fun i j ↦ ∫ ω, ((B ω)ᵀ * B ω) i j ∂P := by rfl

/-- Entry `(i, j)` of `condGramMatrix P B`. -/
@[simp, grind =] lemma condGramMatrix_apply (P : Measure Ω) (B : Ω → Matrix ι ι ℝ) (i j : ι) :
    condGramMatrix P B i j = ∫ ω, ((B ω)ᵀ * B ω) i j ∂P := by rfl

/-- Symmetry of the expected Gram matrix `condGramMatrix P B`. -/
theorem isSymm_condGramMatrix (P : Measure Ω) (B : Ω → Matrix ι ι ℝ) :
    (condGramMatrix P B).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, condGramMatrix_apply, Matrix.mul_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm]

/-- Entrywise $P$-integrability of $B(\omega)^\intercal B(\omega)$ when the entries of $B$
belong to $L^2(P)$. -/
theorem integrable_transpose_mul_entry {P : Measure Ω} {B : Ω → Matrix ι ι ℝ}
    (hB : ∀ i j, MemLp (fun ω ↦ B ω i j) 2 P) (i j : ι) :
    Integrable (fun ω ↦ ((B ω)ᵀ * B ω) i j) P := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact integrable_finsetSum Finset.univ fun k _ ↦ (hB k i).integrable_mul (hB k j)

/-- Quadratic form identity
$p^\intercal\,\mathbf{E}[B^\intercal B]\,p = \mathbf{E}[\|B p\|_2^2]$ for entrywise
$L^2(P)$ random sensitivity matrices $B$. -/
theorem dotProduct_condGramMatrix_mulVec {P : Measure Ω} {B : Ω → Matrix ι ι ℝ}
    (hB : ∀ i j, MemLp (fun ω ↦ B ω i j) 2 P) (p : ι → ℝ) :
    p ⬝ᵥ (condGramMatrix P B *ᵥ p) = ∫ ω, vecNormSq (B ω *ᵥ p) ∂P := by
  have hint : ∀ i j : ι, Integrable (fun ω ↦ p i * (((B ω)ᵀ * B ω) i j * p j)) P :=
    fun i j ↦ ((integrable_transpose_mul_entry hB i j).mul_const (p j)).const_mul (p i)
  have hpt : (fun ω ↦ vecNormSq (B ω *ᵥ p)) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, p i * (((B ω)ᵀ * B ω) i j * p j) := by
    ext ω
    calc
      vecNormSq (B ω *ᵥ p) = (B ω *ᵥ p) ⬝ᵥ (B ω *ᵥ p) := vecNormSq_def (B ω *ᵥ p)
      _ = p ⬝ᵥ (((B ω)ᵀ * B ω) *ᵥ p) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          dotProduct_comm]
      _ = ∑ i : ι, ∑ j : ι, p i * (((B ω)ᵀ * B ω) i j * p j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hpt, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  simp only [dotProduct, Matrix.mulVec, condGramMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_mul_const]

/-- Positive semidefiniteness of `condGramMatrix P B` for entrywise $L^2(P)$ sensitivity
matrices $B$. -/
theorem posSemidef_condGramMatrix {P : Measure Ω} {B : Ω → Matrix ι ι ℝ}
    (hB : ∀ i j, MemLp (fun ω ↦ B ω i j) 2 P) :
    (condGramMatrix P B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_condGramMatrix P B)) fun x ↦ ?_
  rw [star_trivial, dotProduct_condGramMatrix_mulVec hB x]
  exact integral_nonneg fun ω ↦ vecNormSq_nonneg (B ω *ᵥ x)

/-- On a probability space, the expected Gram matrix of a deterministic sensitivity matrix $B_0$
is $B_0^\intercal B_0$. -/
@[simp] theorem condGramMatrix_const (P : Measure Ω) [IsProbabilityMeasure P]
    (B₀ : Matrix ι ι ℝ) :
    condGramMatrix P (fun _ ↦ B₀) = B₀ᵀ * B₀ := by
  ext i j
  simp [condGramMatrix_apply]

/-- Expected target-deviation cross-term vector
$\mathbf{E}[B_{k+1}^\intercal (t - d_{k+1}) \mid I_k]$ under a conditional probability measure
$P$ (`optimal-policy.tex` Theorem 1, line 99). -/
noncomputable def condTargetCross
    (P : Measure Ω) (B : Ω → Matrix ι ι ℝ) (d : Ω → ι → ℝ) (t : ι → ℝ) : ι → ℝ :=
  vecMean P (fun ω ↦ (B ω)ᵀ *ᵥ (t - d ω))

/-- Definitional unfolding of `condTargetCross P B d t`. -/
lemma condTargetCross_def
    (P : Measure Ω) (B : Ω → Matrix ι ι ℝ) (d : Ω → ι → ℝ) (t : ι → ℝ) :
    condTargetCross P B d t = vecMean P (fun ω ↦ (B ω)ᵀ *ᵥ (t - d ω)) := by rfl

/-- Coordinate `i` of `condTargetCross P B d t`. -/
@[simp, grind =] lemma condTargetCross_apply
    (P : Measure Ω) (B : Ω → Matrix ι ι ℝ) (d : Ω → ι → ℝ) (t : ι → ℝ) (i : ι) :
    condTargetCross P B d t i = ∫ ω, ((B ω)ᵀ *ᵥ (t - d ω)) i ∂P := by
  rw [condTargetCross_def, vecMean_apply]

/-- Coordinatewise $P$-integrability of $B(\omega)^\intercal (t - d(\omega))$ when $B$ and $d$
are in $L^2(P)$. -/
theorem integrable_transpose_mulVec_sub {P : Measure Ω} [IsFiniteMeasure P]
    {B : Ω → Matrix ι ι ℝ} {d : Ω → ι → ℝ}
    (hB : ∀ i j, MemLp (fun ω ↦ B ω i j) 2 P)
    (hd : ∀ i, MemLp (fun ω ↦ d ω i) 2 P) (t : ι → ℝ) (i : ι) :
    Integrable (fun ω ↦ ((B ω)ᵀ *ᵥ (t - d ω)) i) P := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply]
  exact integrable_finsetSum Finset.univ fun k _ ↦
    (hB k i).integrable_mul ((memLp_const (t k)).sub (hd k))

/-- Inner product identity
$\mathbf{E}[B^\intercal (t - d)] \cdot p = \mathbf{E}[(B^\intercal (t - d)) \cdot p]$ for
$L^2(P)$ sensitivity $B$ and demand $d$. -/
theorem condTargetCross_dotProduct {P : Measure Ω} [IsFiniteMeasure P]
    {B : Ω → Matrix ι ι ℝ} {d : Ω → ι → ℝ}
    (hB : ∀ i j, MemLp (fun ω ↦ B ω i j) 2 P)
    (hd : ∀ i, MemLp (fun ω ↦ d ω i) 2 P) (t p : ι → ℝ) :
    condTargetCross P B d t ⬝ᵥ p = ∫ ω, ((B ω)ᵀ *ᵥ (t - d ω)) ⬝ᵥ p ∂P := by
  simp only [dotProduct, condTargetCross_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    (integrable_transpose_mulVec_sub hB hd t i).mul_const (p i)]
  exact Finset.sum_congr rfl fun i _ ↦ (integral_mul_const (p i) _).symm

/-- On a probability space, for a deterministic sensitivity matrix $B_0$ and integrable demand
$d$, `condTargetCross` simplifies to $B_0^\intercal (t - \mathbf{E}[d])$. -/
theorem condTargetCross_const_matrix {P : Measure Ω} [IsProbabilityMeasure P]
    (B₀ : Matrix ι ι ℝ) {d : Ω → ι → ℝ} (hd : ∀ i, Integrable (fun ω ↦ d ω i) P) (t : ι → ℝ) :
    condTargetCross P (fun _ ↦ B₀) d t = B₀ᵀ *ᵥ (t - vecMean P d) := by
  have htd : ∀ i, Integrable (fun ω ↦ (t - d ω) i) P :=
    fun i ↦ (integrable_const (t i)).sub (hd i)
  rw [condTargetCross_def, vecMean_mulVec B₀ᵀ htd,
    vecMean_sub (fun i ↦ integrable_const (t i)) hd, vecMean_const]

/-- Optimal target-loss price policy
$p_{k+1}^* = [\mathbf{E}(B_{k+1}^\intercal B_{k+1} \mid I_k)]^{-1}
  \mathbf{E}(B_{k+1}^\intercal (t - d_{k+1}) \mid I_k)$
under Assumption 1 ($\lambda = 0$) (`optimal-policy.tex` Theorem 1, ,
line 99; `appendix-a-proofs.tex` lines 12, 16). -/
noncomputable def optimalTargetLossPrice [DecidableEq ι]
    (P : Measure Ω) (B : Ω → Matrix ι ι ℝ) (d : Ω → ι → ℝ) (t : ι → ℝ) : ι → ℝ :=
  (condGramMatrix P B)⁻¹ *ᵥ condTargetCross P B d t

/-- Definitional unfolding of `optimalTargetLossPrice P B d t`. -/
lemma optimalTargetLossPrice_def [DecidableEq ι]
    (P : Measure Ω) (B : Ω → Matrix ι ι ℝ) (d : Ω → ι → ℝ) (t : ι → ℝ) :
    optimalTargetLossPrice P B d t = (condGramMatrix P B)⁻¹ *ᵥ condTargetCross P B d t := by rfl

/-- Coordinate `i` of `optimalTargetLossPrice P B d t`. -/
@[simp, grind =] lemma optimalTargetLossPrice_apply [DecidableEq ι]
    (P : Measure Ω) (B : Ω → Matrix ι ι ℝ) (d : Ω → ι → ℝ) (t : ι → ℝ) (i : ι) :
    optimalTargetLossPrice P B d t i = ((condGramMatrix P B)⁻¹ *ᵥ condTargetCross P B d t) i := by
  rfl

/-- First-order normal equation
$\mathbf{E}[B_{k+1}^\intercal B_{k+1} \mid I_k]\,p_{k+1}^* =
  \mathbf{E}[B_{k+1}^\intercal (t - d_{k+1}) \mid I_k]$
characterizing `optimalTargetLossPrice` when `condGramMatrix P B` is invertible
(`appendix-a-proofs.tex` lines 10–12). -/
theorem condGramMatrix_mulVec_optimalTargetLossPrice [DecidableEq ι]
    {P : Measure Ω} {B : Ω → Matrix ι ι ℝ} (d : Ω → ι → ℝ) (t : ι → ℝ)
    (hG : IsUnit (condGramMatrix P B)) :
    condGramMatrix P B *ᵥ optimalTargetLossPrice P B d t = condTargetCross P B d t := by
  rw [optimalTargetLossPrice_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((condGramMatrix P B).isUnit_iff_isUnit_det.mp hG),
    Matrix.one_mulVec]

/-- For a deterministic invertible sensitivity matrix $B_0$, the optimal target-loss price
reduces to the market-clearing price $B_0^{-1}(t - \mathbf{E}[d_{k+1} \mid I_k])$. -/
theorem optimalTargetLossPrice_const_matrix [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {B₀ : Matrix ι ι ℝ} (hB₀ : IsUnit B₀)
    {d : Ω → ι → ℝ} (hd : ∀ i, Integrable (fun ω ↦ d ω i) P) (t : ι → ℝ) :
    optimalTargetLossPrice P (fun _ ↦ B₀) d t = B₀⁻¹ *ᵥ (t - vecMean P d) := by
  have hB₀_det : IsUnit B₀.det := B₀.isUnit_iff_isUnit_det.mp hB₀
  have hB₀T_det : IsUnit B₀ᵀ.det := by simpa only [Matrix.det_transpose] using hB₀_det
  rw [optimalTargetLossPrice_def, condGramMatrix_const, condTargetCross_const_matrix B₀ hd t,
    Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hB₀T_det, Matrix.mul_one]

/-- Expected single-block target deviation loss
$\mathbf{E}[\|d_{k+1} + B_{k+1} p_{k+1} + \epsilon_{k+1}^y - t\|_2^2 \mid I_k]$
(`appendix-a-proofs.tex` line 7). -/
noncomputable def expectedTargetStageLoss
    (P : Measure Ω) (d : Ω → ι → ℝ) (B : Ω → Matrix ι ι ℝ) (εy : Ω → ι → ℝ)
    (t p : ι → ℝ) : ℝ :=
  ∫ ω, targetStageLoss (observedDemand (d ω) (B ω) p (εy ω)) t ∂P

/-- Definitional unfolding of `expectedTargetStageLoss P d B εy t p`. -/
lemma expectedTargetStageLoss_def
    (P : Measure Ω) (d : Ω → ι → ℝ) (B : Ω → Matrix ι ι ℝ) (εy : Ω → ι → ℝ)
    (t p : ι → ℝ) :
    expectedTargetStageLoss P d B εy t p =
      ∫ ω, targetStageLoss (observedDemand (d ω) (B ω) p (εy ω)) t ∂P := by rfl

/-- Evaluation of `expectedTargetStageLoss P d B εy t p`. -/
@[simp, grind =] lemma expectedTargetStageLoss_apply
    (P : Measure Ω) (d : Ω → ι → ℝ) (B : Ω → Matrix ι ι ℝ) (εy : Ω → ι → ℝ)
    (t p : ι → ℝ) :
    expectedTargetStageLoss P d B εy t p =
      ∫ ω, targetStageLoss (observedDemand (d ω) (B ω) p (εy ω)) t ∂P := by rfl

/-- Nonnegativity of `expectedTargetStageLoss`. -/
theorem expectedTargetStageLoss_nonneg
    (P : Measure Ω) (d : Ω → ι → ℝ) (B : Ω → Matrix ι ι ℝ) (εy : Ω → ι → ℝ)
    (t p : ι → ℝ) :
    0 ≤ expectedTargetStageLoss P d B εy t p := by
  rw [expectedTargetStageLoss_def]
  exact integral_nonneg fun ω ↦ targetStageLoss_nonneg (observedDemand (d ω) (B ω) p (εy ω)) t

/-- Pointwise quadratic expansion of the single-block target deviation loss
$\|d + B p + \epsilon^y - t\|_2^2$ with respect to the price vector $p$. -/
theorem targetStageLoss_observedDemand_eq
    (d₀ : ι → ℝ) (B₀ : Matrix ι ι ℝ) (ε₀ t p : ι → ℝ) :
    targetStageLoss (observedDemand d₀ B₀ p ε₀) t =
      vecNormSq (B₀ *ᵥ p) - 2 * ((B₀ᵀ *ᵥ (t - d₀)) ⬝ᵥ p) +
        2 * ((B₀ᵀ *ᵥ ε₀) ⬝ᵥ p) + targetStageLoss (d₀ + ε₀) t := by
  rw [Matrix.mulVec_transpose B₀ (t - d₀), ← Matrix.dotProduct_mulVec (t - d₀) B₀ p,
    Matrix.mulVec_transpose B₀ ε₀, ← Matrix.dotProduct_mulVec ε₀ B₀ p]
  simp only [targetStageLoss_apply, observedDemand_apply, vecNormSq_apply, dotProduct,
    Pi.add_apply, Pi.sub_apply, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- When the observation shock $\epsilon^y$ has mean zero and is uncorrelated with the
sensitivity matrix $B$, the cross-expectation $\mathbf{E}[B^\intercal \epsilon^y]$ vanishes. -/
theorem vecMean_transpose_mulVec_eq_zero_of_uncorrelated
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → Matrix ι ι ℝ} {εy : Ω → ι → ℝ}
    (hB : ∀ i j, MemLp (fun ω ↦ B ω i j) 2 P)
    (hε : ∀ i, MemLp (fun ω ↦ εy ω i) 2 P)
    (hε0 : vecMean P εy = 0)
    (hcov : ∀ i j, cov[fun ω ↦ B ω i j, fun ω ↦ εy ω i; P] = 0) :
    vecMean P (fun ω ↦ (B ω)ᵀ *ᵥ εy ω) = 0 := by
  ext j
  simp only [vecMean_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [integral_finsetSum Finset.univ (f := fun i ω ↦ B ω i j * εy ω i)
    (fun i _ ↦ (hB i j).integrable_mul (hε i))]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hcov_eq := covariance_eq_sub (hB i j) (hε i)
  have hεi : ∫ ω, εy ω i ∂P = 0 := by
    simpa only [vecMean_apply, Pi.zero_apply] using congr_fun hε0 i
  rw [hcov i j, hεi, mul_zero, sub_zero] at hcov_eq
  exact hcov_eq.symm

/-- Quadratic expansion of `expectedTargetStageLoss` in the decision variable $p$
(`appendix-a-proofs.tex` lines 7–11). -/
theorem expectedTargetStageLoss_eq_quadratic
    {P : Measure Ω} [IsProbabilityMeasure P]
    {d : Ω → ι → ℝ} {B : Ω → Matrix ι ι ℝ} {εy : Ω → ι → ℝ}
    (hd : ∀ i, MemLp (fun ω ↦ d ω i) 2 P)
    (hB : ∀ i j, MemLp (fun ω ↦ B ω i j) 2 P)
    (hε : ∀ i, MemLp (fun ω ↦ εy ω i) 2 P)
    (hBε : vecMean P (fun ω ↦ (B ω)ᵀ *ᵥ εy ω) = 0)
    (t p : ι → ℝ) :
    expectedTargetStageLoss P d B εy t p =
      p ⬝ᵥ (condGramMatrix P B *ᵥ p) - 2 * (condTargetCross P B d t ⬝ᵥ p) +
        ∫ ω, targetStageLoss (d ω + εy ω) t ∂P := by
  have hint_quad : Integrable (fun ω ↦ vecNormSq (B ω *ᵥ p)) P := by
    simp only [vecNormSq_apply, Matrix.mulVec, dotProduct]
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have hBi : MemLp (fun ω ↦ ∑ j : ι, B ω i j * p j) 2 P :=
      memLp_finsetSum Finset.univ fun j _ ↦ (hB i j).mul_const (p j)
    exact hBi.integrable_mul hBi
  have hint_cross : Integrable (fun ω ↦ ((B ω)ᵀ *ᵥ (t - d ω)) ⬝ᵥ p) P :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_transpose_mulVec_sub hB hd t i).mul_const (p i)
  have hint_noise : Integrable (fun ω ↦ ((B ω)ᵀ *ᵥ εy ω) ⬝ᵥ p) P := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact (integrable_finsetSum Finset.univ fun k _ ↦
      (hB k i).integrable_mul (hε k)).mul_const (p i)
  have hint_const : Integrable (fun ω ↦ targetStageLoss (d ω + εy ω) t) P := by
    simp only [targetStageLoss_apply, Pi.add_apply]
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have hdi : MemLp (fun ω ↦ d ω i + εy ω i - t i) 2 P :=
      ((hd i).add (hε i)).sub (memLp_const (t i))
    exact hdi.integrable_mul hdi
  have h_noise_zero : ∫ ω, ((B ω)ᵀ *ᵥ εy ω) ⬝ᵥ p ∂P = 0 := by
    simp only [dotProduct]
    rw [integral_finsetSum Finset.univ fun i _ ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact (integrable_finsetSum Finset.univ fun k _ ↦
        (hB k i).integrable_mul (hε k)).mul_const (p i)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_mul_const]
    have hi : ∫ ω, ((B ω)ᵀ *ᵥ εy ω) i ∂P = 0 := by
      simpa only [vecMean_apply, Pi.zero_apply] using congr_fun hBε i
    rw [hi, zero_mul]
  rw [expectedTargetStageLoss_def]
  simp_rw [targetStageLoss_observedDemand_eq]
  have h1 := integral_add
    (f := fun ω ↦ vecNormSq (B ω *ᵥ p) - 2 * (((B ω)ᵀ *ᵥ (t - d ω)) ⬝ᵥ p) +
      2 * (((B ω)ᵀ *ᵥ εy ω) ⬝ᵥ p))
    (g := fun ω ↦ targetStageLoss (d ω + εy ω) t)
    ((hint_quad.sub (hint_cross.const_mul 2)).add (hint_noise.const_mul 2))
    hint_const
  have h2 := integral_add
    (f := fun ω ↦ vecNormSq (B ω *ᵥ p) - 2 * (((B ω)ᵀ *ᵥ (t - d ω)) ⬝ᵥ p))
    (g := fun ω ↦ 2 * (((B ω)ᵀ *ᵥ εy ω) ⬝ᵥ p))
    (hint_quad.sub (hint_cross.const_mul 2)) (hint_noise.const_mul 2)
  have h3 := integral_sub
    (f := fun ω ↦ vecNormSq (B ω *ᵥ p))
    (g := fun ω ↦ 2 * (((B ω)ᵀ *ᵥ (t - d ω)) ⬝ᵥ p))
    hint_quad (hint_cross.const_mul 2)
  rw [h1, h2, h3, integral_const_mul, integral_const_mul,
    ← dotProduct_condGramMatrix_mulVec hB p,
    ← condTargetCross_dotProduct hB hd t p,
    h_noise_zero, mul_zero, add_zero]

/-- Completion of squares for Theorem 1: when
$\mathbf{E}[B_{k+1}^\intercal B_{k+1} \mid I_k]$ is invertible, the expected target loss at any
candidate price $p$ decomposes into the optimal expected loss at
$p^* = \mathrm{optimalTargetLossPrice}\ P\ B\ d\ t$ plus the non-negative quadratic excess
$(p - p^*)^\intercal\,\mathbf{E}[B_{k+1}^\intercal B_{k+1} \mid I_k]\,(p - p^*)$
(`optimal-policy.tex` Theorem 1, line 99; `appendix-a-proofs.tex` lines 6–12). -/
theorem expectedTargetStageLoss_sub_optimalTargetLossPrice [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {d : Ω → ι → ℝ} {B : Ω → Matrix ι ι ℝ} {εy : Ω → ι → ℝ}
    (hd : ∀ i, MemLp (fun ω ↦ d ω i) 2 P)
    (hB : ∀ i j, MemLp (fun ω ↦ B ω i j) 2 P)
    (hε : ∀ i, MemLp (fun ω ↦ εy ω i) 2 P)
    (hBε : vecMean P (fun ω ↦ (B ω)ᵀ *ᵥ εy ω) = 0)
    (hG : IsUnit (condGramMatrix P B))
    (t p : ι → ℝ) :
    expectedTargetStageLoss P d B εy t p =
      expectedTargetStageLoss P d B εy t (optimalTargetLossPrice P B d t) +
        (p - optimalTargetLossPrice P B d t) ⬝ᵥ
          (condGramMatrix P B *ᵥ (p - optimalTargetLossPrice P B d t)) := by
  rw [expectedTargetStageLoss_eq_quadratic hd hB hε hBε t p,
    expectedTargetStageLoss_eq_quadratic hd hB hε hBε t (optimalTargetLossPrice P B d t)]
  set G := condGramMatrix P B
  set c := condTargetCross P B d t
  set pStar := optimalTargetLossPrice P B d t
  have hGp : G *ᵥ pStar = c := condGramMatrix_mulVec_optimalTargetLossPrice d t hG
  have hG_symm : G.IsSymm := isSymm_condGramMatrix P B
  have hsymm_dot : p ⬝ᵥ (G *ᵥ pStar) = pStar ⬝ᵥ (G *ᵥ p) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG_symm.eq, dotProduct_comm]
  simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
  rw [← hsymm_dot, hGp, dotProduct_comm p c, dotProduct_comm pStar c]
  ring

/-- **Theorem 1 (, Single-Stage Global Optimality)**: under Assumption 1
($\lambda = 0$), `optimalTargetLossPrice P B d t` minimizes `expectedTargetStageLoss P d B εy t`
over all candidate price vectors $p \in \mathbb{R}^\iota$ (`optimal-policy.tex` line 99;
`appendix-a-proofs.tex` lines 6–17). This single-stage optimality result is a building block for
the full filtration/`condExp`/$\lim_{K \to \infty}$ Theorem 1 proof in
`Papers.arxiv_2309_12735.StochasticTargetLoss`. -/
theorem expectedTargetStageLoss_optimalTargetLossPrice_le [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {d : Ω → ι → ℝ} {B : Ω → Matrix ι ι ℝ} {εy : Ω → ι → ℝ}
    (hd : ∀ i, MemLp (fun ω ↦ d ω i) 2 P)
    (hB : ∀ i j, MemLp (fun ω ↦ B ω i j) 2 P)
    (hε : ∀ i, MemLp (fun ω ↦ εy ω i) 2 P)
    (hBε : vecMean P (fun ω ↦ (B ω)ᵀ *ᵥ εy ω) = 0)
    (hG : IsUnit (condGramMatrix P B))
    (t p : ι → ℝ) :
    expectedTargetStageLoss P d B εy t (optimalTargetLossPrice P B d t) ≤
      expectedTargetStageLoss P d B εy t p := by
  rw [expectedTargetStageLoss_sub_optimalTargetLossPrice hd hB hε hBε hG t p]
  have hnonneg :
      0 ≤ (p - optimalTargetLossPrice P B d t) ⬝ᵥ
        (condGramMatrix P B *ᵥ (p - optimalTargetLossPrice P B d t)) := by
    simpa only [star_trivial] using
      (posSemidef_condGramMatrix hB).dotProduct_mulVec_nonneg
        (p - optimalTargetLossPrice P B d t)
  linarith

/-- **Theorem 1 (, Single-Stage Uniqueness)**: when
$\mathbf{E}[B_{k+1}^\intercal B_{k+1} \mid I_k]$ is positive definite, a candidate price vector
$p$ achieves the minimum expected target loss if and only if
$p = \mathrm{optimalTargetLossPrice}\ P\ B\ d\ t$. This single-stage uniqueness result is a
building block for the full filtration/`condExp`/$\lim_{K \to \infty}$ Theorem 1 proof in
`Papers.arxiv_2309_12735.StochasticTargetLoss`. -/
theorem expectedTargetStageLoss_eq_optimal_iff [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {d : Ω → ι → ℝ} {B : Ω → Matrix ι ι ℝ} {εy : Ω → ι → ℝ}
    (hd : ∀ i, MemLp (fun ω ↦ d ω i) 2 P)
    (hB : ∀ i j, MemLp (fun ω ↦ B ω i j) 2 P)
    (hε : ∀ i, MemLp (fun ω ↦ εy ω i) 2 P)
    (hBε : vecMean P (fun ω ↦ (B ω)ᵀ *ᵥ εy ω) = 0)
    (hG : (condGramMatrix P B).PosDef)
    (t p : ι → ℝ) :
    expectedTargetStageLoss P d B εy t p =
      expectedTargetStageLoss P d B εy t (optimalTargetLossPrice P B d t) ↔
      p = optimalTargetLossPrice P B d t := by
  constructor
  · intro heq
    rw [expectedTargetStageLoss_sub_optimalTargetLossPrice hd hB hε hBε hG.isUnit t p] at heq
    have hquad :
        (p - optimalTargetLossPrice P B d t) ⬝ᵥ
          (condGramMatrix P B *ᵥ (p - optimalTargetLossPrice P B d t)) = 0 := by
      linarith
    by_contra hne
    have hsub_ne : p - optimalTargetLossPrice P B d t ≠ 0 := sub_ne_zero.mpr hne
    have hpos :
        0 < (p - optimalTargetLossPrice P B d t) ⬝ᵥ
          (condGramMatrix P B *ᵥ (p - optimalTargetLossPrice P B d t)) := by
      simpa only [star_trivial] using hG.dotProduct_mulVec_pos hsub_ne
    linarith
  · rintro rfl
    rfl

/-- Finite-horizon sum optimality building block for Theorem 1 (`appendix-a-proofs.tex` lines 5–13):
since the $K$-block target loss objective $J_K$ separates into a sum of single-block quadratic
terms, setting $p_{k+1} = \mathrm{optimalTargetLossPrice}\ (P\ k)\ (B\ (k + 1))\ (d\ (k + 1))\ t$
at each block $k$ minimizes the cumulative $K$-horizon expected target loss. Used as a building
block for the full filtration/`condExp`/$\lim_{K \to \infty}$ Theorem 1 proof in
`Papers.arxiv_2309_12735.StochasticTargetLoss`. -/
theorem sum_expectedTargetStageLoss_optimalTargetLossPrice_le [DecidableEq ι]
    (P : ℕ → Measure Ω) [∀ k, IsProbabilityMeasure (P k)]
    {d : ℕ → Ω → ι → ℝ} {B : ℕ → Ω → Matrix ι ι ℝ} {εy : ℕ → Ω → ι → ℝ}
    (hd : ∀ k i, MemLp (fun ω ↦ d (k + 1) ω i) 2 (P k))
    (hB : ∀ k i j, MemLp (fun ω ↦ B (k + 1) ω i j) 2 (P k))
    (hε : ∀ k i, MemLp (fun ω ↦ εy (k + 1) ω i) 2 (P k))
    (hBε : ∀ k, vecMean (P k) (fun ω ↦ (B (k + 1) ω)ᵀ *ᵥ εy (k + 1) ω) = 0)
    (hG : ∀ k, IsUnit (condGramMatrix (P k) (B (k + 1))))
    (t : ι → ℝ) (p : ℕ → ι → ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range K,
      expectedTargetStageLoss (P k) (d (k + 1)) (B (k + 1)) (εy (k + 1)) t
        (optimalTargetLossPrice (P k) (B (k + 1)) (d (k + 1)) t)) ≤
      ∑ k ∈ Finset.range K,
        expectedTargetStageLoss (P k) (d (k + 1)) (B (k + 1)) (εy (k + 1)) t (p (k + 1)) :=
  Finset.sum_le_sum fun k _ ↦
    expectedTargetStageLoss_optimalTargetLossPrice_le
      (hd k) (hB k) (hε k) (hBε k) (hG k) t (p (k + 1))

/-- Finite-horizon average cost optimality building block for Problem Eq. (5) under Assumption 1
($\lambda = 0$) (`optimal-policy.tex` Eq. (5) and Theorem 1; `appendix-a-proofs.tex` lines 5–17).
Used as a building block for the full filtration/`condExp`/$\lim_{K \to \infty}$ Theorem 1 proof in
`Papers.arxiv_2309_12735.StochasticTargetLoss`. -/
theorem avg_expectedTargetStageLoss_optimalTargetLossPrice_le [DecidableEq ι]
    (P : ℕ → Measure Ω) [∀ k, IsProbabilityMeasure (P k)]
    {d : ℕ → Ω → ι → ℝ} {B : ℕ → Ω → Matrix ι ι ℝ} {εy : ℕ → Ω → ι → ℝ}
    (hd : ∀ k i, MemLp (fun ω ↦ d (k + 1) ω i) 2 (P k))
    (hB : ∀ k i j, MemLp (fun ω ↦ B (k + 1) ω i j) 2 (P k))
    (hε : ∀ k i, MemLp (fun ω ↦ εy (k + 1) ω i) 2 (P k))
    (hBε : ∀ k, vecMean (P k) (fun ω ↦ (B (k + 1) ω)ᵀ *ᵥ εy (k + 1) ω) = 0)
    (hG : ∀ k, IsUnit (condGramMatrix (P k) (B (k + 1))))
    (t : ι → ℝ) (p : ℕ → ι → ℝ) (K : ℕ) :
    (K : ℝ)⁻¹ * (∑ k ∈ Finset.range K,
      expectedTargetStageLoss (P k) (d (k + 1)) (B (k + 1)) (εy (k + 1)) t
        (optimalTargetLossPrice (P k) (B (k + 1)) (d (k + 1)) t)) ≤
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        expectedTargetStageLoss (P k) (d (k + 1)) (B (k + 1)) (εy (k + 1)) t (p (k + 1)) :=
  mul_le_mul_of_nonneg_left
    (sum_expectedTargetStageLoss_optimalTargetLossPrice_le P hd hB hε hBε hG t p K)
    (inv_nonneg.mpr (Nat.cast_nonneg K))

end TargetLossOptimalPolicy

/-! ### Section 4: Resource Design and Separable Eigenresources (Theorem 3) -/

section Eigenresources
variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Coordinatewise optimal eigenprice formula
$\tilde{p}_{k+1, i}^* =
  \frac{\mathbf{E}[\delta_{k+1, i}(\tilde{t}_i - \tilde{d}_{k+1, i}) \mid I_k]}
    {\mathbf{E}[\delta_{k+1, i}^2 \mid I_k]}$
(`resource-design.tex` Theorem 3, , line 70;
`appendix-a-proofs.tex` line 97). -/
noncomputable def optimalEigenPrice
    (P : Measure Ω) (δ dTilde : Ω → ι → ℝ) (tTilde : ι → ℝ) : ι → ℝ :=
  fun i ↦ (∫ ω, δ ω i * (tTilde i - dTilde ω i) ∂P) / (∫ ω, (δ ω i) ^ 2 ∂P)

/-- Definitional unfolding of `optimalEigenPrice P δ dTilde tTilde`. -/
lemma optimalEigenPrice_def
    (P : Measure Ω) (δ dTilde : Ω → ι → ℝ) (tTilde : ι → ℝ) :
    optimalEigenPrice P δ dTilde tTilde =
      fun i ↦ (∫ ω, δ ω i * (tTilde i - dTilde ω i) ∂P) / (∫ ω, (δ ω i) ^ 2 ∂P) := by rfl

/-- Coordinate `i` of `optimalEigenPrice P δ dTilde tTilde` depends solely on eigenresource $i$'s
own sensitivity $\delta_i$, eigendemand $\tilde{d}_i$, and eigentarget $\tilde{t}_i$. -/
@[simp, grind =] lemma optimalEigenPrice_apply
    (P : Measure Ω) (δ dTilde : Ω → ι → ℝ) (tTilde : ι → ℝ) (i : ι) :
    optimalEigenPrice P δ dTilde tTilde i =
      (∫ ω, δ ω i * (tTilde i - dTilde ω i) ∂P) / (∫ ω, (δ ω i) ^ 2 ∂P) := by rfl

variable [Fintype ι] [DecidableEq ι]

/-- Price-sensitivity matrix principal-component decomposition
$B_k = U\,\mathrm{diag}(\delta_k)\,V^\intercal$ into fixed orthogonal matrices
$U, V \in \mathbb{R}^{\iota \times \iota}$ and eigenresource sensitivity vector
$\delta_k \in \mathbb{R}^\iota$ (`resource-design.tex` Assumption 3,
, line 18). -/
def eigenSensitivityMatrix
    (U V : Matrix ι ι ℝ) (δ : ι → ℝ) : Matrix ι ι ℝ :=
  U * Matrix.diagonal δ * Vᵀ

/-- Definitional unfolding of `eigenSensitivityMatrix U V δ`. -/
lemma eigenSensitivityMatrix_def
    (U V : Matrix ι ι ℝ) (δ : ι → ℝ) :
    eigenSensitivityMatrix U V δ = U * Matrix.diagonal δ * Vᵀ := by rfl

/-- Entry `(i, j)` of `eigenSensitivityMatrix U V δ`. -/
@[simp, grind =] lemma eigenSensitivityMatrix_apply
    (U V : Matrix ι ι ℝ) (δ : ι → ℝ) (i j : ι) :
    eigenSensitivityMatrix U V δ i j = (U * Matrix.diagonal δ * Vᵀ) i j := by rfl

/-- Mean-reverting dynamics for the eigenresource sensitivity vector $\delta_k$
(`resource-design.tex` Assumption 3, Eq. (9), , line 21):
$\delta_{k+1} = (I - A^\delta)\mu^\delta + A^\delta \delta_k + \epsilon_k^\delta$. -/
def eigenSensitivityStep
    (Aδ : Matrix ι ι ℝ) (μδ δk εδ : ι → ℝ) : ι → ℝ :=
  meanRevertingStep Aδ μδ δk εδ

/-- Definitional unfolding of `eigenSensitivityStep Aδ μδ δk εδ`. -/
lemma eigenSensitivityStep_def
    (Aδ : Matrix ι ι ℝ) (μδ δk εδ : ι → ℝ) :
    eigenSensitivityStep Aδ μδ δk εδ = meanRevertingStep Aδ μδ δk εδ := by rfl

/-- Coordinate `i` of `eigenSensitivityStep Aδ μδ δk εδ`. -/
@[simp, grind =] lemma eigenSensitivityStep_apply
    (Aδ : Matrix ι ι ℝ) (μδ δk εδ : ι → ℝ) (i : ι) :
    eigenSensitivityStep Aδ μδ δk εδ i = ((1 - Aδ) *ᵥ μδ) i + (Aδ *ᵥ δk) i + εδ i := by
  rw [eigenSensitivityStep_def, meanRevertingStep_apply]

/-- Centered deviation form
$\delta_{k+1} - \mu^\delta = A^\delta(\delta_k - \mu^\delta) + \epsilon_k^\delta$ of
`eigenSensitivityStep`. -/
theorem eigenSensitivityStep_sub_mean
    (Aδ : Matrix ι ι ℝ) (μδ δk εδ : ι → ℝ) :
    eigenSensitivityStep Aδ μδ δk εδ - μδ = Aδ *ᵥ (δk - μδ) + εδ := by
  rw [eigenSensitivityStep_def]
  exact meanRevertingStep_sub_mean Aδ μδ δk εδ

omit [DecidableEq ι] in
/-- Eigendemand vector $\tilde{y}_k = U^\intercal y_k = U^{-1} y_k$ in the orthogonal
eigenresource basis $U$ (`resource-design.tex` line 31). -/
def eigenDemand (U : Matrix ι ι ℝ) (y : ι → ℝ) : ι → ℝ :=
  Uᵀ *ᵥ y

omit [DecidableEq ι] in
/-- Definitional unfolding of `eigenDemand U y`. -/
lemma eigenDemand_def (U : Matrix ι ι ℝ) (y : ι → ℝ) :
    eigenDemand U y = Uᵀ *ᵥ y := by rfl

omit [DecidableEq ι] in
/-- Coordinate `i` of `eigenDemand U y`. -/
@[simp, grind =] lemma eigenDemand_apply (U : Matrix ι ι ℝ) (y : ι → ℝ) (i : ι) :
    eigenDemand U y i = (Uᵀ *ᵥ y) i := by rfl

/-- Reconstruction $U \tilde{y}_k = y_k$ when $U U^\intercal = I$. -/
theorem mulVec_eigenDemand {U : Matrix ι ι ℝ} (hU : U * Uᵀ = 1) (y : ι → ℝ) :
    U *ᵥ eigenDemand U y = y := by
  rw [eigenDemand_def, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

/-- When $U U^\intercal = I$, `eigenDemand U y` coincides with $U^{-1} y$
(`resource-design.tex` line 31). -/
theorem inv_mulVec_eq_eigenDemand
    {U : Matrix ι ι ℝ} (hU : U * Uᵀ = 1) (y : ι → ℝ) :
    U⁻¹ *ᵥ y = eigenDemand U y := by
  rw [Matrix.inv_eq_right_inv hU, eigenDemand_def]

omit [DecidableEq ι] in
/-- Eigenprice vector $\tilde{p}_k = V^\intercal p_k$ in the orthogonal eigenprice basis $V$
(`resource-design.tex` line 37). -/
def eigenPrice (V : Matrix ι ι ℝ) (p : ι → ℝ) : ι → ℝ :=
  Vᵀ *ᵥ p

omit [DecidableEq ι] in
/-- Definitional unfolding of `eigenPrice V p`. -/
lemma eigenPrice_def (V : Matrix ι ι ℝ) (p : ι → ℝ) :
    eigenPrice V p = Vᵀ *ᵥ p := by rfl

omit [DecidableEq ι] in
/-- Coordinate `i` of `eigenPrice V p`. -/
@[simp, grind =] lemma eigenPrice_apply (V : Matrix ι ι ℝ) (p : ι → ℝ) (i : ι) :
    eigenPrice V p i = (Vᵀ *ᵥ p) i := by rfl

/-- Reconstruction $V \tilde{p}_k = p_k$ when $V V^\intercal = I$. -/
theorem mulVec_eigenPrice {V : Matrix ι ι ℝ} (hV : V * Vᵀ = 1) (p : ι → ℝ) :
    V *ᵥ eigenPrice V p = p := by
  rw [eigenPrice_def, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]

omit [DecidableEq ι] in
/-- Eigentarget vector $\tilde{t} = U^\intercal t = U^{-1} t$ in the orthogonal eigenresource
basis $U$ (`resource-design.tex` line 41). -/
def eigenTarget (U : Matrix ι ι ℝ) (t : ι → ℝ) : ι → ℝ :=
  Uᵀ *ᵥ t

omit [DecidableEq ι] in
/-- Definitional unfolding of `eigenTarget U t`. -/
lemma eigenTarget_def (U : Matrix ι ι ℝ) (t : ι → ℝ) :
    eigenTarget U t = Uᵀ *ᵥ t := by rfl

omit [DecidableEq ι] in
/-- Coordinate `i` of `eigenTarget U t`. -/
@[simp, grind =] lemma eigenTarget_apply (U : Matrix ι ι ℝ) (t : ι → ℝ) (i : ι) :
    eigenTarget U t i = (Uᵀ *ᵥ t) i := by rfl

/-- Reconstruction $U \tilde{t} = t$ when $U U^\intercal = I$. -/
theorem mulVec_eigenTarget {U : Matrix ι ι ℝ} (hU : U * Uᵀ = 1) (t : ι → ℝ) :
    U *ᵥ eigenTarget U t = t := by
  rw [eigenTarget_def, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

/-- Euclidean $\ell_2$-norm preservation $\|Q^\intercal v\|_2^2 = \|v\|_2^2$ under an orthogonal
matrix $Q$ satisfying $Q Q^\intercal = I$. -/
theorem vecNormSq_mulVec_orthogonal {Q : Matrix ι ι ℝ} (hQ : Q * Qᵀ = 1) (v : ι → ℝ) :
    vecNormSq (Qᵀ *ᵥ v) = vecNormSq v := by
  rw [vecNormSq_def, vecNormSq_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

/-- Target deviation cost invariance $\|\tilde{y}_k - \tilde{t}\|_2^2 = \|y_k - t\|_2^2$ in the
eigenresource coordinates (`resource-design.tex` line 43). -/
theorem targetStageLoss_eigenDemand {U : Matrix ι ι ℝ} (hU : U * Uᵀ = 1) (yk t : ι → ℝ) :
    targetStageLoss (eigenDemand U yk) (eigenTarget U t) = targetStageLoss yk t := by
  rw [targetStageLoss_def, eigenDemand_def, eigenTarget_def, ← Matrix.mulVec_sub,
    vecNormSq_mulVec_orthogonal hU, ← targetStageLoss_def]

/-- Price fluctuation cost invariance
$\|\tilde{p}_k - \tilde{p}_{k-1}\|_2^2 = \|p_k - p_{k-1}\|_2^2$ in the eigenprice coordinates. -/
theorem priceFluctStageLoss_eigenPrice {V : Matrix ι ι ℝ} (hV : V * Vᵀ = 1) (pk pPrev : ι → ℝ) :
    priceFluctStageLoss (eigenPrice V pk) (eigenPrice V pPrev) = priceFluctStageLoss pk pPrev := by
  rw [priceFluctStageLoss_def, eigenPrice_def, eigenPrice_def, ← Matrix.mulVec_sub,
    vecNormSq_mulVec_orthogonal hV, ← priceFluctStageLoss_def]

/-- Transformed eigendemand observation equation
$\tilde{y}_k = \tilde{d}_k + \mathrm{diag}(\delta_k)\tilde{p}_k + \tilde{\epsilon}_k^y$
under Assumption 3 (`resource-design.tex` lines 48–51). -/
theorem eigenDemand_observedDemand
    {U V : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (d δ p εy : ι → ℝ) :
    eigenDemand U (observedDemand d (eigenSensitivityMatrix U V δ) p εy) =
      eigenDemand U d + Matrix.diagonal δ *ᵥ eigenPrice V p + eigenDemand U εy := by
  rw [eigenDemand_def, observedDemand_def, Matrix.mulVec_add, Matrix.mulVec_add,
    eigenSensitivityMatrix_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hU, Matrix.one_mul, ← Matrix.mulVec_mulVec, ← eigenDemand_def, ← eigenPrice_def,
    ← eigenDemand_def]

/-- Gram matrix factorization
$B_k^\intercal B_k = V\,\mathrm{diag}(\delta_k)^2\,V^\intercal$ for
$B_k = U\,\mathrm{diag}(\delta_k)\,V^\intercal$ with $U^\intercal U = I$
(`appendix-a-proofs.tex` lines 93–94). -/
theorem transpose_mul_eigenSensitivityMatrix
    {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (V : Matrix ι ι ℝ) (δ : ι → ℝ) :
    (eigenSensitivityMatrix U V δ)ᵀ * eigenSensitivityMatrix U V δ =
      V * Matrix.diagonal (fun i ↦ δ i ^ 2) * Vᵀ := by
  have hdiag_sq :
      Matrix.diagonal δ * Matrix.diagonal δ = Matrix.diagonal (fun i ↦ δ i ^ 2) := by
    rw [Matrix.diagonal_mul_diagonal]
    refine congr_arg Matrix.diagonal (funext fun i ↦ ?_)
    ring
  calc
    (eigenSensitivityMatrix U V δ)ᵀ * eigenSensitivityMatrix U V δ =
        V * (Matrix.diagonal δ * ((Uᵀ * U) * Matrix.diagonal δ)) * Vᵀ := by
      simp only [eigenSensitivityMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    _ = V * Matrix.diagonal (fun i ↦ δ i ^ 2) * Vᵀ := by
      rw [hU, Matrix.one_mul, hdiag_sq]

/-- Expected Gram matrix diagonalization
$\mathbf{E}[B_{k+1}^\intercal B_{k+1} \mid I_k] =
  V\,\mathrm{diag}(\mathbf{E}[\delta_{k+1, i}^2 \mid I_k])\,V^\intercal$
under Assumption 3 (`appendix-a-proofs.tex` lines 93–94). -/
theorem condGramMatrix_eigenSensitivityMatrix
    {P : Measure Ω} {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (V : Matrix ι ι ℝ)
    {δ : Ω → ι → ℝ} (hδ : ∀ i, MemLp (fun ω ↦ δ ω i) 2 P) :
    condGramMatrix P (fun ω ↦ eigenSensitivityMatrix U V (δ ω)) =
      V * Matrix.diagonal (fun i ↦ ∫ ω, (δ ω i) ^ 2 ∂P) * Vᵀ := by
  have hint_sq : ∀ k : ι, Integrable (fun ω ↦ (δ ω k) ^ 2) P := fun k ↦ by
    have hmul : Integrable (fun ω ↦ δ ω k * δ ω k) P := (hδ k).integrable_mul (hδ k)
    simpa only [sq] using hmul
  ext i j
  rw [condGramMatrix_apply]
  have hpt : (fun ω ↦ ((eigenSensitivityMatrix U V (δ ω))ᵀ *
      eigenSensitivityMatrix U V (δ ω)) i j) =
      fun ω ↦ ∑ k : ι, V i k * (δ ω k) ^ 2 * V j k := by
    ext ω
    rw [transpose_mul_eigenSensitivityMatrix hU V (δ ω), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [hpt, integral_finsetSum Finset.univ (f := fun k ω ↦ V i k * (δ ω k) ^ 2 * V j k)
    (fun k _ ↦ ((hint_sq k).const_mul (V i k)).mul_const (V j k))]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, integral_mul_const, integral_const_mul]

/-- Explicit matrix inverse
$(\mathbf{E}[B_{k+1}^\intercal B_{k+1} \mid I_k])^{-1} =
  V\,\mathrm{diag}((\mathbf{E}[\delta_{k+1, i}^2 \mid I_k])^{-1})\,V^\intercal$
when $U^\intercal U = I$, $V^\intercal V = I$, $V V^\intercal = I$, and each expected squared
eigenprice sensitivity $\mathbf{E}[\delta_{k+1, i}^2 \mid I_k]$ is nonzero
(`appendix-a-proofs.tex` lines 93–94). -/
theorem inv_condGramMatrix_eigenSensitivityMatrix
    {P : Measure Ω} {U V : Matrix ι ι ℝ}
    (hU : Uᵀ * U = 1) (hVtV : Vᵀ * V = 1) (hVVt : V * Vᵀ = 1)
    {δ : Ω → ι → ℝ} (hδ : ∀ i, MemLp (fun ω ↦ δ ω i) 2 P)
    (hδ_ne : ∀ i, (∫ ω, (δ ω i) ^ 2 ∂P) ≠ 0) :
    (condGramMatrix P (fun ω ↦ eigenSensitivityMatrix U V (δ ω)))⁻¹ =
      V * Matrix.diagonal (fun i ↦ (∫ ω, (δ ω i) ^ 2 ∂P)⁻¹) * Vᵀ := by
  rw [condGramMatrix_eigenSensitivityMatrix hU V hδ]
  refine Matrix.inv_eq_right_inv ?_
  have hdiag :
      Matrix.diagonal (fun i ↦ ∫ ω, (δ ω i) ^ 2 ∂P) *
        Matrix.diagonal (fun i ↦ (∫ ω, (δ ω i) ^ 2 ∂P)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i ↦ (∫ ω, (δ ω i) ^ 2 ∂P) * (∫ ω, (δ ω i) ^ 2 ∂P)⁻¹) = fun _ ↦ 1 :=
      funext fun i ↦ mul_inv_cancel₀ (hδ_ne i)
    rw [h1, Matrix.diagonal_one]
  calc
    V * Matrix.diagonal (fun i ↦ ∫ ω, (δ ω i) ^ 2 ∂P) * Vᵀ *
        (V * Matrix.diagonal (fun i ↦ (∫ ω, (δ ω i) ^ 2 ∂P)⁻¹) * Vᵀ) =
        V * (Matrix.diagonal (fun i ↦ ∫ ω, (δ ω i) ^ 2 ∂P) *
          ((Vᵀ * V) * Matrix.diagonal (fun i ↦ (∫ ω, (δ ω i) ^ 2 ∂P)⁻¹))) * Vᵀ := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hVtV, Matrix.one_mul, hdiag, Matrix.mul_one, hVVt]

/-- Expected cross-term factorization
$\mathbf{E}[B_{k+1}^\intercal (t - d_{k+1}) \mid I_k] =
  V\,\mathbf{E}[\mathrm{diag}(\delta_{k+1})(\tilde{t} - \tilde{d}_{k+1}) \mid I_k]$
under Assumption 3 (`appendix-a-proofs.tex` lines 93–94). -/
theorem condTargetCross_eigenSensitivityMatrix
    {P : Measure Ω} [IsFiniteMeasure P] (U V : Matrix ι ι ℝ)
    {δ d : Ω → ι → ℝ}
    (hδ : ∀ i, MemLp (fun ω ↦ δ ω i) 2 P)
    (hd : ∀ i, MemLp (fun ω ↦ d ω i) 2 P)
    (t : ι → ℝ) :
    condTargetCross P (fun ω ↦ eigenSensitivityMatrix U V (δ ω)) d t =
      V *ᵥ (fun i ↦ ∫ ω, δ ω i * (eigenTarget U t i - eigenDemand U (d ω) i) ∂P) := by
  have hpt : (fun ω ↦ (eigenSensitivityMatrix U V (δ ω))ᵀ *ᵥ (t - d ω)) =
      fun ω ↦ V *ᵥ (fun i ↦ δ ω i * (eigenTarget U t i - eigenDemand U (d ω) i)) := by
    ext ω j
    have hmul :
        (eigenSensitivityMatrix U V (δ ω))ᵀ *ᵥ (t - d ω) =
          V *ᵥ (Matrix.diagonal (δ ω) *ᵥ (Uᵀ *ᵥ (t - d ω))) := by
      simp only [eigenSensitivityMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mulVec_mulVec]
    rw [congr_fun hmul j]
    congr 1
    ext i
    rw [Matrix.mulVec_diagonal, Matrix.mulVec_sub, Pi.sub_apply, ← eigenTarget_def,
      ← eigenDemand_def]
  have hint : ∀ i : ι,
      Integrable (fun ω ↦ δ ω i * (eigenTarget U t i - eigenDemand U (d ω) i)) P := by
    intro i
    have hdT : MemLp (fun ω ↦ eigenTarget U t i - eigenDemand U (d ω) i) 2 P :=
      (memLp_const (eigenTarget U t i)).sub (memLp_mulVec Uᵀ hd i)
    exact (hδ i).integrable_mul hdT
  rw [condTargetCross_def, hpt, vecMean_mulVec V hint, vecMean_def]

/-- **Theorem 3 (, Single-Stage Optimal Price in Original Coordinates)**: under
Assumption 1 ($\lambda = 0$) and Assumption 3
($B_{k+1} = U\,\mathrm{diag}(\delta_{k+1})\,V^\intercal$), the optimal target-loss price vector
satisfies $p_{k+1}^* = V \tilde{p}_{k+1}^*$, where $\tilde{p}_{k+1}^*$ is given coordinatewise
by `optimalEigenPrice` (`resource-design.tex` Theorem 3, lines 68–71;
`appendix-a-proofs.tex` lines 90–95). This single-stage result is a building block for the full
filtration/`condExp`/$\lim_{K \to \infty}$ Theorem 3 proof in
`Papers.arxiv_2309_12735.StochasticTargetLoss`. -/
theorem optimalTargetLossPrice_eigenSensitivityMatrix
    {P : Measure Ω} [IsFiniteMeasure P]
    {U V : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (hVtV : Vᵀ * V = 1) (hVVt : V * Vᵀ = 1)
    {δ d : Ω → ι → ℝ}
    (hδ : ∀ i, MemLp (fun ω ↦ δ ω i) 2 P)
    (hd : ∀ i, MemLp (fun ω ↦ d ω i) 2 P)
    (hδ_ne : ∀ i, (∫ ω, (δ ω i) ^ 2 ∂P) ≠ 0)
    (t : ι → ℝ) :
    optimalTargetLossPrice P (fun ω ↦ eigenSensitivityMatrix U V (δ ω)) d t =
      V *ᵥ optimalEigenPrice P δ (fun ω ↦ eigenDemand U (d ω)) (eigenTarget U t) := by
  have hV :
      (V * Matrix.diagonal (fun i ↦ (∫ ω, (δ ω i) ^ 2 ∂P)⁻¹) * Vᵀ) * V =
        V * Matrix.diagonal (fun i ↦ (∫ ω, (δ ω i) ^ 2 ∂P)⁻¹) := by
    rw [Matrix.mul_assoc, hVtV, Matrix.mul_one]
  rw [optimalTargetLossPrice_def,
    inv_condGramMatrix_eigenSensitivityMatrix hU hVtV hVVt hδ hδ_ne,
    condTargetCross_eigenSensitivityMatrix U V hδ hd t,
    Matrix.mulVec_mulVec, hV, ← Matrix.mulVec_mulVec]
  congr 1
  ext i
  rw [Matrix.mulVec_diagonal, optimalEigenPrice_apply, div_eq_inv_mul]

/-- **Theorem 3 (, Single-Stage Coordinatewise Separable Optimal Eigenprice)**:
transforming the optimal price $p_{k+1}^*$ into eigenprice coordinates
$\tilde{p}_{k+1}^* = V^\intercal p_{k+1}^*$ yields `optimalEigenPrice`, so the $i$-th optimal
eigenprice
$\tilde{p}_{k+1, i}^* =
  \frac{\mathbf{E}[\delta_{k+1, i}(\tilde{t}_i - \tilde{d}_{k+1, i}) \mid I_k]}
    {\mathbf{E}[\delta_{k+1, i}^2 \mid I_k]}$
depends only on eigenresource $i$'s own sensitivity, expected demand, and target
(`resource-design.tex` lines 69–83; `appendix-a-proofs.tex` lines 96–98). This single-stage result
is a building block for the full filtration/`condExp`/$\lim_{K \to \infty}$ Theorem 3 proof in
`Papers.arxiv_2309_12735.StochasticTargetLoss`. -/
theorem eigenPrice_optimalTargetLossPrice_eigenSensitivityMatrix
    {P : Measure Ω} [IsFiniteMeasure P]
    {U V : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (hVtV : Vᵀ * V = 1) (hVVt : V * Vᵀ = 1)
    {δ d : Ω → ι → ℝ}
    (hδ : ∀ i, MemLp (fun ω ↦ δ ω i) 2 P)
    (hd : ∀ i, MemLp (fun ω ↦ d ω i) 2 P)
    (hδ_ne : ∀ i, (∫ ω, (δ ω i) ^ 2 ∂P) ≠ 0)
    (t : ι → ℝ) :
    eigenPrice V (optimalTargetLossPrice P (fun ω ↦ eigenSensitivityMatrix U V (δ ω)) d t) =
      optimalEigenPrice P δ (fun ω ↦ eigenDemand U (d ω)) (eigenTarget U t) := by
  rw [optimalTargetLossPrice_eigenSensitivityMatrix hU hVtV hVVt hδ hd hδ_ne t,
    eigenPrice_def, Matrix.mulVec_mulVec, hVtV, Matrix.one_mulVec]

/-- Positive definiteness of `condGramMatrix` for an eigenresource sensitivity family
$B(\omega) = U\,\mathrm{diag}(\delta(\omega))\,V^\intercal$ whenever $U^\intercal U = I$,
$V V^\intercal = I$, and $\mathbf{E}[\delta_i^2] > 0$ for every eigenresource $i$. -/
theorem posDef_condGramMatrix_eigenSensitivityMatrix
    {P : Measure Ω} {U V : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (hVVt : V * Vᵀ = 1)
    {δ : Ω → ι → ℝ} (hδ : ∀ i, MemLp (fun ω ↦ δ ω i) 2 P)
    (hδ_pos : ∀ i, 0 < ∫ ω, (δ ω i) ^ 2 ∂P) :
    (condGramMatrix P (fun ω ↦ eigenSensitivityMatrix U V (δ ω))).PosDef := by
  rw [condGramMatrix_eigenSensitivityMatrix hU V hδ]
  have hD : (Matrix.diagonal (fun i ↦ ∫ ω, (δ ω i) ^ 2 ∂P)).PosDef :=
    Matrix.PosDef.diagonal hδ_pos
  have hV_inj : Function.Injective V.vecMul := by
    intro x y hxy
    have h := congr_arg Vᵀ.vecMul hxy
    simpa only [Matrix.vecMul_vecMul, hVVt, Matrix.vecMul_one] using h
  exact hD.mul_mul_conjTranspose_same hV_inj

/-- Concrete two-resource non-vacuity witness on `Fin 2` demonstrating joint satisfiability of
all hypotheses of the single-stage Theorem 1 and Theorem 3 building blocks with a non-identity
orthogonal basis $U, V \ne I$, a non-constant random eigenprice-sensitivity process $\delta$,
positive definite expected Gram matrix, and explicit separable optimal eigenprice. -/
theorem exists_eigenresource_optimal_policy_witness_fin_two :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (U V : Matrix (Fin 2) (Fin 2) ℝ)
      (δ d εy : Bool → Fin 2 → ℝ) (t : Fin 2 → ℝ),
      U ≠ 1 ∧ V ≠ 1 ∧
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
      (∃ ω₁ ω₂, δ ω₁ ≠ δ ω₂) ∧
      (condGramMatrix P (fun ω ↦ eigenSensitivityMatrix U V (δ ω))).PosDef ∧
      (∀ p : Fin 2 → ℝ,
        expectedTargetStageLoss P d (fun ω ↦ eigenSensitivityMatrix U V (δ ω)) εy t
          (optimalTargetLossPrice P (fun ω ↦ eigenSensitivityMatrix U V (δ ω)) d t) ≤
        expectedTargetStageLoss P d (fun ω ↦ eigenSensitivityMatrix U V (δ ω)) εy t p) ∧
      eigenPrice V (optimalTargetLossPrice P (fun ω ↦ eigenSensitivityMatrix U V (δ ω)) d t) =
        optimalEigenPrice P δ (fun ω ↦ eigenDemand U (d ω)) (eigenTarget U t) := by
  let P : Measure Bool := (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ENNReal) + 1 = 2 by norm_num]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hQ_ne : Q ≠ 1 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [Q] at h00
  have hQT : Qᵀ = Q := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hQQ : Q * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hQtQ : Qᵀ * Q = 1 := by rw [hQT, hQQ]
  have hQQt : Q * Qᵀ = 1 := by rw [hQT, hQQ]
  let δ : Bool → Fin 2 → ℝ := fun b i ↦ if b then (if i = 0 then -1 else -2) else -3
  let d : Bool → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 10 else 20
  let εy : Bool → Fin 2 → ℝ := fun _ _ ↦ 0
  let t : Fin 2 → ℝ := fun i ↦ if i = 0 then 8 else 15
  have hδ_nonconst : ∃ ω₁ ω₂, δ ω₁ ≠ δ ω₂ := by
    refine ⟨true, false, fun h ↦ ?_⟩
    have h0 := congr_fun h 0
    simp [δ] at h0
  have hδ_lp : ∀ i, MemLp (fun ω ↦ δ ω i) 2 P := fun _ ↦ MemLp.of_discrete
  have hd_lp : ∀ i, MemLp (fun ω ↦ d ω i) 2 P := fun _ ↦ MemLp.of_discrete
  have hε_lp : ∀ i, MemLp (fun ω ↦ εy ω i) 2 P := fun _ ↦ MemLp.of_discrete
  have hB_lp : ∀ i j, MemLp (fun ω ↦ eigenSensitivityMatrix Q Q (δ ω) i j) 2 P :=
    fun _ _ ↦ MemLp.of_discrete
  have hP_eval (f : Bool → ℝ) : ∫ ω, f ω ∂P = (1 / 2 : ℝ) * (f true + f false) := by
    simp only [P, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_dirac, integral_dirac]
  have hδ_pos : ∀ i : Fin 2, 0 < ∫ ω, (δ ω i) ^ 2 ∂P := by
    intro i
    rw [hP_eval]
    fin_cases i <;> simp [δ] <;> norm_num
  have hδ_ne : ∀ i : Fin 2, (∫ ω, (δ ω i) ^ 2 ∂P) ≠ 0 :=
    fun i ↦ ne_of_gt (hδ_pos i)
  have hPosDef :
      (condGramMatrix P (fun ω ↦ eigenSensitivityMatrix Q Q (δ ω))).PosDef :=
    posDef_condGramMatrix_eigenSensitivityMatrix hQtQ hQQt hδ_lp hδ_pos
  have hBε : vecMean P (fun ω ↦ (eigenSensitivityMatrix Q Q (δ ω))ᵀ *ᵥ εy ω) = 0 := by
    ext i
    simp [vecMean_apply, εy, Matrix.mulVec, dotProduct]
  refine ⟨P, hP, Q, Q, δ, d, εy, t, hQ_ne, hQ_ne, hQtQ, hQQt, hQtQ, hQQt, hδ_nonconst,
    hPosDef, fun p ↦
      expectedTargetStageLoss_optimalTargetLossPrice_le
        hd_lp hB_lp hε_lp hBε hPosDef.isUnit t p,
    eigenPrice_optimalTargetLossPrice_eigenSensitivityMatrix
      hQtQ hQtQ hQQt hδ_lp hd_lp hδ_ne t⟩

end Eigenresources

end Papers.arxiv_2309_12735
