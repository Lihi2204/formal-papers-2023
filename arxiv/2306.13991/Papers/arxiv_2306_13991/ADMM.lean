module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongrong Lin, Yingjia Yao, Yulan Liu,
   "Kernel Support Vector Machine Classifiers with the $\ell_0$-Norm Hinge Loss",
   arXiv:2306.13991 (v1), https://arxiv.org/abs/2306.13991. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13991.SupportVectors

import Mathlib.Algebra.Order.Star.Real

/-!
# ADMM Algorithm for $\ell_0$-KSVM

Formalization of Section 4.2 of Rongrong Lin, Yingjia Yao, and Yulan Liu,
"Kernel Support Vector Machine Classifiers with the $\ell_0$-Norm Hinge Loss"
(`arXiv:2306.13991v1`, `L01KSVM_IEEE.tex`).

## Main declarations

* `Papers.arxiv_2306_13991.augmentedLagrangian` and
  `Papers.arxiv_2306_13991.augmentedLagrangian_eq_sq`: the augmented Lagrangian function and
  its completed-square reformulation on canonical `(c, b, u, lam)` coordinates.
* `Papers.arxiv_2306_13991.admmUpdateU`,
  `Papers.arxiv_2306_13991.admmUpdateU_isMinOn`,
  `Papers.arxiv_2306_13991.IsAdmmCEq`,
  `Papers.arxiv_2306_13991.isAdmmCEq_isMinOn`,
  `Papers.arxiv_2306_13991.admmUpdateC`,
  `Papers.arxiv_2306_13991.admmUpdateB`,
  `Papers.arxiv_2306_13991.admmUpdateB_isMinOn`,
  `Papers.arxiv_2306_13991.admmUpdateLam`,
  `Papers.arxiv_2306_13991.IsAdmmStep`,
  `Papers.arxiv_2306_13991.IsAdmmTrajectory`,
  `Papers.arxiv_2306_13991.IsAdmmStepEq`,
  `Papers.arxiv_2306_13991.IsAdmmTrajectoryEq`,
  `Papers.arxiv_2306_13991.admmStep`,
  `Papers.arxiv_2306_13991.ksvmDecisionFun_eq_sum_supportVectors`, and
  `Papers.arxiv_2306_13991.ksvmDecisionFun_eq_sum_supportVectors_of_isStrictlyPosDef`: exact
  subproblem minimizers, ADMM updates, deterministic iteration step, and sparse decision
  hyperplane formula.

## Source correspondence

* `L01KSVM_IEEE.tex`:
  - Section 4.2: `augmentedLagrangian`,
    `augmentedLagrangian_eq_sq`.
  - Section 4.2 (Eqs. (4.8)–(4.13) and Algorithm 4.1):
    `admmEta`, `admmActiveSet`, `admmUpdateU`, `admmUpdateU_isMinOn`,
    `admmXi`, `IsAdmmCEq`, `isAdmmCEq_posDef_iff`, `isAdmmCEq_isMinOn`, `admmUpdateC`,
    `admmUpdateB`, `admmUpdateB_isMinOn`, `admmUpdateLam`, `IsAdmmStep`,
    `IsAdmmTrajectory`, `IsAdmmStepEq`, `IsAdmmTrajectoryEq`, `admmStep`,
    `ksvmDecisionFun`, `ksvmDecisionFun_eq_sum_supportVectors`,
    `ksvmDecisionFun_eq_sum_supportVectors_of_isStrictlyPosDef`.

## Formalization Notes

* In `arXiv:2306.13991v1`, Section 4.2 writes Eq. (4.12) (`L01KSVM_IEEE.tex`, line 1289) for
  $b^{k+1}$ using $\boldsymbol{\lambda}^{k+1}$ before updating $\boldsymbol{\lambda}^{k+1}$ in
  Step 5 of Algorithm 4.1. We formalize both the algorithmic update using `s.2.2.2`
  (`IsAdmmStep`, `IsAdmmTrajectory`, `admmStep`) and the literal equation Eq. (4.12) using
  `sNext.2.2.2` (`IsAdmmStepEq`, `IsAdmmTrajectoryEq`); both yield the same convergence theorems
  in `Papers/arxiv_2306_13991/ADMMConvergence.lean`.
-/

public section

noncomputable section

open Filter Finset InnerProductSpace Matrix Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2306_13991

/-! ### Augmented Lagrangian, ADMM subproblems, and algorithm updates -/

section AdmmUpdates

/-- Augmented Lagrangian for the equality-constrained $\ell_0$-KSVM split problem. -/
@[expose] def augmentedLagrangian {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (C σ : ℝ) (c : EuclideanSpace ℝ (Fin m)) (b : ℝ)
    (u lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * (c.ofLp ⬝ᵥ K *ᵥ c.ofLp) + C * vecL01HingeLoss u +
    ⟪lam, u + WithLp.toLp 2 (fun i ↦ y i * (K *ᵥ c.ofLp) i) +
      b • WithLp.toLp 2 y - WithLp.toLp 2 (fun _ ↦ (1 : ℝ))⟫_ℝ +
    (σ / 2) * ‖u + WithLp.toLp 2 (fun i ↦ y i * (K *ᵥ c.ofLp) i) +
      b • WithLp.toLp 2 y - WithLp.toLp 2 (fun _ ↦ (1 : ℝ))‖ ^ 2

/-- Definitional unfolding of `augmentedLagrangian`. -/
theorem augmentedLagrangian_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (C σ : ℝ) (c : EuclideanSpace ℝ (Fin m)) (b : ℝ)
    (u lam : EuclideanSpace ℝ (Fin m)) :
    augmentedLagrangian K y C σ c b u lam =
      (1 / 2 : ℝ) * (c.ofLp ⬝ᵥ K *ᵥ c.ofLp) + C * vecL01HingeLoss u +
        ⟪lam, u + WithLp.toLp 2 (fun i ↦ y i * (K *ᵥ c.ofLp) i) +
          b • WithLp.toLp 2 y - WithLp.toLp 2 (fun _ ↦ (1 : ℝ))⟫_ℝ +
        (σ / 2) * ‖u + WithLp.toLp 2 (fun i ↦ y i * (K *ᵥ c.ofLp) i) +
          b • WithLp.toLp 2 y - WithLp.toLp 2 (fun _ ↦ (1 : ℝ))‖ ^ 2 :=
  rfl

/-- Evaluation formula for `augmentedLagrangian`. -/
@[simp, grind =]
theorem augmentedLagrangian_apply {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (C σ : ℝ) (c : EuclideanSpace ℝ (Fin m)) (b : ℝ)
    (u lam : EuclideanSpace ℝ (Fin m)) :
    augmentedLagrangian K y C σ c b u lam =
      (1 / 2 : ℝ) * (c.ofLp ⬝ᵥ K *ᵥ c.ofLp) + C * vecL01HingeLoss u +
        ⟪lam, u + WithLp.toLp 2 (fun i ↦ y i * (K *ᵥ c.ofLp) i) +
          b • WithLp.toLp 2 y - WithLp.toLp 2 (fun _ ↦ (1 : ℝ))⟫_ℝ +
        (σ / 2) * ‖u + WithLp.toLp 2 (fun i ↦ y i * (K *ᵥ c.ofLp) i) +
          b • WithLp.toLp 2 y - WithLp.toLp 2 (fun _ ↦ (1 : ℝ))‖ ^ 2 :=
  rfl

/-- Completed-square reformulation of the augmented Lagrangian for `σ ≠ 0`. -/
theorem augmentedLagrangian_eq_sq {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (C : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (c : EuclideanSpace ℝ (Fin m)) (b : ℝ)
    (u lam : EuclideanSpace ℝ (Fin m)) :
    augmentedLagrangian K y C σ c b u lam =
      (1 / 2 : ℝ) * (c.ofLp ⬝ᵥ K *ᵥ c.ofLp) + C * vecL01HingeLoss u +
        (σ / 2) * ‖u - (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) -
          WithLp.toLp 2 (fun i ↦ y i * (K *ᵥ c.ofLp) i) - b • WithLp.toLp 2 y -
          (1 / σ) • lam)‖ ^ 2 -
        (1 / (2 * σ)) * ‖lam‖ ^ 2 := by
  rw [augmentedLagrangian_apply]
  have hquad : ⟪lam, u + WithLp.toLp 2 (fun i ↦ y i * (K *ᵥ c.ofLp) i) +
        b • WithLp.toLp 2 y - WithLp.toLp 2 (fun _ ↦ (1 : ℝ))⟫_ℝ +
      (σ / 2) * ‖u + WithLp.toLp 2 (fun i ↦ y i * (K *ᵥ c.ofLp) i) +
        b • WithLp.toLp 2 y - WithLp.toLp 2 (fun _ ↦ (1 : ℝ))‖ ^ 2 =
      (σ / 2) * ‖u - (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) -
        WithLp.toLp 2 (fun i ↦ y i * (K *ᵥ c.ofLp) i) - b • WithLp.toLp 2 y -
        (1 / σ) • lam)‖ ^ 2 -
      (1 / (2 * σ)) * ‖lam‖ ^ 2 := by
    rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Real.norm_eq_abs, sq_abs]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hσ]
    ring
  linarith

/-- Intermediate vector
$\boldsymbol{\eta}^k = \mathbf{1} - \mathrm{diag}(\boldsymbol{y})\boldsymbol{K}\boldsymbol{c}^k
- b^k\boldsymbol{y} - \boldsymbol{\lambda}^k / \sigma$
for the ADMM `u`-update subproblem. -/
@[expose] def admmEta {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (σ : ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (b : ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ 1 - y i * (K *ᵥ c.ofLp) i - b * y i - lam i / σ

/-- Definitional unfolding of `admmEta`. -/
theorem admmEta_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (σ : ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (b : ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) :
    admmEta K y σ c b lam =
      WithLp.toLp 2 fun i ↦ 1 - y i * (K *ᵥ c.ofLp) i - b * y i - lam i / σ :=
  rfl

/-- Coordinate evaluation of `admmEta`. -/
@[simp, grind =]
theorem admmEta_apply {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (σ : ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (b : ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    admmEta K y σ c b lam i = 1 - y i * (K *ᵥ c.ofLp) i - b * y i - lam i / σ :=
  rfl

/-- ADMM active index set
$\Gamma_k = \{i \in \mathrm{Fin}\, m \mid \eta^k_i \in (0, \sqrt{2C/\sigma}]\}$. -/
@[expose] def admmActiveSet {m : ℕ} (C σ : ℝ) (η : EuclideanSpace ℝ (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ 0 < η i ∧ η i ≤ Real.sqrt (2 * C / σ)

/-- Definitional unfolding of `admmActiveSet`. -/
theorem admmActiveSet_def {m : ℕ} (C σ : ℝ) (η : EuclideanSpace ℝ (Fin m)) :
    admmActiveSet C σ η =
      Finset.univ.filter fun i : Fin m ↦ 0 < η i ∧ η i ≤ Real.sqrt (2 * C / σ) :=
  rfl

/-- Membership characterization for `admmActiveSet`. -/
@[simp, grind =]
theorem mem_admmActiveSet_iff {m : ℕ} {C σ : ℝ} {η : EuclideanSpace ℝ (Fin m)} {i : Fin m} :
    i ∈ admmActiveSet C σ η ↔ 0 < η i ∧ η i ≤ Real.sqrt (2 * C / σ) := by
  simp [admmActiveSet]

/-- ADMM `u`-update via the tie-broken $L_{0/1}$ proximal operator with parameter
$\gamma = 1/\sigma$. -/
@[expose] def admmUpdateU {m : ℕ} (C σ : ℝ) (η : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  l01Prox (1 / σ) C η

/-- Definitional unfolding of `admmUpdateU`. -/
theorem admmUpdateU_def {m : ℕ} (C σ : ℝ) (η : EuclideanSpace ℝ (Fin m)) :
    admmUpdateU C σ η = l01Prox (1 / σ) C η :=
  rfl

/-- Coordinate evaluation of `admmUpdateU`. -/
@[simp, grind =]
theorem admmUpdateU_apply {m : ℕ} (C σ : ℝ) (η : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    admmUpdateU C σ η i = l01Prox (1 / σ) C η i :=
  rfl

/-- Piecewise closed form of `admmUpdateU`: zero on `admmActiveSet C σ η` and equal to `η` on
its complement. -/
theorem admmUpdateU_eq_piecewise {m : ℕ} (C σ : ℝ) (η : EuclideanSpace ℝ (Fin m)) :
    ∀ i : Fin m,
      (i ∈ admmActiveSet C σ η → admmUpdateU C σ η i = 0) ∧
        (i ∉ admmActiveSet C σ η → admmUpdateU C σ η i = η i) := by
  intro i
  rw [admmUpdateU_apply, l01Prox_apply, mem_admmActiveSet_iff,
    show 2 * (1 / σ) * C = 2 * C / σ by ring]
  split_ifs with h
  · exact ⟨fun _ ↦ rfl, fun hn ↦ absurd h hn⟩
  · exact ⟨fun hm ↦ absurd hm h, fun _ ↦ rfl⟩

/-- Global optimality of `admmUpdateU` for the augmented Lagrangian `u`-subproblem when `0 < σ`
and `0 < C`. -/
theorem admmUpdateU_isMinOn {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    {C σ : ℝ} (hσ : 0 < σ) (hC : 0 < C)
    (c : EuclideanSpace ℝ (Fin m)) (b : ℝ) (lam : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun u ↦ augmentedLagrangian K y C σ c b u lam) Set.univ
      (admmUpdateU C σ (admmEta K y σ c b lam)) := by
  let η := admmEta K y σ c b lam
  have hprox := l01Prox_mem_l01ProxSet (one_div_pos.mpr hσ) hC η
  rw [mem_l01ProxSet_iff] at hprox
  intro u hu
  have hle := hprox hu
  change l01ProxObj (1 / σ) C η (l01Prox (1 / σ) C η) ≤ l01ProxObj (1 / σ) C η u at hle
  change augmentedLagrangian K y C σ c b (admmUpdateU C σ η) lam ≤
    augmentedLagrangian K y C σ c b u lam
  rw [augmentedLagrangian_eq_sq K y C hσ.ne' c b (admmUpdateU C σ η) lam,
    augmentedLagrangian_eq_sq K y C hσ.ne' c b u lam]
  have hη_eq : WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ)) -
      WithLp.toLp 2 (fun i ↦ y i * (K *ᵥ c.ofLp) i) - b • WithLp.toLp 2 y - (1 / σ) • lam =
      η := by
    ext i
    simp [η, admmEta_apply, div_eq_mul_inv, mul_comm]
  rw [hη_eq]
  have hcoeff : σ / 2 = 1 / (2 * (1 / σ)) := by field_simp [hσ.ne']
  rw [l01ProxObj_apply, l01ProxObj_apply, ← hcoeff] at hle
  change C * vecL01HingeLoss (admmUpdateU C σ η) + σ / 2 * ‖admmUpdateU C σ η - η‖ ^ 2 ≤
    C * vecL01HingeLoss u + σ / 2 * ‖u - η‖ ^ 2 at hle
  linarith

/-- Intermediate vector
$\boldsymbol{\xi}^k = \mathbf{1} - \boldsymbol{u}^{k+1} - b^k\boldsymbol{y}
- \boldsymbol{\lambda}^k / \sigma$
for the ADMM `c`-update subproblem. -/
@[expose] def admmXi {m : ℕ} (y : Fin m → ℝ) (σ : ℝ)
    (uNext : EuclideanSpace ℝ (Fin m)) (b : ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ 1 - uNext i - b * y i - lam i / σ

/-- Definitional unfolding of `admmXi`. -/
theorem admmXi_def {m : ℕ} (y : Fin m → ℝ) (σ : ℝ)
    (uNext : EuclideanSpace ℝ (Fin m)) (b : ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) :
    admmXi y σ uNext b lam =
      WithLp.toLp 2 fun i ↦ 1 - uNext i - b * y i - lam i / σ :=
  rfl

/-- Coordinate evaluation of `admmXi`. -/
@[simp, grind =]
theorem admmXi_apply {m : ℕ} (y : Fin m → ℝ) (σ : ℝ)
    (uNext : EuclideanSpace ℝ (Fin m)) (b : ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    admmXi y σ uNext b lam i = 1 - uNext i - b * y i - lam i / σ :=
  rfl

/-- Linear optimality system for the ADMM `c`-update:
$(K + \sigma K^2) c^{k+1} = \sigma K \mathrm{diag}(y) \xi^k$. -/
@[expose] def IsAdmmCEq {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (σ : ℝ)
    (uNext : EuclideanSpace ℝ (Fin m)) (b : ℝ)
    (lam cNext : EuclideanSpace ℝ (Fin m)) : Prop :=
  (K + σ • (K * K)) *ᵥ cNext.ofLp =
    σ • (K *ᵥ fun i ↦ y i * admmXi y σ uNext b lam i)

/-- Definitional unfolding of `IsAdmmCEq`. -/
theorem isAdmmCEq_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (σ : ℝ)
    (uNext : EuclideanSpace ℝ (Fin m)) (b : ℝ)
    (lam cNext : EuclideanSpace ℝ (Fin m)) :
    IsAdmmCEq K y σ uNext b lam cNext =
      ((K + σ • (K * K)) *ᵥ cNext.ofLp =
        σ • (K *ᵥ fun i ↦ y i * admmXi y σ uNext b lam i)) :=
  rfl

/-- Simp characterization of `IsAdmmCEq`. -/
@[simp, grind =]
theorem isAdmmCEq_iff {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ} {σ : ℝ}
    {uNext : EuclideanSpace ℝ (Fin m)} {b : ℝ}
    {lam cNext : EuclideanSpace ℝ (Fin m)} :
    IsAdmmCEq K y σ uNext b lam cNext ↔
      (K + σ • (K * K)) *ᵥ cNext.ofLp =
        σ • (K *ᵥ fun i ↦ y i * admmXi y σ uNext b lam i) :=
  Iff.rfl

/-- Reduced nonsingular linear system `((1 / σ) • 1 + K) *ᵥ cNext = diag(y) ξ` when `K.PosDef`
and `0 < σ`. -/
theorem isAdmmCEq_posDef_iff {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.PosDef)
    (y : Fin m → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (uNext : EuclideanSpace ℝ (Fin m)) (b : ℝ)
    (lam cNext : EuclideanSpace ℝ (Fin m)) :
    IsAdmmCEq K y σ uNext b lam cNext ↔
      ((1 / σ) • (1 : Matrix (Fin m) (Fin m) ℝ) + K) *ᵥ cNext.ofLp =
        fun i ↦ y i * admmXi y σ uNext b lam i := by
  rw [isAdmmCEq_iff]
  let lhsVec : Fin m → ℝ := ((1 / σ) • (1 : Matrix (Fin m) (Fin m) ℝ) + K) *ᵥ cNext.ofLp
  let rhsVec : Fin m → ℝ := fun i ↦ y i * admmXi y σ uNext b lam i
  have hfact : (K + σ • (K * K)) *ᵥ cNext.ofLp = σ • (K *ᵥ lhsVec) := by
    ext i
    simp only [lhsVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_add,
      Matrix.mulVec_smul]
    field_simp [hσ.ne']
  rw [hfact]
  constructor
  · intro heq
    have hK_eq : K *ᵥ lhsVec = K *ᵥ rhsVec := by
      ext i
      have hi := congrFun heq i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      exact (mul_left_cancel₀ hσ.ne' hi)
    have hdiff : K *ᵥ (lhsVec - rhsVec) = 0 := by
      rw [Matrix.mulVec_sub, hK_eq, sub_self]
    by_contra hne
    have hsub_ne : lhsVec - rhsVec ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < star (lhsVec - rhsVec) ⬝ᵥ K *ᵥ (lhsVec - rhsVec) :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp hK).2 hsub_ne
    rw [hdiff, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro heq
    change lhsVec = rhsVec at heq
    rw [heq]

/-- Global optimality of any solution `cNext` of `IsAdmmCEq` for the augmented Lagrangian
`c`-subproblem when `K.PosSemidef`, `0 < σ`, and `∀ i, (y i) ^ 2 = 1`. -/
theorem isAdmmCEq_isMinOn {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.PosSemidef)
    {y : Fin m → ℝ} (hy : ∀ i : Fin m, (y i) ^ 2 = 1)
    (C : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (uNext : EuclideanSpace ℝ (Fin m)) (b : ℝ) (lam cNext : EuclideanSpace ℝ (Fin m))
    (hceq : IsAdmmCEq K y σ uNext b lam cNext) :
    IsMinOn (fun c ↦ augmentedLagrangian K y C σ c b uNext lam) Set.univ cNext := by
  have hK_symm : K.IsSymm := hK.isHermitian
  intro c _
  let d : EuclideanSpace ℝ (Fin m) := c - cNext
  have hc_eq : c.ofLp = cNext.ofLp + d.ofLp := by
    ext i
    simp [d]
  change augmentedLagrangian K y C σ cNext b uNext lam ≤
    augmentedLagrangian K y C σ c b uNext lam
  rw [augmentedLagrangian_eq_sq K y C hσ.ne' cNext b uNext lam,
    augmentedLagrangian_eq_sq K y C hσ.ne' c b uNext lam]
  have hquad_diff : (1 / 2 : ℝ) * (c.ofLp ⬝ᵥ K *ᵥ c.ofLp) -
      (1 / 2 : ℝ) * (cNext.ofLp ⬝ᵥ K *ᵥ cNext.ofLp) =
      (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ K *ᵥ d.ofLp) + cNext.ofLp ⬝ᵥ K *ᵥ d.ofLp := by
    rw [hc_eq, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    have hsym_dot : d.ofLp ⬝ᵥ K *ᵥ cNext.ofLp = cNext.ofLp ⬝ᵥ K *ᵥ d.ofLp := by
      rw [dotProduct_mulVec, ← K.mulVec_transpose d.ofLp, hK_symm.eq, dotProduct_comm]
    rw [hsym_dot]
    ring
  let ξ := admmXi y σ uNext b lam
  have hpen_eq : ∀ x : EuclideanSpace ℝ (Fin m),
      ‖uNext - (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) -
        WithLp.toLp 2 (fun i ↦ y i * (K *ᵥ x.ofLp) i) - b • WithLp.toLp 2 y -
        (1 / σ) • lam)‖ ^ 2 =
      ∑ i : Fin m, ((K *ᵥ x.ofLp) i - y i * ξ i) ^ 2 := by
    intro x
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs,
      sq_abs, ξ, admmXi_apply]
    have hlin : uNext i - (1 - y i * (K *ᵥ x.ofLp) i - b * y i - 1 / σ * lam i) =
        y i * ((K *ᵥ x.ofLp) i - y i * (1 - uNext i - b * y i - lam i / σ)) := by
      have h1 : 1 / σ * lam i = lam i / σ := one_div_mul_eq_div σ (lam i)
      rw [h1]
      calc uNext i - (1 - y i * (K *ᵥ x.ofLp) i - b * y i - lam i / σ)
          = y i * (K *ᵥ x.ofLp) i - 1 * (1 - uNext i - b * y i - lam i / σ) := by ring
        _ = y i * (K *ᵥ x.ofLp) i - (y i) ^ 2 * (1 - uNext i - b * y i - lam i / σ) := by
            rw [hy i]
        _ = y i * ((K *ᵥ x.ofLp) i - y i * (1 - uNext i - b * y i - lam i / σ)) := by ring
    rw [hlin, mul_pow, hy i, one_mul]
  have hpen_diff : (σ / 2) * ∑ i : Fin m, ((K *ᵥ c.ofLp) i - y i * ξ i) ^ 2 -
      (σ / 2) * ∑ i : Fin m, ((K *ᵥ cNext.ofLp) i - y i * ξ i) ^ 2 =
      (σ / 2) * ∑ i : Fin m, ((K *ᵥ d.ofLp) i) ^ 2 +
        σ * (cNext.ofLp ⬝ᵥ (K * K) *ᵥ d.ofLp -
          (K *ᵥ fun i ↦ y i * ξ i) ⬝ᵥ d.ofLp) := by
    have hKc : K *ᵥ c.ofLp = K *ᵥ cNext.ofLp + K *ᵥ d.ofLp := by
      rw [hc_eq, Matrix.mulVec_add]
    have hdot1 : cNext.ofLp ⬝ᵥ (K * K) *ᵥ d.ofLp =
        ∑ i : Fin m, (K *ᵥ cNext.ofLp) i * (K *ᵥ d.ofLp) i := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← K.mulVec_transpose cNext.ofLp, hK_symm.eq]
      rfl
    have hdot2 : (K *ᵥ fun i ↦ y i * ξ i) ⬝ᵥ d.ofLp =
        ∑ i : Fin m, (y i * ξ i) * (K *ᵥ d.ofLp) i := by
      rw [dotProduct_comm, dotProduct_mulVec, ← K.mulVec_transpose d.ofLp, hK_symm.eq]
      simp only [dotProduct, mul_comm]
    rw [hdot1, hdot2]
    simp only [Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hKi : (K *ᵥ c.ofLp) i = (K *ᵥ cNext.ofLp) i + (K *ᵥ d.ofLp) i :=
      congrFun hKc i
    rw [hKi]
    ring
  have hgrad_zero : cNext.ofLp ⬝ᵥ K *ᵥ d.ofLp +
      σ * (cNext.ofLp ⬝ᵥ (K * K) *ᵥ d.ofLp - (K *ᵥ fun i ↦ y i * ξ i) ⬝ᵥ d.ofLp) = 0 := by
    have h1 : cNext.ofLp ⬝ᵥ K *ᵥ d.ofLp = (K *ᵥ cNext.ofLp) ⬝ᵥ d.ofLp := by
      rw [dotProduct_mulVec, ← K.mulVec_transpose cNext.ofLp, hK_symm.eq]
    have h2 : cNext.ofLp ⬝ᵥ (K * K) *ᵥ d.ofLp = ((K * K) *ᵥ cNext.ofLp) ⬝ᵥ d.ofLp := by
      have hKK_sym : (K * K).IsSymm := by
        ext i j
        simp only [Matrix.transpose_mul, hK_symm.eq]
      rw [dotProduct_mulVec, ← (K * K).mulVec_transpose cNext.ofLp, hKK_sym.eq]
    rw [h1, h2]
    have heq_vec : (K + σ • (K * K)) *ᵥ cNext.ofLp - σ • (K *ᵥ fun i ↦ y i * ξ i) = 0 :=
      sub_eq_zero.mpr hceq
    have hdot0 : ((K + σ • (K * K)) *ᵥ cNext.ofLp -
        σ • (K *ᵥ fun i ↦ y i * ξ i)) ⬝ᵥ d.ofLp = 0 := by
      rw [heq_vec, zero_dotProduct]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, sub_dotProduct, add_dotProduct,
      smul_dotProduct, smul_dotProduct] at hdot0
    simp only [smul_eq_mul] at hdot0
    linarith
  have hd_psd : 0 ≤ d.ofLp ⬝ᵥ K *ᵥ d.ofLp := hK.dotProduct_mulVec_nonneg d.ofLp
  have hKd_nonneg : 0 ≤ (σ / 2) * ∑ i : Fin m, ((K *ᵥ d.ofLp) i) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  rw [hpen_eq cNext, hpen_eq c]
  linarith

/-- Explicit ADMM `c`-update formula when `K.PosDef` and `0 < σ`:
$c^{k+1} = ((1 / \sigma) I_m + K)^{-1} \mathrm{diag}(y)\xi^k$. -/
@[expose] def admmUpdateC {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (σ : ℝ)
    (uNext : EuclideanSpace ℝ (Fin m)) (b : ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2
    (((1 / σ) • (1 : Matrix (Fin m) (Fin m) ℝ) + K)⁻¹ *ᵥ
      fun i ↦ y i * admmXi y σ uNext b lam i)

/-- Definitional unfolding of `admmUpdateC`. -/
theorem admmUpdateC_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (σ : ℝ)
    (uNext : EuclideanSpace ℝ (Fin m)) (b : ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) :
    admmUpdateC K y σ uNext b lam =
      WithLp.toLp 2
        (((1 / σ) • (1 : Matrix (Fin m) (Fin m) ℝ) + K)⁻¹ *ᵥ
          fun i ↦ y i * admmXi y σ uNext b lam i) :=
  rfl

/-- Coordinate evaluation of `admmUpdateC`. -/
@[simp, grind =]
theorem admmUpdateC_apply {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (σ : ℝ)
    (uNext : EuclideanSpace ℝ (Fin m)) (b : ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    admmUpdateC K y σ uNext b lam i =
      (((1 / σ) • (1 : Matrix (Fin m) (Fin m) ℝ) + K)⁻¹ *ᵥ
        fun j ↦ y j * admmXi y σ uNext b lam j) i :=
  rfl

/-- Correctness of `admmUpdateC` for `K.PosDef` and `0 < σ`: `admmUpdateC` solves
`IsAdmmCEq K y σ uNext b lam`. -/
theorem admmUpdateC_isAdmmCEq {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.PosDef)
    (y : Fin m → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (uNext : EuclideanSpace ℝ (Fin m)) (b : ℝ) (lam : EuclideanSpace ℝ (Fin m)) :
    IsAdmmCEq K y σ uNext b lam (admmUpdateC K y σ uNext b lam) := by
  rw [isAdmmCEq_posDef_iff hK y hσ]
  let A : Matrix (Fin m) (Fin m) ℝ := (1 / σ) • (1 : Matrix (Fin m) (Fin m) ℝ) + K
  have hA_symm : A.IsHermitian := by
    have hI_symm : ((1 / σ) • (1 : Matrix (Fin m) (Fin m) ℝ)).IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial,
        Matrix.one_apply]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    exact hI_symm.add hK.isHermitian
  have hA_pd : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hA_symm, fun x hx ↦ ?_⟩
    have hxK : 0 < star x ⬝ᵥ K *ᵥ x :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp hK).2 hx
    have hxI : 0 < star x ⬝ᵥ x := by
      have hne : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
      rcases hne with ⟨i₀, hi₀⟩
      simp only [dotProduct, star_trivial]
      refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have hsplit : star x ⬝ᵥ A *ᵥ x = (1 / σ) * (star x ⬝ᵥ x) + star x ⬝ᵥ K *ᵥ x := by
      simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hsplit]
    have hterm1 : 0 < (1 / σ) * (star x ⬝ᵥ x) := mul_pos (one_div_pos.mpr hσ) hxI
    linarith
  have hA_det : IsUnit A.det := IsUnit.mk0 A.det (Matrix.PosDef.det_pos hA_pd).ne'
  change A *ᵥ (A⁻¹ *ᵥ fun i ↦ y i * admmXi y σ uNext b lam i) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA_det, Matrix.one_mulVec]

/-- Explicit ADMM `b`-update:
$b^{k+1} = \frac{1}{m} \sum_{i=1}^m y_i (1 - u^{k+1}_i - y_i (K c^{k+1})_i - \lambda_i / \sigma)$.
-/
@[expose] def admmUpdateB {m : ℕ} (y : Fin m → ℝ) (σ : ℝ)
    (uNext : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin m) (Fin m) ℝ)
    (cNext lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, y i * (1 - uNext i - y i * (K *ᵥ cNext.ofLp) i - lam i / σ)

/-- Definitional unfolding of `admmUpdateB`. -/
theorem admmUpdateB_def {m : ℕ} (y : Fin m → ℝ) (σ : ℝ)
    (uNext : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin m) (Fin m) ℝ)
    (cNext lam : EuclideanSpace ℝ (Fin m)) :
    admmUpdateB y σ uNext K cNext lam =
      (1 / (m : ℝ)) * ∑ i : Fin m,
        y i * (1 - uNext i - y i * (K *ᵥ cNext.ofLp) i - lam i / σ) :=
  rfl

/-- Evaluation formula for `admmUpdateB`. -/
@[simp, grind =]
theorem admmUpdateB_apply {m : ℕ} (y : Fin m → ℝ) (σ : ℝ)
    (uNext : EuclideanSpace ℝ (Fin m)) (K : Matrix (Fin m) (Fin m) ℝ)
    (cNext lam : EuclideanSpace ℝ (Fin m)) :
    admmUpdateB y σ uNext K cNext lam =
      (1 / (m : ℝ)) * ∑ i : Fin m,
        y i * (1 - uNext i - y i * (K *ᵥ cNext.ofLp) i - lam i / σ) :=
  rfl

/-- Global optimality of `admmUpdateB` for the augmented Lagrangian `b`-subproblem when `0 < σ`
and `∀ i, (y i) ^ 2 = 1`. -/
theorem admmUpdateB_isMinOn {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    {y : Fin m → ℝ} (hy : ∀ i : Fin m, (y i) ^ 2 = 1)
    (C : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (cNext uNext lam : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun b ↦ augmentedLagrangian K y C σ cNext b uNext lam) Set.univ
      (admmUpdateB y σ uNext K cNext lam) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro b _
    have hy0 : WithLp.toLp 2 y = (0 : EuclideanSpace ℝ (Fin 0)) := Subsingleton.elim _ _
    simp [augmentedLagrangian, hy0]
  let bStar := admmUpdateB y σ uNext K cNext lam
  intro b _
  change augmentedLagrangian K y C σ cNext bStar uNext lam ≤
    augmentedLagrangian K y C σ cNext b uNext lam
  rw [augmentedLagrangian_eq_sq K y C hσ.ne' cNext bStar uNext lam,
    augmentedLagrangian_eq_sq K y C hσ.ne' cNext b uNext lam]
  let s : Fin m → ℝ := fun i ↦ 1 - uNext i - y i * (K *ᵥ cNext.ofLp) i - lam i / σ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbStar_sum : (m : ℝ) * bStar = ∑ i : Fin m, y i * s i := by
    dsimp [bStar, admmUpdateB, s]
    rw [one_div, mul_inv_cancel_left₀ hm_pos.ne']
  have horth : (∑ i : Fin m, y i * (bStar * y i - s i)) = 0 := by
    have hrew : (∑ i : Fin m, y i * (bStar * y i - s i)) =
        bStar * (∑ i : Fin m, (y i) ^ 2) - ∑ i : Fin m, y i * s i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hy_sum : (∑ i : Fin m, (y i) ^ 2) = m := by
      simp [hy]
    rw [hrew, hy_sum, mul_comm bStar (m : ℝ), hbStar_sum, sub_self]
  let db : ℝ := b - bStar
  have hpen : ∀ x : ℝ,
      ‖uNext - (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) -
        WithLp.toLp 2 (fun i ↦ y i * (K *ᵥ cNext.ofLp) i) - x • WithLp.toLp 2 y -
        (1 / σ) • lam)‖ ^ 2 =
      ∑ i : Fin m, (x * y i - s i) ^ 2 := by
    intro x
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, s]
    ring
  have hsum_le : (∑ i : Fin m, (bStar * y i - s i) ^ 2) ≤
      ∑ i : Fin m, (b * y i - s i) ^ 2 := by
    have hexp : (∑ i : Fin m, (b * y i - s i) ^ 2) =
        (∑ i : Fin m, (bStar * y i - s i) ^ 2) +
          2 * db * (∑ i : Fin m, y i * (bStar * y i - s i)) +
          db ^ 2 * ∑ i : Fin m, (y i) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hb_eq : b = bStar + db := by ring
      rw [hb_eq]
      ring
    rw [hexp, horth, mul_zero, add_zero]
    have hnonneg : 0 ≤ db ^ 2 * ∑ i : Fin m, (y i) ^ 2 :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    linarith
  rw [hpen bStar, hpen b]
  have hscaled := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ σ / 2)
  linarith

/-- ADMM multiplier update on the active index set
`admmActiveSet C σ (admmEta K y σ s.1 s.2.1 s.2.2.2)`, setting non-active coordinates to `0`. -/
@[expose] def admmUpdateLam {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (C σ ι : ℝ)
    (s : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))
    (uNext cNext : EuclideanSpace ℝ (Fin m)) (bNext : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  let Γ := admmActiveSet C σ (admmEta K y σ s.1 s.2.1 s.2.2.2)
  WithLp.toLp 2 fun i : Fin m ↦
    if i ∈ Γ then
      s.2.2.2 i + ι * σ * (uNext i + y i * (K *ᵥ cNext.ofLp) i + bNext * y i - 1)
    else 0

/-- Definitional unfolding of `admmUpdateLam`. -/
theorem admmUpdateLam_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (C σ ι : ℝ)
    (s : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))
    (uNext cNext : EuclideanSpace ℝ (Fin m)) (bNext : ℝ) :
    admmUpdateLam K y C σ ι s uNext cNext bNext =
      let Γ := admmActiveSet C σ (admmEta K y σ s.1 s.2.1 s.2.2.2)
      WithLp.toLp 2 fun i : Fin m ↦
        if i ∈ Γ then
          s.2.2.2 i + ι * σ * (uNext i + y i * (K *ᵥ cNext.ofLp) i + bNext * y i - 1)
        else 0 :=
  rfl

/-- Coordinate evaluation of `admmUpdateLam`. -/
@[simp, grind =]
theorem admmUpdateLam_apply {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (C σ ι : ℝ)
    (s : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))
    (uNext cNext : EuclideanSpace ℝ (Fin m)) (bNext : ℝ) (i : Fin m) :
    admmUpdateLam K y C σ ι s uNext cNext bNext i =
      if i ∈ admmActiveSet C σ (admmEta K y σ s.1 s.2.1 s.2.2.2) then
        s.2.2.2 i + ι * σ * (uNext i + y i * (K *ᵥ cNext.ofLp) i + bNext * y i - 1)
      else 0 :=
  rfl

/-- Single ADMM iteration step in algorithmic update order, using `s.2.2.2` in the `b`-update
before updating `lam`. -/
@[expose] def IsAdmmStep {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (C σ ι : ℝ)
    (s sNext : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    Prop :=
  sNext.2.2.1 = admmUpdateU C σ (admmEta K y σ s.1 s.2.1 s.2.2.2) ∧
    IsAdmmCEq K y σ sNext.2.2.1 s.2.1 s.2.2.2 sNext.1 ∧
    sNext.2.1 = admmUpdateB y σ sNext.2.2.1 K sNext.1 s.2.2.2 ∧
    sNext.2.2.2 = admmUpdateLam K y C σ ι s sNext.2.2.1 sNext.1 sNext.2.1

/-- Definitional unfolding of `IsAdmmStep`. -/
theorem isAdmmStep_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (C σ ι : ℝ)
    (s sNext : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    IsAdmmStep K y C σ ι s sNext =
      (sNext.2.2.1 = admmUpdateU C σ (admmEta K y σ s.1 s.2.1 s.2.2.2) ∧
        IsAdmmCEq K y σ sNext.2.2.1 s.2.1 s.2.2.2 sNext.1 ∧
        sNext.2.1 = admmUpdateB y σ sNext.2.2.1 K sNext.1 s.2.2.2 ∧
        sNext.2.2.2 = admmUpdateLam K y C σ ι s sNext.2.2.1 sNext.1 sNext.2.1) :=
  rfl

/-- Simp characterization of `IsAdmmStep`. -/
@[simp, grind =]
theorem isAdmmStep_iff {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ}
    {C σ ι : ℝ}
    {s sNext : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)} :
    IsAdmmStep K y C σ ι s sNext ↔
      sNext.2.2.1 = admmUpdateU C σ (admmEta K y σ s.1 s.2.1 s.2.2.2) ∧
        IsAdmmCEq K y σ sNext.2.2.1 s.2.1 s.2.2.2 sNext.1 ∧
        sNext.2.1 = admmUpdateB y σ sNext.2.2.1 K sNext.1 s.2.2.2 ∧
        sNext.2.2.2 = admmUpdateLam K y C σ ι s sNext.2.2.1 sNext.1 sNext.2.1 :=
  Iff.rfl

/-- Infinite ADMM trajectory predicate under `IsAdmmStep`. -/
@[expose] def IsAdmmTrajectory {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (C σ ι : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    Prop :=
  ∀ k : ℕ, IsAdmmStep K y C σ ι (s k) (s (k + 1))

/-- Definitional unfolding of `IsAdmmTrajectory`. -/
theorem isAdmmTrajectory_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (C σ ι : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    IsAdmmTrajectory K y C σ ι s =
      ∀ k : ℕ, IsAdmmStep K y C σ ι (s k) (s (k + 1)) :=
  rfl

/-- Simp characterization of `IsAdmmTrajectory`. -/
@[simp, grind =]
theorem isAdmmTrajectory_iff {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ}
    {C σ ι : ℝ}
    {s : ℕ → EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)} :
    IsAdmmTrajectory K y C σ ι s ↔
      ∀ k : ℕ, IsAdmmStep K y C σ ι (s k) (s (k + 1)) :=
  Iff.rfl

/-- ADMM iteration step using the updated multiplier `sNext.2.2.2` in the `b`-update. -/
@[expose] def IsAdmmStepEq {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (C σ ι : ℝ)
    (s sNext : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    Prop :=
  sNext.2.2.1 = admmUpdateU C σ (admmEta K y σ s.1 s.2.1 s.2.2.2) ∧
    IsAdmmCEq K y σ sNext.2.2.1 s.2.1 s.2.2.2 sNext.1 ∧
    sNext.2.1 = admmUpdateB y σ sNext.2.2.1 K sNext.1 sNext.2.2.2 ∧
    sNext.2.2.2 = admmUpdateLam K y C σ ι s sNext.2.2.1 sNext.1 sNext.2.1

/-- Definitional unfolding of `IsAdmmStepEq`. -/
theorem isAdmmStepEq_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (C σ ι : ℝ)
    (s sNext : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    IsAdmmStepEq K y C σ ι s sNext =
      (sNext.2.2.1 = admmUpdateU C σ (admmEta K y σ s.1 s.2.1 s.2.2.2) ∧
        IsAdmmCEq K y σ sNext.2.2.1 s.2.1 s.2.2.2 sNext.1 ∧
        sNext.2.1 = admmUpdateB y σ sNext.2.2.1 K sNext.1 sNext.2.2.2 ∧
        sNext.2.2.2 = admmUpdateLam K y C σ ι s sNext.2.2.1 sNext.1 sNext.2.1) :=
  rfl

/-- Simp characterization of `IsAdmmStepEq`. -/
@[simp, grind =]
theorem isAdmmStepEq_iff {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ}
    {C σ ι : ℝ}
    {s sNext : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)} :
    IsAdmmStepEq K y C σ ι s sNext ↔
      sNext.2.2.1 = admmUpdateU C σ (admmEta K y σ s.1 s.2.1 s.2.2.2) ∧
        IsAdmmCEq K y σ sNext.2.2.1 s.2.1 s.2.2.2 sNext.1 ∧
        sNext.2.1 = admmUpdateB y σ sNext.2.2.1 K sNext.1 sNext.2.2.2 ∧
        sNext.2.2.2 = admmUpdateLam K y C σ ι s sNext.2.2.1 sNext.1 sNext.2.1 :=
  Iff.rfl

/-- Infinite ADMM trajectory predicate under `IsAdmmStepEq`. -/
@[expose] def IsAdmmTrajectoryEq {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (C σ ι : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    Prop :=
  ∀ k : ℕ, IsAdmmStepEq K y C σ ι (s k) (s (k + 1))

/-- Definitional unfolding of `IsAdmmTrajectoryEq`. -/
theorem isAdmmTrajectoryEq_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (C σ ι : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    IsAdmmTrajectoryEq K y C σ ι s =
      ∀ k : ℕ, IsAdmmStepEq K y C σ ι (s k) (s (k + 1)) :=
  rfl

/-- Simp characterization of `IsAdmmTrajectoryEq`. -/
@[simp, grind =]
theorem isAdmmTrajectoryEq_iff {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ}
    {C σ ι : ℝ}
    {s : ℕ → EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)} :
    IsAdmmTrajectoryEq K y C σ ι s ↔
      ∀ k : ℕ, IsAdmmStepEq K y C σ ι (s k) (s (k + 1)) :=
  Iff.rfl

/-- Deterministic single ADMM step operator for strictly positive definite kernels. -/
@[expose] def admmStep {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (C σ ι : ℝ)
    (s : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
  let uNext := admmUpdateU C σ (admmEta K y σ s.1 s.2.1 s.2.2.2)
  let cNext := admmUpdateC K y σ uNext s.2.1 s.2.2.2
  let bNext := admmUpdateB y σ uNext K cNext s.2.2.2
  let lamNext := admmUpdateLam K y C σ ι s uNext cNext bNext
  (cNext, bNext, uNext, lamNext)

/-- Definitional unfolding of `admmStep`. -/
theorem admmStep_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (C σ ι : ℝ)
    (s : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    admmStep K y C σ ι s =
      let uNext := admmUpdateU C σ (admmEta K y σ s.1 s.2.1 s.2.2.2)
      let cNext := admmUpdateC K y σ uNext s.2.1 s.2.2.2
      let bNext := admmUpdateB y σ uNext K cNext s.2.2.2
      let lamNext := admmUpdateLam K y C σ ι s uNext cNext bNext
      (cNext, bNext, uNext, lamNext) :=
  rfl

/-- When `K.PosDef` and `0 < σ`, `admmStep K y C σ ι s` satisfies `IsAdmmStep K y C σ ι s`. -/
theorem admmStep_isAdmmStep {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.PosDef)
    (y : Fin m → ℝ) (C : ℝ) {σ : ℝ} (hσ : 0 < σ) (ι : ℝ)
    (s : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    IsAdmmStep K y C σ ι s (admmStep K y C σ ι s) :=
  ⟨rfl, admmUpdateC_isAdmmCEq hK y hσ _ s.2.1 s.2.2.2, rfl, rfl⟩

/-- $\ell_0$-KSVM decision function $h(z) = \sum_{i=1}^m c^*_i K(x_i, z) + b^*$. -/
@[expose] def ksvmDecisionFun {X : Type*} (K : X → X → ℝ) {m : ℕ} (x : Fin m → X)
    (cStar : EuclideanSpace ℝ (Fin m)) (bStar : ℝ) (z : X) : ℝ :=
  (∑ i : Fin m, cStar i * K (x i) z) + bStar

/-- Definitional unfolding of `ksvmDecisionFun`. -/
theorem ksvmDecisionFun_def {X : Type*} (K : X → X → ℝ) {m : ℕ} (x : Fin m → X)
    (cStar : EuclideanSpace ℝ (Fin m)) (bStar : ℝ) (z : X) :
    ksvmDecisionFun K x cStar bStar z = (∑ i : Fin m, cStar i * K (x i) z) + bStar :=
  rfl

/-- Evaluation formula for `ksvmDecisionFun`. -/
@[simp, grind =]
theorem ksvmDecisionFun_apply {X : Type*} (K : X → X → ℝ) {m : ℕ} (x : Fin m → X)
    (cStar : EuclideanSpace ℝ (Fin m)) (bStar : ℝ) (z : X) :
    ksvmDecisionFun K x cStar bStar z = (∑ i : Fin m, cStar i * K (x i) z) + bStar :=
  rfl

/-- Sparse support-vector classifier representation: for `(kernelMatrix K x).PosDef`,
`ksvmDecisionFun K x cStar bStar z` reduces to a sum over `supportVectorSet γ C uStar lamStar`. -/
theorem ksvmDecisionFun_eq_sum_supportVectors {X : Type*} (K : X → X → ℝ) {m : ℕ}
    (x : Fin m → X) (hK : (kernelMatrix K x).PosDef)
    {y : Fin m → ℝ} {C : ℝ} {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin m)} {γ : ℝ}
    (hstat : IsProximalStationaryPointWith (kernelMatrix K x) y C cStar bStar uStar lamStar γ)
    (z : X) :
    ksvmDecisionFun K x cStar bStar z =
      (∑ i ∈ supportVectorSet γ C uStar lamStar, y i * (-lamStar i) * K (x i) z) + bStar := by
  rcases hstat with ⟨hγ, h1, _, _, hprox⟩
  let w : Fin m → ℝ := cStar.ofLp + fun i ↦ y i * lamStar i
  have hw_mul : kernelMatrix K x *ᵥ w = 0 := by
    dsimp [w]
    rw [Matrix.mulVec_add]
    exact h1
  have hw0 : w = 0 := by
    by_contra hwne
    have hpos : 0 < star w ⬝ᵥ kernelMatrix K x *ᵥ w :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp hK).2 hwne
    rw [hw_mul, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hc : ∀ i : Fin m, cStar i = -(y i * lamStar i) := fun i ↦ by
    have hwi : w i = 0 := congrFun hw0 i
    dsimp [w] at hwi
    linarith
  rw [ksvmDecisionFun_apply]
  congr 1
  have hsum_all : (∑ i : Fin m, cStar i * K (x i) z) =
      ∑ i : Fin m, y i * (-lamStar i) * K (x i) z := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc i]
    ring
  rw [hsum_all]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
  rw [lam_eq_zero_of_notMem_supportVectorSet hγ hprox hi, neg_zero, mul_zero, zero_mul]

/-- Sparse support-vector classifier representation for a strictly positive definite kernel
`hK : Matrix.IsStrictlyPosDef K` and injective sample tuple `hx : Function.Injective x`. -/
theorem ksvmDecisionFun_eq_sum_supportVectors_of_isStrictlyPosDef {X : Type*} (K : X → X → ℝ)
    (hK : Matrix.IsStrictlyPosDef K) {m : ℕ} (x : Fin m → X) (hx : Function.Injective x)
    {y : Fin m → ℝ} {C : ℝ} {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin m)} {γ : ℝ}
    (hstat : IsProximalStationaryPointWith (kernelMatrix K x) y C cStar bStar uStar lamStar γ)
    (z : X) :
    ksvmDecisionFun K x cStar bStar z =
      (∑ i ∈ supportVectorSet γ C uStar lamStar, y i * (-lamStar i) * K (x i) z) + bStar :=
  ksvmDecisionFun_eq_sum_supportVectors K x (posDef_kernelMatrix_of_isStrictlyPosDef hK hx)
    hstat z

end AdmmUpdates

end Papers.arxiv_2306_13991
