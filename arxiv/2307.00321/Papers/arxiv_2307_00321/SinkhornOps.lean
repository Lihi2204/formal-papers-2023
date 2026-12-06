
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry A. Pasechnyuk, Michael Persiianov,
   Pavel Dvurechensky, Alexander Gasnikov, "Algorithms for Euclidean-regularised Optimal
   Transport", arXiv:2307.00321 (v1), https://arxiv.org/abs/2307.00321. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00321.BreakpointSelect
public import Papers.arxiv_2307_00321.Common
public import Papers.arxiv_2307_00321.Rounding

/-!
# Euclidean Sinkhorn--Knopp Coordinate Updates, Algorithm 1, and Arithmetic Complexity

Formalizes Section 3.2 (Equations (4)–(6), Algorithm 1 `main.tex:186-208`, and
Proposition 1) of Pasechnyuk–Persiianov–Dvurechensky–Gasnikov (`arXiv:2307.00321v1`):

* `Papers.arxiv_2307_00321.rowPosSum`, `Papers.arxiv_2307_00321.colPosSum`: row and column
  piecewise-linear marginal sums $f_i(\lambda)$ and $g_j(\mu)$ in Equation (4), bridged to
  `hingeSum` and `primalFromDual`.
* `Papers.arxiv_2307_00321.sinkhornUpdateLam`, `Papers.arxiv_2307_00321.sinkhornUpdateMu`:
  exact closed-form order-statistic coordinate maximizers (Equation (6)), together with exact
  marginal feasibility and coordinate optimality on `dualObj`.
* `Papers.arxiv_2307_00321.sinkhornStep`, `Papers.arxiv_2307_00321.sinkhornIter`,
  `Papers.arxiv_2307_00321.sinkhornPlan`, `Papers.arxiv_2307_00321.sinkhornRun`:
  Euclidean Sinkhorn--Knopp iteration (Algorithm 1).
* `Papers.arxiv_2307_00321.fastSinkhornStep`, `Papers.arxiv_2307_00321.fastSinkhornStep_val_eq`,
  `Papers.arxiv_2307_00321.cost_fastSinkhornStep`: verified counted-operation implementation of
  Algorithm 1 establishing Proposition 1 (`O((n + m)^2)` `+`, `-`, `*`, `≤` operations,
  `≤ n + m + 1` divisions, and zero built-in transcendental calls per iteration).

## Source correspondence

* Section 3.2: `rowPosSum`, `colPosSum`,
  `sinkhornUpdateLam`, `sinkhornUpdateMu`, `sum_primalFromDual_row_sinkhornUpdateLam`,
  `sum_primalFromDual_col_sinkhornUpdateMu`.
* Algorithm 1: `sinkhornStep`, `sinkhornIter`, `sinkhornPlan`,
  `sinkhornRun`, `sinkhornRun_spec`.
* Proposition 1: `fastSinkhornStep`, `fastSinkhornStep_val_eq`, `cost_fastSinkhornStep`.

## Formalization Notes

None in this module (see `SinkhornConvergence.lean` and `README.md#formalization-notes` for Lemma 1
and Theorem 3.1).
-/

public section

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2307_00321

/-! ### Row and column positive-part marginal functions (Equation (4)) -/

section MarginalsAndUpdates

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Row piecewise-linear marginal function `f_i(t) = ∑_j max 0 (-C i j - t - mu j)` in
Equation (4) (`main.tex:165-171`). -/
def rowPosSum (C : Matrix ι κ ℝ) (mu : κ → ℝ) (i : ι) (t : ℝ) : ℝ :=
  ∑ j : κ, max 0 (-C i j - t - mu j)

omit [Fintype ι] in
theorem rowPosSum_def (C : Matrix ι κ ℝ) (mu : κ → ℝ) (i : ι) (t : ℝ) :
    rowPosSum C mu i t = ∑ j : κ, max 0 (-C i j - t - mu j) := by
  unfold rowPosSum; rfl

/-- Column piecewise-linear marginal function `g_j(t) = ∑_i max 0 (-C i j - lam i - t)` in
Equation (4) (`main.tex:165-171`). -/
def colPosSum (C : Matrix ι κ ℝ) (lam : ι → ℝ) (j : κ) (t : ℝ) : ℝ :=
  ∑ i : ι, max 0 (-C i j - lam i - t)

omit [Fintype κ] in
theorem colPosSum_def (C : Matrix ι κ ℝ) (lam : ι → ℝ) (j : κ) (t : ℝ) :
    colPosSum C lam j t = ∑ i : ι, max 0 (-C i j - lam i - t) := by
  unfold colPosSum; rfl

omit [Fintype ι] in
/-- Bridge between `rowPosSum C mu i t` and `hingeSum` on the shifted row `[C i j + mu j]`. -/
theorem rowPosSum_eq_hingeSum (C : Matrix ι κ ℝ) (mu : κ → ℝ) (i : ι) (t : ℝ) :
    rowPosSum C mu i t = hingeSum (Finset.univ.toList.map fun j ↦ C i j + mu j) (-t) := by
  rw [rowPosSum_def, hingeSum_def]
  have h1 : (Finset.univ.toList.map fun j ↦ max 0 (-C i j - t - mu j)).sum =
      ∑ j : κ, max 0 (-C i j - t - mu j) := by
    rw [Finset.sum_map_toList]
  rw [← h1, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun j _ ↦ ?_)
  dsimp only [Function.comp_apply]
  ring_nf

omit [Fintype κ] in
/-- Bridge between `colPosSum C lam j t` and `hingeSum` on the shifted column `[C i j + lam i]`. -/
theorem colPosSum_eq_hingeSum (C : Matrix ι κ ℝ) (lam : ι → ℝ) (j : κ) (t : ℝ) :
    colPosSum C lam j t = hingeSum (Finset.univ.toList.map fun i ↦ C i j + lam i) (-t) := by
  rw [colPosSum_def, hingeSum_def]
  have h1 : (Finset.univ.toList.map fun i ↦ max 0 (-C i j - lam i - t)).sum =
      ∑ i : ι, max 0 (-C i j - lam i - t) := by
    rw [Finset.sum_map_toList]
  rw [← h1, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_)
  dsimp only [Function.comp_apply]
  ring_nf

omit [Fintype ι] in
/-- `rowPosSum C mu i (lam i)` equals `γ` times the `i`-th row sum of `primalFromDual`. -/
theorem rowPosSum_eq_gamma_mul_rowSum (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (lam : ι → ℝ) (mu : κ → ℝ) (i : ι) :
    rowPosSum C mu i (lam i) = γ * ∑ j : κ, primalFromDual C γ lam mu i j := by
  unfold rowPosSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [primalFromDual_apply hγ]
  field_simp [hγ.ne']

omit [Fintype κ] in
/-- `colPosSum C lam j (mu j)` equals `γ` times the `j`-th column sum of `primalFromDual`. -/
theorem colPosSum_eq_gamma_mul_colSum (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (lam : ι → ℝ) (mu : κ → ℝ) (j : κ) :
    colPosSum C lam j (mu j) = γ * ∑ i : ι, primalFromDual C γ lam mu i j := by
  unfold colPosSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [primalFromDual_apply hγ]
  field_simp [hγ.ne']

/-- Exact closed-form row dual update (Equation (6), `main.tex:174-179`):
`λ_i = - (γ a_i + ∑_{j=1}^l (C^T_i + μ)_{(j)}) / l`. -/
def sinkhornUpdateLam (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (mu : κ → ℝ) (i : ι) : ℝ :=
  orderStatRoot (Finset.univ.toList.map fun j ↦ C i j + mu j) (γ * a i)

omit [Fintype ι] in
theorem sinkhornUpdateLam_def (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (mu : κ → ℝ) (i : ι) :
    sinkhornUpdateLam C γ a mu i =
      orderStatRoot (Finset.univ.toList.map fun j ↦ C i j + mu j) (γ * a i) := by
  unfold sinkhornUpdateLam; rfl

/-- Exact closed-form column dual update (Equation (6), `main.tex:174-179`):
`μ_j = - (γ b_j + ∑_{i=1}^k (C_j + λ)_{(i)}) / k`. -/
def sinkhornUpdateMu (C : Matrix ι κ ℝ) (γ : ℝ) (b : κ → ℝ) (lam : ι → ℝ) (j : κ) : ℝ :=
  orderStatRoot (Finset.univ.toList.map fun i ↦ C i j + lam i) (γ * b j)

omit [Fintype κ] in
theorem sinkhornUpdateMu_def (C : Matrix ι κ ℝ) (γ : ℝ) (b : κ → ℝ) (lam : ι → ℝ) (j : κ) :
    sinkhornUpdateMu C γ b lam j =
      orderStatRoot (Finset.univ.toList.map fun i ↦ C i j + lam i) (γ * b j) := by
  unfold sinkhornUpdateMu; rfl

omit [Fintype ι] in
/-- Row optimality equation `f_i(λ'_i) = γ a_i` in Equation (4) after `sinkhornUpdateLam`. -/
theorem rowPosSum_sinkhornUpdateLam [Nonempty κ] (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (mu : κ → ℝ) (i : ι) :
    rowPosSum C mu i (sinkhornUpdateLam C γ a mu i) = γ * a i := by
  rw [rowPosSum_eq_hingeSum]
  unfold sinkhornUpdateLam
  have hne : ((Finset.univ : Finset κ).toList.map fun j ↦ C i j + mu j) ≠ [] := by
    simp [Finset.univ_nonempty.ne_empty]
  exact hingeSum_orderStatRoot _ hne (mul_nonneg hγ.le (ha i))

omit [Fintype κ] in
/-- Column optimality equation `g_j(μ'_j) = γ b_j` in Equation (4) after `sinkhornUpdateMu`. -/
theorem colPosSum_sinkhornUpdateMu [Nonempty ι] (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j) (lam : ι → ℝ) (j : κ) :
    colPosSum C lam j (sinkhornUpdateMu C γ b lam j) = γ * b j := by
  rw [colPosSum_eq_hingeSum]
  unfold sinkhornUpdateMu
  have hne : ((Finset.univ : Finset ι).toList.map fun i ↦ C i j + lam i) ≠ [] := by
    simp [Finset.univ_nonempty.ne_empty]
  exact hingeSum_orderStatRoot _ hne (mul_nonneg hγ.le (hb j))

omit [Fintype ι] in
/-- After updating `λ' := sinkhornUpdateLam C γ a mu`, the primal plan `primalFromDual C γ λ' mu`
satisfies exact row marginals `∑ j, X i j = a i`. -/
theorem sum_primalFromDual_row_sinkhornUpdateLam [Nonempty κ] (C : Matrix ι κ ℝ) {γ : ℝ}
    (hγ : 0 < γ) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (mu : κ → ℝ) (i : ι) :
    ∑ j : κ, primalFromDual C γ (sinkhornUpdateLam C γ a mu) mu i j = a i := by
  have h := rowPosSum_sinkhornUpdateLam C hγ ha mu i
  rw [rowPosSum_eq_gamma_mul_rowSum C hγ] at h
  exact mul_left_cancel₀ hγ.ne' h

omit [Fintype κ] in
/-- After updating `μ' := sinkhornUpdateMu C γ b lam`, the primal plan `primalFromDual C γ lam μ'`
satisfies exact column marginals `∑ i, X i j = b j`. -/
theorem sum_primalFromDual_col_sinkhornUpdateMu [Nonempty ι] (C : Matrix ι κ ℝ) {γ : ℝ}
    (hγ : 0 < γ) {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j) (lam : ι → ℝ) (j : κ) :
    ∑ i : ι, primalFromDual C γ lam (sinkhornUpdateMu C γ b lam) i j = b j := by
  have h := colPosSum_sinkhornUpdateMu C hγ hb lam j
  rw [colPosSum_eq_gamma_mul_colSum C hγ] at h
  exact mul_left_cancel₀ hγ.ne' h

/-- **Coordinate global maximality in `λ`**: for any fixed `μ`, `lam' := sinkhornUpdateLam C γ a mu`
maximizes `dualObj C γ a b · mu` over all `lam : ι → ℝ`. -/
theorem isMaxOn_dualObj_lam_sinkhornUpdateLam [Nonempty κ] (C : Matrix ι κ ℝ) {γ : ℝ}
    (hγ : 0 < γ) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (b : κ → ℝ) (mu : κ → ℝ)
    (lam : ι → ℝ) :
    dualObj C γ a b lam mu ≤ dualObj C γ a b (sinkhornUpdateLam C γ a mu) mu := by
  set lam' := sinkhornUpdateLam C γ a mu
  let v := pairToVec lam' mu
  let h := pairToVec (fun i ↦ lam i - lam' i) (0 : κ → ℝ)
  have hvh : v + h = pairToVec lam mu := by
    ext x
    cases x with
    | inl i => simp [v, h]
    | inr j => simp [v, h]
  have hs := (negDualFun_sandwich C hγ a b v h).1
  rw [hvh, negDualFun_def, negDualFun_def] at hs
  have hlam_v : vecLam v = lam' := funext fun i ↦ vecLam_pairToVec lam' mu i
  have hmu_v : vecMu v = mu := funext fun j ↦ vecMu_pairToVec lam' mu j
  have hlam_vh : vecLam (pairToVec lam mu) = lam := funext fun i ↦ vecLam_pairToVec lam mu i
  have hmu_vh : vecMu (pairToVec lam mu) = mu := funext fun j ↦ vecMu_pairToVec lam mu j
  rw [hlam_v, hmu_v, hlam_vh, hmu_vh] at hs
  have hinner : ⟪negDualGrad C γ a b v, h⟫ = 0 := by
    rw [negDualGrad_def, inner_pairToVec]
    rw [hlam_v, hmu_v]
    have hrow : ∀ i, a i - ∑ j, primalFromDual C γ lam' mu i j = 0 := fun i ↦ by
      rw [sum_primalFromDual_row_sinkhornUpdateLam C hγ ha mu i, sub_self]
    simp [hrow]
  linarith

/-- **Coordinate global maximality in `μ`**: for any fixed `λ`, `mu' := sinkhornUpdateMu C γ b lam`
maximizes `dualObj C γ a b lam ·` over all `mu : κ → ℝ`. -/
theorem isMaxOn_dualObj_mu_sinkhornUpdateMu [Nonempty ι] (C : Matrix ι κ ℝ) {γ : ℝ}
    (hγ : 0 < γ) (a : ι → ℝ) {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j) (lam : ι → ℝ)
    (mu : κ → ℝ) :
    dualObj C γ a b lam mu ≤ dualObj C γ a b lam (sinkhornUpdateMu C γ b lam) := by
  set mu' := sinkhornUpdateMu C γ b lam
  let v := pairToVec lam mu'
  let h := pairToVec (0 : ι → ℝ) (fun j ↦ mu j - mu' j)
  have hvh : v + h = pairToVec lam mu := by
    ext x
    cases x with
    | inl i => simp [v, h]
    | inr j => simp [v, h]
  have hs := (negDualFun_sandwich C hγ a b v h).1
  rw [hvh, negDualFun_def, negDualFun_def] at hs
  have hlam_v : vecLam v = lam := funext fun i ↦ vecLam_pairToVec lam mu' i
  have hmu_v : vecMu v = mu' := funext fun j ↦ vecMu_pairToVec lam mu' j
  have hlam_vh : vecLam (pairToVec lam mu) = lam := funext fun i ↦ vecLam_pairToVec lam mu i
  have hmu_vh : vecMu (pairToVec lam mu) = mu := funext fun j ↦ vecMu_pairToVec lam mu j
  rw [hlam_v, hmu_v, hlam_vh, hmu_vh] at hs
  have hinner : ⟪negDualGrad C γ a b v, h⟫ = 0 := by
    rw [negDualGrad_def, inner_pairToVec]
    rw [hlam_v, hmu_v]
    have hcol : ∀ j, b j - ∑ i, primalFromDual C γ lam mu' i j = 0 := fun j ↦ by
      rw [sum_primalFromDual_col_sinkhornUpdateMu C hγ hb lam j, sub_self]
    simp [hcol]
  linarith

end MarginalsAndUpdates

/-! ### Algorithm 1: Euclidean Sinkhorn--Knopp iteration (`main.tex:186-208`) -/

section SinkhornAlgorithm

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- One alternating dual update step of Algorithm 1: updates `λ` on even `k` and `μ` on odd `k`. -/
def sinkhornStep (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (k : ℕ)
    (p : (ι → ℝ) × (κ → ℝ)) : (ι → ℝ) × (κ → ℝ) :=
  if Even k then (sinkhornUpdateLam C γ a p.2, p.2)
  else (p.1, sinkhornUpdateMu C γ b p.1)

theorem sinkhornStep_def (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (k : ℕ)
    (p : (ι → ℝ) × (κ → ℝ)) :
    sinkhornStep C γ a b k p =
      if Even k then (sinkhornUpdateLam C γ a p.2, p.2)
      else (p.1, sinkhornUpdateMu C γ b p.1) := by
  unfold sinkhornStep; rfl

/-- Dual iterate `(λ_k, μ_k)` after `k` steps of Algorithm 1 starting from `(0, 0)`. -/
def sinkhornIter (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    ℕ → (ι → ℝ) × (κ → ℝ)
  | 0 => (0, 0)
  | k + 1 => sinkhornStep C γ a b k (sinkhornIter C γ a b k)

@[simp] theorem sinkhornIter_zero (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    sinkhornIter C γ a b 0 = (0, 0) :=
  sinkhornIter.eq_1 C γ a b

@[simp] theorem sinkhornIter_succ (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (k : ℕ) :
    sinkhornIter C γ a b (k + 1) = sinkhornStep C γ a b k (sinkhornIter C γ a b k) :=
  sinkhornIter.eq_2 C γ a b k

/-- Primal transport plan `X_k = X(λ_k, μ_k)` at iteration `k` of Algorithm 1. -/
def sinkhornPlan (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (k : ℕ) :
    Matrix ι κ ℝ :=
  primalFromDual C γ (sinkhornIter C γ a b k).1 (sinkhornIter C γ a b k).2

theorem sinkhornPlan_def (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (k : ℕ) :
    sinkhornPlan C γ a b k =
      primalFromDual C γ (sinkhornIter C γ a b k).1 (sinkhornIter C γ a b k).2 := by
  unfold sinkhornPlan; rfl

/-- Combined `ℓ_1` marginal violation `‖X 1_m - a‖_1 + ‖X^T 1_n - b‖_1`. -/
def marginalL1Err (X : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) : ℝ :=
  (∑ i : ι, |∑ j : κ, X i j - a i|) + ∑ j : κ, |∑ i : ι, X i j - b j|

theorem marginalL1Err_def (X : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    marginalL1Err X a b =
      (∑ i : ι, |∑ j : κ, X i j - a i|) + ∑ j : κ, |∑ i : ι, X i j - b j| := by
  unfold marginalL1Err; rfl

/-- Stopping criterion of Algorithm 1 (`marginalL1Err X a b ≤ ε`). -/
def sinkhornStopCond (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (ε : ℝ)
    (p : (ι → ℝ) × (κ → ℝ)) : Prop :=
  marginalL1Err (primalFromDual C γ p.1 p.2) a b ≤ ε

@[simp] theorem sinkhornStopCond_iff (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (ε : ℝ)
    (p : (ι → ℝ) × (κ → ℝ)) :
    sinkhornStopCond C γ a b ε p ↔ marginalL1Err (primalFromDual C γ p.1 p.2) a b ≤ ε :=
  Iff.rfl

/-- Recursive loop for Algorithm 1 (`for k = 0, 1, ..., K`), breaking at the first `k ≤ K` where
the updated iterate `(λ_{k+1}, μ_{k+1})` satisfies `sinkhornStopCond`. -/
def sinkhornLoop (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (ε : ℝ)
    (K : ℕ) : ℕ → (ι → ℝ) × (κ → ℝ)
  | k =>
    let p := sinkhornIter C γ a b (k + 1)
    if hlt : k < K then
      have : Decidable (sinkhornStopCond C γ a b ε p) := Classical.propDecidable _
      if sinkhornStopCond C γ a b ε p then p
      else sinkhornLoop C γ a b ε K (k + 1)
    else p
termination_by k => K - k

/-- Output of Algorithm 1 (`main.tex:186-208`) run with horizon `K` and tolerance `ε`. -/
def sinkhornRun (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (ε : ℝ) (K : ℕ) :
    (ι → ℝ) × (κ → ℝ) :=
  sinkhornLoop C γ a b ε K 0

private lemma sinkhornLoop_spec (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (ε : ℝ)
    (K : ℕ) : ∀ m k, K - k = m → k ≤ K →
      (∃ j, k ≤ j ∧ j ≤ K ∧ sinkhornLoop C γ a b ε K k = sinkhornIter C γ a b (j + 1)) ∧
      ((∃ j, k ≤ j ∧ j ≤ K ∧ sinkhornStopCond C γ a b ε (sinkhornIter C γ a b (j + 1))) →
        sinkhornStopCond C γ a b ε (sinkhornLoop C γ a b ε K k)) := by
  classical
  intro m
  induction m with
  | zero =>
    intro k hm hk
    have hkeq : k = K := by omega
    subst hkeq
    rw [sinkhornLoop.eq_def]
    simp only [lt_self_iff_false, ↓reduceDIte]
    refine ⟨⟨k, le_rfl, le_rfl, rfl⟩, ?_⟩
    rintro ⟨j, hkj, hjk, hj⟩
    have : j = k := by omega
    rwa [this] at hj
  | succ m ih =>
    intro k hm hk
    have hlt : k < K := by omega
    rw [sinkhornLoop.eq_def]
    simp only [hlt, ↓reduceDIte]
    split_ifs with hstop
    · exact ⟨⟨k, le_rfl, hk, rfl⟩, fun _ ↦ hstop⟩
    · have hih := ih (k + 1) (by omega) (by omega)
      refine ⟨?_, ?_⟩
      · obtain ⟨j, hkj, hjK, hj⟩ := hih.1
        exact ⟨j, by omega, hjK, hj⟩
      · rintro ⟨j, hkj, hjK, hj⟩
        rcases eq_or_lt_of_le hkj with rfl | hlt'
        · exact absurd hj hstop
        · exact hih.2 ⟨j, hlt', hjK, hj⟩

/-- **Specification of Algorithm 1 (`sinkhornRun`)**: returns `sinkhornIter C γ a b (j + 1)` for
some `j ≤ K`, and guarantees the stopping criterion `marginalL1Err ≤ ε` whenever any iterate
`j + 1` (`j ≤ K`) achieves it. -/
theorem sinkhornRun_spec (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (ε : ℝ) (K : ℕ) :
    (∃ j ≤ K, sinkhornRun C γ a b ε K = sinkhornIter C γ a b (j + 1)) ∧
    ((∃ j ≤ K, sinkhornStopCond C γ a b ε (sinkhornIter C γ a b (j + 1))) →
      sinkhornStopCond C γ a b ε (sinkhornRun C γ a b ε K)) := by
  have h := sinkhornLoop_spec C γ a b ε K K 0 (Nat.sub_zero K) (Nat.zero_le K)
  refine ⟨?_, ?_⟩
  · obtain ⟨j, _, hjK, hj⟩ := h.1
    exact ⟨j, hjK, hj⟩
  · rintro ⟨j, hjK, hj⟩
    exact h.2 ⟨j, Nat.zero_le j, hjK, hj⟩

end SinkhornAlgorithm

/-! ### Proposition 1: Counted arithmetic complexity per iteration of Algorithm 1 -/

section ArithmeticComplexity

/-- Counted positive-part operation `[x]_+ = max 0 x`: uses `1` comparison (`0 ≤ x`) and zero
built-in functions. -/
def opMaxZero (x : ℝ) : OpVal ℝ := do
  let b ← opLe 0 x
  pure (if b then x else 0)

theorem opMaxZero_val (x : ℝ) : (opMaxZero x).val = max 0 x := by
  unfold opMaxZero
  rcases le_total 0 x with h | h
  · simp [h]
  · by_cases heq : 0 = x
    · subst heq; simp
    · have hlt : x < 0 := lt_of_le_of_ne h (Ne.symm heq)
      simp [not_le.2 hlt, max_eq_left h]

theorem opMaxZero_cost (x : ℝ) : (opMaxZero x).cost = { cmps := 1 } := by
  unfold opMaxZero; ext <;> simp

/-- Counted absolute value `|x|`: uses `1` comparison (`0 ≤ x`) and at most `1` negation. -/
def opAbs (x : ℝ) : OpVal ℝ := do
  let b ← opLe 0 x
  if b then pure x else opNeg x

theorem opAbs_val (x : ℝ) : (opAbs x).val = |x| := by
  unfold opAbs
  rcases le_total 0 x with h | h
  · simp [h, abs_of_nonneg]
  · by_cases heq : 0 = x
    · subst heq; simp
    · have hlt : x < 0 := lt_of_le_of_ne h (Ne.symm heq)
      simp [not_le.2 hlt, abs_of_neg hlt]

theorem opAbs_cost_le (x : ℝ) :
    (opAbs x).cost.adds ≤ 1 ∧ (opAbs x).cost.muls = 0 ∧
      (opAbs x).cost.cmps = 1 ∧ (opAbs x).cost.divs = 0 := by
  unfold opAbs
  by_cases h : 0 ≤ x <;> simp [h]

/-- Counted vector `ℓ_1` difference `∑ k, |u k - v k|` over a list of indices `ks`. -/
def opVecL1Diff {α : Type*} (u v : α → ℝ) : List α → OpVal ℝ
  | [] => pure 0
  | k :: ks => do
    let d ← opSub (u k) (v k)
    let ad ← opAbs d
    let rest ← opVecL1Diff u v ks
    opAdd ad rest

theorem opVecL1Diff_val {α : Type*} (u v : α → ℝ) (ks : List α) :
    (opVecL1Diff u v ks).val = (ks.map fun k ↦ |u k - v k|).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp [opVecL1Diff, ih, opAbs_val]

theorem opVecL1Diff_cost {α : Type*} (u v : α → ℝ) (ks : List α) :
    (opVecL1Diff u v ks).cost.adds ≤ 3 * ks.length ∧
    (opVecL1Diff u v ks).cost.muls = 0 ∧
    (opVecL1Diff u v ks).cost.cmps = ks.length ∧
    (opVecL1Diff u v ks).cost.divs = 0 := by
  induction ks with
  | nil => simp [opVecL1Diff]
  | cons k ks ih =>
    simp only [opVecL1Diff, opVal_bind_cost, List.length_cons, opCounts_add_adds,
      opCounts_add_muls, opCounts_add_cmps, opCounts_add_divs, opSub_val, opSub_cost, opAdd_cost]
    have habs := opAbs_cost_le (u k - v k)
    refine ⟨by omega, by omega, by omega, by omega⟩

/-- Counted row shift `[C i j + mu j]` along `js : List κ` (`1` addition per entry). -/
def opShiftRow {ι κ : Type*} (C : Matrix ι κ ℝ) (mu : κ → ℝ) (i : ι) :
    List κ → OpVal (List ℝ)
  | [] => pure []
  | j :: js => do
    let v ← opAdd (C i j) (mu j)
    let vs ← opShiftRow C mu i js
    pure (v :: vs)

theorem opShiftRow_val {ι κ : Type*} (C : Matrix ι κ ℝ) (mu : κ → ℝ) (i : ι) (js : List κ) :
    (opShiftRow C mu i js).val = js.map fun j ↦ C i j + mu j := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [opShiftRow, ih]

theorem opShiftRow_cost {ι κ : Type*} (C : Matrix ι κ ℝ) (mu : κ → ℝ) (i : ι) (js : List κ) :
    (opShiftRow C mu i js).cost = ⟨js.length, 0, 0, 0⟩ := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [opShiftRow, opVal_bind_cost, opVal_pure_cost, ih, opAdd_cost, List.length_cons]
    ext <;> simp; omega

/-- Counted column shift `[C i j + lam i]` along `is : List ι` (`1` addition per entry). -/
def opShiftCol {ι κ : Type*} (C : Matrix ι κ ℝ) (lam : ι → ℝ) (j : κ) :
    List ι → OpVal (List ℝ)
  | [] => pure []
  | i :: is => do
    let v ← opAdd (C i j) (lam i)
    let vs ← opShiftCol C lam j is
    pure (v :: vs)

theorem opShiftCol_val {ι κ : Type*} (C : Matrix ι κ ℝ) (lam : ι → ℝ) (j : κ) (is : List ι) :
    (opShiftCol C lam j is).val = is.map fun i ↦ C i j + lam i := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [opShiftCol, ih]

theorem opShiftCol_cost {ι κ : Type*} (C : Matrix ι κ ℝ) (lam : ι → ℝ) (j : κ) (is : List ι) :
    (opShiftCol C lam j is).cost = ⟨is.length, 0, 0, 0⟩ := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [opShiftCol, opVal_bind_cost, opVal_pure_cost, ih, opAdd_cost, List.length_cons]
    ext <;> simp; omega

private def opLiftU.{u, v} {α : Type u} (m : OpVal.{u} α) : OpVal.{max u v} (ULift.{v} α) :=
  ⟨ULift.up m.val, m.cost⟩

@[simp] private theorem opLiftU_val.{u, v} {α : Type u} (m : OpVal.{u} α) :
    (opLiftU.{u, v} m).val = ULift.up m.val := rfl

@[simp] private theorem opLiftU_cost.{u, v} {α : Type u} (m : OpVal.{u} α) :
    (opLiftU.{u, v} m).cost = m.cost := rfl

/-- Counted `λ`-update across `is : List ι` using `fastOrderStatRoot`. -/
def fastSinkhornUpdateLamList {ι κ : Type*} [Fintype κ] (C : Matrix ι κ ℝ) (γ : ℝ)
    (a : ι → ℝ) (mu : κ → ℝ) : List ι → OpVal (List (ι × ℝ))
  | [] => pure []
  | i :: is => do
    let r ← opLiftU (do
      let xs ← opShiftRow C mu i Finset.univ.toList
      let t ← opMul γ (a i)
      fastOrderStatRoot xs t)
    let rest ← fastSinkhornUpdateLamList C γ a mu is
    pure ((i, r.down) :: rest)

theorem fastSinkhornUpdateLamList_val {ι κ : Type*} [Fintype κ] [Nonempty κ]
    (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (mu : κ → ℝ) (is : List ι) :
    (fastSinkhornUpdateLamList C γ a mu is).val =
      is.map fun i ↦ (i, sinkhornUpdateLam C γ a mu i) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have hne : ((Finset.univ : Finset κ).toList.map fun j ↦ C i j + mu j) ≠ [] := by
      simp [Finset.univ_nonempty.ne_empty]
    simp [fastSinkhornUpdateLamList, opVal_bind_val, opVal_pure_val, opLiftU_val, ih,
      opShiftRow_val, fastOrderStatRoot_val_eq _ hne (mul_nonneg hγ.le (ha i)),
      sinkhornUpdateLam]

theorem fastSinkhornUpdateLamList_cost {ι κ : Type*} [Fintype κ] (C : Matrix ι κ ℝ) {γ : ℝ}
    (hγ : 0 < γ) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (mu : κ → ℝ) (is : List ι) :
    let m := Fintype.card κ
    (fastSinkhornUpdateLamList C γ a mu is).cost.adds ≤ is.length * (7 * m + 3) ∧
    (fastSinkhornUpdateLamList C γ a mu is).cost.muls ≤ is.length * (2 * m + 2) ∧
    (fastSinkhornUpdateLamList C γ a mu is).cost.cmps ≤ is.length * (410 * m + 2) ∧
    (fastSinkhornUpdateLamList C γ a mu is).cost.divs ≤ is.length := by
  induction is with
  | nil => simp [fastSinkhornUpdateLamList]
  | cons i is ih =>
    simp only [fastSinkhornUpdateLamList, opVal_bind_cost, opVal_pure_cost, opLiftU_cost,
      List.length_cons, opCounts_zero_adds, opCounts_zero_muls, opCounts_zero_cmps,
      opCounts_zero_divs, opCounts_add_adds, opCounts_add_muls, opCounts_add_cmps,
      opCounts_add_divs, opMul_val, opMul_cost]
    have hsh := opShiftRow_cost C mu i (Finset.univ : Finset κ).toList
    have hlen : ((Finset.univ : Finset κ).toList.map fun j ↦ C i j + mu j).length =
        Fintype.card κ := by simp
    have hbr := cost_fastOrderStatRoot ((Finset.univ : Finset κ).toList.map fun j ↦ C i j + mu j)
      (mul_nonneg hγ.le (ha i))
    rw [hlen] at hbr
    rw [opShiftRow_val, hsh]
    simp only [Finset.length_toList, Finset.card_univ] at *
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by omega⟩

/-- Counted `μ`-update across `js : List κ` using `fastOrderStatRoot`. -/
def fastSinkhornUpdateMuList {ι κ : Type*} [Fintype ι] (C : Matrix ι κ ℝ) (γ : ℝ)
    (b : κ → ℝ) (lam : ι → ℝ) : List κ → OpVal (List (κ × ℝ))
  | [] => pure []
  | j :: js => do
    let r ← opLiftU (do
      let xs ← opShiftCol C lam j Finset.univ.toList
      let t ← opMul γ (b j)
      fastOrderStatRoot xs t)
    let rest ← fastSinkhornUpdateMuList C γ b lam js
    pure ((j, r.down) :: rest)

theorem fastSinkhornUpdateMuList_val {ι κ : Type*} [Fintype ι] [Nonempty ι]
    (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ) {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j)
    (lam : ι → ℝ) (js : List κ) :
    (fastSinkhornUpdateMuList C γ b lam js).val =
      js.map fun j ↦ (j, sinkhornUpdateMu C γ b lam j) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have hne : ((Finset.univ : Finset ι).toList.map fun i ↦ C i j + lam i) ≠ [] := by
      simp [Finset.univ_nonempty.ne_empty]
    simp [fastSinkhornUpdateMuList, opVal_bind_val, opVal_pure_val, opLiftU_val, ih,
      opShiftCol_val, fastOrderStatRoot_val_eq _ hne (mul_nonneg hγ.le (hb j)),
      sinkhornUpdateMu]

theorem fastSinkhornUpdateMuList_cost {ι κ : Type*} [Fintype ι] (C : Matrix ι κ ℝ) {γ : ℝ}
    (hγ : 0 < γ) {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j) (lam : ι → ℝ) (js : List κ) :
    let n := Fintype.card ι
    (fastSinkhornUpdateMuList C γ b lam js).cost.adds ≤ js.length * (7 * n + 3) ∧
    (fastSinkhornUpdateMuList C γ b lam js).cost.muls ≤ js.length * (2 * n + 2) ∧
    (fastSinkhornUpdateMuList C γ b lam js).cost.cmps ≤ js.length * (410 * n + 2) ∧
    (fastSinkhornUpdateMuList C γ b lam js).cost.divs ≤ js.length := by
  induction js with
  | nil => simp [fastSinkhornUpdateMuList]
  | cons j js ih =>
    simp only [fastSinkhornUpdateMuList, opVal_bind_cost, opVal_pure_cost, opLiftU_cost,
      List.length_cons, opCounts_zero_adds, opCounts_zero_muls, opCounts_zero_cmps,
      opCounts_zero_divs, opCounts_add_adds, opCounts_add_muls, opCounts_add_cmps,
      opCounts_add_divs, opMul_val, opMul_cost]
    have hsh := opShiftCol_cost C lam j (Finset.univ : Finset ι).toList
    have hlen : ((Finset.univ : Finset ι).toList.map fun i ↦ C i j + lam i).length =
        Fintype.card ι := by simp
    have hbr := cost_fastOrderStatRoot ((Finset.univ : Finset ι).toList.map fun i ↦ C i j + lam i)
      (mul_nonneg hγ.le (hb j))
    rw [hlen] at hbr
    rw [opShiftCol_val, hsh]
    simp only [Finset.length_toList, Finset.card_univ] at *
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by omega⟩

/-- Counted row entries `x_{ij} = [-c_{ij} - λ_i - μ_j]_+ * invγ` for one row `i` across `js`,
returning the entry list and the row sum `∑ j, x_{ij}`. -/
def opPrimalRow {ι κ : Type*} (C : Matrix ι κ ℝ) (invγ : ℝ) (lam : ι → ℝ) (mu : κ → ℝ)
    (i : ι) : List κ → OpVal (List (κ × ℝ) × ℝ)
  | [] => pure ([], 0)
  | j :: js => do
    let r ← opLiftU (do
      let s1 ← opNeg (C i j)
      let s2 ← opSub s1 (lam i)
      let s3 ← opSub s2 (mu j)
      let p ← opMaxZero s3
      opMul p invγ)
    let pr : List (κ × ℝ) × ℝ ← opPrimalRow C invγ lam mu i js
    let rsum' ← opLiftU (opAdd r.down pr.2)
    pure ((j, r.down) :: pr.1, rsum'.down)

theorem opPrimalRow_val {ι κ : Type*} (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (lam : ι → ℝ) (mu : κ → ℝ) (i : ι) (js : List κ) :
    (opPrimalRow C (1 / γ) lam mu i js).val =
      (js.map fun j ↦ (j, primalFromDual C γ lam mu i j),
       (js.map fun j ↦ primalFromDual C γ lam mu i j).sum) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [one_div] at ih
    have hx : max 0 (-C i j - lam i - mu j) * γ⁻¹ = primalFromDual C γ lam mu i j := by
      rw [primalFromDual_apply hγ]; ring
    simp [opPrimalRow, ih, opMaxZero_val, hx]

theorem opPrimalRow_cost {ι κ : Type*} (C : Matrix ι κ ℝ) (invγ : ℝ) (lam : ι → ℝ) (mu : κ → ℝ)
    (i : ι) (js : List κ) :
    (opPrimalRow C invγ lam mu i js).cost =
      ⟨4 * js.length, js.length, js.length, 0⟩ := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [opPrimalRow, opVal_bind_cost, opLiftU_cost, ih, opNeg_cost, opSub_cost,
      opMaxZero_cost, opMul_cost, opAdd_cost, List.length_cons]
    ext <;> simp <;> omega

/-- Counted primal plan construction and row/column marginal accumulation across `is : List ι`:
uses `1` division (`1 / γ`) upfront, `O(n m)` additions, multiplications, and comparisons, and
zero built-ins. -/
def opPrimalAndMarginals.{u, v} {ι : Type u} {κ : Type v} [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (C : Matrix ι κ ℝ) (invγ : ℝ) (lam : ι → ℝ) (mu : κ → ℝ) :
    List ι → OpVal.{max u v} (List (ι × List (κ × ℝ)) × (ι → ℝ) × (κ → ℝ))
  | [] => pure ([], fun _ ↦ 0, fun _ ↦ 0)
  | i :: is => do
    let pRow ← opLiftU.{v, u} (opPrimalRow C invγ lam mu i Finset.univ.toList)
    let pRest ← opPrimalAndMarginals C invγ lam mu is
    let csums' ← opLiftU.{v, u} ((Finset.univ.toList).foldlM
      (fun (acc : κ → ℝ) (j : κ) ↦ do
        let v ← opLiftU (opAdd (acc j) ((pRow.down.1.lookup j).getD 0))
        pure fun j' ↦ if j' = j then v.down else acc j')
      pRest.2.2)
    pure ((i, pRow.down.1) :: pRest.1,
      (fun i' ↦ if i' = i then pRow.down.2 else pRest.2.1 i'), csums'.down)

private lemma foldlM_add_lookup {κ : Type*} [DecidableEq κ] (row : List (κ × ℝ)) :
    ∀ (js : List κ) (csums : κ → ℝ),
      (js.foldlM (fun (acc : κ → ℝ) (j : κ) ↦ do
          let v ← opLiftU (opAdd (acc j) ((row.lookup j).getD 0))
          pure fun j' ↦ if j' = j then v.down else acc j') csums).cost =
        ⟨js.length, 0, 0, 0⟩ := by
  intro js
  induction js with
  | nil => intro _; rfl
  | cons j js ih =>
    intro csums
    simp only [List.foldlM_cons, opVal_bind_cost, opVal_pure_cost, opLiftU_cost, List.length_cons]
    rw [ih]
    simp only [opAdd_cost]
    ext <;> simp; omega

theorem opPrimalAndMarginals_cost.{u, v} {ι : Type u} {κ : Type v} [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (C : Matrix ι κ ℝ) (invγ : ℝ) (lam : ι → ℝ) (mu : κ → ℝ) (is : List ι) :
    let m := Fintype.card κ
    (opPrimalAndMarginals C invγ lam mu is).cost =
      ⟨5 * is.length * m, is.length * m, is.length * m, 0⟩ := by
  intro m
  induction is with
  | nil => simp [opPrimalAndMarginals]; rfl
  | cons i is ih =>
    simp only [opPrimalAndMarginals, opVal_bind_cost, opVal_pure_cost, opLiftU_cost, ih,
      opPrimalRow_cost, foldlM_add_lookup, List.length_cons, Finset.length_toList,
      Finset.card_univ]
    ext <;> simp <;> ring

/-- **Complete counted iteration of Algorithm 1 (`fastSinkhornStep`)**: performs one alternating
dual update (`λ` on even `k`, `μ` on odd `k`), forms `X_{k+1} = X(λ_{k+1}, μ_{k+1})`, and
evaluates the `ℓ_1` stopping residual `‖X_{k+1} 1_m - a‖_1 + ‖X_{k+1}^T 1_n - b‖_1`. -/
def fastSinkhornStep.{u, v} {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (k : ℕ)
    (p : (ι → ℝ) × (κ → ℝ)) :
    OpVal.{max u v} ((ι → ℝ) × (κ → ℝ) × ℝ) := do
  let p' : (ι → ℝ) × (κ → ℝ) ← if Even k then do
      let lams ← opLiftU.{u, v} (fastSinkhornUpdateLamList C γ a p.2 Finset.univ.toList)
      pure (fun i ↦ (lams.down.lookup i).getD 0, p.2)
    else do
      let mus ← opLiftU.{v, u} (fastSinkhornUpdateMuList C γ b p.1 Finset.univ.toList)
      pure (p.1, fun j ↦ (mus.down.lookup j).getD 0)
  let invγ ← opLiftU (opDiv 1 γ)
  let res ← opPrimalAndMarginals C invγ.down p'.1 p'.2 Finset.univ.toList
  let err ← opLiftU (do
    let errRow ← opVecL1Diff res.2.1 a Finset.univ.toList
    let errCol ← opVecL1Diff res.2.2 b Finset.univ.toList
    opAdd errRow errCol)
  pure (p'.1, p'.2, err.down)

private lemma lookup_map_pair {α : Type*} [DecidableEq α] (f : α → ℝ) (x : α) :
    ∀ (xs : List α), x ∈ xs → ((xs.map fun y ↦ (y, f y)).lookup x).getD 0 = f x
  | [], hx => by simp at hx
  | y :: ys, hx => by
    simp only [List.map_cons, List.lookup_cons]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hbeq : (x == y) = false := beq_eq_false_iff_ne.2 hxy
      simp only [hbeq]
      exact lookup_map_pair f x ys ((List.mem_cons.1 hx).resolve_left hxy)

/-- **Exact value agreement of `fastSinkhornStep`**: its dual output equals `sinkhornStep`
identically on every coordinate. -/
theorem fastSinkhornStep_dual_eq.{u, v} {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] [DecidableEq ι] [DecidableEq κ]
    (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j) (k : ℕ) (p : (ι → ℝ) × (κ → ℝ)) :
    ((fastSinkhornStep C γ a b k p).val.1, (fastSinkhornStep C γ a b k p).val.2.1) =
      sinkhornStep C γ a b k p := by
  unfold fastSinkhornStep sinkhornStep
  by_cases hk : Even k
  · simp only [hk, ↓reduceIte, opVal_bind_val, opVal_pure_val, opLiftU_val,
      fastSinkhornUpdateLamList_val C hγ ha, Prod.mk.injEq]
    refine ⟨funext fun i ↦ ?_, trivial⟩
    exact lookup_map_pair (sinkhornUpdateLam C γ a p.2) i Finset.univ.toList
      (Finset.mem_toList.2 (Finset.mem_univ i))
  · simp only [hk, ↓reduceIte, opVal_bind_val, opVal_pure_val, opLiftU_val,
      fastSinkhornUpdateMuList_val C hγ hb, Prod.mk.injEq]
    refine ⟨trivial, funext fun j ↦ ?_⟩
    exact lookup_map_pair (sinkhornUpdateMu C γ b p.1) j Finset.univ.toList
      (Finset.mem_toList.2 (Finset.mem_univ j))

/-- **Proposition 1 (`main.tex:182-184`)**: one iteration of Algorithm 1 (`fastSinkhornStep`)
uses `O((n + m)^2)` arithmetic operations (`≤ 12 n m + 6 (n + m) + 1` additions/subtractions,
`≤ 3 n m + 2 (n + m)` multiplications, `≤ 411 n m + 3 (n + m)` comparisons), at most
`n + m + 1` divisions (`O(n + m)`), and zero built-in transcendental functions. -/
theorem cost_fastSinkhornStep {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j) (k : ℕ) (p : (ι → ℝ) × (κ → ℝ)) :
    let n := Fintype.card ι
    let m := Fintype.card κ
    (fastSinkhornStep C γ a b k p).cost.adds ≤ 12 * n * m + 6 * (n + m) + 1 ∧
    (fastSinkhornStep C γ a b k p).cost.muls ≤ 3 * n * m + 2 * (n + m) ∧
    (fastSinkhornStep C γ a b k p).cost.cmps ≤ 411 * n * m + 3 * (n + m) ∧
    (fastSinkhornStep C γ a b k p).cost.divs ≤ n + m + 1 := by
  intro n m
  unfold fastSinkhornStep
  by_cases hk : Even k
  · simp only [hk, ↓reduceIte, opVal_bind_cost, opVal_bind_val, opVal_pure_cost, opVal_pure_val,
      opLiftU_cost, opLiftU_val, opDiv_val, opDiv_cost, opAdd_cost, opPrimalAndMarginals_cost,
      Finset.length_toList, Finset.card_univ, opCounts_zero_adds, opCounts_zero_muls,
      opCounts_zero_cmps, opCounts_zero_divs, opCounts_add_adds, opCounts_add_muls,
      opCounts_add_cmps, opCounts_add_divs]
    have hlam := fastSinkhornUpdateLamList_cost C hγ ha p.2 (Finset.univ : Finset ι).toList
    have herr1 := opVecL1Diff_cost
      (opPrimalAndMarginals C (1 / γ)
        (fun i ↦ (((fastSinkhornUpdateLamList C γ a p.2 Finset.univ.toList).val).lookup i).getD 0)
        p.2 Finset.univ.toList).val.2.1 a (Finset.univ : Finset ι).toList
    have herr2 := opVecL1Diff_cost
      (opPrimalAndMarginals C (1 / γ)
        (fun i ↦ (((fastSinkhornUpdateLamList C γ a p.2 Finset.univ.toList).val).lookup i).getD 0)
        p.2 Finset.univ.toList).val.2.2 b (Finset.univ : Finset κ).toList
    simp only [Finset.length_toList, Finset.card_univ] at hlam herr1 herr2
    have hnm : n * m = m * n := Nat.mul_comm n m
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := hlam.1; have := herr1.1; have := herr2.1; nlinarith
    · have := hlam.2.1; have := herr1.2.1; have := herr2.2.1; nlinarith
    · have := hlam.2.2.1; have := herr1.2.2.1; have := herr2.2.2.1; nlinarith
    · have := hlam.2.2.2; have := herr1.2.2.2; have := herr2.2.2.2; omega
  · simp only [hk, ↓reduceIte, opVal_bind_cost, opVal_bind_val, opVal_pure_cost, opVal_pure_val,
      opLiftU_cost, opLiftU_val, opDiv_val, opDiv_cost, opAdd_cost, opPrimalAndMarginals_cost,
      Finset.length_toList, Finset.card_univ, opCounts_zero_adds, opCounts_zero_muls,
      opCounts_zero_cmps, opCounts_zero_divs, opCounts_add_adds, opCounts_add_muls,
      opCounts_add_cmps, opCounts_add_divs]
    have hmu := fastSinkhornUpdateMuList_cost C hγ hb p.1 (Finset.univ : Finset κ).toList
    have herr1 := opVecL1Diff_cost
      (opPrimalAndMarginals C (1 / γ) p.1
        (fun j ↦ (((fastSinkhornUpdateMuList C γ b p.1 Finset.univ.toList).val).lookup j).getD 0)
        Finset.univ.toList).val.2.1 a (Finset.univ : Finset ι).toList
    have herr2 := opVecL1Diff_cost
      (opPrimalAndMarginals C (1 / γ) p.1
        (fun j ↦ (((fastSinkhornUpdateMuList C γ b p.1 Finset.univ.toList).val).lookup j).getD 0)
        Finset.univ.toList).val.2.2 b (Finset.univ : Finset κ).toList
    simp only [Finset.length_toList, Finset.card_univ] at hmu herr1 herr2
    have hnm : n * m = m * n := Nat.mul_comm n m
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := hmu.1; have := herr1.1; have := herr2.1; nlinarith
    · have := hmu.2.1; have := herr1.2.1; have := herr2.2.1; nlinarith
    · have := hmu.2.2.1; have := herr1.2.2.1; have := herr2.2.2.1; nlinarith
    · have := hmu.2.2.2; have := herr1.2.2.2; have := herr2.2.2.2; omega

end ArithmeticComplexity

end Papers.arxiv_2307_00321
