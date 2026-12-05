module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thi Yen Ngoc, Vo Anh Khoa, "An
   explicit Fourier-Klibanov method for an age-dependent tumor growth model of Gompertz type",
   arXiv:2304.13177, https://arxiv.org/abs/2304.13177. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Explicit Characteristic Finite Difference Scheme and Norm Estimates

This module formalizes Section 2.3 and the discrete unrolling and norm-bound estimates of
Section 3 in Ngoc and Khoa (`arXiv:2304.13177`) on the canonical Mathlib carriers
`EuclideanSpace ℝ (Fin N)` (equipped with the Euclidean $2$-norm `‖X‖`) and
`Matrix (Fin N) (Fin N) ℝ` (equipped with the Frobenius norm `Matrix.Norms.Frobenius`):

1. **Characteristic finite difference discretization**: uniform time-age
   mesh $\Delta t = T / M$, characteristic directional difference identity along $t = a$,
   coefficient matrices $\mathbb{K}_j^i$, quadratic operators $\mathbb{G}_{m,j}^i$, and the
   explicit forward-Euler recurrence
   $S_N V_j^i = S_N V_{j-1}^{i-1} + \Delta t \mathbb{F}_{j-1}^{i-1}(V_{j-1}^{i-1})$.
2. **Characteristic unrolling representation**: exact
   summation formulas along the characteristics $i - j = \text{const}$ ($i \ge j$) and
   $j - i = \text{const}$ ($i < j$), together with the explicit $S_N^{-1}$ form.
3. **Euclidean $2$-norm and Frobenius norm bounds (`\label{3.7}`, lines 520–528)**: matrix-vector
   Frobenius submultiplicativity $\|A V\|_2 \le \|A\|_F \|V\|_2$, quadratic form estimates,
   nonlinear growth bound $\|\mathbb{F}_j^i(V)\|_2 \le P_j^i (\|V\|_2 + \|V\|_2^2)$, and local
   Lipschitz difference bound $\|\mathbb{F}_j^i(V) - \mathbb{F}_j^i(\tilde{V})\|_2 \le
   P_j^i (1 + 4C) \|V - \tilde{V}\|_2$ on the ball $\|V\|_2, \|\tilde{V}\|_2 \le 2C$.

## Main declarations

* `timeStep`, `timeGridPoint`, `ageGridCount`, `ageGridPoint`,
  `characteristic_difference_identity`: time-age characteristic grid and directional finite
  difference identity.
* `schemeLinearMatrix`, `schemeQuadMatrix`, `quadVec`, `schemeNonlinOp`,
  `IsCharacteristicSchemeSolution`: discrete coupled system.
* `characteristic_unroll_ge`, `characteristic_unroll_lt`, `characteristic_explicit_ge`,
  `characteristic_explicit_lt`: characteristic unrolling formulas.
* `norm_mulVec_le_frobenius`, `abs_dotProduct_le_norm`, `abs_quadForm_le_frobenius`,
  `norm_quadVec_le_frobenius`, `norm_schemeNonlinOp_le`, `quadForm_sub_eq`,
  `norm_schemeNonlinOp_sub_le`: Euclidean $2$-norm and Frobenius norm estimates.

## Source correspondence

* `prob.tex`, Section 2.3 (lines 343–380).
* `prob.tex`, Section 3 (`\label{eq:3.1}`, lines 520–528).
-/

@[expose] public section

open Real Finset Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2304_13177

/-! ### Time-age characteristic mesh and difference operators -/

section CharacteristicGrid

/-- Time increment $\Delta t = T / M$ (`prob.tex`, line 343). -/
noncomputable def timeStep (T : ℝ) (M : ℕ) : ℝ := T / M

/-- Time mesh point $t_i = i \Delta t$ (`prob.tex`, line 344). -/
noncomputable def timeGridPoint (T : ℝ) (M i : ℕ) : ℝ := i * timeStep T M

/-- Number of age grid points $K = \lfloor a_\dagger / \Delta t + 1 \rfloor$
(`prob.tex`, line 345). -/
noncomputable def ageGridCount (aDag dt : ℝ) : ℕ := Int.toNat ⌊aDag / dt + 1⌋

/-- Age mesh point $a_j = j \Delta t$ (`prob.tex`, line 348). -/
noncomputable def ageGridPoint (T : ℝ) (M j : ℕ) : ℝ := j * timeStep T M

/-- Characteristic directional finite difference identity along $t = a$ (`prob.tex`, line 354):
$\frac{v_{n,j}^i - v_{n,j}^{i-1}}{\Delta t} + \frac{v_{n,j}^{i-1} - v_{n,j-1}^{i-1}}{\Delta t} =
\frac{v_{n,j}^i - v_{n,j-1}^{i-1}}{\Delta t}$. -/
theorem characteristic_difference_identity (v_ij v_prev_t v_prev_ta dt : ℝ) :
    (v_ij - v_prev_t) / dt + (v_prev_t - v_prev_ta) / dt = (v_ij - v_prev_ta) / dt := by
  ring

/-- Linear coefficient matrix $\mathbb{K}_j^i = (\mu_j - \rho_{\mathrm{eff}}) S_N + D_j^i \kappa$
(`prob.tex`, line 365). -/
noncomputable def schemeLinearMatrix {N : ℕ} (S κMat : Matrix (Fin N) (Fin N) ℝ)
    (μj ρ_eff Dij : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (μj - ρ_eff) • S + Dij • κMat

/-- Quadratic coefficient matrix $\mathbb{G}_{m,j}^i = 2 D_j^i \Pi_j \varsigma_m$
(`prob.tex`, line 367). -/
noncomputable def schemeQuadMatrix {N : ℕ} (ςTensor : Fin N → Matrix (Fin N) (Fin N) ℝ)
    (Dij Pij : ℝ) (m : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  (2 * Dij * Pij) • ςTensor m

/-- Quadratic vector operator $(V^T G_1 V, \dots, V^T G_N V)^T \in \mathbb{R}^N$. -/
noncomputable def quadVec {N : ℕ} (G : Fin N → Matrix (Fin N) (Fin N) ℝ)
    (V : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun m ↦ dotProduct V.ofLp ((G m).mulVec V.ofLp)

lemma quadVec_def {N : ℕ} (G : Fin N → Matrix (Fin N) (Fin N) ℝ)
    (V : EuclideanSpace ℝ (Fin N)) :
    quadVec G V = WithLp.toLp 2 fun m ↦ dotProduct V.ofLp ((G m).mulVec V.ofLp) := rfl

@[simp]
lemma quadVec_apply {N : ℕ} (G : Fin N → Matrix (Fin N) (Fin N) ℝ)
    (V : EuclideanSpace ℝ (Fin N)) (m : Fin N) :
    (quadVec G V).ofLp m = dotProduct V.ofLp ((G m).mulVec V.ofLp) := rfl

/-- Nonlinear step operator $\mathbb{F}_j^i(V) = \mathbb{K}_j^i V +
(V^T \mathbb{G}_{m,j}^i V)_{m=1}^N$ (`prob.tex`, line 409). -/
noncomputable def schemeNonlinOp {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (G : Fin N → Matrix (Fin N) (Fin N) ℝ) (V : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (K.mulVec V.ofLp) + quadVec G V

lemma schemeNonlinOp_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (G : Fin N → Matrix (Fin N) (Fin N) ℝ) (V : EuclideanSpace ℝ (Fin N)) :
    schemeNonlinOp K G V = WithLp.toLp 2 (K.mulVec V.ofLp) + quadVec G V := rfl

@[simp]
lemma schemeNonlinOp_apply {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (G : Fin N → Matrix (Fin N) (Fin N) ℝ) (V : EuclideanSpace ℝ (Fin N)) (m : Fin N) :
    (schemeNonlinOp K G V).ofLp m = (K.mulVec V.ofLp) m + (quadVec G V).ofLp m := rfl

/-- Explicit forward-Euler characteristic recurrence (`\label{discrete}`, line 370):
$S_N V_j^i = S_N V_{j-1}^{i-1} + \Delta t \mathbb{F}_{j-1}^{i-1}(V_{j-1}^{i-1})$ for all
$i, j \ge 0$ (indexed with $0$-based step $(i+1, j+1)$ from $(i, j)$). -/
def IsCharacteristicSchemeSolution {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (dt : ℝ)
    (K : ℕ → ℕ → Matrix (Fin N) (Fin N) ℝ)
    (G : ℕ → ℕ → Fin N → Matrix (Fin N) (Fin N) ℝ)
    (V : ℕ → ℕ → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ i j : ℕ,
    WithLp.toLp 2 (S.mulVec (V (i + 1) (j + 1)).ofLp) =
      WithLp.toLp 2 (S.mulVec (V i j).ofLp) + dt • schemeNonlinOp (K i j) (G i j) (V i j)

/-! ### Unrolling along characteristics -/

/-- Characteristic unrolling for $i \ge j$ (`\label{compact}`, line 402):
$S_N V_j^i = S_N V_0^{i-j} + \Delta t \sum_{r=0}^{j-1} \mathbb{F}_r^{r+i-j}(V_r^{r+i-j})$. -/
theorem characteristic_unroll_ge {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} {dt : ℝ}
    {K : ℕ → ℕ → Matrix (Fin N) (Fin N) ℝ}
    {G : ℕ → ℕ → Fin N → Matrix (Fin N) (Fin N) ℝ}
    {V : ℕ → ℕ → EuclideanSpace ℝ (Fin N)}
    (hsol : IsCharacteristicSchemeSolution S dt K G V) :
    ∀ j i : ℕ, j ≤ i →
      WithLp.toLp 2 (S.mulVec (V i j).ofLp) =
        WithLp.toLp 2 (S.mulVec (V (i - j) 0).ofLp) +
          dt • ∑ r ∈ Finset.range j,
            schemeNonlinOp (K (r + (i - j)) r) (G (r + (i - j)) r) (V (r + (i - j)) r)
  | 0, i, _ => by simp
  | j + 1, 0, hle => by omega
  | j + 1, i + 1, hle => by
    have hij : j ≤ i := Nat.succ_le_succ_iff.mp hle
    have hdiff : (i + 1) - (j + 1) = i - j := Nat.succ_sub_succ i j
    rw [hsol i j, characteristic_unroll_ge hsol j i hij, hdiff, Finset.sum_range_succ, smul_add,
      add_assoc]
    have hidx : j + (i - j) = i := Nat.add_sub_of_le hij
    rw [hidx]

/-- Characteristic unrolling for $i < j$ (`\label{compact}`, line 403):
$S_N V_j^i = S_N V_{j-i}^0 + \Delta t \sum_{r=0}^{i-1} \mathbb{F}_{r+j-i}^r(V_{r+j-i}^r)$. -/
theorem characteristic_unroll_lt {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} {dt : ℝ}
    {K : ℕ → ℕ → Matrix (Fin N) (Fin N) ℝ}
    {G : ℕ → ℕ → Fin N → Matrix (Fin N) (Fin N) ℝ}
    {V : ℕ → ℕ → EuclideanSpace ℝ (Fin N)}
    (hsol : IsCharacteristicSchemeSolution S dt K G V) :
    ∀ i j : ℕ, i < j →
      WithLp.toLp 2 (S.mulVec (V i j).ofLp) =
        WithLp.toLp 2 (S.mulVec (V 0 (j - i)).ofLp) +
          dt • ∑ r ∈ Finset.range i,
            schemeNonlinOp (K r (r + (j - i))) (G r (r + (j - i))) (V r (r + (j - i)))
  | 0, j, _ => by simp
  | i + 1, 0, hlt => by omega
  | i + 1, j + 1, hlt => by
    have hij : i < j := Nat.succ_lt_succ_iff.mp hlt
    have hdiff : (j + 1) - (i + 1) = j - i := Nat.succ_sub_succ j i
    rw [hsol i j, characteristic_unroll_lt hsol i j hij, hdiff, Finset.sum_range_succ, smul_add,
      add_assoc]
    have hidx : i + (j - i) = j := Nat.add_sub_of_le (Nat.le_of_lt hij)
    rw [hidx]

private lemma inv_mulVec_toLp {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : IsUnit S)
    (X : EuclideanSpace ℝ (Fin N)) :
    WithLp.toLp 2 (S⁻¹.mulVec (WithLp.toLp 2 (S.mulVec X.ofLp)).ofLp) = X := by
  ext m
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det (A := S)).mp hS
  simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet]

private lemma inv_mulVec_add_smul {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (dt : ℝ)
    (X Y : EuclideanSpace ℝ (Fin N)) :
    WithLp.toLp 2 (S⁻¹.mulVec (X + dt • Y).ofLp) =
      WithLp.toLp 2 (S⁻¹.mulVec X.ofLp) + dt • WithLp.toLp 2 (S⁻¹.mulVec Y.ofLp) := by
  ext m
  simp [Matrix.mulVec_add, Matrix.mulVec_smul]

/-- Explicit $S_N^{-1}$ characteristic representation for $i \ge j$
(`\label{compact2}`, line 421). -/
theorem characteristic_explicit_ge {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : IsUnit S) {dt : ℝ}
    {K : ℕ → ℕ → Matrix (Fin N) (Fin N) ℝ}
    {G : ℕ → ℕ → Fin N → Matrix (Fin N) (Fin N) ℝ}
    {V : ℕ → ℕ → EuclideanSpace ℝ (Fin N)}
    (hsol : IsCharacteristicSchemeSolution S dt K G V) {i j : ℕ} (hij : j ≤ i) :
    V i j = V (i - j) 0 +
      dt • WithLp.toLp 2 (S⁻¹.mulVec (∑ r ∈ Finset.range j,
        schemeNonlinOp (K (r + (i - j)) r) (G (r + (i - j)) r) (V (r + (i - j)) r)).ofLp) := by
  have hunroll := congr_arg (fun Z : EuclideanSpace ℝ (Fin N) ↦
    WithLp.toLp 2 (S⁻¹.mulVec Z.ofLp)) (characteristic_unroll_ge hsol j i hij)
  dsimp only at hunroll
  rw [inv_mulVec_toLp hS, inv_mulVec_add_smul, inv_mulVec_toLp hS] at hunroll
  exact hunroll

/-- Explicit $S_N^{-1}$ characteristic representation for $i < j$
(`\label{compact2}`, line 422). -/
theorem characteristic_explicit_lt {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : IsUnit S) {dt : ℝ}
    {K : ℕ → ℕ → Matrix (Fin N) (Fin N) ℝ}
    {G : ℕ → ℕ → Fin N → Matrix (Fin N) (Fin N) ℝ}
    {V : ℕ → ℕ → EuclideanSpace ℝ (Fin N)}
    (hsol : IsCharacteristicSchemeSolution S dt K G V) {i j : ℕ} (hij : i < j) :
    V i j = V 0 (j - i) +
      dt • WithLp.toLp 2 (S⁻¹.mulVec (∑ r ∈ Finset.range i,
        schemeNonlinOp (K r (r + (j - i))) (G r (r + (j - i))) (V r (r + (j - i)))).ofLp) := by
  have hunroll := congr_arg (fun Z : EuclideanSpace ℝ (Fin N) ↦
    WithLp.toLp 2 (S⁻¹.mulVec Z.ofLp)) (characteristic_unroll_lt hsol i j hij)
  dsimp only at hunroll
  rw [inv_mulVec_toLp hS, inv_mulVec_add_smul, inv_mulVec_toLp hS] at hunroll
  exact hunroll

end CharacteristicGrid

/-! ### Euclidean $2$-norm and Frobenius norm bounds -/

section NormBounds

/-- Frobenius matrix-vector inequality: $\|A V\|_2 \le \|A\|_F \|V\|_2$. -/
theorem norm_mulVec_le_frobenius {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (V : EuclideanSpace ℝ (Fin N)) :
    ‖WithLp.toLp 2 (A.mulVec V.ofLp)‖ ≤ ‖A‖ * ‖V‖ := by
  have hcol : replicateCol (Fin 1) (A.mulVec V.ofLp) = A * replicateCol (Fin 1) V.ofLp := by
    ext i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  calc ‖WithLp.toLp 2 (A.mulVec V.ofLp)‖
    _ = ‖replicateCol (Fin 1) (A.mulVec V.ofLp)‖ :=
        (Matrix.frobenius_norm_replicateCol (ι := Fin 1) (A.mulVec V.ofLp)).symm
    _ = ‖A * replicateCol (Fin 1) V.ofLp‖ := by rw [hcol]
    _ ≤ ‖A‖ * ‖replicateCol (Fin 1) V.ofLp‖ := Matrix.frobenius_norm_mul A _
    _ = ‖A‖ * ‖V‖ := by
        congr 1
        exact Matrix.frobenius_norm_replicateCol (ι := Fin 1) V.ofLp

/-- Cauchy–Schwarz bound for the Euclidean dot product:
$|V \cdot W| \le \|V\|_2 \|W\|_2$. -/
theorem abs_dotProduct_le_norm {N : ℕ} (V W : EuclideanSpace ℝ (Fin N)) :
    |dotProduct V.ofLp W.ofLp| ≤ ‖V‖ * ‖W‖ := by
  have hinner : inner ℝ V W = dotProduct V.ofLp W.ofLp := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [← hinner]
  exact abs_real_inner_le_norm V W

/-- Bilinear Frobenius bound: $|U^T G W| \le \|G\|_F \|U\|_2 \|W\|_2$. -/
theorem abs_bilin_le_frobenius {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (U W : EuclideanSpace ℝ (Fin N)) :
    |dotProduct U.ofLp (G.mulVec W.ofLp)| ≤ ‖G‖ * ‖U‖ * ‖W‖ := by
  calc |dotProduct U.ofLp (G.mulVec W.ofLp)|
    _ = |dotProduct U.ofLp (WithLp.toLp 2 (G.mulVec W.ofLp)).ofLp| := rfl
    _ ≤ ‖U‖ * ‖WithLp.toLp 2 (G.mulVec W.ofLp)‖ := abs_dotProduct_le_norm U _
    _ ≤ ‖U‖ * (‖G‖ * ‖W‖) := by
        gcongr
        exact norm_mulVec_le_frobenius G W
    _ = ‖G‖ * ‖U‖ * ‖W‖ := by ring

/-- Quadratic form bound: $|V^T G V| \le \|G\|_F \|V\|_2^2$. -/
theorem abs_quadForm_le_frobenius {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (V : EuclideanSpace ℝ (Fin N)) :
    |dotProduct V.ofLp (G.mulVec V.ofLp)| ≤ ‖G‖ * ‖V‖ ^ 2 := by
  calc |dotProduct V.ofLp (G.mulVec V.ofLp)|
    _ ≤ ‖G‖ * ‖V‖ * ‖V‖ := abs_bilin_le_frobenius G V V
    _ = ‖G‖ * ‖V‖ ^ 2 := by ring

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    simp only [Finset.sum_insert hx]
    have hx0 : 0 ≤ a x := ha x (Finset.mem_insert_self x t)
    have ht0 : 0 ≤ ∑ i ∈ t, a i := Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Euclidean $2$-norm is bounded by the $\ell^1$-sum of component magnitudes:
$\|Y\|_2 \le \sum_{m=1}^N |Y_m|$. -/
lemma norm_toLp_le_sum_abs {N : ℕ} (y : Fin N → ℝ) :
    ‖WithLp.toLp 2 y‖ ≤ ∑ m : Fin N, |y m| := by
  rw [PiLp.norm_eq_of_L2]
  rw [Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun m _ ↦ abs_nonneg _, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  calc ∑ m : Fin N, y m ^ 2
    _ = ∑ m : Fin N, |y m| ^ 2 := Finset.sum_congr rfl fun m _ ↦ (sq_abs (y m)).symm
    _ ≤ (∑ m : Fin N, |y m|) ^ 2 := sum_sq_le_sq_sum_nonneg Finset.univ _ fun m _ ↦ abs_nonneg _

/-- Quadratic vector bound (`\label{3.7}`, line 452):
$\|(V^T \mathbb{G}_m V)_{m=1}^N\|_2 \le
(\sum_{m=1}^N \|\mathbb{G}_m\|_F) \|V\|_2^2$. -/
theorem norm_quadVec_le_frobenius {N : ℕ} (G : Fin N → Matrix (Fin N) (Fin N) ℝ)
    (V : EuclideanSpace ℝ (Fin N)) :
    ‖quadVec G V‖ ≤ (∑ m : Fin N, ‖G m‖) * ‖V‖ ^ 2 := by
  calc ‖quadVec G V‖
    _ ≤ ∑ m : Fin N, |dotProduct V.ofLp ((G m).mulVec V.ofLp)| := norm_toLp_le_sum_abs _
    _ ≤ ∑ m : Fin N, ‖G m‖ * ‖V‖ ^ 2 :=
        Finset.sum_le_sum fun m _ ↦ abs_quadForm_le_frobenius (G m) V
    _ = (∑ m : Fin N, ‖G m‖) * ‖V‖ ^ 2 := by rw [Finset.sum_mul]

/-- Nonlinear operator growth bound (`\label{3.7}`, line 458):
if $\|\mathbb{K}\|_F + \sum_{m=1}^N \|\mathbb{G}_m\|_F \le P$, then
$\|\mathbb{F}(V)\|_2 \le P (\|V\|_2 + \|V\|_2^2)$. -/
theorem norm_schemeNonlinOp_le {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    {G : Fin N → Matrix (Fin N) (Fin N) ℝ} {P : ℝ}
    (hP : ‖K‖ + ∑ m : Fin N, ‖G m‖ ≤ P) (V : EuclideanSpace ℝ (Fin N)) :
    ‖schemeNonlinOp K G V‖ ≤ P * (‖V‖ + ‖V‖ ^ 2) := by
  have h1 : ‖schemeNonlinOp K G V‖ ≤ ‖K‖ * ‖V‖ + (∑ m : Fin N, ‖G m‖) * ‖V‖ ^ 2 := by
    calc ‖schemeNonlinOp K G V‖
      _ ≤ ‖WithLp.toLp 2 (K.mulVec V.ofLp)‖ + ‖quadVec G V‖ := norm_add_le _ _
      _ ≤ ‖K‖ * ‖V‖ + (∑ m : Fin N, ‖G m‖) * ‖V‖ ^ 2 :=
          add_le_add (norm_mulVec_le_frobenius K V) (norm_quadVec_le_frobenius G V)
  have hK_le : ‖K‖ ≤ P := by
    have hsum_nn : 0 ≤ ∑ m : Fin N, ‖G m‖ := Finset.sum_nonneg fun m _ ↦ norm_nonneg _
    linarith
  have hG_le : ∑ m : Fin N, ‖G m‖ ≤ P := by
    have hK_nn : 0 ≤ ‖K‖ := norm_nonneg _
    linarith
  calc ‖schemeNonlinOp K G V‖
    _ ≤ ‖K‖ * ‖V‖ + (∑ m : Fin N, ‖G m‖) * ‖V‖ ^ 2 := h1
    _ ≤ P * ‖V‖ + P * ‖V‖ ^ 2 := by gcongr
    _ = P * (‖V‖ + ‖V‖ ^ 2) := by ring

/-- Quadratic form difference identity (`prob.tex`, line 521):
$V^T G_m V - \tilde{V}^T G_m \tilde{V} =
V^T G_m (V - \tilde{V}) + (V - \tilde{V})^T G_m \tilde{V}$. -/
theorem quadForm_sub_eq {N : ℕ} (Gm : Matrix (Fin N) (Fin N) ℝ)
    (V W : EuclideanSpace ℝ (Fin N)) :
    dotProduct V.ofLp (Gm.mulVec V.ofLp) - dotProduct W.ofLp (Gm.mulVec W.ofLp) =
      dotProduct V.ofLp (Gm.mulVec (V - W).ofLp) +
        dotProduct (V - W).ofLp (Gm.mulVec W.ofLp) := by
  simp [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]

/-- Quadratic vector difference bound (`prob.tex`, line 526):
$\|\mathbb{G}(V) - \mathbb{G}(\tilde{V})\|_2 \le
(\sum_{m=1}^N \|\mathbb{G}_m\|_F) (\|V\|_2 + \|\tilde{V}\|_2) \|V - \tilde{V}\|_2$. -/
theorem norm_quadVec_sub_le {N : ℕ} (G : Fin N → Matrix (Fin N) (Fin N) ℝ)
    (V W : EuclideanSpace ℝ (Fin N)) :
    ‖quadVec G V - quadVec G W‖ ≤
      (∑ m : Fin N, ‖G m‖) * (‖V‖ + ‖W‖) * ‖V - W‖ := by
  have hcomp : quadVec G V - quadVec G W =
      WithLp.toLp 2 fun m ↦
        dotProduct V.ofLp ((G m).mulVec V.ofLp) - dotProduct W.ofLp ((G m).mulVec W.ofLp) := by
    ext m
    rfl
  rw [hcomp]
  refine (norm_toLp_le_sum_abs _).trans ?_
  calc ∑ m : Fin N, |dotProduct V.ofLp ((G m).mulVec V.ofLp) -
        dotProduct W.ofLp ((G m).mulVec W.ofLp)|
    _ ≤ ∑ m : Fin N, ‖G m‖ * (‖V‖ + ‖W‖) * ‖V - W‖ := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [quadForm_sub_eq]
        have h1 := abs_bilin_le_frobenius (G m) V (V - W)
        have h2 := abs_bilin_le_frobenius (G m) (V - W) W
        calc |dotProduct V.ofLp ((G m).mulVec (V - W).ofLp) +
              dotProduct (V - W).ofLp ((G m).mulVec W.ofLp)|
          _ ≤ |dotProduct V.ofLp ((G m).mulVec (V - W).ofLp)| +
                |dotProduct (V - W).ofLp ((G m).mulVec W.ofLp)| := abs_add_le _ _
          _ ≤ ‖G m‖ * ‖V‖ * ‖V - W‖ + ‖G m‖ * ‖V - W‖ * ‖W‖ := add_le_add h1 h2
          _ = ‖G m‖ * (‖V‖ + ‖W‖) * ‖V - W‖ := by ring
    _ = (∑ m : Fin N, ‖G m‖) * (‖V‖ + ‖W‖) * ‖V - W‖ := by
        simp only [Finset.sum_mul]

/-- Local Lipschitz bound for $\mathbb{F}_j^i$ on the ball of radius $2C$ (`prob.tex`, line 527):
if $\|\mathbb{K}\|_F + \sum_{m=1}^N \|\mathbb{G}_m\|_F \le P$ and $\|V\|_2, \|\tilde{V}\|_2 \le 2C$,
then $\|\mathbb{F}(V) - \mathbb{F}(\tilde{V})\|_2 \le P (1 + 4C) \|V - \tilde{V}\|_2$. -/
theorem norm_schemeNonlinOp_sub_le {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    {G : Fin N → Matrix (Fin N) (Fin N) ℝ} {P C : ℝ}
    (hP : ‖K‖ + ∑ m : Fin N, ‖G m‖ ≤ P) {V W : EuclideanSpace ℝ (Fin N)}
    (hV : ‖V‖ ≤ 2 * C) (hW : ‖W‖ ≤ 2 * C) :
    ‖schemeNonlinOp K G V - schemeNonlinOp K G W‖ ≤ P * (1 + 4 * C) * ‖V - W‖ := by
  have hlin : WithLp.toLp 2 (K.mulVec V.ofLp) - WithLp.toLp 2 (K.mulVec W.ofLp) =
      WithLp.toLp 2 (K.mulVec (V - W).ofLp) := by
    ext m
    simp [Matrix.mulVec_sub]
  have hsplit : schemeNonlinOp K G V - schemeNonlinOp K G W =
      WithLp.toLp 2 (K.mulVec (V - W).ofLp) + (quadVec G V - quadVec G W) := by
    unfold schemeNonlinOp
    rw [← hlin]
    abel
  have hK_le : ‖K‖ ≤ P := by
    have hsum_nn : 0 ≤ ∑ m : Fin N, ‖G m‖ := Finset.sum_nonneg fun m _ ↦ norm_nonneg _
    linarith
  have hG_le : ∑ m : Fin N, ‖G m‖ ≤ P := by
    have hK_nn : 0 ≤ ‖K‖ := norm_nonneg _
    linarith
  have hP_nn : 0 ≤ P := le_trans (norm_nonneg K) hK_le
  have hG_nn : 0 ≤ ∑ m : Fin N, ‖G m‖ := Finset.sum_nonneg fun m _ ↦ norm_nonneg _
  have hC_nn : 0 ≤ C := by
    have : 0 ≤ ‖V‖ := norm_nonneg _
    linarith
  calc ‖schemeNonlinOp K G V - schemeNonlinOp K G W‖
    _ = ‖WithLp.toLp 2 (K.mulVec (V - W).ofLp) + (quadVec G V - quadVec G W)‖ := by rw [hsplit]
    _ ≤ ‖WithLp.toLp 2 (K.mulVec (V - W).ofLp)‖ + ‖quadVec G V - quadVec G W‖ :=
        norm_add_le _ _
    _ ≤ ‖K‖ * ‖V - W‖ + (∑ m : Fin N, ‖G m‖) * (‖V‖ + ‖W‖) * ‖V - W‖ :=
        add_le_add (norm_mulVec_le_frobenius K (V - W)) (norm_quadVec_sub_le G V W)
    _ ≤ P * ‖V - W‖ + P * (2 * C + 2 * C) * ‖V - W‖ := by gcongr
    _ = P * (1 + 4 * C) * ‖V - W‖ := by ring

end NormBounds

end Papers.arxiv_2304_13177
