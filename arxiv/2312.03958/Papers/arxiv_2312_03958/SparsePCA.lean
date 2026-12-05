module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behnam Mafakheri, Jonathan H. Manton, Iman
   Shames, "On Distributed Nonconvex Optimisation Via Modified ADMM", arXiv:2312.03958,
   https://arxiv.org/abs/2312.03958. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2312_03958.Convergence

import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Section 5: Sparse PCA, Ring Graph, Metropolis Weights, Gap Metrics, and Counterexamples

Formalization of Section 5 (`Numerical Results`), the Sparse PCA witness for repaired Theorem
`\label{main_theorem_sync}`, and the counterexamples to un-repaired Theorem
`\label{main_theorem_sync}` and un-repaired Lemma `\label{aug-lag-bdd}` in
`root.tex` by Behnam Mafakheri, Jonathan H. Manton, and Iman
Shames, *"On Distributed Nonconvex Optimisation Via Modified ADMM"* (`arXiv:2312.03958`).

## Main declarations

- **Sparse PCA formulation**: `sparsePcaLocalObj`, `sparsePcaReg`,
  `sparsePcaLocalObj_hasLipschitzGrad`, `gradient_sparsePcaLocalObj`,
  `sparsePcaLocalObj_smoothLocalObjectives`, `sparsePcaReg_isProperLscConvex`,
  `sparsePca_properAndLowerBounded`, `sparsePca_exists_isDistributedAdmmTraj`,
  `sparsePca_repaired_theorem7_witness`.
- **Ring graph and Metropolis–Hastings weights**: `metropolisWeights`, `metropolisWeights_diag`,
  `metropolisWeights_adj`, `metropolisWeights_mem_doublyStochastic`,
  `metropolisWeights_isGraphWeightMatrix`, `cycleGraph_metropolis_consensus_rate` (on Mathlib's
  `SimpleGraph.cycleGraph`).
- **Convergence gap metrics**: `proximalGradGap`, `disagreementGap`,
  `disagreementGap_eq_zero_of_isKKTPoint`, `proximalGradGap_eq_zero_of_isKKTPoint`.
- **Un-repaired convergence counterexamples**: `theorem7_counterexample`,
  `lemma11_counterexample`.

## Source correspondence

Corresponds to `root.tex`, Section `\label{numerical_results}`
(lines 423–455), Lemma 11 (`\label{aug-lag-bdd}`, line 246), and Theorem 7
(`\label{main_theorem_sync}`, lines 211–221):

- Sparse PCA problem (lines 424–438): `sparsePcaLocalObj`, `sparsePcaReg`,
  `sparsePcaLocalObj_hasLipschitzGrad`, `sparsePcaLocalObj_smoothLocalObjectives`,
  `sparsePcaReg_isProperLscConvex`, `sparsePca_properAndLowerBounded`,
  `sparsePca_exists_isDistributedAdmmTraj`, `sparsePca_repaired_theorem7_witness`.
- Ring communication graph and Metropolis–Hastings weights (line 438): `SimpleGraph.cycleGraph`,
  `metropolisWeights`, `metropolisWeights_mem_doublyStochastic`,
  `metropolisWeights_isGraphWeightMatrix`, `cycleGraph_metropolis_consensus_rate`.
- Proximal gradient and disagreement gap metrics (line 438): `proximalGradGap`,
  `disagreementGap`, `disagreementGap_eq_zero_of_isKKTPoint`,
  `proximalGradGap_eq_zero_of_isKKTPoint`.
- Un-repaired Theorem 7 (`\label{main_theorem_sync}`, lines 211–221): `theorem7_counterexample`.
- Un-repaired Lemma 11 (`\label{aug-lag-bdd}`, line 246): `lemma11_counterexample`.

## Formalization Notes

See `README.md#formalization-notes`:
- In `arXiv:2312.03958`, the statement of Theorem 7 omits the
  penalty-parameter condition $\frac{\beta - L}{2} - \frac{L^2}{\beta} > 0$ (equivalently
  $2L < \beta$), iterate boundedness, and closedness/lower semicontinuity of $g$ used in the
  proof of Lemma 13. `theorem7_counterexample` constructs
  under standard Lean axioms an explicit three-node quadratic counterexample with $L = 1$ and
  $\beta = 2$ (satisfying all standing assumptions, lower semicontinuity of $g$, iterate
  boundedness, the logarithmic consensus schedule, and $L < \beta$) whose bounded distributed ADMM
  trajectory has a cluster point that fails KKT stationarity.
- The statement of Lemma 11 asserts lower boundedness of the distributed
  augmented Lagrangian without requiring exact consensus `x_{0,i} = x_0` or iterate boundedness.
  `lemma11_counterexample` constructs under standard Lean axioms an explicit two-node quadratic
  ADMM trajectory with $L = 1$, $\beta = 4$ (so $(β - L) / 2 - L ^ 2 / β > 0$) and $g = 0$ whose
  augmented Lagrangian diverges to $-\infty$.
-/

@[expose] public section

open Filter Set
open scoped Matrix NNReal Topology InnerProductSpace RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2312_03958

/-! ### 1. Sparse PCA Optimization Problem -/

section SparsePCA

/-- Local Sparse PCA objective `fᵢ(x) = -‖Pᵢ x‖²` for agent `i` with data matrix `P i`. -/
noncomputable def sparsePcaLocalObj {V : Type*} {m p : ℕ}
    (P : V → Matrix (Fin m) (Fin p) ℝ) (i : V) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  -‖WithLp.toLp 2 ((P i) *ᵥ x.ofLp)‖ ^ 2

/-- Definitional unfolding of `sparsePcaLocalObj`. -/
theorem sparsePcaLocalObj_def {V : Type*} {m p : ℕ}
    (P : V → Matrix (Fin m) (Fin p) ℝ) (i : V) :
    sparsePcaLocalObj P i = fun x : EuclideanSpace ℝ (Fin p) ↦
      -‖WithLp.toLp 2 ((P i) *ᵥ x.ofLp)‖ ^ 2 := rfl

/-- Evaluation formula for `sparsePcaLocalObj`. -/
@[simp, grind =]
theorem sparsePcaLocalObj_apply {V : Type*} {m p : ℕ}
    (P : V → Matrix (Fin m) (Fin p) ℝ) (i : V) (x : EuclideanSpace ℝ (Fin p)) :
    sparsePcaLocalObj P i x = -‖WithLp.toLp 2 ((P i) *ᵥ x.ofLp)‖ ^ 2 := rfl

private noncomputable def sparsePcaMulCLM {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin p)).trans
    LinearMap.toContinuousLinearMap A

private lemma sparsePcaMulCLM_apply {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    sparsePcaMulCLM A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl

/-- Each Sparse PCA local objective `sparsePcaLocalObj P i` is smooth with explicit gradient
`x ↦ (-2 : ℝ) • WithLp.toLp 2 (((P i)ᵀ * P i) *ᵥ x.ofLp)` and Lipschitz constant
`2 * ‖(P i)ᵀ * P i‖`. -/
theorem sparsePcaLocalObj_hasLipschitzGrad {V : Type*} {m p : ℕ}
    (P : V → Matrix (Fin m) (Fin p) ℝ) (i : V) :
    TauCeti.HasLipschitzGrad (2 * ‖(P i)ᵀ * P i‖) (sparsePcaLocalObj P i)
      (fun x ↦ (-2 : ℝ) • WithLp.toLp 2 (((P i)ᵀ * P i) *ᵥ x.ofLp)) := by
  let A := P i
  let T := sparsePcaMulCLM A
  refine ⟨mul_nonneg zero_le_two (norm_nonneg _), fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin p) ↦ ‖T z‖ ^ 2)
        ((2 • (innerSL ℝ (T x))).comp (T : EuclideanSpace ℝ (Fin p) →L[ℝ]
          EuclideanSpace ℝ (Fin m))) x :=
      (hasStrictFDerivAt_norm_sq (T x)).hasFDerivAt.comp x T.hasFDerivAt
    have hneg : HasFDerivAt (sparsePcaLocalObj P i)
        (-(2 • (innerSL ℝ (T x)).comp (T : EuclideanSpace ℝ (Fin p) →L[ℝ]
          EuclideanSpace ℝ (Fin m)))) x := hnorm.neg
    refine hneg.congr_fderiv ?_
    ext v
    simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      nsmul_eq_mul, Nat.cast_ofNat, T, sparsePcaMulCLM_apply, real_inner_smul_left]
    have hinner : ⟪WithLp.toLp 2 (A *ᵥ x.ofLp), WithLp.toLp 2 (A *ᵥ v.ofLp)⟫_ℝ =
        ⟪WithLp.toLp 2 ((Aᵀ * A) *ᵥ x.ofLp), v⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      change (A *ᵥ v.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) = v.ofLp ⬝ᵥ ((Aᵀ * A) *ᵥ x.ofLp)
      rw [dotProduct_comm (A *ᵥ v.ofLp), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, dotProduct_comm]
    rw [hinner]
    ring
  · have hdiff : (-2 : ℝ) • WithLp.toLp 2 ((Aᵀ * A) *ᵥ x.ofLp) -
        (-2 : ℝ) • WithLp.toLp 2 ((Aᵀ * A) *ᵥ y.ofLp) =
        (-2 : ℝ) • WithLp.toLp 2 ((Aᵀ * A) *ᵥ (x - y).ofLp) := by
      ext k
      simp [Matrix.mulVec_sub]
      ring
    rw [hdiff, norm_smul, show ‖(-2 : ℝ)‖ = 2 by norm_num, mul_assoc]
    have hmul : ‖WithLp.toLp 2 ((Aᵀ * A) *ᵥ (x - y).ofLp)‖ ≤ ‖Aᵀ * A‖ * ‖x - y‖ := by
      simpa using Matrix.l2_opNorm_mulVec (Aᵀ * A) (x - y)
    exact mul_le_mul_of_nonneg_left hmul zero_le_two

/-- Explicit Fréchet gradient formula for `sparsePcaLocalObj P i`. -/
theorem gradient_sparsePcaLocalObj {V : Type*} {m p : ℕ}
    (P : V → Matrix (Fin m) (Fin p) ℝ) (i : V) (x : EuclideanSpace ℝ (Fin p)) :
    gradient (sparsePcaLocalObj P i) x =
      (-2 : ℝ) • WithLp.toLp 2 (((P i)ᵀ * P i) *ᵥ x.ofLp) := by
  have hd := (sparsePcaLocalObj_hasLipschitzGrad P i).hasFDerivAt x
  rw [show innerSL ℝ ((-2 : ℝ) • WithLp.toLp 2 (((P i)ᵀ * P i) *ᵥ x.ofLp)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        ((-2 : ℝ) • WithLp.toLp 2 (((P i)ᵀ * P i) *ᵥ x.ofLp)) from by ext v; rfl] at hd
  exact hd.hasGradientAt.gradient.trans
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm_apply_apply _)

/-- Smoothness of `sparsePcaLocalObj P i` with respect to Mathlib's `gradient`. -/
theorem sparsePcaLocalObj_hasLipschitzGrad_gradient {V : Type*} {m p : ℕ}
    (P : V → Matrix (Fin m) (Fin p) ℝ) (i : V) :
    TauCeti.HasLipschitzGrad (2 * ‖(P i)ᵀ * P i‖) (sparsePcaLocalObj P i)
      (gradient (sparsePcaLocalObj P i)) := by
  have h := sparsePcaLocalObj_hasLipschitzGrad P i
  rwa [show (fun x ↦ (-2 : ℝ) • WithLp.toLp 2 (((P i)ᵀ * P i) *ᵥ x.ofLp)) =
      gradient (sparsePcaLocalObj P i) from
    (funext (gradient_sparsePcaLocalObj P i)).symm] at h

/-- Uniform `SmoothLocalObjectives` bound for the Sparse PCA local objectives over any nonempty
finite network `V`. -/
theorem sparsePcaLocalObj_smoothLocalObjectives {V : Type*} [Fintype V] [Nonempty V] {m p : ℕ}
    (P : V → Matrix (Fin m) (Fin p) ℝ) :
    SmoothLocalObjectives
      (2 * Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ ‖(P i)ᵀ * P i‖)
      (sparsePcaLocalObj P) := fun i ↦
  (sparsePcaLocalObj_hasLipschitzGrad_gradient P i).mono <|
    mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j : V ↦ ‖(P j)ᵀ * P j‖) (Finset.mem_univ i))
      zero_le_two

/-- Sparse PCA regularizer `g(x) = λ ‖x‖₁` on the unit closed Euclidean ball `‖x‖² ≤ 1` and
`+∞` outside it. -/
noncomputable def sparsePcaReg {p : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin p)) : EReal :=
  if ‖x‖ ^ 2 ≤ 1 then ((lam * ∑ k : Fin p, |x k| : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `sparsePcaReg`. -/
theorem sparsePcaReg_def {p : ℕ} (lam : ℝ) :
    sparsePcaReg (p := p) lam = fun x : EuclideanSpace ℝ (Fin p) ↦
      if ‖x‖ ^ 2 ≤ 1 then ((lam * ∑ k : Fin p, |x k| : ℝ) : EReal) else ⊤ := rfl

/-- Evaluation formula for `sparsePcaReg`. -/
@[simp, grind =]
theorem sparsePcaReg_apply {p : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    sparsePcaReg lam x =
      if ‖x‖ ^ 2 ≤ 1 then ((lam * ∑ k : Fin p, |x k| : ℝ) : EReal) else ⊤ := rfl

/-- Evaluation of `sparsePcaReg` on the unit closed ball `‖x‖² ≤ 1`. -/
theorem sparsePcaReg_of_norm_sq_le_one {p : ℕ} (lam : ℝ) {x : EuclideanSpace ℝ (Fin p)}
    (hx : ‖x‖ ^ 2 ≤ 1) :
    sparsePcaReg lam x = ((lam * ∑ k : Fin p, |x k| : ℝ) : EReal) := by
  rw [sparsePcaReg_apply, ite_eq_left_iff.2 fun h ↦ absurd hx h]

/-- Evaluation of `sparsePcaReg` strictly outside the unit closed ball `‖x‖² ≤ 1`. -/
theorem sparsePcaReg_of_one_lt_norm_sq {p : ℕ} (lam : ℝ) {x : EuclideanSpace ℝ (Fin p)}
    (hx : 1 < ‖x‖ ^ 2) :
    sparsePcaReg lam x = ⊤ := by
  rw [sparsePcaReg_apply, ite_eq_right_iff.2 fun h ↦ absurd h (not_le.mpr hx)]

/-- For `0 ≤ lam`, `sparsePcaReg lam` is proper, lower semicontinuous, and epigraphically convex. -/
theorem sparsePcaReg_isProperLscConvex {p : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    IsProperLscConvex (sparsePcaReg (p := p) lam) := by
  refine ⟨⟨fun z ↦ ?_, 0, ?_⟩, ?_, ?_⟩
  · by_cases hz : ‖z‖ ^ 2 ≤ 1
    · rw [sparsePcaReg_of_norm_sq_le_one lam hz]
      exact EReal.coe_ne_bot _
    · rw [sparsePcaReg_of_one_lt_norm_sq lam (not_le.mp hz)]
      exact top_ne_bot
  · rw [sparsePcaReg_of_norm_sq_le_one lam (by simp)]
    exact EReal.coe_ne_top _
  · intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hq₁ hq₂ ⊢
    have hfin₁ : ‖q₁.1‖ ^ 2 ≤ 1 := by
      by_contra! hgt
      rw [sparsePcaReg_of_one_lt_norm_sq lam hgt] at hq₁
      exact EReal.coe_ne_top q₁.2 (top_le_iff.mp hq₁)
    have hfin₂ : ‖q₂.1‖ ^ 2 ≤ 1 := by
      by_contra! hgt
      rw [sparsePcaReg_of_one_lt_norm_sq lam hgt] at hq₂
      exact EReal.coe_ne_top q₂.2 (top_le_iff.mp hq₂)
    rw [sparsePcaReg_of_norm_sq_le_one lam hfin₁, EReal.coe_le_coe_iff] at hq₁
    rw [sparsePcaReg_of_norm_sq_le_one lam hfin₂, EReal.coe_le_coe_iff] at hq₂
    have hn₁ : ‖q₁.1‖ ≤ 1 := by nlinarith [norm_nonneg q₁.1]
    have hn₂ : ‖q₂.1‖ ≤ 1 := by nlinarith [norm_nonneg q₂.1]
    have hcomb_norm : ‖(a • q₁ + b • q₂).1‖ ≤ 1 := by
      change ‖a • q₁.1 + b • q₂.1‖ ≤ 1
      calc ‖a • q₁.1 + b • q₂.1‖
          ≤ ‖a • q₁.1‖ + ‖b • q₂.1‖ := norm_add_le _ _
        _ = a * ‖q₁.1‖ + b * ‖q₂.1‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by gcongr
        _ = 1 := by linarith
    have hcomb_sq : ‖(a • q₁ + b • q₂).1‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (a • q₁ + b • q₂).1]
    rw [sparsePcaReg_of_norm_sq_le_one lam hcomb_sq, EReal.coe_le_coe_iff]
    have hl1 : ∑ k : Fin p, |(a • q₁.1 + b • q₂.1) k| ≤
        a * ∑ k : Fin p, |q₁.1 k| + b * ∑ k : Fin p, |q₂.1 k| := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      change |a * q₁.1 k + b * q₂.1 k| ≤ a * |q₁.1 k| + b * |q₂.1 k|
      calc |a * q₁.1 k + b * q₂.1 k|
          ≤ |a * q₁.1 k| + |b * q₂.1 k| := abs_add_le _ _
        _ = a * |q₁.1 k| + b * |q₂.1 k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hmul := mul_le_mul_of_nonneg_left hl1 hlam
    change lam * ∑ k : Fin p, |(a • q₁.1 + b • q₂.1) k| ≤ a * q₁.2 + b * q₂.2
    nlinarith
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y with
    | bot =>
      have hemp : sparsePcaReg (p := p) lam ⁻¹' Set.Iic ⊥ = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff, Set.mem_empty_iff_false, iff_false]
        by_cases hx : ‖x‖ ^ 2 ≤ 1
        · rw [sparsePcaReg_of_norm_sq_le_one lam hx]
          exact EReal.coe_ne_bot _
        · rw [sparsePcaReg_of_one_lt_norm_sq lam (not_le.mp hx)]
          exact top_ne_bot
      rw [hemp]
      exact isClosed_empty
    | top =>
      simp
    | coe a =>
      have heq : sparsePcaReg (p := p) lam ⁻¹' Set.Iic (a : EReal) =
          ((fun x : EuclideanSpace ℝ (Fin p) ↦ ‖x‖ ^ 2) ⁻¹' Set.Iic 1) ∩
            ((fun x : EuclideanSpace ℝ (Fin p) ↦ lam * ∑ k : Fin p, |x k|) ⁻¹' Set.Iic a) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff]
        by_cases hx : ‖x‖ ^ 2 ≤ 1
        · rw [sparsePcaReg_of_norm_sq_le_one lam hx, EReal.coe_le_coe_iff]
          exact ⟨fun h ↦ ⟨hx, h⟩, fun ⟨_, h⟩ ↦ h⟩
        · rw [sparsePcaReg_of_one_lt_norm_sq lam (not_le.mp hx)]
          simp [hx]
      rw [heq]
      refine (isClosed_Iic.preimage (continuous_norm.pow 2)).inter (isClosed_Iic.preimage ?_)
      have hcont_apply : ∀ k : Fin p, Continuous fun x : EuclideanSpace ℝ (Fin p) ↦ |x k| :=
        fun k ↦ (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) k).abs
      fun_prop

/-- For `0 ≤ lam`, `sparsePcaReg lam` is a proper potential. -/
theorem sparsePcaReg_isProperPotential {p : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    VariationalAnalysis.IsProperPotential (sparsePcaReg (p := p) lam) :=
  (sparsePcaReg_isProperLscConvex hlam).isProperPotential

/-- For `0 ≤ lam`, `sparsePcaReg lam` satisfies `ConvexRegularizer`. -/
theorem sparsePcaReg_convexRegularizer {p : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexRegularizer (sparsePcaReg (p := p) lam) :=
  (sparsePcaReg_isProperLscConvex hlam).convex_epigraph

/-- For `0 ≤ lam`, `sparsePcaReg lam` is lower semicontinuous. -/
theorem sparsePcaReg_lowerSemicontinuous {p : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    LowerSemicontinuous (sparsePcaReg (p := p) lam) :=
  (sparsePcaReg_isProperLscConvex hlam).lowerSemicontinuous

/-- For `0 ≤ lam`, the Sparse PCA problem `(sparsePcaLocalObj P, sparsePcaReg lam)` satisfies
`ProperAndLowerBounded`. -/
theorem sparsePca_properAndLowerBounded {V : Type*} [Fintype V] {m p : ℕ}
    (P : V → Matrix (Fin m) (Fin p) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ProperAndLowerBounded (sparsePcaLocalObj P) (sparsePcaReg (p := p) lam) := by
  refine ⟨sparsePcaReg_isProperPotential hlam, -(∑ i : V, ‖P i‖ ^ 2), fun x ↦ ?_⟩
  rw [totalObj_apply]
  by_cases hx : ‖x‖ ^ 2 ≤ 1
  · rw [sparsePcaReg_of_norm_sq_le_one lam hx, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hxn : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
    have hloc : ∀ i : V, -(‖P i‖ ^ 2) ≤ sparsePcaLocalObj P i x := fun i ↦ by
      rw [sparsePcaLocalObj_apply]
      have hmul : ‖WithLp.toLp 2 ((P i) *ᵥ x.ofLp)‖ ≤ ‖P i‖ := by
        simpa using (Matrix.l2_opNorm_mulVec (P i) x).trans
          (mul_le_of_le_one_right (norm_nonneg (P i)) hxn)
      nlinarith [norm_nonneg (WithLp.toLp 2 ((P i) *ᵥ x.ofLp)), norm_nonneg (P i)]
    have hsum : -(∑ i : V, ‖P i‖ ^ 2) ≤ ∑ i : V, sparsePcaLocalObj P i x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ ↦ hloc i
    have hreg : 0 ≤ lam * ∑ k : Fin p, |x k| :=
      mul_nonneg hlam (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)
    linarith
  · rw [sparsePcaReg_of_one_lt_norm_sq lam (not_le.mp hx),
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top

/-- Existence of a distributed ADMM trajectory for the Sparse PCA problem whenever `0 ≤ lam`
and `β` exceeds the uniform smoothness constant `2 * max_i ‖Pᵢᵀ Pᵢ‖`. -/
theorem sparsePca_exists_isDistributedAdmmTraj {V : Type*} [Fintype V] [Nonempty V] {m p : ℕ}
    (P : V → Matrix (Fin m) (Fin p) ℝ) {lam β : ℝ} (hlam : 0 ≤ lam)
    (hLβ : 2 * Finset.univ.sup' Finset.univ_nonempty (fun i : V ↦ ‖(P i)ᵀ * P i‖) < β)
    (W : Matrix V V ℝ) (t : ℕ → ℕ)
    (xInit lamInit x0Init : V → EuclideanSpace ℝ (Fin p)) :
    ∃ x lamSeq x0 : ℕ → V → EuclideanSpace ℝ (Fin p),
      x 0 = xInit ∧ lamSeq 0 = lamInit ∧ x0 0 = x0Init ∧
      IsDistributedAdmmTraj W t (sparsePcaLocalObj P) (sparsePcaReg (p := p) lam) β x lamSeq
        x0 :=
  exists_isDistributedAdmmTraj (sparsePcaLocalObj_smoothLocalObjectives P)
    (sparsePcaReg_isProperLscConvex hlam) hLβ W t xInit lamInit x0Init

end SparsePCA

/-! ### 2. Ring Communication Graph and Metropolis–Hastings Weights -/

section RingGraphAndMetropolis

/-- Metropolis–Hastings doubly stochastic weight matrix associated with a finite simple graph `G`.
-/
noncomputable def metropolisWeights {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  fun i j ↦
    if i = j then
      1 - ∑ k ∈ Finset.univ.erase i,
        (if G.Adj i k then (1 + (max (G.degree i) (G.degree k) : ℝ))⁻¹ else 0)
    else if G.Adj i j then
      (1 + (max (G.degree i) (G.degree j) : ℝ))⁻¹
    else 0

/-- Definitional unfolding of `metropolisWeights`. -/
theorem metropolisWeights_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    metropolisWeights G = fun i j ↦
      if i = j then
        1 - ∑ k ∈ Finset.univ.erase i,
          (if G.Adj i k then (1 + (max (G.degree i) (G.degree k) : ℝ))⁻¹ else 0)
      else if G.Adj i j then
        (1 + (max (G.degree i) (G.degree j) : ℝ))⁻¹
      else 0 := rfl

/-- Diagonal entry formula for `metropolisWeights`. -/
@[simp, grind =]
theorem metropolisWeights_diag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    metropolisWeights G i i =
      1 - ∑ k ∈ Finset.univ.erase i,
        (if G.Adj i k then (1 + (max (G.degree i) (G.degree k) : ℝ))⁻¹ else 0) := by
  simp [metropolisWeights]

/-- Off-diagonal formula for `metropolisWeights` along an edge of `G`. -/
theorem metropolisWeights_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {i j : V} (hij : G.Adj i j) :
    metropolisWeights G i j = (1 + (max (G.degree i) (G.degree j) : ℝ))⁻¹ := by
  simp [metropolisWeights, hij.ne, hij]

/-- Off-diagonal vanishing of `metropolisWeights` at non-adjacent distinct vertices. -/
theorem metropolisWeights_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {i j : V} (hne : i ≠ j) (hij : ¬G.Adj i j) :
    metropolisWeights G i j = 0 := by
  simp [metropolisWeights, hne, hij]

/-- Symmetry of the Metropolis–Hastings weight matrix. -/
theorem isSymm_metropolisWeights {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : (metropolisWeights G).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, metropolisWeights]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    simp [hij, hji, G.adj_comm, max_comm]

private lemma metropolisWeights_diag_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    (1 + (G.degree i : ℝ))⁻¹ ≤ metropolisWeights G i i := by
  rw [metropolisWeights_diag]
  have hsum_eq : ∑ k ∈ Finset.univ.erase i,
      (if G.Adj i k then (1 + (max (G.degree i) (G.degree k) : ℝ))⁻¹ else 0) =
      ∑ k ∈ G.neighborFinset i, (1 + (max (G.degree i) (G.degree k) : ℝ))⁻¹ := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun k _ ↦ rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      G.mem_neighborFinset]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
  rw [hsum_eq]
  have hterm : ∀ k ∈ G.neighborFinset i,
      (1 + (max (G.degree i) (G.degree k) : ℝ))⁻¹ ≤ (1 + (G.degree i : ℝ))⁻¹ := by
    intro k _
    have hle : (G.degree i : ℝ) ≤ max (G.degree i : ℝ) (G.degree k : ℝ) := le_max_left _ _
    have hpos : (0 : ℝ) < 1 + (G.degree i : ℝ) := by positivity
    exact (inv_le_inv₀ (by linarith) hpos).mpr (by linarith)
  have hsum_le : ∑ k ∈ G.neighborFinset i, (1 + (max (G.degree i) (G.degree k) : ℝ))⁻¹ ≤
      (G.degree i : ℝ) * (1 + (G.degree i : ℝ))⁻¹ := by
    calc ∑ k ∈ G.neighborFinset i, (1 + (max (G.degree i) (G.degree k) : ℝ))⁻¹
        ≤ ∑ _k ∈ G.neighborFinset i, (1 + (G.degree i : ℝ))⁻¹ :=
          Finset.sum_le_sum hterm
      _ = (G.degree i : ℝ) * (1 + (G.degree i : ℝ))⁻¹ := by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
  have hid : (1 : ℝ) - (G.degree i : ℝ) * (1 + (G.degree i : ℝ))⁻¹ =
      (1 + (G.degree i : ℝ))⁻¹ := by
    have hne : (1 + (G.degree i : ℝ)) ≠ 0 := by positivity
    field_simp [hne]
    ring
  linarith

/-- For every finite simple graph `G`, `metropolisWeights G` is doubly stochastic. -/
theorem metropolisWeights_mem_doublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    metropolisWeights G ∈ doublyStochastic ℝ V := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      exact (inv_nonneg.mpr (by positivity)).trans (metropolisWeights_diag_ge G i)
    · by_cases hadj : G.Adj i j
      · rw [metropolisWeights_adj hadj]
        positivity
      · rw [metropolisWeights_not_adj hij hadj]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), metropolisWeights_diag]
    have hsum : ∑ j ∈ Finset.univ.erase i, metropolisWeights G i j =
        ∑ k ∈ Finset.univ.erase i,
          (if G.Adj i k then (1 + (max (G.degree i) (G.degree k) : ℝ))⁻¹ else 0) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      by_cases hadj : G.Adj i j
      · simp [metropolisWeights_adj hadj, hadj]
      · simp [metropolisWeights_not_adj hne hadj, hadj]
    rw [hsum, sub_add_cancel]
  · have hrow : ∀ x : V, ∑ i : V, metropolisWeights G i x = ∑ j : V, metropolisWeights G x j := by
      intro x
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact congrFun (congrFun (isSymm_metropolisWeights G) x) i
    rw [hrow j, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), metropolisWeights_diag]
    have hsum : ∑ k ∈ Finset.univ.erase j, metropolisWeights G j k =
        ∑ k ∈ Finset.univ.erase j,
          (if G.Adj j k then (1 + (max (G.degree j) (G.degree k) : ℝ))⁻¹ else 0) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : j ≠ k := (Finset.ne_of_mem_erase hk).symm
      by_cases hadj : G.Adj j k
      · simp [metropolisWeights_adj hadj, hadj]
      · simp [metropolisWeights_not_adj hne hadj, hadj]
    rw [hsum, sub_add_cancel]

/-- On any nonempty finite graph `G`, `metropolisWeights G` is a valid graph weight matrix with
positive lower threshold `η = (2 * (Fintype.card V : ℝ))⁻¹`. -/
theorem metropolisWeights_isGraphWeightMatrix {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsGraphWeightMatrix G (metropolisWeights G) := by
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨(2 * (Fintype.card V : ℝ))⁻¹, by positivity, fun i j ↦ ⟨fun hmem ↦ ?_, fun hnot ↦ ?_⟩⟩
  · have hlt : (2 * (Fintype.card V : ℝ))⁻¹ < (Fintype.card V : ℝ)⁻¹ :=
      (inv_lt_inv₀ (by positivity) hcard_pos).mpr (by linarith)
    have hdeg_lt : ∀ v : V, 1 + (G.degree v : ℝ) ≤ (Fintype.card V : ℝ) := fun v ↦ by
      have hnat : 1 + G.degree v ≤ Fintype.card V := by
        have := G.degree_lt_card_verts v
        omega
      exact_mod_cast hnat
    rw [SimpleGraph.mem_closedNeighborSet] at hmem
    rcases hmem with rfl | hadj
    · exact hlt.trans_le (((inv_le_inv₀ hcard_pos (by positivity)).mpr (hdeg_lt j)).trans
        (metropolisWeights_diag_ge G j))
    · rw [metropolisWeights_adj hadj]
      have hmax : 1 + max (G.degree i : ℝ) (G.degree j : ℝ) ≤ (Fintype.card V : ℝ) := by
        rcases le_total (G.degree i : ℝ) (G.degree j : ℝ) with h | h
        · rw [max_eq_right h]; exact hdeg_lt j
        · rw [max_eq_left h]; exact hdeg_lt i
      exact hlt.trans_le ((inv_le_inv₀ hcard_pos (by positivity)).mpr hmax)
  · rw [SimpleGraph.mem_closedNeighborSet, not_or] at hnot
    exact metropolisWeights_not_adj (Ne.symm hnot.1) hnot.2

/-- Exponential consensus convergence rate for the Metropolis–Hastings weight matrix on the ring
graph `SimpleGraph.cycleGraph n` (`1 ≤ n`). -/
theorem cycleGraph_metropolis_consensus_rate {n : ℕ} (hn : 1 ≤ n) :
    ∃ c > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ m ≥ 1,
      ‖metropolisWeights (SimpleGraph.cycleGraph n) ^ m -
        Matrix.completeConsensus (Fin n)‖ ≤ c * ρ ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have : Nonempty (Fin (k + 1)) := ⟨0⟩
  exact fix_graph_consensus_rate SimpleGraph.connected_cycleGraph_add_one
    (metropolisWeights_mem_doublyStochastic (SimpleGraph.cycleGraph (k + 1)))
    (metropolisWeights_isGraphWeightMatrix (SimpleGraph.cycleGraph (k + 1)))

end RingGraphAndMetropolis

/-! ### 3. Convergence Gap Metrics -/

section GapMetrics

/-- Proximal gradient residual gap
`G(x) = ‖x̄ - prox_g(x̄ - ∑ i, ∇fᵢ(x̄))‖` measuring stationarity at the node average. -/
noncomputable def proximalGradGap {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (fᵢ : V → E → ℝ) (g : E → EReal) (x : V → E) : ℝ :=
  ‖nodeAvg x - VariationalAnalysis.proximalOp g 1
    (nodeAvg x - ∑ i : V, gradient (fᵢ i) (nodeAvg x))‖

/-- Definitional unfolding of `proximalGradGap`. -/
theorem proximalGradGap_def {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (fᵢ : V → E → ℝ) (g : E → EReal) (x : V → E) :
    proximalGradGap fᵢ g x =
      ‖nodeAvg x - VariationalAnalysis.proximalOp g 1
        (nodeAvg x - ∑ i : V, gradient (fᵢ i) (nodeAvg x))‖ := rfl

/-- The proximal gradient gap is always nonnegative. -/
theorem proximalGradGap_nonneg {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (fᵢ : V → E → ℝ) (g : E → EReal) (x : V → E) :
    0 ≤ proximalGradGap fᵢ g x :=
  norm_nonneg _

/-- Consensus disagreement gap `D(x) = max_{i} ‖xᵢ - x̄‖` across a nonempty network. -/
noncomputable def disagreementGap {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : V → E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖x i - nodeAvg x‖

/-- Definitional unfolding of `disagreementGap`. -/
theorem disagreementGap_def {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : V → E) :
    disagreementGap x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖x i - nodeAvg x‖ := rfl

/-- Nodewise upper bound by `disagreementGap`. -/
theorem norm_sub_nodeAvg_le_disagreementGap {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : V → E) (i : V) :
    ‖x i - nodeAvg x‖ ≤ disagreementGap x :=
  Finset.le_sup' (fun j : V ↦ ‖x j - nodeAvg x‖) (Finset.mem_univ i)

/-- The disagreement gap is always nonnegative. -/
theorem disagreementGap_nonneg {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : V → E) :
    0 ≤ disagreementGap x :=
  let ⟨i₀⟩ := ‹Nonempty V›
  (norm_nonneg _).trans (norm_sub_nodeAvg_le_disagreementGap x i₀)

/-- At any KKT point `(xStar, lamStar, x0Star)` on a nonempty network, `disagreementGap xStar = 0`.
-/
theorem disagreementGap_eq_zero_of_isKKTPoint {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {fᵢ : V → E → ℝ} {g : E → EReal} {xStar lamStar x0Star : V → E}
    (hkkt : IsKKTPoint fᵢ g xStar lamStar x0Star) :
    disagreementGap xStar = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hx_const : xStar = fun _ : V ↦ xStar i₀ := funext fun j ↦ (hkkt.2.2 j i₀).2
  have havg : nodeAvg xStar = xStar i₀ := by
    rw [hx_const, nodeAvg_const]
  refine le_antisymm ?_ (disagreementGap_nonneg xStar)
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  rw [havg, (hkkt.2.2 i i₀).2, sub_self, norm_zero]

/-- At any KKT point `(xStar, lamStar, x0Star)` on a nonempty network with proper, lsc, convex
`g`, `proximalGradGap fᵢ g xStar = 0`. -/
theorem proximalGradGap_eq_zero_of_isKKTPoint {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {fᵢ : V → E → ℝ} {g : E → EReal} (hg : IsProperLscConvex g)
    {xStar lamStar x0Star : V → E} (hkkt : IsKKTPoint fᵢ g xStar lamStar x0Star) :
    proximalGradGap fᵢ g xStar = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  rw [isKKTPoint_iff_sum_dual_mem] at hkkt
  rcases hkkt with ⟨h1, h2, h3⟩
  have hx_const : ∀ j : V, xStar j = xStar i₀ := fun j ↦ (h3 j i₀).2
  have havg : nodeAvg xStar = xStar i₀ := by
    rw [show xStar = fun _ : V ↦ xStar i₀ from funext hx_const, nodeAvg_const]
  have hx0 : x0Star i₀ = nodeAvg xStar := (h3 i₀ i₀).1.trans havg.symm
  have hsum_grad : ∑ i : V, gradient (fᵢ i) (nodeAvg xStar) = -∑ i : V, lamStar i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [havg, ← hx_const i]
    exact eq_neg_of_add_eq_zero_left (h1 i)
  have hsub_lim : (∑ j : V, lamStar j) ∈
      VariationalAnalysis.innerLimitingSubdiff g (nodeAvg xStar) :=
    hx0 ▸ h2 i₀
  have hsub_conv : (∑ j : V, lamStar j) ∈ TauCeti.subdifferential (innerₗ E) g (nodeAvg xStar) := by
    rw [← VariationalAnalysis.toDual_mem_limitingSubdiff_iff_mem_subdifferential hg.convex_epigraph,
      show InnerProductSpace.toDual ℝ E (∑ j : V, lamStar j) =
        innerSL ℝ (∑ j : V, lamStar j) from by ext v; rfl]
    exact VariationalAnalysis.mem_innerLimitingSubdiff_iff.mp hsub_lim
  have hsub_prox : ((1 : ℝ≥0) : ℝ)⁻¹ •
      ((nodeAvg xStar - ∑ i : V, gradient (fᵢ i) (nodeAvg xStar)) - nodeAvg xStar) ∈
      TauCeti.subdifferential (innerₗ E) g (nodeAvg xStar) := by
    simpa [hsum_grad] using hsub_conv
  have hprox : nodeAvg xStar = VariationalAnalysis.proximalOp g 1
      (nodeAvg xStar - ∑ i : V, gradient (fᵢ i) (nodeAvg xStar)) :=
    (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hg.isProperPotential
      hg.convex_epigraph hg.lowerSemicontinuous zero_lt_one).2 hsub_prox
  rw [proximalGradGap_def, ← hprox, sub_self, norm_zero]

end GapMetrics

/-! ### 4. Counterexample to Un-repaired Theorem `\label{main_theorem_sync}` -/

section Theorem7Counterexample

private noncomputable def ceVec (s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ s

private lemma ceVec_apply (s : ℝ) : ceVec s 0 = s := rfl

private lemma ceVec_neg (s : ℝ) : ceVec (-s) = -ceVec s := by
  ext i
  fin_cases i
  rfl

private lemma norm_sq_eucl_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_eucl_one (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  simp [PiLp.inner_apply, mul_comm]

private noncomputable def ceF (i : Fin 3) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if i = 2 then (x 0) ^ 2 / 2 else -((x 0) ^ 2 / 2)

private noncomputable def ceG (x : EuclideanSpace ℝ (Fin 1)) : EReal :=
  (((x 0) ^ 2 / 2 : ℝ) : EReal)

private noncomputable def ceAltVec (r : ℕ) : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
  fun i ↦ if i = 0 then ceVec ((-1 : ℝ) ^ r) else if i = 1 then ceVec (-((-1 : ℝ) ^ r)) else 0

private lemma ceAltVec_zero_node (r : ℕ) : ceAltVec r 0 = ceVec ((-1 : ℝ) ^ r) := rfl

private lemma ceAltVec_one_node (r : ℕ) : ceAltVec r 1 = ceVec (-((-1 : ℝ) ^ r)) := by
  simp [ceAltVec]

private lemma ceAltVec_two_node (r : ℕ) : ceAltVec r 2 = 0 := by
  simp [ceAltVec]

private lemma ceAltVec_nodeAvg (r : ℕ) : nodeAvg (ceAltVec r) = 0 := by
  rw [nodeAvg_def]
  dsimp only
  rw [Fin.sum_univ_three, ceAltVec_zero_node, ceAltVec_one_node, ceAltVec_two_node,
    ceVec_neg, add_neg_cancel, zero_add, smul_zero]

private lemma ceAltVec_even (k : ℕ) : ceAltVec (2 * k) = ceAltVec 0 := by
  ext i k₀
  have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
  fin_cases i <;> simp [ceAltVec, hpow]

private noncomputable def ceT (r : ℕ) : ℕ :=
  Nat.ceil ((1 + 1) / Real.log (1 / 2 : ℝ)⁻¹ * Real.log r) + 1

/-- Explicit bounded counterexample on `Fin 3` over `EuclideanSpace ℝ (Fin 1)` to the un-repaired
distributed ADMM convergence claim: with `L = 1` and `β = 2` (right at the threshold `2 * L = β`,
where `(β - L) / 2 - L ^ 2 / β = 0`), every standing assumption, lower semicontinuity of `g`,
iterate boundedness, the logarithmic consensus schedule, and `L < β` all hold, yet the
distributed ADMM trajectory oscillates and admits a cluster point failing `IsKKTPoint`. -/
theorem theorem7_counterexample :
    ∃ (fᵢ : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : EuclideanSpace ℝ (Fin 1) → EReal)
      (W : Matrix (Fin 3) (Fin 3) ℝ) (L β c ρ ζ : ℝ) (t : ℕ → ℕ)
      (x lam x0 : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1))
      (xStar lamStar x0Star : Fin 3 → EuclideanSpace ℝ (Fin 1)),
      0 < β ∧ L < β ∧
      SmoothLocalObjectives L fᵢ ∧
      ProperAndLowerBounded fᵢ g ∧
      ConvexRegularizer g ∧
      LowerSemicontinuous g ∧
      (⊤ : SimpleGraph (Fin 3)).Connected ∧
      W ∈ doublyStochastic ℝ (Fin 3) ∧
      IsGraphWeightMatrix (⊤ : SimpleGraph (Fin 3)) W ∧
      0 < c ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < ζ ∧
      (∀ m ≥ 1, ‖W ^ m - Matrix.completeConsensus (Fin 3)‖ ≤ c * ρ ^ m) ∧
      IsLogConsensusSchedule c ρ ζ t ∧
      IsDistributedAdmmTraj W t fᵢ g β x lam x0 ∧
      (∃ M : ℝ, ∀ (r : ℕ) (i : Fin 3),
        ‖x r i‖ ≤ M ∧ ‖lam r i‖ ≤ M ∧ ‖x0 r i‖ ≤ M) ∧
      MapClusterPt (xStar, lamStar, x0Star) atTop (fun r ↦ (x r, lam r, x0 r)) ∧
      ¬ IsKKTPoint fᵢ g xStar lamStar x0Star := by
  let W : Matrix (Fin 3) (Fin 3) ℝ := Matrix.completeConsensus (Fin 3)
  let x : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1) := ceAltVec
  let lam : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1) := ceAltVec
  let x0 : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let xStar : Fin 3 → EuclideanSpace ℝ (Fin 1) := ceAltVec 0
  let lamStar : Fin 3 → EuclideanSpace ℝ (Fin 1) := ceAltVec 0
  let x0Star : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  refine ⟨ceF, ceG, W, 1, 2, 1, 1 / 2, 1, ceT, x, lam, x0, xStar, lamStar, x0Star,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hplus : TauCeti.HasLipschitzGrad 1
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2)
        (gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2)) := by
      have h0 := TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 1))
      have hgrad : gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2) = id :=
        funext fun z ↦ by
          have hd := h0.hasFDerivAt z
          rw [show innerSL ℝ (id z) =
              InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (id z) from by ext v; rfl] at hd
          exact hd.hasGradientAt.gradient.trans
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm_apply_apply _)
      rwa [hgrad]
    have hminus : TauCeti.HasLipschitzGrad 1
        (-fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2)
        (gradient (-fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2)) := by
      have h0 := (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 1))).neg
      have hgrad : gradient (-fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2) = -id :=
        funext fun z ↦ by
          have hd := h0.hasFDerivAt z
          rw [show innerSL ℝ ((-id) z) =
              InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) ((-id) z) from by
            ext v; rfl] at hd
          exact hd.hasGradientAt.gradient.trans
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm_apply_apply _)
      rwa [hgrad]
    by_cases h2 : i = 2
    · have hi : ceF i = fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2 :=
        funext fun z ↦ by simp [ceF, h2, norm_sq_eucl_one]
      rw [hi]; exact hplus
    · have hi : ceF i = (-fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2) :=
        funext fun z ↦ by simp [ceF, h2, norm_sq_eucl_one]
      rw [hi]; exact hminus
  · refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, 0, fun z ↦ ?_⟩
    rw [totalObj_apply, Fin.sum_univ_three]
    simp only [ceF, ceG, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    ring_nf
    exact le_rfl
  · have hconv : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2) := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := (norm_add_le _ _).trans_eq <| by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have hsq : ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hdiff : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - (a * ‖u‖ + b * ‖v‖) ^ 2 =
            a * b * (‖u‖ - ‖v‖) ^ 2 := by
          linear_combination (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) * hab.symm
        nlinarith [sq_nonneg (‖u‖ - ‖v‖), mul_nonneg ha hb]
      calc ‖a • u + b • v‖ ^ 2 / 2 ≤ (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) / 2 := by gcongr
        _ = a * (‖u‖ ^ 2 / 2) + b * (‖v‖ ^ 2 / 2) := by ring
    rw [convexRegularizer_iff]
    convert hconv.convex_epigraph using 2
    ext ⟨z, r⟩
    simp [ceG, norm_sq_eucl_one, EReal.coe_le_coe_iff]
  · have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ ((z 0) ^ 2 / 2 : ℝ)) :=
      ((PiLp.continuous_apply 2 _ 0).pow 2).div_const 2
    exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  · exact SimpleGraph.Connected.mk fun _ _ ↦ SimpleGraph.reachable_top
  · exact mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.2
      ⟨Matrix.completeConsensus_mem_rowStochastic, Matrix.completeConsensus_mem_colStochastic⟩
  · refine ⟨1 / 6, by norm_num, fun i j ↦ ⟨fun _ ↦ ?_, fun hnot ↦ ?_⟩⟩
    · simp only [W, Matrix.completeConsensus_apply, Fintype.card_fin]
      norm_num
    · simp at hnot
  · intro m hm
    rw [show W ^ m = Matrix.completeConsensus (Fin 3) from Matrix.completeConsensus_pow hm,
      sub_self, norm_zero]
    positivity
  · intro r _
    rw [Real.log_one, zero_div, add_zero]
    dsimp only [ceT]
    exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  · have hW_step : ∀ (v : Fin 3 → EuclideanSpace ℝ (Fin 1)),
        consensusStep W v = fun _ ↦ nodeAvg v := fun v ↦ by
      ext i k
      simp [W, consensusStep_apply, Matrix.completeConsensus_apply, nodeAvg_def, Finset.smul_sum]
    have hW_zero : ∀ k : ℕ, consensusRun W k (0 : Fin 3 → EuclideanSpace ℝ (Fin 1)) = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [consensusRun_succ, ih, hW_step]
        ext i j
        simp [nodeAvg_def]
    have hW_run : ∀ r : ℕ, consensusRun W (ceT r) (ceAltVec r) = 0 := fun r ↦ by
      have hsucc : ceT r = (ceT r - 1) + 1 := by simp [ceT]
      rw [hsucc, consensusRun_def, Function.iterate_succ_apply, hW_step, ceAltVec_nodeAvg]
      exact hW_zero _
    intro r i
    have hdist0 : distAdmmY0 W ceT 2 x lam r i = 0 := by
      simp [distAdmmY0_apply, x, lam, hW_run r]
    refine ⟨?_, ?_, ?_⟩
    · rw [hdist0, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
      intro z
      have hparam : 0 < (nnrealParam (Fin 3) 2)⁻¹ := inv_pos.2 (nnrealParam_pos (by norm_num))
      rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hparam,
        TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hparam, dist_eq_norm, dist_eq_norm]
      simp only [x0, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, ceG, Fin.isValue, PiLp.zero_apply, EReal.coe_zero, add_zero]
      rw [← EReal.coe_add]
      exact EReal.coe_nonneg.2 (by positivity)
    · rw [isMinOn_univ_iff]
      intro z
      have hpow : (-1 : ℝ) ^ (r + 1) = -((-1 : ℝ) ^ r) := by rw [pow_succ]; ring
      fin_cases i
      · simp [x, lam, x0, ceF, ceAltVec, ceVec, norm_sq_eucl_one, inner_eucl_one, hpow]
        nlinarith [sq_nonneg (z 0 + (-1 : ℝ) ^ r)]
      · simp [x, lam, x0, ceF, ceAltVec, ceVec, norm_sq_eucl_one, inner_eucl_one, hpow]
        nlinarith [sq_nonneg (z 0 - (-1 : ℝ) ^ r)]
      · simp [x, lam, x0, ceF, ceAltVec, norm_sq_eucl_one]
        linarith [sq_nonneg (z 0)]
    · have hpow : (-1 : ℝ) ^ (r + 1) = -((-1 : ℝ) ^ r) := by rw [pow_succ]; ring
      fin_cases i
      · ext k
        simp [x, lam, x0, ceAltVec, ceVec, hpow]
        ring
      · ext k
        simp [x, lam, x0, ceAltVec, ceVec, hpow]
        ring
      · ext k
        simp [x, lam, x0, ceAltVec]
  · refine ⟨1, fun r i ↦ ?_⟩
    have hnorm : ‖ceAltVec r i‖ ≤ 1 := by
      have h1 : ((-1 : ℝ) ^ r) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm r 2, pow_mul]
        norm_num
      rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_eucl_one]
      fin_cases i <;> simp [ceAltVec, ceVec, h1]
    exact ⟨hnorm, hnorm, by simp [x0]⟩
  · have hsub : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun k hk ↦ by omega⟩
    have hconst : (fun k : ℕ ↦ (x (2 * k), lam (2 * k), x0 (2 * k))) =
        fun _ ↦ (xStar, lamStar, x0Star) := funext fun k ↦ by
      simp [x, lam, x0, xStar, lamStar, x0Star, ceAltVec_even k]
    exact ((tendsto_const_nhds.congr (fun k ↦ (congrFun hconst k).symm)).mapClusterPt).of_comp
      hsub
  · intro hkkt
    have h00 : x0Star 0 = xStar 0 := (hkkt.2.2 0 1).1
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h00
    simp [x0Star, xStar, ceAltVec_zero_node, ceVec_apply] at hval

end Theorem7Counterexample

/-! ### 5. Counterexample to Un-repaired Lemma 11 -/

section Lemma11Counterexample

private noncomputable def ce2F (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if i = 0 then -((x 0) ^ 2 / 2) else (x 0) ^ 2 / 2

private noncomputable def ce2X (r : ℕ) (i : Fin 2) : EuclideanSpace ℝ (Fin 1) :=
  ceVec (if i = 0 then (5 / 4 : ℝ) * (16 / 15) ^ r else (3 / 4 : ℝ) * (16 / 15) ^ r)

private noncomputable def ce2Lam (r : ℕ) (i : Fin 2) : EuclideanSpace ℝ (Fin 1) :=
  ceVec (if i = 0 then (5 / 4 : ℝ) * (16 / 15) ^ r else -(3 / 4 : ℝ) * (16 / 15) ^ r)

private noncomputable def ce2X0 (r : ℕ) (i : Fin 2) : EuclideanSpace ℝ (Fin 1) :=
  if r = 0 then 0 else
    ceVec (if i = 0 then (21 / 16 : ℝ) * (16 / 15) ^ (r - 1)
      else (13 / 16 : ℝ) * (16 / 15) ^ (r - 1))

/-- Explicit two-node quadratic counterexample over `EuclideanSpace ℝ (Fin 1)` to the un-repaired
statement of the augmented-Lagrangian lower-boundedness lemma: even with `L = 1`, `β = 4`
(satisfying `(β - L) / 2 - L ^ 2 / β > 0`), `g = 0` (proper, convex, lower semicontinuous),
connected graph `⊤` on `Fin 2`, and a genuine distributed ADMM trajectory `(x, lam, x0)`, the
augmented Lagrangian is unbounded below and diverges to `-∞` along `r + 1`. -/
theorem lemma11_counterexample :
    ∃ (fᵢ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : EuclideanSpace ℝ (Fin 1) → EReal)
      (W : Matrix (Fin 2) (Fin 2) ℝ) (L β : ℝ) (t : ℕ → ℕ)
      (x lam x0 : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1)),
      0 < β ∧ L < β ∧ 0 < (β - L) / 2 - L ^ 2 / β ∧
      SmoothLocalObjectives L fᵢ ∧
      ProperAndLowerBounded fᵢ g ∧
      ConvexRegularizer g ∧
      LowerSemicontinuous g ∧
      (⊤ : SimpleGraph (Fin 2)).Connected ∧
      W ∈ doublyStochastic ℝ (Fin 2) ∧
      IsGraphWeightMatrix (⊤ : SimpleGraph (Fin 2)) W ∧
      (∀ r : ℕ, 1 ≤ t r) ∧
      IsDistributedAdmmTraj W t fᵢ g β x lam x0 ∧
      ∀ M : ℝ, ∃ r : ℕ, augLagrangian fᵢ g β (x r) (lam r) (x0 r) < (M : EReal) := by
  let g : EuclideanSpace ℝ (Fin 1) → EReal := fun _ ↦ 0
  let W : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (3 / 4 : ℝ) else 1 / 4
  let t : ℕ → ℕ := fun _ ↦ 1
  refine ⟨ce2F, g, W, 1, 4, t, ce2X, ce2Lam, ce2X0,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ le_rfl, ?_, ?_⟩
  · intro i
    have hplus : TauCeti.HasLipschitzGrad 1
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2)
        (gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2)) := by
      have h0 := TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 1))
      have hgrad : gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2) = id :=
        funext fun z ↦ by
          have hd := h0.hasFDerivAt z
          rw [show innerSL ℝ (id z) =
              InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (id z) from by ext v; rfl] at hd
          exact hd.hasGradientAt.gradient.trans
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm_apply_apply _)
      rwa [hgrad]
    have hminus : TauCeti.HasLipschitzGrad 1
        (-fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2)
        (gradient (-fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2)) := by
      have h0 := (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 1))).neg
      have hgrad : gradient (-fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2) = -id :=
        funext fun z ↦ by
          have hd := h0.hasFDerivAt z
          rw [show innerSL ℝ ((-id) z) =
              InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) ((-id) z) from by
            ext v; rfl] at hd
          exact hd.hasGradientAt.gradient.trans
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm_apply_apply _)
      rwa [hgrad]
    by_cases h0 : i = 0
    · have hi : ce2F i = (-fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2) :=
        funext fun z ↦ by simp [ce2F, h0, norm_sq_eucl_one]
      rw [hi]; exact hminus
    · have hi : ce2F i = fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2 :=
        funext fun z ↦ by simp [ce2F, h0, norm_sq_eucl_one]
      rw [hi]; exact hplus
  · refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, 0, fun z ↦ ?_⟩
    rw [totalObj_apply, Fin.sum_univ_two]
    simp [ce2F, g]
  · rw [convexRegularizer_iff]
    intro p₁ hp₁ p₂ hp₂ a b ha hb _
    simp only [Set.mem_ofPred_eq, g] at hp₁ hp₂ ⊢
    rw [EReal.coe_nonneg] at hp₁ hp₂ ⊢
    change 0 ≤ a * p₁.2 + b * p₂.2
    nlinarith
  · exact lowerSemicontinuous_const
  · exact SimpleGraph.Connected.mk fun _ _ ↦ SimpleGraph.reachable_top
  · rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · by_cases hij : i = j <;> simp [W, hij]; norm_num
    · rw [Fin.sum_univ_two]
      fin_cases i <;> simp [W] <;> norm_num
    · rw [Fin.sum_univ_two]
      fin_cases j <;> simp [W] <;> norm_num
  · refine ⟨1 / 8, by norm_num, fun i j ↦ ⟨fun _ ↦ ?_, fun hnot ↦ ?_⟩⟩
    · by_cases hij : i = j <;> simp [W, hij] <;> norm_num
    · simp at hnot
  · intro r i
    have hq : (16 / 15 : ℝ) ^ (r + 1) = (16 / 15 : ℝ) * (16 / 15) ^ r := pow_succ' _ _
    have hx0_eq : ce2X0 (r + 1) i = distAdmmY0 W t 4 ce2X ce2Lam r i := by
      fin_cases i <;> ext k <;>
        simp [ce2X0, distAdmmY0_apply, t, consensusRun_succ, consensusRun_zero,
          consensusStep_apply, W, Fin.sum_univ_two, ce2X, ce2Lam, ceVec] <;>
        ring
    refine ⟨?_, ?_, ?_⟩
    · rw [← hx0_eq, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
      intro z
      have hparam : 0 < (nnrealParam (Fin 2) 4)⁻¹ := inv_pos.2 (nnrealParam_pos (by norm_num))
      rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hparam,
        TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hparam, dist_eq_norm, dist_eq_norm]
      simp only [g, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, EReal.coe_zero, zero_add]
      exact EReal.coe_nonneg.2 (by positivity)
    · rw [isMinOn_univ_iff]
      intro z
      fin_cases i
      · simp [ce2F, ce2X, ce2Lam, ce2X0, ceVec, norm_sq_eucl_one, inner_eucl_one, hq]
        nlinarith [sq_nonneg (z 0 - (4 / 3 : ℝ) * (16 / 15 : ℝ) ^ r)]
      · simp [ce2F, ce2X, ce2Lam, ce2X0, ceVec, norm_sq_eucl_one, inner_eucl_one, hq]
        nlinarith [sq_nonneg (z 0 - (4 / 5 : ℝ) * (16 / 15 : ℝ) ^ r)]
    · fin_cases i
      · ext k
        simp [ce2X, ce2Lam, ce2X0, ceVec, hq]
        ring
      · ext k
        simp [ce2X, ce2Lam, ce2X0, ceVec, hq]
        ring
  · have haug_val : ∀ r : ℕ,
        augLagrangian ce2F g 4 (ce2X (r + 1)) (ce2Lam (r + 1)) (ce2X0 (r + 1)) =
          ((((-7631 / 14400 : ℝ) * ((16 / 15 : ℝ) ^ 2) ^ r : ℝ) : EReal)) := fun r ↦ by
      have hg_fin : ∀ i : Fin 2, g (ce2X0 (r + 1) i) ≠ ⊥ ∧ g (ce2X0 (r + 1) i) ≠ ⊤ :=
        fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
      have hq : (16 / 15 : ℝ) ^ (r + 1) = (16 / 15 : ℝ) * (16 / 15) ^ r := pow_succ' _ _
      have hpow_sq : ((16 / 15 : ℝ) ^ r) ^ 2 = ((16 / 15 : ℝ) ^ 2) ^ r := by
        rw [← pow_mul, mul_comm r 2, pow_mul]
      rw [← hpow_sq, augLagrangian_eq_coe_augLagrangianReal hg_fin, EReal.coe_eq_coe_iff,
        augLagrangianReal_apply, Fin.sum_univ_two]
      simp [localAugLag_apply, g, ce2F, ce2X, ce2Lam, ce2X0, ceVec, norm_sq_eucl_one,
        inner_eucl_one, hq]
      ring
    intro M
    have hpow_top : Tendsto (fun r : ℕ ↦ ((16 / 15 : ℝ) ^ 2) ^ r) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    obtain ⟨r, hr⟩ := (hpow_top.eventually_gt_atTop ((-M) * (14400 / 7631))).exists
    refine ⟨r + 1, ?_⟩
    rw [haug_val r, EReal.coe_lt_coe_iff]
    linarith

end Lemma11Counterexample

/-! ### 6. Sparse PCA Witness for Repaired Theorem `\label{main_theorem_sync}` -/

section RepairedTheorem7Witness

private def witnessP : Fin 4 → Matrix (Fin 1) (Fin 2) ℝ
  | 0 => Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  | 1 => Matrix.of fun _ j ↦ if j = 1 then (1 : ℝ) else 0
  | 2 => Matrix.of fun _ _ ↦ (1 : ℝ)
  | 3 => Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else -1

private lemma witnessP_ne_zero (i : Fin 4) : witnessP i ≠ 0 := by
  intro h
  have h0 : ∀ j : Fin 2, witnessP i 0 j = 0 := fun j ↦ by
    rw [h]; simp
  fin_cases i
  · have hz := h0 0; simp [witnessP] at hz
  · have hz := h0 1; simp [witnessP] at hz
  · have hz := h0 0; simp [witnessP] at hz
  · have hz := h0 0; simp [witnessP] at hz

private noncomputable def witnessXInit : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else 0
  | 1 => WithLp.toLp 2 fun j : Fin 2 ↦ if j = 1 then (1 : ℝ) else 0
  | 2 => WithLp.toLp 2 fun _ : Fin 2 ↦ (1 / 2 : ℝ)
  | 3 => WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then (-1 / 2 : ℝ) else 1 / 2

private lemma witnessXInit_norm_le_one (i : Fin 4) : ‖witnessXInit i‖ ≤ 1 := by
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  fin_cases i <;> simp [witnessXInit] <;> norm_num

/-- Concrete non-degenerate Sparse PCA witness (`n = 4, m = 1, p = 2`) on the non-complete ring
graph `SimpleGraph.cycleGraph 4` with Metropolis–Hastings weights (verifying vanishing non-edge
weight `W 0 2 = 0`), `λ = 1`, `β = 4 * L + 1`, logarithmic consensus schedule, and nonzero
non-consensus initialization (`x 0 ≠ 0`, `lamSeq 0 ≠ 0`, `0 < disagreementGap (x 0)`, and
`¬ IsKKTPoint` at `r = 0`), certifying every hypothesis of the repaired convergence theorem,
iterate boundedness, existence of a KKT cluster point, and vanishing `disagreementGap` and
`proximalGradGap` at the cluster point. -/
theorem sparsePca_repaired_theorem7_witness :
    ∃ (P : Fin 4 → Matrix (Fin 1) (Fin 2) ℝ)
      (L β c ρ : ℝ) (t : ℕ → ℕ)
      (x lamSeq x0 : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 2))
      (xStar lamStar x0Star : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin 4, P i ≠ 0) ∧
      0 < L ∧ 0 < β ∧ 0 < (β - L) / 2 - L ^ 2 / β ∧
      SmoothLocalObjectives L (sparsePcaLocalObj P) ∧
      ProperAndLowerBounded (sparsePcaLocalObj P) (sparsePcaReg (p := 2) 1) ∧
      IsProperLscConvex (sparsePcaReg (p := 2) 1) ∧
      (SimpleGraph.cycleGraph 4).Connected ∧
      metropolisWeights (SimpleGraph.cycleGraph 4) ∈ doublyStochastic ℝ (Fin 4) ∧
      IsGraphWeightMatrix (SimpleGraph.cycleGraph 4)
        (metropolisWeights (SimpleGraph.cycleGraph 4)) ∧
      metropolisWeights (SimpleGraph.cycleGraph 4) 0 2 = 0 ∧
      0 < c ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ m ≥ 1, ‖metropolisWeights (SimpleGraph.cycleGraph 4) ^ m -
        Matrix.completeConsensus (Fin 4)‖ ≤ c * ρ ^ m) ∧
      IsLogConsensusSchedule c ρ 1 t ∧
      IsDistributedAdmmTraj (metropolisWeights (SimpleGraph.cycleGraph 4)) t
        (sparsePcaLocalObj P) (sparsePcaReg (p := 2) 1) β x lamSeq x0 ∧
      x 0 ≠ 0 ∧ lamSeq 0 ≠ 0 ∧ 0 < disagreementGap (x 0) ∧
      ¬ IsKKTPoint (sparsePcaLocalObj P) (sparsePcaReg (p := 2) 1) (x 0) (lamSeq 0) (x0 0) ∧
      (∃ M : ℝ, ∀ (r : ℕ) (i : Fin 4),
        ‖x r i‖ ≤ M ∧ ‖lamSeq r i‖ ≤ M ∧ ‖x0 r i‖ ≤ M) ∧
      MapClusterPt (xStar, lamStar, x0Star) atTop (fun r ↦ (x r, lamSeq r, x0 r)) ∧
      IsKKTPoint (sparsePcaLocalObj P) (sparsePcaReg (p := 2) 1) xStar lamStar x0Star ∧
      disagreementGap xStar = 0 ∧
      proximalGradGap (sparsePcaLocalObj P) (sparsePcaReg (p := 2) 1) xStar = 0 := by
  let L : ℝ := 2 * Finset.univ.sup' Finset.univ_nonempty
    fun i : Fin 4 ↦ ‖(witnessP i)ᵀ * witnessP i‖
  let β : ℝ := 4 * L + 1
  have hL_ge_two : 2 ≤ L := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else 0
    have he0_norm : ‖e₀‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two]
      simp [e₀]
    have hmul_norm : ‖WithLp.toLp 2 ((witnessP 0) *ᵥ e₀.ofLp)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_one]
      simp [witnessP, e₀, Matrix.mulVec, dotProduct]
    have hnorm_ge : 1 ≤ ‖witnessP 0‖ := by
      have hmul := Matrix.l2_opNorm_mulVec (witnessP 0) e₀
      simpa [hmul_norm, he0_norm] using hmul
    have hGram_ge : 1 ≤ ‖(witnessP 0)ᵀ * witnessP 0‖ := by
      have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (witnessP 0)
      rw [show (witnessP 0)ᴴ = (witnessP 0)ᵀ from rfl] at h1
      rw [h1]
      nlinarith
    have hsup := Finset.le_sup' (fun i : Fin 4 ↦ ‖(witnessP i)ᵀ * witnessP i‖)
      (Finset.mem_univ (0 : Fin 4))
    dsimp only [L]
    linarith
  have hL_pos : 0 < L := by linarith
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hLβ : L < β := by dsimp [β]; linarith
  have h2Lβ : 2 * L < β := by dsimp [β]; linarith
  have hα : 0 < (β - L) / 2 - L ^ 2 / β := by
    have hnum : 0 < β * (β - L) - 2 * L ^ 2 := by
      dsimp [β]
      nlinarith
    have hdiv : (β - L) / 2 - L ^ 2 / β = (β * (β - L) - 2 * L ^ 2) / (2 * β) := by
      field_simp [hβ_pos.ne']
    rw [hdiv]
    positivity
  have hL_smooth : SmoothLocalObjectives L (sparsePcaLocalObj witnessP) :=
    sparsePcaLocalObj_smoothLocalObjectives witnessP
  have hproper : ProperAndLowerBounded (sparsePcaLocalObj witnessP) (sparsePcaReg (p := 2) 1) :=
    sparsePca_properAndLowerBounded witnessP zero_le_one
  have hg : IsProperLscConvex (sparsePcaReg (p := 2) 1) :=
    sparsePcaReg_isProperLscConvex zero_le_one
  have hG_conn : (SimpleGraph.cycleGraph 4).Connected :=
    SimpleGraph.connected_cycleGraph_add_one (n := 3)
  let W : Matrix (Fin 4) (Fin 4) ℝ := metropolisWeights (SimpleGraph.cycleGraph 4)
  have hW_ds : W ∈ doublyStochastic ℝ (Fin 4) := metropolisWeights_mem_doublyStochastic _
  have hW_wt : IsGraphWeightMatrix (SimpleGraph.cycleGraph 4) W :=
    metropolisWeights_isGraphWeightMatrix _
  have hW_zero : W 0 2 = 0 := by
    refine metropolisWeights_not_adj (by decide) ?_
    rw [SimpleGraph.cycleGraph_adj (n := 2)]
    decide
  obtain ⟨c, hc, ρ, hρ, hW_rate⟩ := cycleGraph_metropolis_consensus_rate (by decide : 1 ≤ 4)
  let t : ℕ → ℕ :=
    fun r ↦ Nat.ceil ((1 + 1) / Real.log ρ⁻¹ * Real.log r + Real.log c / Real.log ρ⁻¹) + 1
  have ht : IsLogConsensusSchedule c ρ 1 t := by
    intro r _
    dsimp only [t]
    exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  let lamInit : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ -gradient (sparsePcaLocalObj witnessP i) (witnessXInit i)
  obtain ⟨x, lamSeq, x0, hxInit, hlamInit, hx0Init, htraj⟩ :=
    sparsePca_exists_isDistributedAdmmTraj witnessP zero_le_one hLβ W t
      witnessXInit lamInit witnessXInit
  have hx0_ne_zero : x 0 ≠ 0 := by
    intro h
    have hval := congrArg (fun f : Fin 4 → EuclideanSpace ℝ (Fin 2) ↦ f 0 0) h
    rw [hxInit] at hval
    simp [witnessXInit] at hval
  have hlam0_ne_zero : lamSeq 0 ≠ 0 := by
    intro h
    have hval := congrArg (fun f : Fin 4 → EuclideanSpace ℝ (Fin 2) ↦ f 0 0) h
    rw [hlamInit] at hval
    simp [lamInit, gradient_sparsePcaLocalObj, witnessP, witnessXInit, Matrix.mulVec,
      Matrix.mul_apply, dotProduct] at hval
  have hdis_pos : 0 < disagreementGap (x 0) := by
    refine lt_of_le_of_ne (disagreementGap_nonneg (x 0)) (fun heq ↦ ?_)
    have h0 : ‖x 0 0 - nodeAvg (x 0)‖ = 0 :=
      le_antisymm (heq ▸ norm_sub_nodeAvg_le_disagreementGap (x 0) 0) (norm_nonneg _)
    have h1 : ‖x 0 1 - nodeAvg (x 0)‖ = 0 :=
      le_antisymm (heq ▸ norm_sub_nodeAvg_le_disagreementGap (x 0) 1) (norm_nonneg _)
    have hx01 : x 0 0 = x 0 1 :=
      (sub_eq_zero.mp (norm_eq_zero.mp h0)).trans (sub_eq_zero.mp (norm_eq_zero.mp h1)).symm
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx01
    rw [hxInit] at hval
    simp [witnessXInit] at hval
  have hnot_kkt0 :
      ¬ IsKKTPoint (sparsePcaLocalObj witnessP) (sparsePcaReg (p := 2) 1)
        (x 0) (lamSeq 0) (x0 0) := fun hkkt0 ↦
    hdis_pos.ne' (disagreementGap_eq_zero_of_isKKTPoint hkkt0)
  have hx0_bound : ∀ (r : ℕ) (i : Fin 4), ‖x0 r i‖ ≤ 1 := fun r i ↦ by
    cases r with
    | zero => rw [hx0Init]; exact witnessXInit_norm_le_one i
    | succ r =>
      have hne := apply_ne_top_of_mem_moreauYosidaResolvent_of_proper hg.isProperPotential
        (inv_pos.2 (nnrealParam_pos hβ_pos)) (htraj.x0_mem_resolvent r i)
      have hsq : ‖x0 (r + 1) i‖ ^ 2 ≤ 1 := by
        by_contra! hgt
        exact hne.2 (sparsePcaReg_of_one_lt_norm_sq 1 hgt)
      nlinarith [norm_nonneg (x0 (r + 1) i)]
  have hgrad0 : ∀ i : Fin 4, gradient (sparsePcaLocalObj witnessP i) 0 = 0 := fun i ↦ by
    rw [gradient_sparsePcaLocalObj]
    ext k
    simp
  have hgrad_le : ∀ (i : Fin 4) (z : EuclideanSpace ℝ (Fin 2)),
      ‖gradient (sparsePcaLocalObj witnessP i) z‖ ≤ L * ‖z‖ := fun i z ↦ by
    simpa [hgrad0 i, sub_zero] using (hL_smooth.hasLipschitzGrad i).lipschitz z 0
  have hlam_le : ∀ (r : ℕ) (i : Fin 4), ‖lamSeq r i‖ ≤ L * ‖x r i‖ := fun r i ↦ by
    cases r with
    | zero =>
      rw [hlamInit, hxInit]
      dsimp only [lamInit]
      rw [norm_neg]
      exact hgrad_le i (witnessXInit i)
    | succ r =>
      have hgd := htraj.grad_add_dual_eq_zero hL_smooth r i
      rw [eq_neg_of_add_eq_zero_right hgd, norm_neg]
      exact hgrad_le i (x (r + 1) i)
  let B : ℝ := β / (β - 2 * L)
  have hB_pos : 0 < B := div_pos hβ_pos (sub_pos.2 h2Lβ)
  have hone_le_B : 1 ≤ B := (one_le_div (sub_pos.2 h2Lβ)).2 (by linarith)
  have hB_id : β + L * B = (β - L) * B := by
    have hne : β - 2 * L ≠ 0 := (sub_pos.2 h2Lβ).ne'
    dsimp [B]
    rw [mul_div_assoc', mul_div_assoc', eq_div_iff hne, add_mul, div_mul_cancel₀ _ hne]
    ring
  have hx_bound : ∀ (r : ℕ) (i : Fin 4), ‖x r i‖ ≤ B := by
    intro r
    induction r with
    | zero =>
      intro i
      rw [hxInit]
      exact (witnessXInit_norm_le_one i).trans hone_le_B
    | succ r ih =>
      intro i
      have h1 := htraj.grad_add_dual_eq_zero hL_smooth r i
      have h2 := htraj.dual_update r i
      have heq : β • x (r + 1) i =
          (β • x0 (r + 1) i - lamSeq r i) -
            gradient (sparsePcaLocalObj witnessP i) (x (r + 1) i) := by
        rw [h2, smul_sub] at h1
        rw [← sub_eq_zero]
        calc β • x (r + 1) i - ((β • x0 (r + 1) i - lamSeq r i) -
            gradient (sparsePcaLocalObj witnessP i) (x (r + 1) i))
            = gradient (sparsePcaLocalObj witnessP i) (x (r + 1) i) +
                (lamSeq r i + (β • x (r + 1) i - β • x0 (r + 1) i)) := by module
          _ = 0 := h1
      have hnorm : β * ‖x (r + 1) i‖ ≤
          β * ‖x0 (r + 1) i‖ + ‖lamSeq r i‖ +
            ‖gradient (sparsePcaLocalObj witnessP i) (x (r + 1) i)‖ := by
        calc β * ‖x (r + 1) i‖ = ‖β • x (r + 1) i‖ := by
              rw [norm_smul, Real.norm_of_nonneg hβ_pos.le]
          _ = ‖(β • x0 (r + 1) i - lamSeq r i) -
                gradient (sparsePcaLocalObj witnessP i) (x (r + 1) i)‖ := by rw [heq]
          _ ≤ ‖β • x0 (r + 1) i - lamSeq r i‖ +
                ‖gradient (sparsePcaLocalObj witnessP i) (x (r + 1) i)‖ := norm_sub_le _ _
          _ ≤ (‖β • x0 (r + 1) i‖ + ‖lamSeq r i‖) +
                ‖gradient (sparsePcaLocalObj witnessP i) (x (r + 1) i)‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
          _ = β * ‖x0 (r + 1) i‖ + ‖lamSeq r i‖ +
                ‖gradient (sparsePcaLocalObj witnessP i) (x (r + 1) i)‖ := by
              rw [norm_smul, Real.norm_of_nonneg hβ_pos.le]
      have hstep : (β - L) * ‖x (r + 1) i‖ ≤ (β - L) * B := by
        have hx0_le : β * ‖x0 (r + 1) i‖ ≤ β := by
          simpa using mul_le_mul_of_nonneg_left (hx0_bound (r + 1) i) hβ_pos.le
        have hlam_i : ‖lamSeq r i‖ ≤ L * B :=
          (hlam_le r i).trans (mul_le_mul_of_nonneg_left (ih i) hL_pos.le)
        have hgrad_i := hgrad_le i (x (r + 1) i)
        linarith
      exact le_of_mul_le_mul_left hstep (sub_pos.2 hLβ)
  let M : ℝ := max B (L * B)
  have hbdd : ∃ M0 : ℝ, ∀ (r : ℕ) (i : Fin 4),
      ‖x r i‖ ≤ M0 ∧ ‖lamSeq r i‖ ≤ M0 ∧ ‖x0 r i‖ ≤ M0 :=
    ⟨M, fun r i ↦ ⟨(hx_bound r i).trans (le_max_left _ _),
      ((hlam_le r i).trans (mul_le_mul_of_nonneg_left (hx_bound r i) hL_pos.le)).trans
        (le_max_right _ _),
      (hx0_bound r i).trans (hone_le_B.trans (le_max_left _ _))⟩⟩
  obtain ⟨xStar, lamStar, x0Star, hcluster, hkkt⟩ :=
    exists_kkt_clusterPt_of_bounded hL_smooth hproper hg.convex_epigraph hg.lowerSemicontinuous
      hβ_pos hα htraj hbdd hc hρ hW_rate zero_lt_one ht
  exact ⟨witnessP, L, β, c, ρ, t, x, lamSeq, x0, xStar, lamStar, x0Star,
    witnessP_ne_zero, hL_pos, hβ_pos, hα, hL_smooth, hproper, hg, hG_conn, hW_ds, hW_wt,
    hW_zero, hc, hρ, hW_rate, ht, htraj, hx0_ne_zero, hlam0_ne_zero, hdis_pos, hnot_kkt0,
    hbdd, hcluster, hkkt,
    disagreementGap_eq_zero_of_isKKTPoint hkkt,
    proximalGradGap_eq_zero_of_isKKTPoint hg hkkt⟩

end RepairedTheorem7Witness

end Papers.arxiv_2312_03958
