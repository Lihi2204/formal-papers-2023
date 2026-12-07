module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Giri, Aleksandra Grzesiek,
   Wojciech Żuławiński, S. Sundar, Agnieszka Wyłomańska, "The modified Yule-Walker method for
   multidimensional infinite-variance periodic autoregressive model of order 1",
   arXiv:2308.11293 (v2), https://arxiv.org/abs/2308.11293, DOI:
   https://doi.org/10.1007/s42952-022-00191-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MultivariateStable.SymmetricStable
public import PaperLib.Probability.AffineRecurrence.Basic
public import PaperLib.Statistics.TimeSeries.ARMAFilter

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi

/-!
# Multivariate $\alpha$-Stable Periodic Autoregressive Models of Order 1

This module formalizes Section 3 of Giri, Grzesiek, Żuławiński, Sundar, and Wyłomańska
(`arXiv:2308.11293v2`) under standard Lean axioms. It develops Euclidean matrix-vector
application, periodic functions and backward transition matrix products, one-dimensional and
multivariate $S\alpha S$ periodic autoregressive models (`PAR(p)` and `PAR(1)`), the reduction of
period $T = 1$ to constant-coefficient autoregression, existence and uniqueness of the causal
moving-average solution for $1 < \alpha \le 2$ under absolute transition summability, a
period-block exponential-stability criterion, and the diagonal simplification.

## Main declarations

- `Papers.arxiv_2308_11293.applyMatrix`: Euclidean space application `WithLp.toLp 2 (A *ᵥ v.ofLp)`
  with algebraic, regularity, operator-norm, and $\ell^1$ bounds.
- `Papers.arxiv_2308_11293.IsPeriodicFn`, `Papers.arxiv_2308_11293.parTransition`: integer-time
  $T$-periodicity and backward transition products `sreProd Θ t j`.
- `Papers.arxiv_2308_11293.IsOneDimPARNoise`, `Papers.arxiv_2308_11293.IsOneDimPARModel`,
  `Papers.arxiv_2308_11293.IsMultivariatePARNoise`,
  `Papers.arxiv_2308_11293.IsMultivariatePARModel`,
  `Papers.arxiv_2308_11293.IsMultivariatePAR1Model`: one-dimensional and multivariate
  $S\alpha S$ periodic autoregressive models and period-1 constant-coefficient reductions.
- `Papers.arxiv_2308_11293.IsAbsSummableTransition`,
  `Papers.arxiv_2308_11293.par1CausalSolution`,
  `Papers.arxiv_2308_11293.isMultivariatePAR1Model_par1CausalSolution`,
  `Papers.arxiv_2308_11293.par1CausalSolution_unique_of_L1_bdd`,
  `Papers.arxiv_2308_11293.integral_par1CausalSolution_eq_zero`: causal series convergence,
  uniform $L^1$ boundedness, $L^1$ partial-sum approximation, model satisfaction, uniqueness among
  $L^1$-bounded solutions, and zero mean.
- `Papers.arxiv_2308_11293.isAbsSummableTransition_of_isExpStableMatrix`,
  `Papers.arxiv_2308_11293.diagPeriodProd`,
  `Papers.arxiv_2308_11293.parTransition_diagonal_period`,
  `Papers.arxiv_2308_11293.isAbsSummableTransition_diagonal_iff`: period-block contraction
  criterion and diagonal coefficient simplification.

## Source correspondence

- `main.tex` (`arXiv:2308.11293v2`), Section 3 (lines 223–303):
  Definition 1 (`PAR_def`), Definition 2 (`PARm_def`), Remark 1, Eqs. `(main2)`, `(g)`, `(cond1)`,
  and Eqs. `(gki1)`–`(AandD)`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2308_11293

/-! ### 1. Euclidean Matrix-Vector Application -/

section ApplyMatrix

variable {m : ℕ}

/-- Application of a real $m \times m$ matrix $A$ to a Euclidean vector $v \in \mathbb{R}^m$. -/
def applyMatrix (A : Matrix (Fin m) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (A *ᵥ v.ofLp)

/-- Definitional unfolding of `applyMatrix`. -/
lemma applyMatrix_def (A : Matrix (Fin m) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    applyMatrix A v = WithLp.toLp 2 (A *ᵥ v.ofLp) := rfl

private lemma applyMatrix_eq_toEuclideanCLM (A : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    applyMatrix A v = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) A v := by
  ext i; simp [applyMatrix]

/-- Coordinate formula for `applyMatrix`. -/
@[simp, grind =]
lemma applyMatrix_apply (A : Matrix (Fin m) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m))
    (i : Fin m) : applyMatrix A v i = ∑ j : Fin m, A i j * v j := rfl

/-- Applying the identity matrix acts as the identity on Euclidean space. -/
@[simp, grind =]
lemma applyMatrix_one (v : EuclideanSpace ℝ (Fin m)) :
    applyMatrix (1 : Matrix (Fin m) (Fin m) ℝ) v = v := by
  ext i; simp [Matrix.one_apply]

/-- Applying the zero matrix returns the zero vector. -/
@[simp, grind =]
lemma zero_applyMatrix (v : EuclideanSpace ℝ (Fin m)) :
    applyMatrix (0 : Matrix (Fin m) (Fin m) ℝ) v = 0 := by
  ext i; simp

/-- Applying any matrix to the zero vector returns zero. -/
@[simp, grind =]
lemma applyMatrix_zero (A : Matrix (Fin m) (Fin m) ℝ) : applyMatrix A 0 = 0 := by
  ext i; simp

/-- Multiplicativity: `applyMatrix (A * B) v = applyMatrix A (applyMatrix B v)`. -/
@[simp, grind =]
lemma applyMatrix_mul (A B : Matrix (Fin m) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    applyMatrix (A * B) v = applyMatrix A (applyMatrix B v) := by
  simp only [applyMatrix_eq_toEuclideanCLM, map_mul]; rfl

/-- Additivity of `applyMatrix` in the vector argument. -/
@[simp, grind =]
lemma applyMatrix_add (A : Matrix (Fin m) (Fin m) ℝ) (v w : EuclideanSpace ℝ (Fin m)) :
    applyMatrix A (v + w) = applyMatrix A v + applyMatrix A w := by
  simp only [applyMatrix_eq_toEuclideanCLM, map_add]

/-- Additivity of `applyMatrix` in the matrix argument. -/
@[simp, grind =]
lemma add_applyMatrix (A B : Matrix (Fin m) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    applyMatrix (A + B) v = applyMatrix A v + applyMatrix B v := by
  ext i; simp [add_mul, Finset.sum_add_distrib]

/-- Negation in the vector argument passes through `applyMatrix`. -/
@[simp]
lemma applyMatrix_neg (A : Matrix (Fin m) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    applyMatrix A (-v) = -applyMatrix A v := by
  simp only [applyMatrix_eq_toEuclideanCLM, map_neg]

/-- Subtraction in the vector argument passes through `applyMatrix`. -/
@[simp]
lemma applyMatrix_sub (A : Matrix (Fin m) (Fin m) ℝ) (v w : EuclideanSpace ℝ (Fin m)) :
    applyMatrix A (v - w) = applyMatrix A v - applyMatrix A w := by
  simp only [applyMatrix_eq_toEuclideanCLM, map_sub]

/-- Scalar homogeneity of `applyMatrix` in the vector argument. -/
@[simp, grind =]
lemma applyMatrix_smul (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    applyMatrix A (c • v) = c • applyMatrix A v := by
  simp only [applyMatrix_eq_toEuclideanCLM, map_smul]

/-- Scalar homogeneity of `applyMatrix` in the matrix argument. -/
@[simp]
lemma smul_applyMatrix (c : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    applyMatrix (c • A) v = c • applyMatrix A v := by
  ext i; simp [Finset.mul_sum, mul_assoc]

/-- Continuity of `applyMatrix A` on `EuclideanSpace ℝ (Fin m)`. -/
@[fun_prop]
lemma continuous_applyMatrix (A : Matrix (Fin m) (Fin m) ℝ) : Continuous (applyMatrix A) := by
  have h : applyMatrix A = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) A :=
    funext (applyMatrix_eq_toEuclideanCLM A)
  rw [h]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) A).continuous

/-- Measurability of `applyMatrix A` on `EuclideanSpace ℝ (Fin m)`. -/
@[fun_prop]
lemma measurable_applyMatrix (A : Matrix (Fin m) (Fin m) ℝ) : Measurable (applyMatrix A) :=
  (continuous_applyMatrix A).measurable

/-- Operator norm bound `‖applyMatrix A v‖ ≤ ‖A‖ * ‖v‖`. -/
lemma norm_applyMatrix_le (A : Matrix (Fin m) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    ‖applyMatrix A v‖ ≤ ‖A‖ * ‖v‖ := by
  rw [applyMatrix_eq_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) A).le_opNorm v

/-- Entrywise $\ell^1$ bound `‖applyMatrix A v‖ ≤ (∑ r, ∑ l, |A r l|) * ‖v‖`. -/
lemma norm_applyMatrix_le_l1 (A : Matrix (Fin m) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    ‖applyMatrix A v‖ ≤ (∑ r : Fin m, ∑ l : Fin m, |A r l|) * ‖v‖ := by
  have hdecomp :
      applyMatrix A v = ∑ r : Fin m, (applyMatrix A v r) • EuclideanSpace.single r (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hnorm_sum : ‖applyMatrix A v‖ ≤ ∑ r : Fin m, |applyMatrix A v r| := by
    calc
      ‖applyMatrix A v‖
          = ‖∑ r : Fin m, (applyMatrix A v r) • EuclideanSpace.single r (1 : ℝ)‖ :=
            congrArg norm hdecomp
      _ ≤ ∑ r : Fin m, ‖(applyMatrix A v r) • EuclideanSpace.single r (1 : ℝ)‖ :=
            norm_sum_le _ _
      _ = ∑ r : Fin m, |applyMatrix A v r| := Finset.sum_congr rfl fun r _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
  refine hnorm_sum.trans ?_
  calc
    ∑ r : Fin m, |applyMatrix A v r|
        ≤ ∑ r : Fin m, ∑ l : Fin m, |A r l| * |v l| := Finset.sum_le_sum fun r _ ↦ by
            rw [applyMatrix_apply]
            simpa only [abs_mul] using
              Finset.abs_sum_le_sum_abs (fun l : Fin m ↦ A r l * v l) Finset.univ
    _ ≤ ∑ r : Fin m, ∑ l : Fin m, |A r l| * ‖v‖ := Finset.sum_le_sum fun r _ ↦
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
            (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v l) (abs_nonneg _)
    _ = (∑ r : Fin m, ∑ l : Fin m, |A r l|) * ‖v‖ := by simp_rw [← Finset.sum_mul]

/-- The $\ell^2$ operator norm of a matrix is bounded above by its entrywise $\ell^1$ sum. -/
lemma opNorm_le_entrywise_l1 (A : Matrix (Fin m) (Fin m) ℝ) :
    ‖A‖ ≤ ∑ r : Fin m, ∑ l : Fin m, |A r l| := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun v ↦ ?_
  rw [← applyMatrix_eq_toEuclideanCLM]
  exact norm_applyMatrix_le_l1 A v

/-- Adjoint identity `⟪u, applyMatrix A v⟫ = ⟪applyMatrix Aᵀ u, v⟫`. -/
lemma inner_applyMatrix_eq_transpose (A : Matrix (Fin m) (Fin m) ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) : ⟪u, applyMatrix A v⟫ = ⟪applyMatrix Aᵀ u, v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, applyMatrix_apply,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

end ApplyMatrix

/-! ### 2. Periodicity and Backward Transition Matrix Products -/

section PeriodicityAndTransition

/-- A function `f : ℤ → E` is $T$-periodic if $T > 0$ and $f(t + T) = f(t)$ for all
$t \in \mathbb{Z}$. -/
def IsPeriodicFn {E : Type*} (T : ℕ) (f : ℤ → E) : Prop :=
  0 < T ∧ ∀ t : ℤ, f (t + T) = f t

/-- Definitional unfolding of `IsPeriodicFn`. -/
lemma isPeriodicFn_def {E : Type*} (T : ℕ) (f : ℤ → E) :
    IsPeriodicFn T f = (0 < T ∧ ∀ t : ℤ, f (t + T) = f t) := rfl

/-- Characterization of `IsPeriodicFn`. -/
@[grind =]
lemma isPeriodicFn_iff {E : Type*} (T : ℕ) (f : ℤ → E) :
    IsPeriodicFn T f ↔ 0 < T ∧ ∀ t : ℤ, f (t + T) = f t := Iff.rfl

namespace IsPeriodicFn

variable {E : Type*} {T : ℕ} {f : ℤ → E}

/-- Positivity of the period `T`. -/
lemma pos (hf : IsPeriodicFn T f) : 0 < T := hf.1

/-- Forward shift by one period `T`. -/
lemma add_period (hf : IsPeriodicFn T f) (t : ℤ) : f (t + (T : ℤ)) = f t := hf.2 t

/-- Backward shift by one period `T`. -/
lemma sub_period (hf : IsPeriodicFn T f) (t : ℤ) : f (t - (T : ℤ)) = f t := by
  simpa only [sub_add_cancel] using (hf.add_period (t - (T : ℤ))).symm

/-- Invariance under adding a nonnegative integer multiple `n * T` of the period. -/
lemma add_nat_mul (hf : IsPeriodicFn T f) (t : ℤ) (n : ℕ) :
    f (t + (n : ℤ) * (T : ℤ)) = f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show t + ((n + 1 : ℕ) : ℤ) * (T : ℤ) = (t + (n : ℤ) * (T : ℤ)) + (T : ℤ) by
      push_cast; ring, hf.add_period, ih]

/-- Invariance under subtracting a nonnegative integer multiple `n * T` of the period. -/
lemma sub_nat_mul (hf : IsPeriodicFn T f) (t : ℤ) (n : ℕ) :
    f (t - (n : ℤ) * (T : ℤ)) = f t := by
  simpa only [sub_add_cancel] using (hf.add_nat_mul (t - (n : ℤ) * (T : ℤ)) n).symm

/-- Invariance under adding an arbitrary integer multiple `n * T` of the period. -/
lemma add_int_mul (hf : IsPeriodicFn T f) (t n : ℤ) : f (t + n * (T : ℤ)) = f t := by
  cases n with
  | ofNat k => exact hf.add_nat_mul t k
  | negSucc k => rw [Int.negSucc_eq, neg_mul, ← sub_eq_add_neg]; exact hf.sub_nat_mul t (k + 1)

end IsPeriodicFn

/-- Periodicity reduction at `T = 1`: a function on `ℤ` has period `1` iff it is constant. -/
theorem isPeriodicFn_one_iff {E : Type*} (f : ℤ → E) :
    IsPeriodicFn 1 f ↔ ∀ t : ℤ, f t = f 0 :=
  ⟨fun hf t ↦ by simpa only [zero_add, Nat.cast_one, mul_one] using hf.add_int_mul 0 t,
   fun hf ↦ ⟨Nat.one_pos, fun t ↦ by simp only [Nat.cast_one]; rw [hf (t + 1), hf t]⟩⟩

/-- Backward transition matrix product
$g(t, t - j + 1) = \Theta(t) \Theta(t-1) \cdots \Theta(t-j+1)$ of length $j$ with
$g(t, t+1) = I$. -/
def parTransition {m : ℕ} (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ) (t : ℤ) (j : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  ProbabilityTheory.AffineRecurrence.sreProd Θ t j

/-- Definitional unfolding of `parTransition`. -/
lemma parTransition_def {m : ℕ} (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ) (t : ℤ) (j : ℕ) :
    parTransition Θ t j = ProbabilityTheory.AffineRecurrence.sreProd Θ t j := rfl

/-- At lag length `0`, `parTransition Θ t 0 = 1`. -/
@[simp, grind =]
lemma parTransition_zero {m : ℕ} (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ) (t : ℤ) :
    parTransition Θ t 0 = 1 := rfl

/-- At lag length `1`, `parTransition Θ t 1 = Θ t`. -/
@[grind =]
lemma parTransition_one {m : ℕ} (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ) (t : ℤ) :
    parTransition Θ t 1 = Θ t :=
  ProbabilityTheory.AffineRecurrence.sreProd_one Θ t

/-- Right-recursion step `parTransition Θ t (j + 1) = parTransition Θ t j * Θ (t - j)`. -/
@[simp, grind =]
lemma parTransition_succ {m : ℕ} (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ) (t : ℤ) (j : ℕ) :
    parTransition Θ t (j + 1) = parTransition Θ t j * Θ (t - (j : ℤ)) := rfl

/-- Left-factorization step `parTransition Θ t (j + 1) = Θ t * parTransition Θ (t - 1) j`. -/
lemma parTransition_succ_left {m : ℕ} (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ) (t : ℤ) (j : ℕ) :
    parTransition Θ t (j + 1) = Θ t * parTransition Θ (t - 1) j :=
  ProbabilityTheory.AffineRecurrence.sreProd_succ_left Θ t j

/-- Cocycle decomposition
`parTransition Θ t (a + b) = parTransition Θ t a * parTransition Θ (t - a) b`. -/
lemma parTransition_add {m : ℕ} (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ) (t : ℤ) (a b : ℕ) :
    parTransition Θ t (a + b) = parTransition Θ t a * parTransition Θ (t - (a : ℤ)) b :=
  ProbabilityTheory.AffineRecurrence.sreProd_add Θ t a b

/-- Periodicity of `t ↦ parTransition Θ t j` under arbitrary integer period shifts. -/
lemma parTransition_add_int_mul {m T : ℕ} {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ}
    (hΘ : IsPeriodicFn T Θ) (t n : ℤ) (j : ℕ) :
    parTransition Θ (t + n * (T : ℤ)) j = parTransition Θ t j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [parTransition_succ, parTransition_succ, ih,
      show t + n * (T : ℤ) - (j : ℤ) = (t - (j : ℤ)) + n * (T : ℤ) by ring, hΘ.add_int_mul]

/-- Periodicity of `t ↦ parTransition Θ t j` under nonnegative period shifts. -/
lemma parTransition_add_nat_mul {m T : ℕ} {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ}
    (hΘ : IsPeriodicFn T Θ) (t : ℤ) (n j : ℕ) :
    parTransition Θ (t + (n : ℤ) * (T : ℤ)) j = parTransition Θ t j :=
  parTransition_add_int_mul hΘ t n j

/-- For every fixed lag `j`, `t ↦ parTransition Θ t j` is $T$-periodic whenever `Θ` is. -/
lemma isPeriodicFn_parTransition {m T : ℕ} {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ}
    (hΘ : IsPeriodicFn T Θ) (j : ℕ) :
    IsPeriodicFn T (fun t : ℤ ↦ parTransition Θ t j) :=
  ⟨hΘ.pos, fun t ↦ by simpa only [one_mul] using parTransition_add_int_mul hΘ t 1 j⟩

private lemma parTransition_eq_mod {m T : ℕ} {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ}
    (hΘ : IsPeriodicFn T Θ) (t : ℤ) :
    ∃ r ∈ Finset.range T, ∀ j : ℕ, parTransition Θ t j = parTransition Θ (r : ℤ) j := by
  have hTpos : (0 : ℤ) < (T : ℤ) := Int.natCast_pos.mpr hΘ.pos
  let r : ℕ := (t % (T : ℤ)).toNat
  have hr_eq : (r : ℤ) = t % (T : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg t hTpos.ne')
  have hmod_lt : t % (T : ℤ) < (T : ℤ) := Int.emod_lt_of_pos t hTpos
  refine ⟨r, Finset.mem_range.mpr (by omega), fun j ↦ ?_⟩
  have ht_eq : t = (r : ℤ) + (t / (T : ℤ)) * (T : ℤ) := by
    rw [hr_eq, mul_comm, Int.emod_add_mul_ediv]
  rw [ht_eq, parTransition_add_int_mul hΘ]

end PeriodicityAndTransition

/-! ### 3. One-Dimensional and Multivariate $S\alpha S$ PAR Models -/

section ModelDefinitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Independent identically distributed one-dimensional symmetric $\alpha$-stable noise sequence
with stability index $0 < \alpha \le 2$ and scale $\sigma \ge 0$. -/
def IsOneDimPARNoise (P : Measure Ω) (α : ℝ) (σ : ℝ≥0) (Z : ℤ → Ω → ℝ) : Prop :=
  0 < α ∧ α ≤ 2 ∧ iIndepFun Z P ∧
    ∀ t : ℤ, HasLaw (Z t) (TauCeti.Probability.stableMeasure α 0 σ 0) P

/-- Definitional unfolding of `IsOneDimPARNoise`. -/
lemma isOneDimPARNoise_def (P : Measure Ω) (α : ℝ) (σ : ℝ≥0) (Z : ℤ → Ω → ℝ) :
    IsOneDimPARNoise P α σ Z = (0 < α ∧ α ≤ 2 ∧ iIndepFun Z P ∧
      ∀ t : ℤ, HasLaw (Z t) (TauCeti.Probability.stableMeasure α 0 σ 0) P) := rfl

/-- Logical equivalence characterizing `IsOneDimPARNoise`. -/
@[grind =]
lemma isOneDimPARNoise_iff (P : Measure Ω) (α : ℝ) (σ : ℝ≥0) (Z : ℤ → Ω → ℝ) :
    IsOneDimPARNoise P α σ Z ↔ 0 < α ∧ α ≤ 2 ∧ iIndepFun Z P ∧
      ∀ t : ℤ, HasLaw (Z t) (TauCeti.Probability.stableMeasure α 0 σ 0) P := Iff.rfl

/-- One-dimensional $\alpha$-stable periodic autoregressive model of order $p$ and period $T$. -/
def IsOneDimPARModel (P : Measure Ω) (α : ℝ) (σ : ℝ≥0) (Z : ℤ → Ω → ℝ) (T p : ℕ)
    (θ : Fin p → ℤ → ℝ) (X : ℤ → Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ IsOneDimPARNoise P α σ Z ∧ (∀ k : Fin p, IsPeriodicFn T (θ k)) ∧
    ∀ t : ℤ, ∀ᵐ ω ∂P, X t ω = (∑ k : Fin p, θ k t * X (t - (k.1 : ℤ) - 1) ω) + Z t ω

/-- Definitional unfolding of `IsOneDimPARModel`. -/
lemma isOneDimPARModel_def (P : Measure Ω) (α : ℝ) (σ : ℝ≥0) (Z : ℤ → Ω → ℝ) (T p : ℕ)
    (θ : Fin p → ℤ → ℝ) (X : ℤ → Ω → ℝ) :
    IsOneDimPARModel P α σ Z T p θ X =
      (IsProbabilityMeasure P ∧ IsOneDimPARNoise P α σ Z ∧ (∀ k : Fin p, IsPeriodicFn T (θ k)) ∧
        ∀ t : ℤ, ∀ᵐ ω ∂P, X t ω = (∑ k : Fin p, θ k t * X (t - (k.1 : ℤ) - 1) ω) + Z t ω) := rfl

/-- Logical equivalence characterizing `IsOneDimPARModel`. -/
@[grind =]
lemma isOneDimPARModel_iff (P : Measure Ω) (α : ℝ) (σ : ℝ≥0) (Z : ℤ → Ω → ℝ) (T p : ℕ)
    (θ : Fin p → ℤ → ℝ) (X : ℤ → Ω → ℝ) :
    IsOneDimPARModel P α σ Z T p θ X ↔
      IsProbabilityMeasure P ∧ IsOneDimPARNoise P α σ Z ∧ (∀ k : Fin p, IsPeriodicFn T (θ k)) ∧
        ∀ t : ℤ, ∀ᵐ ω ∂P, X t ω = (∑ k : Fin p, θ k t * X (t - (k.1 : ℤ) - 1) ω) + Z t ω :=
  Iff.rfl

variable {m : ℕ}

/-- Independent identically distributed $m$-dimensional symmetric $\alpha$-stable noise sequence
with stability index $0 < \alpha \le 2$ and symmetric spectral measure $\Gamma$ on the Euclidean
unit sphere. -/
def IsMultivariatePARNoise (P : Measure Ω) (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)) : Prop :=
  0 < α ∧ α ≤ 2 ∧ IsSymmetricSpectralMeasure Γ ∧ iIndepFun Z P ∧
    ∀ t : ℤ, IsMultivariateSAS P α Γ (Z t)

/-- Definitional unfolding of `IsMultivariatePARNoise`. -/
lemma isMultivariatePARNoise_def (P : Measure Ω) (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)) :
    IsMultivariatePARNoise P α Γ Z =
      (0 < α ∧ α ≤ 2 ∧ IsSymmetricSpectralMeasure Γ ∧ iIndepFun Z P ∧
        ∀ t : ℤ, IsMultivariateSAS P α Γ (Z t)) := rfl

/-- Logical equivalence characterizing `IsMultivariatePARNoise`. -/
@[grind =]
lemma isMultivariatePARNoise_iff (P : Measure Ω) (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)) :
    IsMultivariatePARNoise P α Γ Z ↔
      0 < α ∧ α ≤ 2 ∧ IsSymmetricSpectralMeasure Γ ∧ iIndepFun Z P ∧
        ∀ t : ℤ, IsMultivariateSAS P α Γ (Z t) := Iff.rfl

namespace IsMultivariatePARNoise

variable {P : Measure Ω} {α : ℝ}
  {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
  {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)}

lemma alpha_pos (hZ : IsMultivariatePARNoise P α Γ Z) : 0 < α := hZ.1
lemma alpha_le_two (hZ : IsMultivariatePARNoise P α Γ Z) : α ≤ 2 := hZ.2.1
lemma isSymmetricSpectralMeasure (hZ : IsMultivariatePARNoise P α Γ Z) :
    IsSymmetricSpectralMeasure Γ := hZ.2.2.1
lemma iIndepFun (hZ : IsMultivariatePARNoise P α Γ Z) : iIndepFun Z P := hZ.2.2.2.1
lemma isMultivariateSAS (hZ : IsMultivariatePARNoise P α Γ Z) (t : ℤ) :
    IsMultivariateSAS P α Γ (Z t) := hZ.2.2.2.2 t

/-- Uniform $L^1$ norm bound across all innovation times `t : ℤ` when `1 < α`. -/
lemma exists_uniform_L1_norm_bound (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℤ,
      Integrable (fun ω ↦ ‖Z t ω‖) P ∧ ∫ ω, ‖Z t ω‖ ∂P ≤ C := by
  let C : ℝ := ∑ i : Fin m, ∫ ω, |Z 0 ω i| ∂P
  refine ⟨C, Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _, fun t ↦ ?_⟩
  have hZt := hZ.isMultivariateSAS t
  have hZ0 := hZ.isMultivariateSAS 0
  have hInt := hZt.integrable_norm hα
  have hcoord_int : ∀ i : Fin m, Integrable (fun ω ↦ |Z t ω i|) P := fun i ↦
    ((hZt.integrable_inner hα (EuclideanSpace.single i (1 : ℝ))).norm).congr (.of_forall fun ω ↦ by
      simp [EuclideanSpace.inner_single_left, Real.norm_eq_abs])
  have hpt : ∀ ω : Ω, ‖Z t ω‖ ≤ ∑ i : Fin m, |Z t ω i| := fun ω ↦ by
    have hdecomp : Z t ω = ∑ i : Fin m, (Z t ω i) • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc
      ‖Z t ω‖ = ‖∑ i : Fin m, (Z t ω i) • EuclideanSpace.single i (1 : ℝ)‖ :=
          congrArg norm hdecomp
      _ ≤ ∑ i : Fin m, ‖(Z t ω i) • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
      _ = ∑ i : Fin m, |Z t ω i| := Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
  refine ⟨hInt, ?_⟩
  calc
    ∫ ω, ‖Z t ω‖ ∂P ≤ ∫ ω, ∑ i : Fin m, |Z t ω i| ∂P :=
        integral_mono hInt (integrable_finsetSum Finset.univ fun i _ ↦ hcoord_int i) hpt
    _ = ∑ i : Fin m, ∫ ω, |Z t ω i| ∂P :=
        integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i
    _ = C := Finset.sum_congr rfl fun i _ ↦ by
        have ht := (hZt.hasLaw_apply i).integral_comp (f := abs) continuous_abs.aestronglyMeasurable
        have h0 := (hZ0.hasLaw_apply i).integral_comp (f := abs) continuous_abs.aestronglyMeasurable
        simpa only [Function.comp_apply] using ht.trans h0.symm

end IsMultivariatePARNoise

/-- Multidimensional $\alpha$-stable periodic autoregressive model of order $p$ and period $T$. -/
def IsMultivariatePARModel (P : Measure Ω) (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)) (T p : ℕ)
    (Θ : Fin p → ℤ → Matrix (Fin m) (Fin m) ℝ)
    (X : ℤ → Ω → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsProbabilityMeasure P ∧ IsMultivariatePARNoise P α Γ Z ∧
    (∀ k : Fin p, IsPeriodicFn T (Θ k)) ∧
    ∀ t : ℤ, ∀ᵐ ω ∂P,
      X t ω = (∑ k : Fin p, applyMatrix (Θ k t) (X (t - (k.1 : ℤ) - 1) ω)) + Z t ω

/-- Definitional unfolding of `IsMultivariatePARModel`. -/
lemma isMultivariatePARModel_def (P : Measure Ω) (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)) (T p : ℕ)
    (Θ : Fin p → ℤ → Matrix (Fin m) (Fin m) ℝ)
    (X : ℤ → Ω → EuclideanSpace ℝ (Fin m)) :
    IsMultivariatePARModel P α Γ Z T p Θ X =
      (IsProbabilityMeasure P ∧ IsMultivariatePARNoise P α Γ Z ∧
        (∀ k : Fin p, IsPeriodicFn T (Θ k)) ∧
        ∀ t : ℤ, ∀ᵐ ω ∂P,
          X t ω = (∑ k : Fin p, applyMatrix (Θ k t) (X (t - (k.1 : ℤ) - 1) ω)) + Z t ω) := rfl

/-- Logical equivalence characterizing `IsMultivariatePARModel`. -/
@[grind =]
lemma isMultivariatePARModel_iff (P : Measure Ω) (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)) (T p : ℕ)
    (Θ : Fin p → ℤ → Matrix (Fin m) (Fin m) ℝ)
    (X : ℤ → Ω → EuclideanSpace ℝ (Fin m)) :
    IsMultivariatePARModel P α Γ Z T p Θ X ↔
      IsProbabilityMeasure P ∧ IsMultivariatePARNoise P α Γ Z ∧
        (∀ k : Fin p, IsPeriodicFn T (Θ k)) ∧
        ∀ t : ℤ, ∀ᵐ ω ∂P,
          X t ω = (∑ k : Fin p, applyMatrix (Θ k t) (X (t - (k.1 : ℤ) - 1) ω)) + Z t ω :=
  Iff.rfl

/-- Multidimensional $\alpha$-stable periodic autoregressive model of order $1$ and period $T$. -/
def IsMultivariatePAR1Model (P : Measure Ω) (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)) (T : ℕ)
    (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (X : ℤ → Ω → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsProbabilityMeasure P ∧ IsMultivariatePARNoise P α Γ Z ∧ IsPeriodicFn T Θ ∧
    ∀ t : ℤ, ∀ᵐ ω ∂P, X t ω = applyMatrix (Θ t) (X (t - 1) ω) + Z t ω

/-- Definitional unfolding of `IsMultivariatePAR1Model`. -/
lemma isMultivariatePAR1Model_def (P : Measure Ω) (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)) (T : ℕ)
    (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (X : ℤ → Ω → EuclideanSpace ℝ (Fin m)) :
    IsMultivariatePAR1Model P α Γ Z T Θ X =
      (IsProbabilityMeasure P ∧ IsMultivariatePARNoise P α Γ Z ∧ IsPeriodicFn T Θ ∧
        ∀ t : ℤ, ∀ᵐ ω ∂P, X t ω = applyMatrix (Θ t) (X (t - 1) ω) + Z t ω) := rfl

/-- Logical equivalence characterizing `IsMultivariatePAR1Model`. -/
@[grind =]
lemma isMultivariatePAR1Model_iff (P : Measure Ω) (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)) (T : ℕ)
    (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (X : ℤ → Ω → EuclideanSpace ℝ (Fin m)) :
    IsMultivariatePAR1Model P α Γ Z T Θ X ↔
      IsProbabilityMeasure P ∧ IsMultivariatePARNoise P α Γ Z ∧ IsPeriodicFn T Θ ∧
        ∀ t : ℤ, ∀ᵐ ω ∂P, X t ω = applyMatrix (Θ t) (X (t - 1) ω) + Z t ω := Iff.rfl

/-- Equivalence between `IsMultivariatePAR1Model` and the `p = 1` case of
`IsMultivariatePARModel`. -/
theorem isMultivariatePAR1Model_iff_parModel_one (P : Measure Ω) (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)) (T : ℕ)
    (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ) (X : ℤ → Ω → EuclideanSpace ℝ (Fin m)) :
    IsMultivariatePAR1Model P α Γ Z T Θ X ↔
      IsMultivariatePARModel P α Γ Z T 1 (fun _ ↦ Θ) X := by
  simp only [isMultivariatePAR1Model_iff, isMultivariatePARModel_iff, Fin.forall_fin_one,
    Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, CharP.cast_eq_zero, sub_zero,
    Finset.sum_singleton]

/-- `IsMultivariatePAR1Model` is invariant under $P$-almost-everywhere equality at each time `t`. -/
lemma IsMultivariatePAR1Model.congr_ae {P : Measure Ω} {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} {T : ℕ}
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} {X Y : ℤ → Ω → EuclideanSpace ℝ (Fin m)}
    (hX : IsMultivariatePAR1Model P α Γ Z T Θ X) (hXY : ∀ t : ℤ, X t =ᵐ[P] Y t) :
    IsMultivariatePAR1Model P α Γ Z T Θ Y := by
  refine ⟨hX.1, hX.2.1, hX.2.2.1, fun t ↦ ?_⟩
  filter_upwards [hX.2.2.2 t, hXY t, hXY (t - 1)] with ω hrec ht htm1
  rw [← ht, ← htm1, hrec]

/-- At period `T = 1`, `IsOneDimPARModel` reduces to a constant-coefficient one-dimensional
`AR(p)` model with coefficients `θ k 0`. -/
theorem isOneDimPARModel_period_one_iff (P : Measure Ω) (α : ℝ) (σ : ℝ≥0) (Z : ℤ → Ω → ℝ)
    (p : ℕ) (θ : Fin p → ℤ → ℝ) (X : ℤ → Ω → ℝ) :
    IsOneDimPARModel P α σ Z 1 p θ X ↔
      IsProbabilityMeasure P ∧ IsOneDimPARNoise P α σ Z ∧ (∀ k : Fin p, ∀ t : ℤ, θ k t = θ k 0) ∧
        ∀ t : ℤ, ∀ᵐ ω ∂P, X t ω = (∑ k : Fin p, θ k 0 * X (t - (k.1 : ℤ) - 1) ω) + Z t ω := by
  simp only [isOneDimPARModel_iff, isPeriodicFn_one_iff]
  refine ⟨fun ⟨hP, hZ, hper, hrec⟩ ↦ ⟨hP, hZ, hper, fun t ↦ by
    filter_upwards [hrec t] with ω hω; simpa only [hper _ t] using hω⟩,
    fun ⟨hP, hZ, hc, hrec⟩ ↦ ⟨hP, hZ, hc, fun t ↦ by
      filter_upwards [hrec t] with ω hω; simpa only [hc _ t] using hω⟩⟩

/-- At period `T = 1`, `IsMultivariatePARModel` reduces to a constant-coefficient $m$-dimensional
`AR(p)` model with coefficient matrices `Θ k 0`. -/
theorem isMultivariatePARModel_period_one_iff (P : Measure Ω) (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)) (p : ℕ)
    (Θ : Fin p → ℤ → Matrix (Fin m) (Fin m) ℝ) (X : ℤ → Ω → EuclideanSpace ℝ (Fin m)) :
    IsMultivariatePARModel P α Γ Z 1 p Θ X ↔
      IsProbabilityMeasure P ∧ IsMultivariatePARNoise P α Γ Z ∧
        (∀ k : Fin p, ∀ t : ℤ, Θ k t = Θ k 0) ∧
        ∀ t : ℤ, ∀ᵐ ω ∂P,
          X t ω = (∑ k : Fin p, applyMatrix (Θ k 0) (X (t - (k.1 : ℤ) - 1) ω)) + Z t ω := by
  simp only [isMultivariatePARModel_iff, isPeriodicFn_one_iff]
  refine ⟨fun ⟨hP, hZ, hper, hrec⟩ ↦ ⟨hP, hZ, hper, fun t ↦ by
    filter_upwards [hrec t] with ω hω; simpa only [hper _ t] using hω⟩,
    fun ⟨hP, hZ, hc, hrec⟩ ↦ ⟨hP, hZ, hc, fun t ↦ by
      filter_upwards [hrec t] with ω hω; simpa only [hc _ t] using hω⟩⟩

/-- At period `T = 1`, `IsMultivariatePAR1Model` reduces to a constant-coefficient vector
`AR(1)` model with coefficient matrix `Θ 0`. -/
theorem isMultivariatePAR1Model_period_one_iff (P : Measure Ω) (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin m))
    (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ) (X : ℤ → Ω → EuclideanSpace ℝ (Fin m)) :
    IsMultivariatePAR1Model P α Γ Z 1 Θ X ↔
      IsProbabilityMeasure P ∧ IsMultivariatePARNoise P α Γ Z ∧ (∀ t : ℤ, Θ t = Θ 0) ∧
        ∀ t : ℤ, ∀ᵐ ω ∂P, X t ω = applyMatrix (Θ 0) (X (t - 1) ω) + Z t ω := by
  simp only [isMultivariatePAR1Model_iff_parModel_one, isMultivariatePARModel_period_one_iff,
    Fin.forall_fin_one, Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero,
    CharP.cast_eq_zero, sub_zero, Finset.sum_singleton]

end ModelDefinitions

/-! ### 4. Causal Bounded Solution under Absolute Transition Summability -/

section CausalSolution

/-- Entrywise absolute summability of the backward transition matrices `parTransition Θ t j`:
$\sum_{j=0}^{\infty} |g_{rl}(t, t - j + 1)| < \infty$ for all $t \in \mathbb{Z}$ and all
$r, l \in \mathrm{Fin}\,m$. -/
def IsAbsSummableTransition {m : ℕ} (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ t : ℤ, ∀ r l : Fin m, Summable (fun j : ℕ ↦ |(parTransition Θ t j) r l|)

/-- Definitional unfolding of `IsAbsSummableTransition`. -/
lemma isAbsSummableTransition_def {m : ℕ} (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ) :
    IsAbsSummableTransition Θ =
      (∀ t : ℤ, ∀ r l : Fin m, Summable (fun j : ℕ ↦ |(parTransition Θ t j) r l|)) := rfl

/-- Logical equivalence characterizing `IsAbsSummableTransition`. -/
@[grind =]
lemma isAbsSummableTransition_iff {m : ℕ} (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ) :
    IsAbsSummableTransition Θ ↔
      ∀ t : ℤ, ∀ r l : Fin m, Summable (fun j : ℕ ↦ |(parTransition Θ t j) r l|) := Iff.rfl

/-- Causal moving-average solution process
$\mathbf{X}(t) = \sum_{j=0}^{\infty} g(t, t - j + 1) \mathbf{Z}(t - j)$. -/
def par1CausalSolution {Ω : Type*} {m : ℕ} (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)) (t : ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  ∑' j : ℕ, applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)

/-- Definitional unfolding of `par1CausalSolution`. -/
lemma par1CausalSolution_def {Ω : Type*} {m : ℕ} (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)) (t : ℤ) (ω : Ω) :
    par1CausalSolution Θ Z t ω =
      ∑' j : ℕ, applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω) := rfl

/-- Pointwise evaluation of `par1CausalSolution`. -/
@[simp, grind =]
lemma par1CausalSolution_apply {Ω : Type*} {m : ℕ} (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)) (t : ℤ) (ω : Ω) :
    par1CausalSolution Θ Z t ω =
      ∑' j : ℕ, applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω) := rfl

/-- Under `IsAbsSummableTransition Θ`, `‖parTransition Θ t j‖` is summable in `j` for every `t`. -/
theorem summable_opNorm_parTransition {m : ℕ} {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ}
    (habs : IsAbsSummableTransition Θ) (t : ℤ) :
    Summable (fun j : ℕ ↦ ‖parTransition Θ t j‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ opNorm_le_entrywise_l1 _)
    (summable_sum fun r _ ↦ summable_sum fun l _ ↦ habs t r l)

/-- Under `IsPeriodicFn T Θ` and `IsAbsSummableTransition Θ`, `‖parTransition Θ t j‖` is
summable for every `t : ℤ` with a uniform upper bound on `∑' j, ‖parTransition Θ t j‖`. -/
theorem exists_tsum_opNorm_parTransition_le {m T : ℕ} {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ}
    (hΘ : IsPeriodicFn T Θ) (habs : IsAbsSummableTransition Θ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ t : ℤ,
      Summable (fun j : ℕ ↦ ‖parTransition Θ t j‖) ∧ ∑' j : ℕ, ‖parTransition Θ t j‖ ≤ S := by
  let S : ℝ := ∑ r ∈ Finset.range T, ∑' j : ℕ, ‖parTransition Θ (r : ℤ) j‖
  refine ⟨S, Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _, fun t ↦
    ⟨summable_opNorm_parTransition habs t, ?_⟩⟩
  obtain ⟨r, hr, hteq⟩ := parTransition_eq_mod hΘ t
  calc
    ∑' j : ℕ, ‖parTransition Θ t j‖
        = ∑' j : ℕ, ‖parTransition Θ (r : ℤ) j‖ := tsum_congr fun j ↦ by rw [hteq j]
    _ ≤ S := Finset.single_le_sum (f := fun k : ℕ ↦ ∑' j : ℕ, ‖parTransition Θ (k : ℤ) j‖)
        (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hr

/-- Under `IsPeriodicFn T Θ` and `IsAbsSummableTransition Θ`, the period-window supremum of
`‖parTransition Θ r j‖` converges to `0` as `j → ∞`. -/
theorem tendsto_sup'_opNorm_parTransition {m T : ℕ} {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ}
    (hΘ : IsPeriodicFn T Θ) (habs : IsAbsSummableTransition Θ) :
    Tendsto
      (fun j : ℕ ↦ (Finset.range T).sup' (Finset.nonempty_range_iff.mpr hΘ.pos.ne')
        (fun r ↦ ‖parTransition Θ (r : ℤ) j‖))
      atTop (𝓝 0) := by
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr hΘ.pos.ne'
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcoord : ∀ r : ℕ, ∃ J : ℕ, r ∈ Finset.range T →
      ∀ j ≥ J, ‖parTransition Θ (r : ℤ) j‖ < ε := fun r ↦ by
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp
      (summable_opNorm_parTransition habs (r : ℤ)).tendsto_atTop_zero ε hε
    exact ⟨J, fun _ j hj ↦ by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hJ j hj⟩
  choose J hJ using hcoord
  refine ⟨(Finset.range T).sup' hne J, fun j hj ↦ ?_⟩
  have hlt : (Finset.range T).sup' hne (fun r ↦ ‖parTransition Θ (r : ℤ) j‖) < ε :=
    (Finset.sup'_lt_iff hne).mpr fun r hr ↦ hJ r hr j ((Finset.le_sup' J hr).trans hj)
  have hnn : 0 ≤ (Finset.range T).sup' hne (fun r ↦ ‖parTransition Θ (r : ℤ) j‖) := by
    obtain ⟨r₀, hr₀⟩ := hne
    exact (norm_nonneg _).trans
      (Finset.le_sup' (f := fun r : ℕ ↦ ‖parTransition Θ (r : ℤ) j‖) hr₀)
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hlt

/-- Under `IsPeriodicFn T Θ` and `IsAbsSummableTransition Θ`, `‖parTransition Θ t j‖ → 0`
uniformly in `t : ℤ` as `j → ∞`. -/
theorem uniform_tendsto_zero_opNorm_parTransition {m T : ℕ} {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ}
    (hΘ : IsPeriodicFn T Θ) (habs : IsAbsSummableTransition Θ) :
    ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t : ℤ, ‖parTransition Θ t j‖ < ε := by
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr hΘ.pos.ne'
  intro ε hε
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp (tendsto_sup'_opNorm_parTransition hΘ habs) ε hε
  refine ⟨J, fun j hj t ↦ ?_⟩
  obtain ⟨r, hr, hteq⟩ := parTransition_eq_mod hΘ t
  have hsup_nn : 0 ≤ (Finset.range T).sup' hne (fun k ↦ ‖parTransition Θ (k : ℤ) j‖) := by
    obtain ⟨r₀, hr₀⟩ := hne
    exact (norm_nonneg _).trans
      (Finset.le_sup' (f := fun k : ℕ ↦ ‖parTransition Θ (k : ℤ) j‖) hr₀)
  have hsup_lt : (Finset.range T).sup' hne (fun k ↦ ‖parTransition Θ (k : ℤ) j‖) < ε := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn] using hJ j hj
  calc
    ‖parTransition Θ t j‖ = ‖parTransition Θ (r : ℤ) j‖ := by rw [hteq j]
    _ ≤ (Finset.range T).sup' hne (fun k : ℕ ↦ ‖parTransition Θ (k : ℤ) j‖) :=
        Finset.le_sup' (f := fun k : ℕ ↦ ‖parTransition Θ (k : ℤ) j‖) hr
    _ < ε := hsup_lt

section StochasticCausal

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}

private lemma aemeasurable_par1Term {P : Measure Ω} {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z)
    (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ) (t : ℤ) (j : ℕ) :
    AEMeasurable (fun ω ↦ applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)) P :=
  (measurable_applyMatrix (parTransition Θ t j)).comp_aemeasurable
    (hZ.isMultivariateSAS (t - (j : ℤ))).aemeasurable

private lemma lintegral_tsum_par1Term_lt_top (P : Measure Ω) {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (habs : IsAbsSummableTransition Θ) (t : ℤ) :
    ∫⁻ ω, (∑' j : ℕ,
      ENNReal.ofReal ‖applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)‖) ∂P ≤
      ENNReal.ofReal ((∑' j : ℕ, ‖parTransition Θ t j‖) *
        (Classical.choose (hZ.exists_uniform_L1_norm_bound hα))) := by
  let C := Classical.choose (hZ.exists_uniform_L1_norm_bound hα)
  have hC := Classical.choose_spec (hZ.exists_uniform_L1_norm_bound hα)
  have hmeas : ∀ j : ℕ, AEMeasurable
      (fun ω ↦ ENNReal.ofReal ‖applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)‖) P :=
    fun j ↦ (continuous_norm.measurable.comp_aemeasurable
      (aemeasurable_par1Term hZ Θ t j)).ennreal_ofReal
  rw [lintegral_tsum hmeas]
  have hterm_le : ∀ j : ℕ,
      ∫⁻ ω, ENNReal.ofReal ‖applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)‖ ∂P ≤
        ENNReal.ofReal (‖parTransition Θ t j‖ * C) := fun j ↦ by
    have hZ_int := (hC.2 (t - (j : ℤ))).1
    have hterm_int : Integrable
        (fun ω ↦ ‖applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)‖) P := by
      refine (hZ_int.const_mul ‖parTransition Θ t j‖).mono'
        (aemeasurable_par1Term hZ Θ t j).aestronglyMeasurable.norm (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_applyMatrix_le _ _
    rw [← ofReal_integral_eq_lintegral_ofReal hterm_int (ae_of_all P fun _ ↦ norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      ∫ ω, ‖applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)‖ ∂P
          ≤ ∫ ω, ‖parTransition Θ t j‖ * ‖Z (t - (j : ℤ)) ω‖ ∂P :=
            integral_mono hterm_int (hZ_int.const_mul _) fun ω ↦ norm_applyMatrix_le _ _
      _ = ‖parTransition Θ t j‖ * ∫ ω, ‖Z (t - (j : ℤ)) ω‖ ∂P := integral_const_mul _ _
      _ ≤ ‖parTransition Θ t j‖ * C :=
            mul_le_mul_of_nonneg_left (hC.2 (t - (j : ℤ))).2 (norm_nonneg _)
  calc
    ∑' j : ℕ, ∫⁻ ω, ENNReal.ofReal ‖applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)‖ ∂P
        ≤ ∑' j : ℕ, ENNReal.ofReal (‖parTransition Θ t j‖ * C) := tsum_le_tsum hterm_le
    _ = ENNReal.ofReal (∑' j : ℕ, ‖parTransition Θ t j‖ * C) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _) hC.1)
            ((summable_opNorm_parTransition habs t).mul_right C)).symm
    _ = ENNReal.ofReal ((∑' j : ℕ, ‖parTransition Θ t j‖) * C) := by rw [tsum_mul_right]

/-- Almost-sure absolute convergence of the causal series `par1CausalSolution Θ Z t`. -/
theorem ae_summable_par1CausalSolution (P : Measure Ω) {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (habs : IsAbsSummableTransition Θ) (t : ℤ) :
    ∀ᵐ ω ∂P, Summable (fun j : ℕ ↦ ‖applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)‖) := by
  have hlt := (lintegral_tsum_par1Term_lt_top P hZ hα habs t).trans_lt ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun j ↦
    (continuous_norm.measurable.comp_aemeasurable (aemeasurable_par1Term hZ Θ t j)).ennreal_ofReal)
    hlt.ne] with ω hω
  have hcoe : (fun j : ℕ ↦ ((Real.toNNReal
      ‖applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)‖ : ℝ≥0) : ℝ)) =
      fun j : ℕ ↦ ‖applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)‖ :=
    funext fun j ↦ Real.coe_toNNReal _ (norm_nonneg _)
  exact hcoe ▸ NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hω.ne)

/-- Almost-everywhere measurability of `par1CausalSolution Θ Z t` under `P`. -/
theorem aemeasurable_par1CausalSolution (P : Measure Ω) {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (habs : IsAbsSummableTransition Θ) (t : ℤ) :
    AEMeasurable (par1CausalSolution Θ Z t) P := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop (fun N ↦
    (Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun j _ ↦
      (aemeasurable_par1Term hZ Θ t j).aestronglyMeasurable).aemeasurable) ?_
  filter_upwards [ae_summable_par1CausalSolution P hZ hα habs t] with ω hω
  exact hω.of_norm.hasSum.tendsto_sum_nat

/-- Norm integrability of `par1CausalSolution Θ Z t` under `P`. -/
theorem integrable_par1CausalSolution_norm (P : Measure Ω) {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (habs : IsAbsSummableTransition Θ) (t : ℤ) :
    Integrable (fun ω ↦ ‖par1CausalSolution Θ Z t ω‖) P := by
  refine ⟨(aemeasurable_par1CausalSolution P hZ hα habs t).aestronglyMeasurable.norm, ?_⟩
  have hlt := (lintegral_tsum_par1Term_lt_top P hZ hα habs t).trans_lt ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlt
  filter_upwards [ae_summable_par1CausalSolution P hZ hα habs t] with ω hω
  rw [← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _),
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hω]
  exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hω)

/-- Bochner integrability of `par1CausalSolution Θ Z t` under `P`. -/
theorem integrable_par1CausalSolution (P : Measure Ω) {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (habs : IsAbsSummableTransition Θ) (t : ℤ) :
    Integrable (par1CausalSolution Θ Z t) P :=
  (integrable_norm_iff (aemeasurable_par1CausalSolution P hZ hα habs t).aestronglyMeasurable).mp
    (integrable_par1CausalSolution_norm P hZ hα habs t)

/-- Uniform $L^1$ bound on `‖par1CausalSolution Θ Z t ω‖` over all `t : ℤ`. -/
theorem exists_uniform_L1_bound_par1CausalSolution {T : ℕ} (P : Measure Ω)
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (hΘ : IsPeriodicFn T Θ)
    (habs : IsAbsSummableTransition Θ) :
    ∃ B : ℝ, ∀ t : ℤ, ∫ ω, ‖par1CausalSolution Θ Z t ω‖ ∂P ≤ B := by
  obtain ⟨S, hS0, hS⟩ := exists_tsum_opNorm_parTransition_le hΘ habs
  let C := Classical.choose (hZ.exists_uniform_L1_norm_bound hα)
  have hC0 : 0 ≤ C := (Classical.choose_spec (hZ.exists_uniform_L1_norm_bound hα)).1
  refine ⟨S * C, fun t ↦ ?_⟩
  have hInt := integrable_par1CausalSolution_norm P hZ hα habs t
  have hlint :
      ∫⁻ ω, ENNReal.ofReal ‖par1CausalSolution Θ Z t ω‖ ∂P ≤ ENNReal.ofReal (S * C) := by
    calc
      ∫⁻ ω, ENNReal.ofReal ‖par1CausalSolution Θ Z t ω‖ ∂P
          ≤ ∫⁻ ω, (∑' j : ℕ,
              ENNReal.ofReal ‖applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)‖) ∂P := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_summable_par1CausalSolution P hZ hα habs t] with ω hω
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hω]
            exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hω)
      _ ≤ ENNReal.ofReal ((∑' j : ℕ, ‖parTransition Θ t j‖) * C) :=
            lintegral_tsum_par1Term_lt_top P hZ hα habs t
      _ ≤ ENNReal.ofReal (S * C) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hS t).2 hC0)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all P fun _ ↦ norm_nonneg _)] at hlint
  exact ENNReal.ofReal_le_ofReal_iff (mul_nonneg hS0 hC0) |>.mp hlint

/-- $L^1$ convergence of the partial sums of `par1CausalSolution Θ Z t` to
`par1CausalSolution Θ Z t`. -/
theorem tendsto_L1_par1CausalSolution_partialSum (P : Measure Ω) {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (habs : IsAbsSummableTransition Θ) (t : ℤ) :
    Tendsto
      (fun N : ℕ ↦
        ∫ ω, ‖(∑ j ∈ Finset.range N, applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)) -
          par1CausalSolution Θ Z t ω‖ ∂P)
      atTop (𝓝 0) := by
  let S : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun N ω ↦
    ∑ j ∈ Finset.range N, applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)
  let G : Ω → ℝ≥0∞ := fun ω ↦
    ∑' j : ℕ, ENNReal.ofReal ‖applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)‖
  let F : Ω → ℝ := fun ω ↦ 2 * (G ω).toReal
  have hX_meas : AEStronglyMeasurable (par1CausalSolution Θ Z t) P :=
    (aemeasurable_par1CausalSolution P hZ hα habs t).aestronglyMeasurable
  have hS_meas : ∀ N : ℕ, AEStronglyMeasurable (S N) P := fun N ↦
    Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun j _ ↦
      (aemeasurable_par1Term hZ Θ t j).aestronglyMeasurable
  have hG_meas : AEMeasurable G P := AEMeasurable.tsum fun j ↦
    (continuous_norm.measurable.comp_aemeasurable (aemeasurable_par1Term hZ Θ t j)).ennreal_ofReal
  have hF_int : Integrable F P := by
    refine ⟨(hG_meas.ennreal_toReal.const_mul 2).aestronglyMeasurable, ?_⟩
    have hlt := (lintegral_tsum_par1Term_lt_top P hZ hα habs t).trans_lt ENNReal.ofReal_lt_top
    have hle : ∫⁻ ω, ‖F ω‖ₑ ∂P ≤ (2 : ℝ≥0∞) * ∫⁻ ω, G ω ∂P := by
      rw [← lintegral_const_mul'' (2 : ℝ≥0∞) hG_meas]
      refine lintegral_mono fun ω ↦ ?_
      dsimp only [F]
      rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      gcongr
      exact ENNReal.ofReal_toReal_le
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (by norm_num) hlt)
  have hbound : ∀ N : ℕ, ∀ᵐ ω ∂P, ‖‖S N ω - par1CausalSolution Θ Z t ω‖‖ ≤ F ω := by
    intro N
    filter_upwards [ae_summable_par1CausalSolution P hZ hα habs t] with ω hω
    have hG_eq : (G ω).toReal =
        ∑' j : ℕ, ‖applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)‖ := by
      dsimp only [G]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hω,
        ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ norm_nonneg _)]
    have hS_le : ‖S N ω‖ ≤ (G ω).toReal := by
      rw [hG_eq]
      exact (norm_sum_le _ _).trans
        (hω.sum_le_tsum (Finset.range N) (fun _ _ ↦ norm_nonneg _))
    have hX_le : ‖par1CausalSolution Θ Z t ω‖ ≤ (G ω).toReal := by
      rw [hG_eq, par1CausalSolution_apply]
      exact norm_tsum_le_tsum_norm hω
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc
      ‖S N ω - par1CausalSolution Θ Z t ω‖ ≤ ‖S N ω‖ + ‖par1CausalSolution Θ Z t ω‖ :=
        norm_sub_le _ _
      _ ≤ (G ω).toReal + (G ω).toReal := add_le_add hS_le hX_le
      _ = F ω := by dsimp only [F]; ring
  have hlim : ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦ ‖S N ω - par1CausalSolution Θ Z t ω‖) atTop (𝓝 0) := by
    filter_upwards [ae_summable_par1CausalSolution P hZ hα habs t] with ω hω
    exact tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_sub_nhds_zero_iff.mpr hω.of_norm.hasSum.tendsto_sum_nat)
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (F := fun N ω ↦ ‖S N ω - par1CausalSolution Θ Z t ω‖)
      F (fun N ↦ ((hS_meas N).sub hX_meas).norm) hF_int hbound hlim

/-- The causal moving-average series `par1CausalSolution Θ Z` solves the multivariate `PAR(1)`
model equation whenever `1 < α`, `Θ` is $T$-periodic, and `IsAbsSummableTransition Θ` holds. -/
theorem isMultivariatePAR1Model_par1CausalSolution {T : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (hΘ : IsPeriodicFn T Θ)
    (habs : IsAbsSummableTransition Θ) :
    IsMultivariatePAR1Model P α Γ Z T Θ (par1CausalSolution Θ Z) := by
  refine ⟨inferInstance, hZ, hΘ, fun t ↦ ?_⟩
  filter_upwards [ae_summable_par1CausalSolution P hZ hα habs (t - 1)] with ω hω
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) (Θ t)
  have hmap :
      HasSum (fun j : ℕ ↦ applyMatrix (parTransition Θ t (j + 1)) (Z (t - ((j + 1 : ℕ) : ℤ)) ω))
        (applyMatrix (Θ t) (par1CausalSolution Θ Z (t - 1) ω)) := by
    rw [par1CausalSolution_apply, applyMatrix_eq_toEuclideanCLM]
    refine (hω.of_norm.hasSum.mapL L).congr_fun fun j ↦ ?_
    change applyMatrix (parTransition Θ t (j + 1)) (Z (t - ((j + 1 : ℕ) : ℤ)) ω) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) (Θ t)
        (applyMatrix (parTransition Θ (t - 1) j) (Z (t - 1 - (j : ℤ)) ω))
    rw [← applyMatrix_eq_toEuclideanCLM, parTransition_succ_left, applyMatrix_mul,
      show t - ((j + 1 : ℕ) : ℤ) = t - 1 - (j : ℤ) by push_cast; ring]
  rw [par1CausalSolution_apply, ((summable_nat_add_iff 1).mp hmap.summable).tsum_eq_zero_add,
    hmap.tsum_eq]
  simp [add_comm]

/-- Uniqueness of the bounded solution among all $L^1$-bounded solutions to the multivariate
`PAR(1)` model: any solution `Y` with uniformly bounded first norm moment agrees $P$-a.e. with
`par1CausalSolution Θ Z` at every time `t`. -/
theorem par1CausalSolution_unique_of_L1_bdd {T : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (hΘ : IsPeriodicFn T Θ)
    (habs : IsAbsSummableTransition Θ)
    {Y : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hY : IsMultivariatePAR1Model P α Γ Z T Θ Y)
    (hYbdd : ∃ B : ℝ, ∀ t : ℤ, Integrable (fun ω ↦ ‖Y t ω‖) P ∧ ∫ ω, ‖Y t ω‖ ∂P ≤ B) :
    ∀ t : ℤ, Y t =ᵐ[P] par1CausalSolution Θ Z t := by
  let X := par1CausalSolution Θ Z
  have hX := isMultivariatePAR1Model_par1CausalSolution P hZ hα hΘ habs
  obtain ⟨Bx, hBx⟩ := exists_uniform_L1_bound_par1CausalSolution P hZ hα hΘ habs
  obtain ⟨By, hBy⟩ := hYbdd
  have hdiff : ∀ (N : ℕ) (t : ℤ), ∀ᵐ ω ∂P,
      Y t ω - X t ω =
        applyMatrix (parTransition Θ t N) (Y (t - (N : ℤ)) ω - X (t - (N : ℤ)) ω) := by
    intro N
    induction N with
    | zero => intro t; filter_upwards with ω; simp
    | succ N ih =>
      intro t
      filter_upwards [hY.2.2.2 t, hX.2.2.2 t, ih (t - 1)] with ω hYt hXt hprev
      dsimp only [X] at hprev ⊢
      rw [hYt, hXt, add_sub_add_right_eq_sub, ← applyMatrix_sub, hprev, ← applyMatrix_mul,
        ← parTransition_succ_left,
        show t - 1 - (N : ℤ) = t - ((N + 1 : ℕ) : ℤ) by push_cast; ring]
  intro t
  have hnull_eps : ∀ ε : ℝ, 0 < ε → P {ω : Ω | ε ≤ ‖Y t ω - X t ω‖} = 0 := by
    intro ε hε
    let A : Set Ω := {ω : Ω | ε ≤ ‖Y t ω - X t ω‖}
    have hPA_le : ∀ N : ℕ, ε * P.real A ≤ ‖parTransition Θ t N‖ * (By + Bx) := fun N ↦ by
      let g : Ω → ℝ := fun ω ↦
        ‖parTransition Θ t N‖ * (‖Y (t - (N : ℤ)) ω‖ + ‖X (t - (N : ℤ)) ω‖)
      have hg_int : Integrable g P := ((hBy (t - (N : ℤ))).1.add
        (integrable_par1CausalSolution_norm P hZ hα habs (t - (N : ℤ)))).const_mul _
      have hae_le : ∀ᵐ ω ∂P, ‖Y t ω - X t ω‖ ≤ g ω := by
        filter_upwards [hdiff N t] with ω hω
        calc
          ‖Y t ω - X t ω‖ = ‖applyMatrix (parTransition Θ t N)
              (Y (t - (N : ℤ)) ω - X (t - (N : ℤ)) ω)‖ := congrArg norm hω
          _ ≤ ‖parTransition Θ t N‖ * ‖Y (t - (N : ℤ)) ω - X (t - (N : ℤ)) ω‖ :=
                norm_applyMatrix_le _ _
          _ ≤ ‖parTransition Θ t N‖ * (‖Y (t - (N : ℤ)) ω‖ + ‖X (t - (N : ℤ)) ω‖) :=
                mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      have hPA_real : P.real A ≤ P.real {ω : Ω | ε ≤ g ω} := by
        have hsub_ae : A ⊆ {ω : Ω | ε ≤ g ω} ∪ {ω : Ω | ¬ ‖Y t ω - X t ω‖ ≤ g ω} :=
          fun ω hωA ↦ (em (‖Y t ω - X t ω‖ ≤ g ω)).imp (fun h ↦ hωA.trans h) id
        have hP_le : P A ≤ P {ω : Ω | ε ≤ g ω} := calc
          P A ≤ P ({ω : Ω | ε ≤ g ω} ∪ {ω : Ω | ¬ ‖Y t ω - X t ω‖ ≤ g ω}) :=
                measure_mono hsub_ae
          _ ≤ P {ω : Ω | ε ≤ g ω} + P {ω : Ω | ¬ ‖Y t ω - X t ω‖ ≤ g ω} :=
                measure_union_le _ _
          _ = P {ω : Ω | ε ≤ g ω} := by rw [ae_iff.mp hae_le, add_zero]
        exact ENNReal.toReal_mono (measure_ne_top P _) hP_le
      have hmarkov : ε * P.real {ω : Ω | ε ≤ g ω} ≤ ∫ ω, g ω ∂P :=
        mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦
          mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))) hg_int ε
      have hint_le : ∫ ω, g ω ∂P ≤ ‖parTransition Θ t N‖ * (By + Bx) := by
        dsimp only [g]
        rw [integral_const_mul, integral_add (hBy (t - (N : ℤ))).1
          (integrable_par1CausalSolution_norm P hZ hα habs (t - (N : ℤ)))]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (hBy (t - (N : ℤ))).2 (hBx (t - (N : ℤ)))) (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_left hPA_real hε.le).trans (hmarkov.trans hint_le)
    have htend : Tendsto (fun N : ℕ ↦ ‖parTransition Θ t N‖ * (By + Bx)) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (summable_opNorm_parTransition habs t).tendsto_atTop_zero.mul_const (By + Bx)
    have hle0 : ε * P.real A ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds htend hPA_le
    have hreal0 : P.real A = 0 := by
      have hnn : 0 ≤ P.real A := measureReal_nonneg
      nlinarith
    exact (measureReal_eq_zero_iff (measure_ne_top P A)).mp hreal0
  have hpos_null : P {ω : Ω | 0 < ‖Y t ω - X t ω‖} = 0 := by
    have hsub : {ω : Ω | 0 < ‖Y t ω - X t ω‖} ⊆
        ⋃ n : ℕ, {ω : Ω | (1 / ((n : ℝ) + 1)) ≤ ‖Y t ω - X t ω‖} := fun ω hω ↦ by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (Set.mem_ofPred.mp hω)
      exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
    exact measure_mono_null hsub (measure_iUnion_null fun n ↦ hnull_eps _ (by positivity))
  rw [EventuallyEq, ae_iff]
  simpa only [ne_eq, sub_eq_zero, norm_pos_iff] using hpos_null

/-- Zero mean property: every linear projection `ω ↦ ⟪u, par1CausalSolution Θ Z t ω⟫` has
expectation `0` when `1 < α`. -/
theorem integral_par1CausalSolution_eq_zero (P : Measure Ω) {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (habs : IsAbsSummableTransition Θ)
    (t : ℤ) (u : EuclideanSpace ℝ (Fin m)) :
    ∫ ω, ⟪u, par1CausalSolution Θ Z t ω⟫ ∂P = 0 := by
  let S : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun N ω ↦
    ∑ j ∈ Finset.range N, applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)
  have hterm_int : ∀ j : ℕ,
      Integrable (fun ω ↦ ⟪u, applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)⟫) P :=
    fun j ↦ ((hZ.isMultivariateSAS (t - (j : ℤ))).integrable_inner hα
      (applyMatrix ((parTransition Θ t j)ᵀ) u)).congr (.of_forall fun ω ↦
        (inner_applyMatrix_eq_transpose _ _ _).symm)
  have hterm_zero : ∀ j : ℕ,
      ∫ ω, ⟪u, applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)⟫ ∂P = 0 := fun j ↦ by
    simpa only [inner_applyMatrix_eq_transpose] using
      (hZ.isMultivariateSAS (t - (j : ℤ))).integral_inner_eq_zero hα
        (applyMatrix ((parTransition Θ t j)ᵀ) u)
  have hS_zero : ∀ N : ℕ, ∫ ω, ⟪u, S N ω⟫ ∂P = 0 := fun N ↦ by
    have hsum_eq : (fun ω ↦ ⟪u, S N ω⟫) =
        fun ω ↦ ∑ j ∈ Finset.range N,
          ⟪u, applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)⟫ := by
      ext ω; simp [S, inner_sum]
    rw [hsum_eq, integral_finsetSum _ fun j _ ↦ hterm_int j]
    simp [hterm_zero]
  have hX_proj_int : Integrable (fun ω ↦ ⟪u, par1CausalSolution Θ Z t ω⟫) P :=
    ((integrable_par1CausalSolution_norm P hZ hα habs t).const_mul ‖u‖).mono'
      ((continuous_const.inner continuous_id).comp_aestronglyMeasurable
        (aemeasurable_par1CausalSolution P hZ hα habs t).aestronglyMeasurable)
      (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm u _)
  have hS_int : ∀ N : ℕ, Integrable (S N) P := fun N ↦ integrable_finsetSum (Finset.range N)
    fun j _ ↦ ((hZ.isMultivariateSAS (t - (j : ℤ))).integrable_norm hα |>.const_mul
      ‖parTransition Θ t j‖).mono' (aemeasurable_par1Term hZ Θ t j).aestronglyMeasurable
      (ae_of_all P fun ω ↦ norm_applyMatrix_le _ _)
  have hS_proj_int : ∀ N : ℕ, Integrable (fun ω ↦ ⟪u, S N ω⟫) P := fun N ↦ by
    have hsum_eq : (fun ω ↦ ⟪u, S N ω⟫) =
        fun ω ↦ ∑ j ∈ Finset.range N,
          ⟪u, applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)⟫ := by
      ext ω; simp [S, inner_sum]
    rw [hsum_eq]; exact integrable_finsetSum (Finset.range N) fun j _ ↦ hterm_int j
  have htend_rhs :
      Tendsto (fun N : ℕ ↦ ‖u‖ * ∫ ω, ‖S N ω - par1CausalSolution Θ Z t ω‖ ∂P) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_L1_par1CausalSolution_partialSum P hZ hα habs t).const_mul ‖u‖
  have htend_abs :
      Tendsto (fun N : ℕ ↦ |∫ ω, ⟪u, S N ω⟫ ∂P - ∫ ω, ⟪u, par1CausalSolution Θ Z t ω⟫ ∂P|)
        atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun N ↦ ?_) htend_rhs
    have hdiff_int := ((hS_int N).sub (integrable_par1CausalSolution P hZ hα habs t)).norm
    calc
      |∫ ω, ⟪u, S N ω⟫ ∂P - ∫ ω, ⟪u, par1CausalSolution Θ Z t ω⟫ ∂P|
          = |∫ ω, ⟪u, S N ω - par1CausalSolution Θ Z t ω⟫ ∂P| := by
              rw [← integral_sub (hS_proj_int N) hX_proj_int]
              congr 1; exact integral_congr_ae (ae_of_all P fun ω ↦ by
                dsimp only; rw [inner_sub_right])
      _ ≤ ∫ ω, |⟪u, S N ω - par1CausalSolution Θ Z t ω⟫| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, ‖u‖ * ‖S N ω - par1CausalSolution Θ Z t ω‖ ∂P :=
            integral_mono (((hS_proj_int N).sub hX_proj_int).abs.congr
              (ae_of_all P fun ω ↦ by simp [inner_sub_right])) (hdiff_int.const_mul ‖u‖)
              fun ω ↦ abs_real_inner_le_norm u _
      _ = ‖u‖ * ∫ ω, ‖S N ω - par1CausalSolution Θ Z t ω‖ ∂P := integral_const_mul _ _
  have htend_const :
      Tendsto (fun _ : ℕ ↦ |∫ ω, ⟪u, par1CausalSolution Θ Z t ω⟫ ∂P|) atTop (𝓝 0) := by
    simpa only [hS_zero, zero_sub, abs_neg] using htend_abs
  exact abs_eq_zero.mp (tendsto_const_nhds_iff.mp htend_const)

end StochasticCausal

end CausalSolution

/-! ### 5. Period-Block Contraction Criterion and Diagonal Simplification -/

section PeriodBlockAndDiagonal

private lemma summable_of_residue_classes {P : ℕ} (hP : 0 < P) {g : ℕ → ℝ}
    (hg0 : ∀ j : ℕ, 0 ≤ g j) (hres : ∀ k ∈ Finset.range P, Summable (fun n : ℕ ↦ g (n * P + k))) :
    Summable g := by
  refine summable_of_sum_range_le hg0 (c := ∑ k ∈ Finset.range P, ∑' n : ℕ, g (n * P + k))
    fun N ↦ ?_
  let f : ℕ → ℕ × ℕ := fun j ↦ (j % P, j / P)
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have h1 : a % P = b % P := congrArg Prod.fst hab
    have h2 : a / P = b / P := congrArg Prod.snd hab
    have ha := Nat.div_add_mod a P
    have hb := Nat.div_add_mod b P
    rw [← ha, ← hb, h1, h2]
  have hsub : (Finset.range N).image f ⊆ (Finset.range P) ×ˢ (Finset.range N) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨Nat.mod_lt j hP, lt_of_le_of_lt (Nat.div_le_self j P) (Finset.mem_range.mp hj)⟩
  calc
    ∑ j ∈ Finset.range N, g j
        = ∑ p ∈ (Finset.range N).image f, g (p.2 * P + p.1) := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ hf_inj hab)]
            exact Finset.sum_congr rfl fun j _ ↦ by
              dsimp only [f]; rw [mul_comm (j / P) P, Nat.div_add_mod]
    _ ≤ ∑ p ∈ (Finset.range P) ×ˢ (Finset.range N), g (p.2 * P + p.1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hg0 _
    _ = ∑ k ∈ Finset.range P, ∑ n ∈ Finset.range N, g (n * P + k) :=
          Finset.sum_product (Finset.range P) (Finset.range N) (fun p ↦ g (p.2 * P + p.1))
    _ ≤ ∑ k ∈ Finset.range P, ∑' n : ℕ, g (n * P + k) :=
          Finset.sum_le_sum fun k hk ↦ (hres k hk).sum_le_tsum (Finset.range N) (fun _ _ ↦ hg0 _)

private lemma parTransition_mul_periodBlock {m T K : ℕ} {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ}
    (hΘ : IsPeriodicFn T Θ) (t₀ : ℤ) (n : ℕ) :
    parTransition Θ t₀ (n * (K * T)) = (parTransition Θ t₀ (K * T)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, parTransition_add, ih, pow_succ]
    congr 1
    rw [show t₀ - ((n * (K * T) : ℕ) : ℤ) = t₀ + (-(n * K : ℤ)) * (T : ℤ) by push_cast; ring,
      parTransition_add_int_mul hΘ]

/-- Period-block contraction criterion: if `Θ` is $T$-periodic and for some `0 < K` and `t₀ : ℤ`
the multi-period transition product `parTransition Θ t₀ (K * T)` is exponentially stable, then
`IsAbsSummableTransition Θ` holds. -/
theorem isAbsSummableTransition_of_isExpStableMatrix {m T K : ℕ}
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (hΘ : IsPeriodicFn T Θ) (hK : 0 < K) (t₀ : ℤ)
    (hstable : ProbabilityTheory.IsExpStableMatrix (parTransition Θ t₀ (K * T))) :
    IsAbsSummableTransition Θ := by
  let P : ℕ := K * T
  have hP : 0 < P := Nat.mul_pos hK hΘ.pos
  obtain ⟨C, _, ρ, ⟨hρ0, hρ1⟩, hbound⟩ := hstable
  intro t r l
  have hTpos : (0 : ℤ) < (T : ℤ) := Int.natCast_pos.mpr hΘ.pos
  let d : ℕ := ((t - t₀) % (T : ℤ)).toNat
  have hd_eq : (d : ℤ) = (t - t₀) % (T : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hTpos.ne')
  have ht_shift : t - (d : ℤ) = t₀ + ((t - t₀) / (T : ℤ)) * (T : ℤ) := by
    have hdiv := Int.emod_add_mul_ediv (t - t₀) (T : ℤ); rw [← hd_eq] at hdiv; linarith
  rw [← summable_nat_add_iff d]
  refine summable_of_residue_classes hP (fun _ ↦ abs_nonneg _) fun k _ ↦ ?_
  let A : Matrix (Fin m) (Fin m) ℝ := parTransition Θ t d
  let B : Matrix (Fin m) (Fin m) ℝ := parTransition Θ t₀ k
  let M : Matrix (Fin m) (Fin m) ℝ := parTransition Θ t₀ P
  let M_AB : ℝ := (∑ u : Fin m, |A r u|) * (∑ i : Fin m, |B i l|)
  have hterm_le : ∀ n : ℕ, |(parTransition Θ t (n * P + k + d)) r l| ≤ (M_AB * C) * ρ ^ n := by
    intro n
    have hmat : parTransition Θ t (n * P + k + d) = A * M ^ n * B := by
      rw [add_comm (n * P + k) d, parTransition_add, ht_shift, parTransition_add_int_mul hΘ,
        parTransition_add, show P = K * T from rfl, parTransition_mul_periodBlock hΘ t₀ n,
        show t₀ - ((n * (K * T) : ℕ) : ℤ) = t₀ + (-(n * K : ℤ)) * (T : ℤ) by push_cast; ring,
        parTransition_add_int_mul hΘ]
      simp only [A, M, B, P, Matrix.mul_assoc]
    rw [hmat]
    calc
      |((A * M ^ n) * B) r l|
          = |∑ i : Fin m, (∑ u : Fin m, A r u * (M ^ n) u i) * B i l| := by
              simp [Matrix.mul_apply]
      _ ≤ ∑ i : Fin m, |(∑ u : Fin m, A r u * (M ^ n) u i) * B i l| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, |∑ u : Fin m, A r u * (M ^ n) u i| * |B i l| := by simp only [abs_mul]
      _ ≤ ∑ i : Fin m, (∑ u : Fin m, |A r u| * |(M ^ n) u i|) * |B i l| :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
              (by simpa only [abs_mul] using
                Finset.abs_sum_le_sum_abs (fun u ↦ A r u * (M ^ n) u i) Finset.univ)
              (abs_nonneg _)
      _ ≤ ∑ i : Fin m, (∑ u : Fin m, |A r u| * (C * ρ ^ n)) * |B i l| :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum fun u _ ↦
                mul_le_mul_of_nonneg_left (hbound n u i) (abs_nonneg _))
              (abs_nonneg _)
      _ = (M_AB * C) * ρ ^ n := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; dsimp only [M_AB]; ring
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le
    ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left (M_AB * C))

/-- Off-diagonal vanishing of `parTransition Θ t j` when every `Θ s` is diagonal. -/
theorem parTransition_diagonal_ne {m : ℕ} {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ}
    (hdiag : ∀ s : ℤ, ∀ r l : Fin m, r ≠ l → Θ s r l = 0)
    (t : ℤ) (j : ℕ) {r l : Fin m} (hrl : r ≠ l) :
    (parTransition Θ t j) r l = 0 := by
  induction j with
  | zero => simpa only [parTransition_zero] using Matrix.one_apply_ne hrl
  | succ j ih =>
    rw [parTransition_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hil : i = l
    · subst hil; rw [ih, zero_mul]
    · rw [hdiag _ i l hil, mul_zero]

/-- Diagonal entries of `parTransition Θ t j` factor as a product of scalar diagonal entries when
every `Θ s` is diagonal. -/
theorem parTransition_diagonal_eq {m : ℕ} {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ}
    (hdiag : ∀ s : ℤ, ∀ r l : Fin m, r ≠ l → Θ s r l = 0)
    (t : ℤ) (j : ℕ) (r : Fin m) :
    (parTransition Θ t j) r r = ∏ k ∈ Finset.range j, Θ (t - (k : ℤ)) r r := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [parTransition_succ, Matrix.mul_apply, Finset.prod_range_succ, ← ih, Finset.sum_eq_single r]
    · intro i _ hir; rw [hdiag _ i r hir, mul_zero]
    · intro hr; exact False.elim (hr (Finset.mem_univ r))

/-- Full-period product $\prod_{k=0}^{T-1} \Theta_{rr}(k + 1)$ of the $r$-th diagonal entry. -/
def diagPeriodProd {m : ℕ} (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ) (T : ℕ) (r : Fin m) : ℝ :=
  ∏ k ∈ Finset.range T, Θ ((k : ℤ) + 1) r r

/-- Definitional unfolding of `diagPeriodProd`. -/
lemma diagPeriodProd_def {m : ℕ} (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ) (T : ℕ) (r : Fin m) :
    diagPeriodProd Θ T r = ∏ k ∈ Finset.range T, Θ ((k : ℤ) + 1) r r := rfl

private lemma prod_periodic_sub_eq {T : ℕ} {f : ℤ → ℝ} (hf : IsPeriodicFn T f) (t : ℤ) :
    ∏ i ∈ Finset.range T, f (t - (i : ℤ)) = ∏ k ∈ Finset.range T, f ((k : ℤ) + 1) := by
  let g : ℤ → ℝ := fun s ↦ ∏ i ∈ Finset.range T, f (s - (i : ℤ))
  have hg_const : IsPeriodicFn 1 g := by
    refine ⟨Nat.one_pos, fun s ↦ ?_⟩
    dsimp only [g]
    have hT1 : T = (T - 1) + 1 := (Nat.sub_add_cancel hf.pos).symm
    conv_lhs => rw [hT1, Finset.prod_range_succ']
    conv_rhs => rw [hT1, Finset.prod_range_succ]
    have hshift :
        ∏ x ∈ Finset.range (T - 1), f (s + 1 - ((x + 1 : ℕ) : ℤ)) =
          ∏ i ∈ Finset.range (T - 1), f (s - (i : ℤ)) :=
      Finset.prod_congr rfl fun x _ ↦ by congr 1; push_cast; ring
    have hwrap : f (s + 1 - 0) = f (s - ((T - 1 : ℕ) : ℤ)) := by
      have hsub : s - ((T - 1 : ℕ) : ℤ) + (T : ℤ) = s + 1 := by
        have hle : (1 : ℤ) ≤ (T : ℤ) := Int.natCast_pos.mpr hf.pos
        have hcast : ((T - 1 : ℕ) : ℤ) = (T : ℤ) - 1 := by omega
        linarith
      rw [sub_zero, ← hsub, hf.add_period]
    simp only [Nat.cast_one, Nat.cast_zero]
    rw [hshift, hwrap, mul_comm]
  have hEqT : g t = g (T : ℤ) := by
    have h1 := (isPeriodicFn_one_iff g).mp hg_const t
    have h2 := (isPeriodicFn_one_iff g).mp hg_const (T : ℤ)
    exact h1.trans h2.symm
  rw [show ∏ i ∈ Finset.range T, f (t - (i : ℤ)) = g t from rfl, hEqT]
  dsimp only [g]
  rw [← Finset.prod_range_reflect (fun k ↦ f ((T : ℤ) - (k : ℤ))) T]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk_lt : k < T := Finset.mem_range.mp hk
  congr 1; omega

/-- Period-block factorization on the diagonal: for diagonal $T$-periodic $\Theta$,
$g_{rr}(t, t - (NT + k) + 1) = P_r^N g_{rr}(t, t - k + 1)$. -/
theorem parTransition_diagonal_period {m T : ℕ} {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ}
    (hΘ : IsPeriodicFn T Θ) (hdiag : ∀ s : ℤ, ∀ r l : Fin m, r ≠ l → Θ s r l = 0)
    (t : ℤ) (N k : ℕ) (r : Fin m) :
    (parTransition Θ t (N * T + k)) r r =
      (diagPeriodProd Θ T r) ^ N * (parTransition Θ t k) r r := by
  have hper_r : IsPeriodicFn T (fun s ↦ Θ s r r) :=
    ⟨hΘ.pos, fun s ↦ congrArg (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A r r) (hΘ.add_period s)⟩
  have hblk : ∀ s : ℤ, (parTransition Θ s T) r r = diagPeriodProd Θ T r := fun s ↦ by
    rw [parTransition_diagonal_eq hdiag s T r, diagPeriodProd_def]
    exact prod_periodic_sub_eq hper_r s
  have hper_pt : ∀ (s : ℤ) (n j : ℕ),
      (parTransition Θ (s - (n : ℤ) * (T : ℤ)) j) r r = (parTransition Θ s j) r r := by
    intro s n j
    have hshift : s - (n : ℤ) * (T : ℤ) = s + (-(n : ℤ)) * (T : ℤ) := by ring
    rw [hshift]
    exact congrArg (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A r r)
      (parTransition_add_int_mul hΘ s (-(n : ℤ)) j)
  have hpow : ∀ n : ℕ, (parTransition Θ t (n * T)) r r = (diagPeriodProd Θ T r) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, parTransition_add, Matrix.mul_apply, Finset.sum_eq_single r]
      · simp only [Nat.cast_mul] at ih ⊢
        rw [ih, hper_pt t n T, hblk t, pow_succ]
      · intro i _ hir; rw [parTransition_diagonal_ne hdiag t (n * T) hir.symm, zero_mul]
      · intro hr; exact False.elim (hr (Finset.mem_univ r))
  rw [parTransition_add, Matrix.mul_apply, Finset.sum_eq_single r]
  · simp only [Nat.cast_mul]; rw [hpow N, hper_pt t N k]
  · intro i _ hir; rw [parTransition_diagonal_ne hdiag t (N * T) hir.symm, zero_mul]
  · intro hr; exact False.elim (hr (Finset.mem_univ r))

/-- Criterion for `IsAbsSummableTransition` in the diagonal $T$-periodic case:
$\Theta$ satisfies absolute transition summability if and only if $|P_r| < 1$ for every
coordinate $r \in \mathrm{Fin}\,m$. -/
theorem isAbsSummableTransition_diagonal_iff {m T : ℕ} {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ}
    (hΘ : IsPeriodicFn T Θ) (hdiag : ∀ s : ℤ, ∀ r l : Fin m, r ≠ l → Θ s r l = 0) :
    IsAbsSummableTransition Θ ↔ ∀ r : Fin m, |diagPeriodProd Θ T r| < 1 := by
  constructor
  · intro habs r
    have hsub : Summable (fun N : ℕ ↦ |(parTransition Θ 0 (N * T)) r r|) :=
      (habs 0 r r).comp_injective (fun a b hab ↦ mul_right_cancel₀ hΘ.pos.ne' hab)
    have hgeom : Summable (fun N : ℕ ↦ |diagPeriodProd Θ T r| ^ N) := hsub.congr fun N ↦ by
      have hper := parTransition_diagonal_period hΘ hdiag 0 N 0 r
      simp only [add_zero, parTransition_zero, Matrix.one_apply_eq, mul_one] at hper
      rw [hper, abs_pow]
    simpa only [Real.norm_eq_abs, abs_abs] using summable_geometric_iff_norm_lt_one.mp hgeom
  · intro hlt t r l
    by_cases hrl : r = l
    · subst hrl
      refine summable_of_residue_classes hΘ.pos (fun _ ↦ abs_nonneg _) fun k _ ↦ ?_
      exact ((summable_geometric_of_lt_one (abs_nonneg _) (hlt r)).mul_right _).congr fun N ↦ by
        rw [parTransition_diagonal_period hΘ hdiag t N k r, abs_mul, abs_pow]
    · simp only [parTransition_diagonal_ne hdiag t _ hrl, abs_zero]
      exact summable_zero

end PeriodBlockAndDiagonal

/-! ### 6. Concrete Model Witnesses -/

section Witnesses

private noncomputable def model1PeriodMatrix (t : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if t % 3 = 1 then !![0.5, 0.1; -0.6, 0.4]
  else if t % 3 = 2 then !![0.8, -0.1; 0.3, 0.7]
  else !![0.1, -0.4; -0.5, 0.3]

private lemma isPeriodicFn_model1PeriodMatrix : IsPeriodicFn 3 model1PeriodMatrix := by
  refine ⟨by norm_num, fun t ↦ ?_⟩
  simp [model1PeriodMatrix]

private lemma isExpStableMatrix_model1_period :
    ProbabilityTheory.IsExpStableMatrix (parTransition model1PeriodMatrix 3 3) := by
  refine ProbabilityTheory.isExpStableMatrix_of_rowSum_lt_one fun i ↦ ?_
  have hprod : parTransition model1PeriodMatrix 3 3 =
      !![0.1, -0.4; -0.5, 0.3] * (!![0.8, -0.1; 0.3, 0.7] * !![0.5, 0.1; -0.6, 0.4]) := by
    ext a b
    rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, parTransition_succ, parTransition_succ,
      parTransition_one]
    fin_cases a <;> fin_cases b <;>
      simp [model1PeriodMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [hprod]
  fin_cases i <;> norm_num [Fin.sum_univ_two, Matrix.mul_apply]

/-- Concrete 2-dimensional $T = 3$ non-diagonal `PAR(1)` witness (Model 1 from the simulation
study with $\alpha = 1.8$): `IsPeriodicFn 3 Θ`, `IsAbsSummableTransition Θ`, and
`IsMultivariatePAR1Model` are jointly inhabited on the infinite product space `ℤ → Fin 2 → ℝ`. -/
theorem exists_model1_par1_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (Z X : ℤ → Ω → EuclideanSpace ℝ (Fin 2)) (Θ : ℤ → Matrix (Fin 2) (Fin 2) ℝ),
      IsPeriodicFn 3 Θ ∧ IsAbsSummableTransition Θ ∧
      IsMultivariatePAR1Model P (9 / 5) Γ Z 3 Θ X := by
  have habs : IsAbsSummableTransition model1PeriodMatrix :=
    isAbsSummableTransition_of_isExpStableMatrix isPeriodicFn_model1PeriodMatrix
      Nat.one_pos 3 isExpStableMatrix_model1_period
  let d : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ![⟨WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
        norm_num [Fin.sum_univ_two, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]⟩,
      ⟨WithLp.toLp 2 ![-(1 / 2), Real.sqrt 3 / 2], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
        norm_num [Fin.sum_univ_two, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]⟩]
  let w : Fin 2 → ℝ≥0 := ![1 / 2, 1 / 5]
  let α : ℝ := 9 / 5
  have hα0 : 0 < α := by norm_num
  have hα1 : 1 < α := by norm_num
  have hα2 : α ≤ 2 := by norm_num
  let μ : Measure (Fin 2 → ℝ) := symmDiracStableProductMeasure α w
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_symmDiracStableProductMeasure hα0 hα2 w
  let P : Measure (ℤ → Fin 2 → ℝ) := Measure.infinitePi (fun _ : ℤ ↦ μ)
  let Z : ℤ → (ℤ → Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun t ω ↦ symmDiracStableVector d (ω t)
  have hIndep : iIndepFun Z P := ProbabilityTheory.iIndepFun_infinitePi
    (P := fun _ : ℤ ↦ μ) (X := fun _ : ℤ ↦ symmDiracStableVector d)
    fun _ ↦ measurable_symmDiracStableVector d
  have hLaw : ∀ t : ℤ, IsMultivariateSAS P α (symmDiracSpectralMeasure w d) (Z t) := fun t ↦ by
    have hμ := isMultivariateSAS_symmDirac hα0 hα2 w d
    rw [isMultivariateSAS_iff]
    refine ⟨inferInstance, hα0, hα2, hμ.isSymmetricSpectralMeasure,
      ((measurable_symmDiracStableVector d).comp (measurable_pi_apply t)).aemeasurable, fun θ ↦ ?_⟩
    have hmap : P.map (Z t) = μ.map (symmDiracStableVector d) := by
      have hcomp : Z t = symmDiracStableVector d ∘ fun ω : ℤ → Fin 2 → ℝ ↦ ω t := rfl
      rw [hcomp, ← Measure.map_map (measurable_symmDiracStableVector d) (measurable_pi_apply t),
        Measure.infinitePi_map_eval]
    rw [hmap, hμ.charFun_eq]
  have hNoise : IsMultivariatePARNoise P α (symmDiracSpectralMeasure w d) Z :=
    ⟨hα0, hα2, isSymmetricSpectralMeasure_symmDiracSpectralMeasure w d, hIndep, hLaw⟩
  refine ⟨ℤ → Fin 2 → ℝ, inferInstance, P, symmDiracSpectralMeasure w d, Z,
    par1CausalSolution model1PeriodMatrix Z, model1PeriodMatrix,
    isPeriodicFn_model1PeriodMatrix, habs,
    isMultivariatePAR1Model_par1CausalSolution P hNoise hα1 isPeriodicFn_model1PeriodMatrix habs⟩

/-- Sharpness witness for the diagonal summability threshold: the identity matrix has
`|diagPeriodProd (fun _ ↦ 1) 1 0| = 1` and fails `IsAbsSummableTransition`. -/
theorem not_isAbsSummableTransition_one :
    ¬ IsAbsSummableTransition (fun _ : ℤ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  have hper : IsPeriodicFn 1 (fun _ : ℤ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
    ⟨Nat.one_pos, fun _ ↦ rfl⟩
  have hdiag : ∀ (s : ℤ) (r l : Fin 1), r ≠ l → (1 : Matrix (Fin 1) (Fin 1) ℝ) r l = 0 :=
    fun _ r l hrl ↦ False.elim (hrl (Subsingleton.elim r l))
  rw [isAbsSummableTransition_diagonal_iff hper hdiag]
  push Not
  exact ⟨0, by simp [diagPeriodProd]⟩

end Witnesses

end Papers.arxiv_2308_11293
