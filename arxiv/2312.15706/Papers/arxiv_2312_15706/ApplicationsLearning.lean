module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Felix Weiß, "An Exact
   Penalty Approach for General $ \ell_0 $-Sparse Optimization Problems", arXiv:2312.15706,
   https://arxiv.org/abs/2312.15706. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2312_15706.Applications

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Basis Pursuit, Logistic Regression, and Support Vector Machine Applications

Formalization of the application models and theoretical properties in Sections 7.2--7.4
(`\label{Sec:Numerics}`, L2906--3043) of Christian Kanzow and Felix Weiß, *An Exact Penalty Approach
for General $\ell_0$-Sparse Optimization Problems* (`arXiv:2312.15706`,
`main_penalty.tex`):

1. **Sign-Constrained Basis Pursuit (Section 7.2, `\eqref{SCBP}`--`\eqref{PsqSCBP}`, L2906--2937)**:
   `scbpProgram`, zero-objective local optimality of every feasible point, strict interiority of
   `penalizedNLP` under $b = A x^0 + r$ and $\varepsilon = \|r\|_2^2 (1 + \delta)$ ($r \ne 0$,
   $\delta > 0$), MFCQ / KKT multiplier existence for `penalizedNLP`, Slater SP-MFCQ for the
   tightened program when $I_0(x^0) \supseteq I_0(x^*)$, and S-stationarity of $x^*$.
2. **Logistic Regression and Variable Splitting (Section 7.3, L2966--3008)**:
   `logisticProb`, `logisticLoss`, $C^\infty$ smoothness and exact sigmoid gradient, box domain
   `logisticBoxSet`, split program `logisticSplitProgram`, global-minimum equivalence under the
   nonnegative split $a = a^+ - a^-$, `HasSPRCPLD` / `HasASRegularity`, and `splitExampleProgram`.
3. **Support Vector Machines (Section 7.4, L3028--3043)**:
   `svmHinge`, `svmOrigObj`, `svmSlackSet`, `svmSlackObj`, `svmPenalizedNLP`, smoothness and
   universal MFCQ / KKT necessity for `svmPenalizedNLP`, and local/global minimum equivalence.

## Main declarations

- `scbpProgram`, `isFeasible_scbpProgram_iff`, `contDiff_scbpProgram`,
  `isLocalMinOn_spo_scbpProgram_of_isFeasible`, `exists_strict_interior_scbpProgram`,
  `hasMFCQ_penalizedNLP_scbpProgram_of_strict_feasible`,
  `hasMFCQ_penalizedNLP_scbpProgram_of_slater`,
  `exists_isKKTPoint_of_isLocalMinOn_penalizedNLP_scbpProgram`,
  `hasSPMFCQ_scbpProgram_of_strict_feasible`, `hasSPMFCQ_scbpProgram_of_slater`,
  `isSPSStationary_scbpProgram_of_slater`.
- `logisticProb`, `logisticLoss`, `contDiff_logisticLoss`, `hasFDerivAt_logisticLoss`,
  `hasGradientAt_logisticLoss`, `logisticBoxSet`, `splitFst`, `splitSnd`, `splitDiff`,
  `splitJoin`, `posPartVec`, `negPartVec`, `l0Norm_splitJoin_posPartVec_negPartVec`,
  `l0Norm_splitDiff_le`, `l0Norm_splitDiff_eq_iff`, `logisticSplitProgram`,
  `isFeasible_logisticSplitProgram_iff`, `isMinOn_logistic_iff_split`,
  `isMinOn_logistic_backward`, `hasSPRCPLD_logisticSplitProgram`,
  `hasASRegularity_logisticSplitProgram`, `splitExampleProgram`,
  `splitExampleProgram_isMinOn_iff`, `splitExampleProgram_isLocalMinOn_iff`.
- `svmHinge`, `svmOrigObj`, `svmSlackSet`, `svmSlackObj`, `svmPenalizedNLP`,
  `isFeasible_svmPenalizedNLP_iff`, `contDiff_svmPenalizedNLP`, `hasMFCQ_svmPenalizedNLP`,
  `exists_isKKTPoint_of_isLocalMinOn_svmPenalizedNLP`, `svmHinge_mem_svmSlackSet`,
  `l0Norm_svmHinge_le_of_mem_svmSlackSet`, `isMinOn_svmOrig_iff_svmSlack`,
  `isLocalMinOn_svmOrig_iff_svmSlack`, `zeroIndices_eq_svmHinge_of_isMinOn_svmSlack`.

## Source correspondence

Anchored to `main_penalty.tex` (`\label{Sec:Numerics}`, Secs.
7.2--7.4, `\eqref{SCBP}`, `\eqref{PsqSCBP}`, L2906--3043).

## Formalization Notes

- Sec. 7.3 (L3004): the diagonal local minima $\lambda (1, 1)$ of the split example
  $\min_{x^+, x^- \ge 0} (x^+ - x^-)^2 + \|(x^+, x^-)\|_0$ require $\lambda \ge 0$ for
  nonnegativity feasibility (`splitExampleProgram_isLocalMinOn_iff`; see also
  `Reformulation.lean`).
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2312_15706

/-! ### 1. Sign-Constrained Basis Pursuit (Section 7.2, L2906--2937) -/

section SCBP

variable {k n : ℕ}

/-- Sign-constrained basis pursuit `\eqref{SCBP}` (L2913--2915):
$\min_x \|x\|_0$ subject to $\|Ax - b\|_2^2 \le \varepsilon$ and $x \ge 0$. -/
noncomputable def scbpProgram (A : Matrix (Fin k) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin k)) (ε : ℝ) : SparseProgram n 1 0 where
  obj := fun _ ↦ 0
  ineqCon := fun _ x ↦ ‖(Matrix.toEuclideanLin A) x - b‖ ^ 2 - ε
  eqCon := Fin.elim0

@[simp, grind =] lemma scbpProgram_obj (A : Matrix (Fin k) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin k)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (scbpProgram A b ε).obj x = 0 := rfl

@[simp, grind =] lemma scbpProgram_ineqCon (A : Matrix (Fin k) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin k)) (ε : ℝ) (i : Fin 1) (x : EuclideanSpace ℝ (Fin n)) :
    (scbpProgram A b ε).ineqCon i x = ‖(Matrix.toEuclideanLin A) x - b‖ ^ 2 - ε := rfl

@[simp, grind =] lemma scbpProgram_eqCon (A : Matrix (Fin k) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin k)) (ε : ℝ) (j : Fin 0) :
    (scbpProgram A b ε).eqCon j = Fin.elim0 j := rfl

/-- Explicit feasibility characterization of `scbpProgram A b ε`. -/
theorem isFeasible_scbpProgram_iff (A : Matrix (Fin k) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin k)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (scbpProgram A b ε).IsFeasible x ↔
      ‖(Matrix.toEuclideanLin A) x - b‖ ^ 2 ≤ ε ∧ ∀ j, 0 ≤ x j := by
  rw [SparseProgram.isFeasible_iff, Fin.forall_fin_one]
  simp only [scbpProgram_ineqCon, sub_nonpos, IsEmpty.forall_iff, true_and]

/-- Smoothness (`ContDiff ℝ ⊤`) of the objective and constraint of `scbpProgram A b ε`. -/
theorem contDiff_scbpProgram (A : Matrix (Fin k) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin k)) (ε : ℝ) :
    ContDiff ℝ ⊤ (scbpProgram A b ε).obj ∧
      ∀ i, ContDiff ℝ ⊤ ((scbpProgram A b ε).ineqCon i) := by
  refine ⟨contDiff_const, fun i ↦ ?_⟩
  let L := (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hres : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ L x - b) :=
    L.contDiff.sub contDiff_const
  have heq : (scbpProgram A b ε).ineqCon i =
      fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪L x - b, L x - b⟫_ℝ - ε := funext fun x ↦ by
    change ‖L x - b‖ ^ 2 - ε = _
    rw [real_inner_self_eq_norm_sq]
  rw [heq]
  exact ((isBoundedBilinearMap_inner (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin k))).contDiff.comp (hres.prodMk hres)).sub contDiff_const

private lemma hasFDerivAt_normSq_affine {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin k)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖(Matrix.toEuclideanLin A) z - b‖ ^ 2 - ε)
      ((2 : ℝ) • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))
        ((Matrix.toEuclideanLin A) x - b)).comp
          (Matrix.toEuclideanLin A).toContinuousLinearMap)) x := by
  let L := (Matrix.toEuclideanLin A).toContinuousLinearMap
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖(Matrix.toEuclideanLin A) z - b‖ ^ 2 - ε) =
      fun z ↦ ⟪L z - b, L z - b⟫_ℝ - ε := funext fun z ↦ by
    change ‖L z - b‖ ^ 2 - ε = _
    rw [real_inner_self_eq_norm_sq]
  rw [heq]
  have hc := (((isBoundedBilinearMap_inner (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin k))).hasFDerivAt (L x - b, L x - b)).comp x
    ((L.hasFDerivAt.sub_const b).prodMk (L.hasFDerivAt.sub_const b))).sub_const ε
  refine hc.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro d
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    IsBoundedBilinearMap.deriv_apply, smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply]
  change ⟪L x - b, L d⟫_ℝ + ⟪L d, L x - b⟫_ℝ = 2 * ⟪L x - b, L d⟫_ℝ
  rw [real_inner_comm (L d) (L x - b), two_mul]

/-- **Local optimality for zero-objective SCBP (L2920--2922)**: for `0 ≤ ρ`, every point `x`
is a local minimizer of `spoObj (scbpProgram A b ε).obj ρ` on `(scbpProgram A b ε).feasibleSet`. -/
theorem isLocalMinOn_spo_scbpProgram_of_isFeasible (A : Matrix (Fin k) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin k)) (ε : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsLocalMinOn (spoObj (scbpProgram A b ε).obj ρ) (scbpProgram A b ε).feasibleSet x :=
  (scbpProgram A b ε).isLocalMinOn_spo_of_obj_eq_zero (fun _ ↦ rfl) hρ

/-- **Strict interiority of `\eqref{PsqSCBP}` (L2924--2929)**: if `x0 ≥ 0`, `r ≠ 0`, `0 < δ`,
`b = A x0 + r`, and `ε = ‖r‖^2 * (1 + δ)`, then by continuity of `‖A x - b‖^2` there exists
`xInt` strictly positive in every coordinate with `‖A xInt - b‖^2 < ε`, so `(xInt, allOnesVec n)`
lies in the interior of the feasible set of `penalizedNLP`. -/
theorem exists_strict_interior_scbpProgram (A : Matrix (Fin k) (Fin n) ℝ)
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : ∀ j, 0 ≤ x0 j)
    {r : EuclideanSpace ℝ (Fin k)} (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (pen : Fin n → ℝ → ℝ) (α : ℝ) :
    let b := (Matrix.toEuclideanLin A) x0 + r
    let ε := ‖r‖ ^ 2 * (1 + δ)
    ∃ xInt : EuclideanSpace ℝ (Fin n),
      (∀ j, 0 < xInt j) ∧ ‖(Matrix.toEuclideanLin A) xInt - b‖ ^ 2 < ε ∧
      (xInt, allOnesVec n) ∈ interior (((scbpProgram A b ε).penalizedNLP pen α).feasibleSet) := by
  intro b ε
  let L := (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hr_pos : 0 < ‖r‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hr)
  have hlt0 : ‖L (x0 + (0 : ℝ) • allOnesVec n) - b‖ ^ 2 < ε := by
    have hdiff : L (x0 + (0 : ℝ) • allOnesVec n) - b = -r := by simp [L, b]
    rw [hdiff, norm_neg]
    change ‖r‖ ^ 2 < ‖r‖ ^ 2 * (1 + δ)
    nlinarith
  have hcont : ContinuousAt (fun t : ℝ ↦ ‖L (x0 + t • allOnesVec n) - b‖ ^ 2) 0 := by
    have hc : Continuous (fun t : ℝ ↦ L (x0 + t • allOnesVec n) - b) := by fun_prop
    exact (hc.norm.pow 2).continuousAt
  rcases Metric.eventually_nhds_iff.mp (hcont.eventually (Iio_mem_nhds hlt0)) with ⟨η, hη, hball⟩
  let t : ℝ := η / 2
  have ht_pos : 0 < t := half_pos hη
  have htdist : dist t 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact half_lt_self hη
  let xInt : EuclideanSpace ℝ (Fin n) := x0 + t • allOnesVec n
  have hxInt_pos : ∀ j, 0 < xInt j := fun j ↦ by
    change 0 < x0 j + t * allOnesVec n j
    rw [allOnesVec_apply, mul_one]
    linarith [hx0 j]
  have hxInt_ineq : ‖(Matrix.toEuclideanLin A) xInt - b‖ ^ 2 < ε := hball htdist
  refine ⟨xInt, hxInt_pos, hxInt_ineq, ?_⟩
  let U : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖L x - b‖ ^ 2 < ε ∧ ∀ j, 0 < x j}
  let V : Set (EuclideanSpace ℝ (Fin n)) := {y | ∀ j, 0 < y j}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {x : EuclideanSpace ℝ (Fin n) | ‖L x - b‖ ^ 2 < ε} :=
      isOpen_lt ((L.continuous.sub continuous_const).norm.pow 2) continuous_const
    have h2 : IsOpen {x : EuclideanSpace ℝ (Fin n) | ∀ j, 0 < x j} := by
      rw [show {x : EuclideanSpace ℝ (Fin n) | ∀ j, 0 < x j} =
          ⋂ j : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 < x j} from by ext; simp]
      exact isOpen_iInter_of_finite fun j ↦
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
    exact h1.inter h2
  have hV_open : IsOpen V := by
    rw [show V = ⋂ j : Fin n, {y : EuclideanSpace ℝ (Fin n) | 0 < y j} from by
      dsimp only [V]; ext; simp]
    exact isOpen_iInter_of_finite fun j ↦
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have hsub : U ×ˢ V ⊆ ((scbpProgram A b ε).penalizedNLP pen α).feasibleSet := by
    rintro ⟨x, y⟩ ⟨hxU, hyV⟩
    rw [SparseProgram.feasibleSet_penalizedNLP, Set.mem_prod, SparseProgram.mem_feasibleSet_iff,
      isFeasible_scbpProgram_iff]
    exact ⟨⟨hxU.1.le, fun j ↦ (hxU.2 j).le⟩, fun j ↦ (hyV j).le⟩
  exact (hU_open.prod hV_open).subset_interior_iff.mpr hsub
    ⟨⟨hxInt_ineq, hxInt_pos⟩, fun j ↦ by simp⟩

/-- **Slater implies MFCQ for `\eqref{PsqSCBP}`**: given any strictly interior point
`(xInt, yInt)` (`0 < xInt j`, `0 < yInt j`, `‖A xInt - b‖^2 < ε`), `penalizedNLP` satisfies
`HasMFCQ` at every `(x, y)`. -/
theorem hasMFCQ_penalizedNLP_scbpProgram_of_strict_feasible (A : Matrix (Fin k) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin k)) (ε : ℝ) (pen : Fin n → ℝ → ℝ) (α : ℝ)
    {xInt yInt : EuclideanSpace ℝ (Fin n)} (hxInt_pos : ∀ j, 0 < xInt j)
    (hyInt_pos : ∀ j, 0 < yInt j) (hxInt_lt : ‖(Matrix.toEuclideanLin A) xInt - b‖ ^ 2 < ε)
    {x y : EuclideanSpace ℝ (Fin n)} :
    ((scbpProgram A b ε).penalizedNLP pen α).HasMFCQ (x, y) := by
  rw [Optimization.NonlinearProgram.hasMFCQ_iff]
  refine ⟨linearIndependent_empty_type, (xInt - x, yInt - y), fun j ↦ Fin.elim0 j, ?_⟩
  rintro (i | (j | j)) hj
  · rw [Optimization.NonlinearProgram.mem_activeSet_iff] at hj
    change -(‖(Matrix.toEuclideanLin A) x - b‖ ^ 2 - ε) = 0 at hj
    let f0 := fun z : EuclideanSpace ℝ (Fin n) ↦ ‖(Matrix.toEuclideanLin A) z - b‖ ^ 2 - ε
    have hfd : HasFDerivAt
        (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ -f0 w.1)
        (-(((2 : ℝ) • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))
            ((Matrix.toEuclideanLin A) x - b)).comp
          (Matrix.toEuclideanLin A).toContinuousLinearMap)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))))
        (x, y) :=
      ((hasFDerivAt_normSq_affine A b ε x).comp (x, y)
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n))).hasFDerivAt).neg
    have heq : (((scbpProgram A b ε).penalizedNLP pen α).ineqCon (Sum.inl i)) =
        fun w ↦ -f0 w.1 := rfl
    have hd_eq : fderiv ℝ (((scbpProgram A b ε).penalizedNLP pen α).ineqCon (Sum.inl i)) (x, y)
        (xInt - x, yInt - y) =
        -(2 * ⟪(Matrix.toEuclideanLin A) x - b,
          (Matrix.toEuclideanLin A) (xInt - x)⟫_ℝ) := by
      rw [heq, hfd.fderiv]
      simp only [neg_apply, ContinuousLinearMap.comp_apply,
        smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
        ContinuousLinearMap.coe_fst']
      rfl
    rw [hd_eq]
    let u := (Matrix.toEuclideanLin A) x - b
    let v := (Matrix.toEuclideanLin A) xInt - b
    have huv : (Matrix.toEuclideanLin A) (xInt - x) = v - u := by
      simp only [u, v, map_sub]; abel
    have hcalc : -(2 * ⟪u, v - u⟫_ℝ) = ‖u‖ ^ 2 - ‖v‖ ^ 2 + ‖v - u‖ ^ 2 := by
      have hnorm := norm_sub_sq_real v u
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]; linarith
    change -(2 * ⟪u, (Matrix.toEuclideanLin A) (xInt - x)⟫_ℝ) > 0
    rw [huv, hcalc]
    have hu_sq : ‖u‖ ^ 2 = ε := by change ‖(Matrix.toEuclideanLin A) x - b‖ ^ 2 = ε; linarith
    have hv_lt : ‖v‖ ^ 2 < ε := hxInt_lt
    nlinarith [sq_nonneg ‖v - u‖]
  · rw [Optimization.NonlinearProgram.mem_activeSet_iff] at hj
    change x j = 0 at hj
    have hfd : HasFDerivAt
        (((scbpProgram A b ε).penalizedNLP pen α).ineqCon (Sum.inr (Sum.inl j)))
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))))
        (x, y) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp (x, y)
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n))).hasFDerivAt
    rw [hfd.fderiv]
    change (xInt - x) j > 0
    simp only [PiLp.sub_apply, hj, sub_zero]
    exact hxInt_pos j
  · rw [Optimization.NonlinearProgram.mem_activeSet_iff] at hj
    change y j = 0 at hj
    have hfd : HasFDerivAt
        (((scbpProgram A b ε).penalizedNLP pen α).ineqCon (Sum.inr (Sum.inr j)))
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))))
        (x, y) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp (x, y)
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n))).hasFDerivAt
    rw [hfd.fderiv]
    change (yInt - y) j > 0
    simp only [PiLp.sub_apply, hj, sub_zero]
    exact hyInt_pos j

/-- **Slater-CQ and MFCQ for `\eqref{PsqSCBP}` under the Section 7.2 construction (L2924--2929)**:
when `b = A x0 + r` and `ε = ‖r‖^2 * (1 + δ)` with `x0 ≥ 0`, `r ≠ 0`, and `0 < δ`,
`penalizedNLP` satisfies `HasMFCQ` at every point `(x, y)`. -/
theorem hasMFCQ_penalizedNLP_scbpProgram_of_slater (A : Matrix (Fin k) (Fin n) ℝ)
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : ∀ j, 0 ≤ x0 j)
    {r : EuclideanSpace ℝ (Fin k)} (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (pen : Fin n → ℝ → ℝ) (α : ℝ) {x y : EuclideanSpace ℝ (Fin n)} :
    ((scbpProgram A ((Matrix.toEuclideanLin A) x0 + r) (‖r‖ ^ 2 * (1 + δ))).penalizedNLP
      pen α).HasMFCQ (x, y) := by
  obtain ⟨xInt, hxInt_pos, hxInt_lt, _⟩ :=
    exists_strict_interior_scbpProgram A hx0 hr hδ pen α
  exact hasMFCQ_penalizedNLP_scbpProgram_of_strict_feasible A _ _ pen α
    (xInt := xInt) (yInt := allOnesVec n) hxInt_pos
    (fun j ↦ by simp) hxInt_lt

/-- **Lagrange multiplier existence for `\eqref{PsqSCBP}` (L2928--2929)**: under the Section 7.2
Slater construction, every local minimizer `(x, y)` of `penalizedNLP` (with `pen` differentiable at
`y`) is a KKT point. -/
theorem exists_isKKTPoint_of_isLocalMinOn_penalizedNLP_scbpProgram (A : Matrix (Fin k) (Fin n) ℝ)
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : ∀ j, 0 ≤ x0 j)
    {r : EuclideanSpace ℝ (Fin k)} (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (pen : Fin n → ℝ → ℝ) (α : ℝ) {x y : EuclideanSpace ℝ (Fin n)}
    (hdiff : ∀ j, DifferentiableAt ℝ (pen j) (y j))
    (hfeas : ((scbpProgram A ((Matrix.toEuclideanLin A) x0 + r)
      (‖r‖ ^ 2 * (1 + δ))).penalizedNLP pen α).IsFeasible (x, y))
    (hmin : IsLocalMinOn
      ((scbpProgram A ((Matrix.toEuclideanLin A) x0 + r)
        (‖r‖ ^ 2 * (1 + δ))).penalizedNLP pen α).obj
      ((scbpProgram A ((Matrix.toEuclideanLin A) x0 + r)
        (‖r‖ ^ 2 * (1 + δ))).penalizedNLP pen α).feasibleSet (x, y)) :
    ∃ μ lam, ((scbpProgram A ((Matrix.toEuclideanLin A) x0 + r)
      (‖r‖ ^ 2 * (1 + δ))).penalizedNLP pen α).IsKKTPoint (x, y) μ lam := by
  let b := (Matrix.toEuclideanLin A) x0 + r
  let ε := ‖r‖ ^ 2 * (1 + δ)
  let Ppen := (scbpProgram A b ε).penalizedNLP pen α
  have hobj_diff : DifferentiableAt ℝ Ppen.obj (x, y) := by
    change DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (0 : ℝ) + penaltyFun pen w.2 + α * ⟪w.1, w.2⟫_ℝ) (x, y)
    have h1 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        penaltyFun pen w.2) (x, y) := by
      have hp := (hasFDerivAt_penaltyFun fun j ↦ (hdiff j).hasDerivAt).comp (x, y)
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n))).hasFDerivAt
      exact hp.differentiableAt.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have h2 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ⟪w.1, w.2⟫_ℝ) (x, y) :=
      ((isBoundedBilinearMap_inner (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin n))).hasFDerivAt (x, y)).differentiableAt
    exact ((differentiableAt_const (0 : ℝ)).add h1).add (h2.const_mul α)
  have hineq_c1 : ∀ q, ContDiffAt ℝ 1 (Ppen.ineqCon q) (x, y) := by
    rintro (i | (j | j))
    · exact (((contDiff_scbpProgram A b ε).2 i).neg.comp contDiff_fst).of_le le_top |>.contDiffAt
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_fst).of_le le_top |>.contDiffAt
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd).of_le le_top |>.contDiffAt
  exact Ppen.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasMFCQ hfeas hmin hobj_diff
    (fun i ↦ Fin.elim0 i) hineq_c1 (hasMFCQ_penalizedNLP_scbpProgram_of_slater A hx0 hr hδ pen α)

/-- **SP-MFCQ for TNLP of `\eqref{SCBP}` from strict interior point on support**:
if `zeroIndices xStar ⊆ zeroIndices x0` and `‖A x0 - b‖^2 < ε`, then `HasSPMFCQ` holds at
`xStar`. -/
theorem hasSPMFCQ_scbpProgram_of_strict_feasible (A : Matrix (Fin k) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin k)) (ε : ℝ) {xStar x0 : EuclideanSpace ℝ (Fin n)}
    (hzero : zeroIndices xStar ⊆ zeroIndices x0)
    (hx0_lt : ‖(Matrix.toEuclideanLin A) x0 - b‖ ^ 2 < ε) :
    (scbpProgram A b ε).HasSPMFCQ xStar := by
  rw [(scbpProgram A b ε).hasSPMFCQ_iff_linearIndependent_and_exists xStar]
  refine ⟨?_, x0 - xStar, fun j ↦ Fin.elim0 j, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rintro (j | j)
    · exact Fin.elim0 j
    · have hval := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j.1) hc
      rw [Fintype.sum_sum_type] at hval
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Sum.elim_inr] at hval
      have hcoord : (∑ u : {k : Fin n // xStar k = 0},
          c (Sum.inr u) • EuclideanSpace.single u.1 (1 : ℝ)) j.1 = c (Sum.inr j) := by
        change (EuclideanSpace.proj (𝕜 := ℝ) j.1)
          (∑ u : {k : Fin n // xStar k = 0},
            c (Sum.inr u) • EuclideanSpace.single u.1 (1 : ℝ)) = c (Sum.inr j)
        rw [map_sum, Finset.sum_eq_single j]
        · simp
        · intro u _ hu
          have hne : u.1 ≠ j.1 := fun h ↦ hu (Subtype.ext h)
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      simpa only [hcoord, PiLp.zero_apply] using hval
  · simp only [PiLp.sub_apply]
    rw [mem_zeroIndices_iff.mp (hzero hj), mem_zeroIndices_iff.mp hj, sub_zero]
  · rw [SparseProgram.mem_activeIneq_iff, scbpProgram_ineqCon] at hi
    have hineq_eq : (scbpProgram A b ε).ineqCon i =
        fun z : EuclideanSpace ℝ (Fin n) ↦ ‖(Matrix.toEuclideanLin A) z - b‖ ^ 2 - ε := rfl
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)),
      toDual_gradient, hineq_eq, (hasFDerivAt_normSq_affine A b ε xStar).fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply]
    let u := (Matrix.toEuclideanLin A) xStar - b
    let v := (Matrix.toEuclideanLin A) x0 - b
    have huv : (Matrix.toEuclideanLin A).toContinuousLinearMap (x0 - xStar) = v - u := by
      change (Matrix.toEuclideanLin A) (x0 - xStar) = v - u
      simp only [u, v, map_sub]; abel
    have hcalc : 2 * ⟪u, v - u⟫_ℝ = ‖v‖ ^ 2 - ‖u‖ ^ 2 - ‖v - u‖ ^ 2 := by
      have hnorm := norm_sub_sq_real v u
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]; linarith
    change 2 * ⟪u, (Matrix.toEuclideanLin A).toContinuousLinearMap (x0 - xStar)⟫_ℝ < 0
    rw [huv, hcalc]
    have hu_sq : ‖u‖ ^ 2 = ε := by change ‖(Matrix.toEuclideanLin A) xStar - b‖ ^ 2 = ε; linarith
    have hv_lt : ‖v‖ ^ 2 < ε := hx0_lt
    nlinarith [sq_nonneg ‖v - u‖]

/-- **Slater implies SP-MFCQ for `\eqref{SCBP}` (L2928--2936)**: if `b = A x0 + r`,
`ε = ‖r‖^2 * (1 + δ)` (`r ≠ 0`, `0 < δ`), and `I₀(x0) = I₀(xStar)`, then `HasSPMFCQ` holds at
`xStar`. -/
theorem hasSPMFCQ_scbpProgram_of_slater (A : Matrix (Fin k) (Fin n) ℝ)
    {x0 xStar : EuclideanSpace ℝ (Fin n)} {r : EuclideanSpace ℝ (Fin k)} (hr : r ≠ 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hzero : zeroIndices x0 = zeroIndices xStar) :
    (scbpProgram A ((Matrix.toEuclideanLin A) x0 + r) (‖r‖ ^ 2 * (1 + δ))).HasSPMFCQ xStar := by
  have hlt : ‖(Matrix.toEuclideanLin A) x0 - ((Matrix.toEuclideanLin A) x0 + r)‖ ^ 2 <
      ‖r‖ ^ 2 * (1 + δ) := by
    rw [sub_add_cancel_left, norm_neg]
    have hr_pos : 0 < ‖r‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hr)
    nlinarith
  exact hasSPMFCQ_scbpProgram_of_strict_feasible A _ _ (by rw [hzero]) hlt

/-- **S-stationarity inference for `\eqref{SCBP}` (L2936)**: under the Section 7.2 Slater
conditions, `xStar` is an S-stationary point of `scbpProgram`. -/
theorem isSPSStationary_scbpProgram_of_slater (A : Matrix (Fin k) (Fin n) ℝ)
    {x0 xStar : EuclideanSpace ℝ (Fin n)} {r : EuclideanSpace ℝ (Fin k)} (hr : r ≠ 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hxStar : (scbpProgram A ((Matrix.toEuclideanLin A) x0 + r)
      (‖r‖ ^ 2 * (1 + δ))).IsFeasible xStar)
    (hzero : zeroIndices x0 = zeroIndices xStar) :
    (scbpProgram A ((Matrix.toEuclideanLin A) x0 + r)
      (‖r‖ ^ 2 * (1 + δ))).IsSPSStationary xStar := by
  let b := (Matrix.toEuclideanLin A) x0 + r
  let ε := ‖r‖ ^ 2 * (1 + δ)
  have hcd := contDiff_scbpProgram A b ε
  exact (scbpProgram A b ε).isSPSStationary_of_isLocalMinOn_hasSPMFCQ (ρ := 1) hxStar
    (isLocalMinOn_spo_scbpProgram_of_isFeasible A b ε zero_le_one xStar)
    (hcd.1.differentiable (by decide) xStar)
    (fun i ↦ (hcd.2 i).differentiable (by decide) xStar)
    (fun j ↦ Fin.elim0 j)
    (hasSPMFCQ_scbpProgram_of_slater A hr hδ hzero)

end SCBP

/-! ### 2. Logistic Regression and Positive/Negative Splitting (Section 7.3, L2966--3008) -/

section LogisticRegression

variable {m n : ℕ}

/-- Sigmoid model probability $p(a; z) = (1 + \exp(-z^\top a))^{-1}$ from Section 7.3 (L2976). -/
noncomputable def logisticProb (a z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sigmoid ⟪z, a⟫_ℝ

lemma logisticProb_def (a z : EuclideanSpace ℝ (Fin n)) :
    logisticProb a z = Real.sigmoid ⟪z, a⟫_ℝ := rfl

lemma logisticProb_apply (a z : EuclideanSpace ℝ (Fin n)) :
    logisticProb a z = (1 + Real.exp (-⟪z, a⟫_ℝ))⁻¹ :=
  Real.sigmoid_def ⟪z, a⟫_ℝ

/-- Smooth empirical logistic regression loss (L2981):
$f(a) = \frac{1}{m} \sum_{i=1}^m \log(1 + \exp(-t_i \langle z_i, a \rangle))$. -/
noncomputable def logisticLoss (z : Fin m → EuclideanSpace ℝ (Fin n)) (t : Fin m → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, Real.log (1 + Real.exp (-t i * ⟪z i, a⟫_ℝ))

lemma logisticLoss_def (z : Fin m → EuclideanSpace ℝ (Fin n)) (t : Fin m → ℝ) :
    logisticLoss z t = fun a ↦
      (1 / (m : ℝ)) * ∑ i : Fin m, Real.log (1 + Real.exp (-t i * ⟪z i, a⟫_ℝ)) := rfl

@[simp, grind =] lemma logisticLoss_apply (z : Fin m → EuclideanSpace ℝ (Fin n)) (t : Fin m → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    logisticLoss z t a =
      (1 / (m : ℝ)) * ∑ i : Fin m, Real.log (1 + Real.exp (-t i * ⟪z i, a⟫_ℝ)) := rfl

/-- `logisticLoss z t` is $C^\infty$ (`ContDiff ℝ ⊤`). -/
theorem contDiff_logisticLoss (z : Fin m → EuclideanSpace ℝ (Fin n)) (t : Fin m → ℝ) :
    ContDiff ℝ ⊤ (logisticLoss z t) := by
  rw [logisticLoss_def]
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
  have hlin : ContDiff ℝ ⊤ (fun a : EuclideanSpace ℝ (Fin n) ↦ -t i * ⟪z i, a⟫_ℝ) :=
    contDiff_const.mul ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (z i)).contDiff)
  have hexp : ContDiff ℝ ⊤ (fun a : EuclideanSpace ℝ (Fin n) ↦
      1 + Real.exp (-t i * ⟪z i, a⟫_ℝ)) := contDiff_const.add hlin.exp
  exact hexp.log fun a ↦ ne_of_gt (by positivity)

/-- Exact Fréchet derivative of `logisticLoss z t` at `a`. -/
theorem hasFDerivAt_logisticLoss (z : Fin m → EuclideanSpace ℝ (Fin n)) (t : Fin m → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (logisticLoss z t)
      ((1 / (m : ℝ)) • ∑ i : Fin m,
        ((-t i * Real.sigmoid (-t i * ⟪z i, a⟫_ℝ)) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (z i))) a := by
  have hterm : ∀ i : Fin m, HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin n) ↦ Real.log (1 + Real.exp (-t i * ⟪z i, w⟫_ℝ)))
      ((-t i * Real.sigmoid (-t i * ⟪z i, a⟫_ℝ)) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (z i)) a := fun i ↦ by
    have hinner : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ -t i * ⟪z i, w⟫_ℝ)
        ((-t i) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (z i)) a :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (z i)).hasFDerivAt).const_mul (-t i)
    have hcomp := (Real.hasDerivAt_log_one_add_exp (-t i * ⟪z i, a⟫_ℝ)).comp_hasFDerivAt a hinner
    refine hcomp.congr_fderiv ?_
    rw [smul_smul, mul_comm (Real.sigmoid _)]
  exact (HasFDerivAt.fun_sum fun i _ ↦ hterm i).const_mul (1 / (m : ℝ))

/-- Exact Euclidean gradient of `logisticLoss z t` at `a`. -/
theorem hasGradientAt_logisticLoss (z : Fin m → EuclideanSpace ℝ (Fin n)) (t : Fin m → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (logisticLoss z t)
      ((1 / (m : ℝ)) • ∑ i : Fin m,
        (-t i * Real.sigmoid (-t i * ⟪z i, a⟫_ℝ)) • z i) a := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul, map_sum]
  simp only [map_smul]
  exact hasFDerivAt_logisticLoss z t a

/-- Box constraint set `{a | ∀ j, -r ≤ a j ∧ a j ≤ r}` for logistic regression (L2981). -/
def logisticBoxSet (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {a | ∀ j, -r ≤ a j ∧ a j ≤ r}

lemma logisticBoxSet_def (r : ℝ) : logisticBoxSet (n := n) r = {a | ∀ j, -r ≤ a j ∧ a j ≤ r} := rfl

@[simp, grind =] lemma mem_logisticBoxSet_iff {r : ℝ} {a : EuclideanSpace ℝ (Fin n)} :
    a ∈ logisticBoxSet r ↔ ∀ j, -r ≤ a j ∧ a j ≤ r := Iff.rfl

/-- Positive block $a^+$ of a split vector $w = (a^+, a^-)$ in `EuclideanSpace ℝ (Fin (n + n))`. -/
noncomputable def splitFst (w : EuclideanSpace ℝ (Fin (n + n))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ w (Fin.castAdd n j))

/-- Negative block $a^-$ of a split vector $w = (a^+, a^-)$ in `EuclideanSpace ℝ (Fin (n + n))`. -/
noncomputable def splitSnd (w : EuclideanSpace ℝ (Fin (n + n))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ w (Fin.natAdd n j))

/-- Reconstructed vector $a^+ - a^-$ from a split vector $w = (a^+, a^-)$. -/
noncomputable def splitDiff (w : EuclideanSpace ℝ (Fin (n + n))) : EuclideanSpace ℝ (Fin n) :=
  splitFst w - splitSnd w

/-- Concatenation `(u, v) ↦ splitJoin u v` on `EuclideanSpace ℝ (Fin (n + n))`. -/
noncomputable def splitJoin (u v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + n)) :=
  WithLp.toLp 2 (Fin.append u.ofLp v.ofLp)

/-- Positive part $a^+$ with coordinate $(a^+)_j = \max(a_j, 0)$. -/
noncomputable def posPartVec (a : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ max (a j) 0)

/-- Negative part $a^-$ with coordinate $(a^-)_j = \max(-a_j, 0)$. -/
noncomputable def negPartVec (a : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ max (-a j) 0)

@[simp] lemma splitFst_apply (w : EuclideanSpace ℝ (Fin (n + n))) (j : Fin n) :
    splitFst w j = w (Fin.castAdd n j) := rfl

@[simp] lemma splitSnd_apply (w : EuclideanSpace ℝ (Fin (n + n))) (j : Fin n) :
    splitSnd w j = w (Fin.natAdd n j) := rfl

@[simp] lemma splitDiff_apply (w : EuclideanSpace ℝ (Fin (n + n))) (j : Fin n) :
    splitDiff w j = w (Fin.castAdd n j) - w (Fin.natAdd n j) := rfl

@[simp] lemma splitJoin_castAdd (u v : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    splitJoin u v (Fin.castAdd n j) = u j := by
  change Fin.append u.ofLp v.ofLp (Fin.castAdd n j) = u j
  rw [Fin.append_left]

@[simp] lemma splitJoin_natAdd (u v : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    splitJoin u v (Fin.natAdd n j) = v j := by
  change Fin.append u.ofLp v.ofLp (Fin.natAdd n j) = v j
  rw [Fin.append_right]

@[simp] lemma splitFst_splitJoin (u v : EuclideanSpace ℝ (Fin n)) :
    splitFst (splitJoin u v) = u := by
  ext j; simp

@[simp] lemma splitSnd_splitJoin (u v : EuclideanSpace ℝ (Fin n)) :
    splitSnd (splitJoin u v) = v := by
  ext j; simp

@[simp] lemma splitDiff_splitJoin (u v : EuclideanSpace ℝ (Fin n)) :
    splitDiff (splitJoin u v) = u - v := by
  ext j; simp

@[simp] lemma posPartVec_apply (a : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    posPartVec a j = max (a j) 0 := rfl

@[simp] lemma negPartVec_apply (a : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    negPartVec a j = max (-a j) 0 := rfl

@[simp] lemma posPartVec_sub_negPartVec (a : EuclideanSpace ℝ (Fin n)) :
    posPartVec a - negPartVec a = a := by
  ext j; change max (a j) 0 - max (-a j) 0 = a j; exact max_zero_sub_max_neg_zero_eq_self (a j)

private lemma l0Norm_eq_sum_ite {k : ℕ} (z : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace.l0Norm z = ∑ j : Fin k, if z j = 0 then (0 : ℕ) else 1 := by
  classical
  rw [EuclideanSpace.l0Norm_def]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp_all

private lemma l0Norm_splitJoin_eq_add (u v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.l0Norm (splitJoin u v) =
      EuclideanSpace.l0Norm u + EuclideanSpace.l0Norm v := by
  let e : Fin (n + n) ≃ Fin n ⊕ Fin n := finSumFinEquiv.symm
  rw [l0Norm_eq_sum_ite, l0Norm_eq_sum_ite, l0Norm_eq_sum_ite, ← Equiv.sum_comp e.symm,
    Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (if splitJoin u v (finSumFinEquiv (Sum.inl j)) = 0 then 0 else 1) = _
    rw [finSumFinEquiv_apply_left, splitJoin_castAdd]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (if splitJoin u v (finSumFinEquiv (Sum.inr j)) = 0 then 0 else 1) = _
    rw [finSumFinEquiv_apply_right, splitJoin_natAdd]

private lemma l0Norm_split_eq_add (w : EuclideanSpace ℝ (Fin (n + n))) :
    EuclideanSpace.l0Norm w =
      EuclideanSpace.l0Norm (splitFst w) + EuclideanSpace.l0Norm (splitSnd w) := by
  have hw : w = splitJoin (splitFst w) (splitSnd w) := by
    ext k
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k
    · rw [splitJoin_castAdd, splitFst_apply]
    · rw [splitJoin_natAdd, splitSnd_apply]
  conv_lhs => rw [hw]
  exact l0Norm_splitJoin_eq_add (splitFst w) (splitSnd w)

/-- Preserving exact $\ell_0$ sparsity under the canonical positive/negative part split. -/
theorem l0Norm_splitJoin_posPartVec_negPartVec (a : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.l0Norm (splitJoin (posPartVec a) (negPartVec a)) =
      EuclideanSpace.l0Norm a := by
  rw [l0Norm_splitJoin_eq_add, l0Norm_eq_sum_ite, l0Norm_eq_sum_ite, l0Norm_eq_sum_ite,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy (a j) 0 with hneg | hzero | hpos
  · have hnp : 0 < -a j := by linarith
    simp [posPartVec, negPartVec, hneg.le, hneg.ne, hnp.le, hnp.ne']
  · simp [posPartVec, negPartVec, hzero]
  · have hn : -a j ≤ 0 := by linarith
    simp [posPartVec, negPartVec, hpos.le, hpos.ne', hn]

private lemma ite_sub_le_ite_add (a b : ℝ) :
    (if a - b = 0 then (0 : ℕ) else 1) ≤ (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, neg_eq_zero]
  split_ifs <;> omega

private lemma ite_sub_eq_ite_add_iff (a b : ℝ) :
    ((if a - b = 0 then (0 : ℕ) else 1) =
      (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1)) ↔ a = 0 ∨ b = 0 := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, neg_eq_zero]
  split_ifs <;> simp

/-- Splitting can never decrease the $\ell_0$ norm: $\|a^+ - a^-\|_0 \le \|(a^+, a^-)\|_0$. -/
theorem l0Norm_splitDiff_le (w : EuclideanSpace ℝ (Fin (n + n))) :
    EuclideanSpace.l0Norm (splitDiff w) ≤ EuclideanSpace.l0Norm w := by
  rw [l0Norm_split_eq_add, l0Norm_eq_sum_ite, l0Norm_eq_sum_ite, l0Norm_eq_sum_ite,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  change (if splitFst w j - splitSnd w j = 0 then (0 : ℕ) else 1) ≤ _
  exact ite_sub_le_ite_add (splitFst w j) (splitSnd w j)

/-- Equality $\|a^+ - a^-\|_0 = \|(a^+, a^-)\|_0$ holds iff `a⁺` and `a⁻` have disjoint supports. -/
theorem l0Norm_splitDiff_eq_iff (w : EuclideanSpace ℝ (Fin (n + n))) :
    EuclideanSpace.l0Norm (splitDiff w) = EuclideanSpace.l0Norm w ↔
      ∀ j, splitFst w j = 0 ∨ splitSnd w j = 0 := by
  let f : Fin n → ℕ := fun j ↦ if splitFst w j - splitSnd w j = 0 then 0 else 1
  let g : Fin n → ℕ := fun j ↦
    (if splitFst w j = 0 then 0 else 1) + (if splitSnd w j = 0 then 0 else 1)
  have hle : ∀ j, f j ≤ g j := fun j ↦ ite_sub_le_ite_add (splitFst w j) (splitSnd w j)
  have heq_iff : ∑ j : Fin n, f j = ∑ j : Fin n, g j ↔ ∀ j, f j = g j := by
    refine ⟨fun hsum j ↦ ?_, fun h ↦ Finset.sum_congr rfl fun j _ ↦ h j⟩
    by_contra hne
    have hlt : f j < g j := lt_of_le_of_ne (hle j) hne
    have hsum_lt : ∑ k : Fin n, f k < ∑ k : Fin n, g k :=
      Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨j, Finset.mem_univ j, hlt⟩
    omega
  rw [l0Norm_split_eq_add, l0Norm_eq_sum_ite, l0Norm_eq_sum_ite, l0Norm_eq_sum_ite,
    ← Finset.sum_add_distrib]
  change ∑ j : Fin n, f j = ∑ j : Fin n, g j ↔ _
  rw [heq_iff]
  exact forall_congr' fun j ↦ ite_sub_eq_ite_add_iff (splitFst w j) (splitSnd w j)

/-- Nonnegatively split `SparseProgram` for box-constrained optimization (L2991--2992):
$\min_{w = (a^+, a^-)} f(a^+ - a^-) + \rho \|w\|_0$ subject to $0 \le w_k \le r$. -/
noncomputable def logisticSplitProgram (f : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) :
    SparseProgram (n + n) (n + n) 0 where
  obj := fun w ↦ f (splitDiff w)
  ineqCon := fun k w ↦ w k - r
  eqCon := Fin.elim0

@[simp, grind =] lemma logisticSplitProgram_obj (f : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ)
    (w : EuclideanSpace ℝ (Fin (n + n))) :
    (logisticSplitProgram f r).obj w = f (splitDiff w) := rfl

@[simp, grind =] lemma logisticSplitProgram_ineqCon (f : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ)
    (k : Fin (n + n)) (w : EuclideanSpace ℝ (Fin (n + n))) :
    (logisticSplitProgram f r).ineqCon k w = w k - r := rfl

@[simp, grind =] lemma logisticSplitProgram_eqCon (f : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ)
    (j : Fin 0) :
    (logisticSplitProgram f r).eqCon j = Fin.elim0 j := rfl

/-- Explicit feasibility characterization of `logisticSplitProgram f r`. -/
theorem isFeasible_logisticSplitProgram_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ)
    (w : EuclideanSpace ℝ (Fin (n + n))) :
    (logisticSplitProgram f r).IsFeasible w ↔ ∀ k, 0 ≤ w k ∧ w k ≤ r := by
  rw [SparseProgram.isFeasible_iff]
  simp only [logisticSplitProgram_ineqCon, sub_nonpos, IsEmpty.forall_iff, true_and]
  exact ⟨fun ⟨hle, hge⟩ k ↦ ⟨hge k, hle k⟩, fun h ↦ ⟨fun k ↦ (h k).2, fun k ↦ (h k).1⟩⟩

/-- Any feasible split vector projects via `splitDiff` into `logisticBoxSet r`. -/
theorem splitDiff_mem_logisticBoxSet_of_isFeasible {f : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ}
    {w : EuclideanSpace ℝ (Fin (n + n))} (hw : (logisticSplitProgram f r).IsFeasible w) :
    splitDiff w ∈ logisticBoxSet r := fun j ↦ by
  obtain ⟨h1, h2⟩ := (isFeasible_logisticSplitProgram_iff f r w).mp hw (Fin.castAdd n j)
  obtain ⟨h3, h4⟩ := (isFeasible_logisticSplitProgram_iff f r w).mp hw (Fin.natAdd n j)
  change -r ≤ w (Fin.castAdd n j) - w (Fin.natAdd n j) ∧
    w (Fin.castAdd n j) - w (Fin.natAdd n j) ≤ r
  exact ⟨by linarith, by linarith⟩

/-- For `0 ≤ r`, the canonical `(posPartVec a, negPartVec a)` lift of `a ∈ logisticBoxSet r` is
feasible for `logisticSplitProgram f r`. -/
theorem splitJoin_pos_neg_mem_logisticSplitProgram {f : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ}
    (hr : 0 ≤ r) {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ logisticBoxSet r) :
    (logisticSplitProgram f r).IsFeasible (splitJoin (posPartVec a) (negPartVec a)) := by
  rw [isFeasible_logisticSplitProgram_iff]
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [splitJoin_castAdd, posPartVec_apply]
    exact ⟨le_max_right _ _, max_le (ha j).2 hr⟩
  · rw [splitJoin_natAdd, negPartVec_apply]
    exact ⟨le_max_right _ _, max_le (by linarith [(ha j).1]) hr⟩

/-- **Global-minimum equivalence for the nonnegative variable split (L2985--2993)**:
for `0 ≤ r` and `0 ≤ ρ`, `a` is a global minimizer of `f(a) + ρ ‖a‖₀` on `logisticBoxSet r` if
and only if `(a⁺, a⁻)` is a global minimizer of `logisticSplitProgram f r`. -/
theorem isMinOn_logistic_iff_split (f : EuclideanSpace ℝ (Fin n) → ℝ) {r ρ : ℝ}
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (a : EuclideanSpace ℝ (Fin n)) :
    (a ∈ logisticBoxSet r ∧ IsMinOn (spoObj f ρ) (logisticBoxSet r) a) ↔
      ((logisticSplitProgram f r).IsFeasible (splitJoin (posPartVec a) (negPartVec a)) ∧
        IsMinOn (spoObj (logisticSplitProgram f r).obj ρ)
          (logisticSplitProgram f r).feasibleSet (splitJoin (posPartVec a) (negPartVec a))) := by
  have heq_a : spoObj (logisticSplitProgram f r).obj ρ (splitJoin (posPartVec a) (negPartVec a)) =
      spoObj f ρ a := by
    simp only [spoObj_apply, logisticSplitProgram_obj, splitDiff_splitJoin,
      posPartVec_sub_negPartVec, l0Norm_splitJoin_posPartVec_negPartVec]
  refine ⟨fun ⟨ha, hmin⟩ ↦ ⟨splitJoin_pos_neg_mem_logisticSplitProgram hr ha, fun w hw ↦ ?_⟩,
    fun ⟨hw_feas, hmin⟩ ↦ ⟨?_, fun a' ha' ↦ ?_⟩⟩
  · change spoObj (logisticSplitProgram f r).obj ρ (splitJoin (posPartVec a) (negPartVec a)) ≤
      spoObj (logisticSplitProgram f r).obj ρ w
    rw [heq_a]
    have hdiff_le := hmin (splitDiff_mem_logisticBoxSet_of_isFeasible hw)
    have hmul : ρ * (EuclideanSpace.l0Norm (splitDiff w) : ℝ) ≤
        ρ * (EuclideanSpace.l0Norm w : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (l0Norm_splitDiff_le w)) hρ
    simp only [spoObj_apply, logisticSplitProgram_obj, Set.mem_ofPred_eq] at hdiff_le ⊢
    linarith
  · simpa only [splitDiff_splitJoin, posPartVec_sub_negPartVec] using
      splitDiff_mem_logisticBoxSet_of_isFeasible hw_feas
  · have hw' := hmin (splitJoin_pos_neg_mem_logisticSplitProgram hr ha')
    change spoObj (logisticSplitProgram f r).obj ρ (splitJoin (posPartVec a) (negPartVec a)) ≤
      spoObj (logisticSplitProgram f r).obj ρ (splitJoin (posPartVec a') (negPartVec a')) at hw'
    have heq_a' : spoObj (logisticSplitProgram f r).obj ρ
        (splitJoin (posPartVec a') (negPartVec a')) = spoObj f ρ a' := by
      simp only [spoObj_apply, logisticSplitProgram_obj, splitDiff_splitJoin,
        posPartVec_sub_negPartVec, l0Norm_splitJoin_posPartVec_negPartVec]
    rwa [heq_a, heq_a'] at hw'

/-- **Backward global-minimum recovery under variable splitting**: for `0 ≤ r` and `0 < ρ`, every
global minimizer `w = (a⁺, a⁻)` of `logisticSplitProgram f r` satisfies complementarity
`a⁺_j = 0 ∨ a⁻_j = 0` and projects to a global minimizer `a⁺ - a⁻` on `logisticBoxSet r`. -/
theorem isMinOn_logistic_backward (f : EuclideanSpace ℝ (Fin n) → ℝ) {r ρ : ℝ}
    (hr : 0 ≤ r) (hρ : 0 < ρ) {w : EuclideanSpace ℝ (Fin (n + n))}
    (hw : (logisticSplitProgram f r).IsFeasible w)
    (hmin : IsMinOn (spoObj (logisticSplitProgram f r).obj ρ)
      (logisticSplitProgram f r).feasibleSet w) :
    (∀ j, splitFst w j = 0 ∨ splitSnd w j = 0) ∧ splitDiff w ∈ logisticBoxSet r ∧
      IsMinOn (spoObj f ρ) (logisticBoxSet r) (splitDiff w) := by
  have hmem := splitDiff_mem_logisticBoxSet_of_isFeasible hw
  let w' := splitJoin (posPartVec (splitDiff w)) (negPartVec (splitDiff w))
  have hw'_feas : (logisticSplitProgram f r).IsFeasible w' :=
    splitJoin_pos_neg_mem_logisticSplitProgram hr hmem
  have hle : spoObj (logisticSplitProgram f r).obj ρ w ≤
      spoObj (logisticSplitProgram f r).obj ρ w' := hmin hw'_feas
  simp only [spoObj_apply, logisticSplitProgram_obj, w', splitDiff_splitJoin,
    posPartVec_sub_negPartVec, l0Norm_splitJoin_posPartVec_negPartVec] at hle
  have hl0_ge : (EuclideanSpace.l0Norm w : ℝ) ≤ (EuclideanSpace.l0Norm (splitDiff w) : ℝ) := by
    nlinarith
  have hl0_le : (EuclideanSpace.l0Norm (splitDiff w) : ℝ) ≤ (EuclideanSpace.l0Norm w : ℝ) := by
    exact_mod_cast l0Norm_splitDiff_le w
  have hl0_eq : EuclideanSpace.l0Norm (splitDiff w) = EuclideanSpace.l0Norm w := by
    exact_mod_cast le_antisymm hl0_le hl0_ge
  refine ⟨(l0Norm_splitDiff_eq_iff w).mp hl0_eq, hmem, fun a' ha' ↦ ?_⟩
  have hwa' := hmin (splitJoin_pos_neg_mem_logisticSplitProgram hr ha')
  change f (splitDiff w) + ρ * (EuclideanSpace.l0Norm w : ℝ) ≤
    f (splitDiff (splitJoin (posPartVec a') (negPartVec a'))) +
      ρ * (EuclideanSpace.l0Norm (splitJoin (posPartVec a') (negPartVec a')) : ℝ) at hwa'
  rw [← hl0_eq, splitDiff_splitJoin, posPartVec_sub_negPartVec,
    l0Norm_splitJoin_posPartVec_negPartVec] at hwa'
  exact hwa'

/-- `logisticSplitProgram f r` satisfies `HasSPRCPLD` everywhere due to box polyhedrality. -/
theorem hasSPRCPLD_logisticSplitProgram (f : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ)
    (wStar : EuclideanSpace ℝ (Fin (n + n))) :
    (logisticSplitProgram f r).HasSPRCPLD wStar := by
  refine (logisticSplitProgram f r).hasSPRCPLD_of_const_grad wStar (fun k w ↦ ?_)
    (fun j ↦ Fin.elim0 j)
  have heq : (logisticSplitProgram f r).ineqCon k =
      fun z : EuclideanSpace ℝ (Fin (n + n)) ↦
        ⟪EuclideanSpace.single k (1 : ℝ), z⟫_ℝ - r := funext fun z ↦ by
    simp [EuclideanSpace.inner_single_left]
  rw [heq]
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin (n + n)),
      ∇ (fun u : EuclideanSpace ℝ (Fin (n + n)) ↦
        ⟪EuclideanSpace.single k (1 : ℝ), u⟫_ℝ - r) z = EuclideanSpace.single k (1 : ℝ) :=
    fun z ↦ (hasGradientAt_iff_hasFDerivAt.mpr
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + n)))
        (EuclideanSpace.single k (1 : ℝ))).hasFDerivAt.sub_const r)).gradient
  rw [hgrad w, hgrad wStar]

/-- `logisticSplitProgram (logisticLoss z t) r` satisfies `HasASRegularity` everywhere. -/
theorem hasASRegularity_logisticSplitProgram (z : Fin m → EuclideanSpace ℝ (Fin n))
    (t : Fin m → ℝ) (r : ℝ) (wStar : EuclideanSpace ℝ (Fin (n + n))) :
    (logisticSplitProgram (logisticLoss z t) r).HasASRegularity wStar := by
  refine (hasSPRCPLD_logisticSplitProgram (logisticLoss z t) r wStar).hasASRegularity_of_contDiffAt
    (fun j ↦ Fin.elim0 j) (fun k ↦ ?_)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.sub contDiff_const).of_le le_top |>.contDiffAt

/-- Section 7.3 variable-splitting counterexample `min_{x⁺, x⁻ ≥ 0} (x⁺ - x⁻)^2 + ‖(x⁺, x⁻)‖₀`
(L3000--3005) packaged as `SparseProgram 2 0 0`. -/
def splitExampleProgram : SparseProgram 2 0 0 where
  obj := fun x ↦ (x 0 - x 1) ^ 2
  ineqCon := Fin.elim0
  eqCon := Fin.elim0

@[simp, grind =] lemma splitExampleProgram_obj (x : EuclideanSpace ℝ (Fin 2)) :
    splitExampleProgram.obj x = (x 0 - x 1) ^ 2 := rfl

lemma isFeasible_splitExampleProgram_iff (x : EuclideanSpace ℝ (Fin 2)) :
    splitExampleProgram.IsFeasible x ↔ x ∈ {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0 ∧ 0 ≤ y 1} := by
  rw [SparseProgram.isFeasible_iff]
  simp only [IsEmpty.forall_iff, true_and, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ k ↦ by fin_cases k <;> assumption⟩

lemma feasibleSet_splitExampleProgram :
    splitExampleProgram.feasibleSet = {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0 ∧ 0 ≤ y 1} := by
  ext x; exact isFeasible_splitExampleProgram_iff x

/-- Global minimizer characterization of `splitExampleProgram` (`(0, 0)` only, L3002--3003). -/
theorem splitExampleProgram_isMinOn_iff (x : EuclideanSpace ℝ (Fin 2)) :
    (splitExampleProgram.IsFeasible x ∧
      IsMinOn (spoObj splitExampleProgram.obj 1) splitExampleProgram.feasibleSet x) ↔
      x = 0 := by
  have hobj : spoObj splitExampleProgram.obj 1 =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 - y 1) ^ 2 + (EuclideanSpace.l0Norm y : ℝ) :=
    funext fun y ↦ by simp [spoObj_apply, splitExampleProgram_obj]
  rw [← SparseProgram.mem_feasibleSet_iff, feasibleSet_splitExampleProgram, hobj]
  exact isMinOn_split_sq_add_l0Norm_iff x

/-- Feasible local minimizer characterization of `splitExampleProgram`: precisely the nonnegative
diagonal `WithLp.toLp 2 ![lam, lam]` (`0 ≤ lam`, L3003--3004 corrected for feasibility). -/
theorem splitExampleProgram_isLocalMinOn_iff (x : EuclideanSpace ℝ (Fin 2)) :
    (splitExampleProgram.IsFeasible x ∧
      IsLocalMinOn (spoObj splitExampleProgram.obj 1) splitExampleProgram.feasibleSet x) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ x = WithLp.toLp 2 ![lam, lam] := by
  have hobj : spoObj splitExampleProgram.obj 1 =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 - y 1) ^ 2 + (EuclideanSpace.l0Norm y : ℝ) :=
    funext fun y ↦ by simp [spoObj_apply, splitExampleProgram_obj]
  rw [← SparseProgram.mem_feasibleSet_iff, feasibleSet_splitExampleProgram, hobj]
  exact isLocalMinOn_split_sq_add_l0Norm_iff x

end LogisticRegression

/-! ### 3. Support Vector Machines (Section 7.4, L3028--3043) -/

section SVM

variable {m n : ℕ}

private abbrev SVMSpace (m n : ℕ) :=
  EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)

/-- SVM hinge vector $\max\{0, e - z \circ (Ac - \gamma)\}$ (L3034). -/
noncomputable def svmHinge (A : Matrix (Fin m) (Fin n) ℝ) (z : Fin m → ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (γ : ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ max 0 (1 - z i * ((A *ᵥ c.ofLp) i - γ)))

@[simp] lemma svmHinge_apply (A : Matrix (Fin m) (Fin n) ℝ) (z : Fin m → ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (i : Fin m) :
    svmHinge A z c γ i = max 0 (1 - z i * ((A *ᵥ c.ofLp) i - γ)) := rfl

/-- Original $\ell_0$-regularized SVM objective (L3034):
$\frac{1}{2m} \|c\|_2^2 + \rho \|\max\{0, e - z \circ (Ac - \gamma)\}\|_0$. -/
noncomputable def svmOrigObj (A : Matrix (Fin m) (Fin n) ℝ) (z : Fin m → ℝ) (ρ : ℝ)
    (q : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  (1 / (2 * (m : ℝ))) * ‖q.1‖ ^ 2 + ρ * (EuclideanSpace.l0Norm (svmHinge A z q.1 q.2) : ℝ)

@[simp, grind =] lemma svmOrigObj_apply (A : Matrix (Fin m) (Fin n) ℝ) (z : Fin m → ℝ) (ρ : ℝ)
    (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    svmOrigObj A z ρ q =
      (1 / (2 * (m : ℝ))) * ‖q.1‖ ^ 2 + ρ * (EuclideanSpace.l0Norm (svmHinge A z q.1 q.2) : ℝ) :=
  rfl

/-- Slack-variable feasible set $\{(c, \gamma, u) \mid u \ge 0,\ u \ge e - z \circ (Ac - \gamma)\}$
from Section 7.4 (L3037). -/
def svmSlackSet (A : Matrix (Fin m) (Fin n) ℝ) (z : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)) :=
  {w | (∀ i, 0 ≤ w.2.2 i) ∧ (∀ i, 1 - z i * ((A *ᵥ w.1.ofLp) i - w.2.1) ≤ w.2.2 i)}

@[simp, grind =] lemma mem_svmSlackSet_iff {A : Matrix (Fin m) (Fin n) ℝ} {z : Fin m → ℝ}
    {w : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)} :
    w ∈ svmSlackSet A z ↔
      (∀ i, 0 ≤ w.2.2 i) ∧ (∀ i, 1 - z i * ((A *ᵥ w.1.ofLp) i - w.2.1) ≤ w.2.2 i) := Iff.rfl

/-- Slack-reformulated SVM objective $\frac{1}{2m} \|c\|_2^2 + \rho \|u\|_0$ (L3037). -/
noncomputable def svmSlackObj (m : ℕ) (ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / (2 * (m : ℝ))) * ‖w.1‖ ^ 2 + ρ * (EuclideanSpace.l0Norm w.2.2 : ℝ)

@[simp, grind =] lemma svmSlackObj_apply (m : ℕ) (ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)) :
    svmSlackObj m ρ w = (1 / (2 * (m : ℝ))) * ‖w.1‖ ^ 2 + ρ * (EuclideanSpace.l0Norm w.2.2 : ℝ) :=
  rfl

/-- Penalized SVM subproblem over `(c, γ, u, y)` (L3040):
$\min \frac{1}{2m} \|c\|_2^2 + p^\rho(y) + \alpha y^\top u$ subject to $u \ge 0$,
$u \ge e - z \circ (Ac - \gamma)$, and $y \ge 0$. -/
noncomputable def svmPenalizedNLP (A : Matrix (Fin m) (Fin n) ℝ) (z : Fin m → ℝ)
    (pen : Fin m → ℝ → ℝ) (α : ℝ) :
    Optimization.NonlinearProgram
      (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))
      (Fin 0) (Fin m ⊕ Fin m ⊕ Fin m) where
  obj := fun w ↦ (1 / (2 * (m : ℝ))) * ‖w.1‖ ^ 2 + penaltyFun pen w.2.2.2 + α * ⟪w.2.2.1, w.2.2.2⟫_ℝ
  eqCon := Fin.elim0
  ineqCon := Sum.elim (fun i w ↦ w.2.2.1 i)
    (Sum.elim (fun i w ↦ w.2.2.1 i - (1 - z i * ((A *ᵥ w.1.ofLp) i - w.2.1)))
      (fun i w ↦ w.2.2.2 i))

/-- Explicit feasibility equivalence for `svmPenalizedNLP A z pen α`. -/
theorem isFeasible_svmPenalizedNLP_iff (A : Matrix (Fin m) (Fin n) ℝ) (z : Fin m → ℝ)
    (pen : Fin m → ℝ → ℝ) (α : ℝ)
    (w : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    (svmPenalizedNLP A z pen α).IsFeasible w ↔
      (w.1, w.2.1, w.2.2.1) ∈ svmSlackSet A z ∧ ∀ i, 0 ≤ w.2.2.2 i := by
  rw [Optimization.NonlinearProgram.isFeasible_iff]
  simp only [IsEmpty.forall_iff, Sum.forall, svmPenalizedNLP, Sum.elim_inl, Sum.elim_inr,
    sub_nonneg, true_and, mem_svmSlackSet_iff]
  tauto

private noncomputable def svmProjC (m n : ℕ) : SVMSpace m n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
    (ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))

private noncomputable def svmProjGamma (m n : ℕ) : SVMSpace m n →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
      (ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)))

private noncomputable def svmProjU (m n : ℕ) : SVMSpace m n →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))).comp
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)))).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
      (ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)))

private noncomputable def svmProjY (m n : ℕ) : SVMSpace m n →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))).comp
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)))).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
      (ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)))

/-- Smoothness (`ContDiff ℝ k`) of `svmPenalizedNLP A z pen α`. -/
theorem contDiff_svmPenalizedNLP {k : WithTop ℕ∞} (A : Matrix (Fin m) (Fin n) ℝ) (z : Fin m → ℝ)
    (pen : Fin m → ℝ → ℝ) (α : ℝ) (hpen : ∀ i, ContDiff ℝ k (pen i)) :
    ContDiff ℝ k (svmPenalizedNLP A z pen α).obj ∧
      ∀ j, ContDiff ℝ ⊤ ((svmPenalizedNLP A z pen α).ineqCon j) := by
  refine ⟨?_, ?_⟩
  · have hobj_eq : (svmPenalizedNLP A z pen α).obj = fun w : SVMSpace m n ↦
        (1 / (2 * (m : ℝ))) * ⟪w.1, w.1⟫_ℝ + penaltyFun pen w.2.2.2 + α * ⟪w.2.2.1, w.2.2.2⟫_ℝ :=
      funext fun w ↦ by simp only [svmPenalizedNLP, real_inner_self_eq_norm_sq]
    rw [hobj_eq]
    have hc1 : ContDiff ℝ k (fun w : SVMSpace m n ↦
        (1 / (2 * (m : ℝ))) * ⟪w.1, w.1⟫_ℝ) :=
      contDiff_const.mul (((isBoundedBilinearMap_inner (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin n))).contDiff.comp
        ((svmProjC m n).contDiff.prodMk (svmProjC m n).contDiff)).of_le le_top)
    have hc2 : ContDiff ℝ k (fun w : SVMSpace m n ↦ penaltyFun pen w.2.2.2) :=
      (contDiff_penaltyFun hpen).comp (svmProjY m n).contDiff
    have hc3 : ContDiff ℝ k (fun w : SVMSpace m n ↦ α * ⟪w.2.2.1, w.2.2.2⟫_ℝ) :=
      contDiff_const.mul (((isBoundedBilinearMap_inner (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin m))).contDiff.comp
        ((svmProjU m n).contDiff.prodMk (svmProjY m n).contDiff)).of_le le_top)
    exact (hc1.add hc2).add hc3
  · rintro (i | (i | i))
    · change ContDiff ℝ ⊤ (fun w : SVMSpace m n ↦ w.2.2.1 i)
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (svmProjU m n)).contDiff
    · change ContDiff ℝ ⊤ (fun w : SVMSpace m n ↦
        w.2.2.1 i - (1 - z i * ((Matrix.toEuclideanLin A w.1) i - w.2.1)))
      have hcA : ContDiff ℝ ⊤ (fun w : SVMSpace m n ↦
          (Matrix.toEuclideanLin A).toContinuousLinearMap w.1 i) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) i).comp
          (Matrix.toEuclideanLin A).toContinuousLinearMap).comp (svmProjC m n)).contDiff
      have hcu : ContDiff ℝ ⊤ (fun w : SVMSpace m n ↦ w.2.2.1 i) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (svmProjU m n)).contDiff
      have hcg : ContDiff ℝ ⊤ (fun w : SVMSpace m n ↦ w.2.1) := (svmProjGamma m n).contDiff
      exact hcu.sub (contDiff_const.sub (contDiff_const.mul (hcA.sub hcg)))
    · change ContDiff ℝ ⊤ (fun w : SVMSpace m n ↦ w.2.2.2 i)
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (svmProjY m n)).contDiff

/-- `svmPenalizedNLP A z pen α` satisfies Slater's condition and hence `HasMFCQ` at every point
`w`. -/
theorem hasMFCQ_svmPenalizedNLP (A : Matrix (Fin m) (Fin n) ℝ) (z : Fin m → ℝ)
    (pen : Fin m → ℝ → ℝ) (α : ℝ)
    (w : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    (svmPenalizedNLP A z pen α).HasMFCQ w := by
  rw [Optimization.NonlinearProgram.hasMFCQ_iff]
  let uInt : EuclideanSpace ℝ (Fin m) := (2 : ℝ) • allOnesVec m
  let yInt : EuclideanSpace ℝ (Fin m) := allOnesVec m
  refine ⟨linearIndependent_empty_type, (-w.1, -w.2.1, uInt - w.2.2.1, yInt - w.2.2.2),
    fun j ↦ Fin.elim0 j, ?_⟩
  rintro (i | (i | i)) hj
  · rw [Optimization.NonlinearProgram.mem_activeSet_iff] at hj
    change w.2.2.1 i = 0 at hj
    let P1 : SVMSpace m n →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp (svmProjU m n)
    have hfd : HasFDerivAt ((svmPenalizedNLP A z pen α).ineqCon (Sum.inl i)) P1 w := P1.hasFDerivAt
    rw [hfd.fderiv]
    change uInt i - w.2.2.1 i > 0
    rw [hj, sub_zero]; simp [uInt]
  · rw [Optimization.NonlinearProgram.mem_activeSet_iff] at hj
    change w.2.2.1 i - (1 - z i * ((A *ᵥ w.1.ofLp) i - w.2.1)) = 0 at hj
    let Lc : SVMSpace m n →L[ℝ] ℝ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (Matrix.toEuclideanLin A).toContinuousLinearMap).comp (svmProjC m n)
    let Lg : SVMSpace m n →L[ℝ] ℝ := svmProjGamma m n
    let Lu : SVMSpace m n →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp (svmProjU m n)
    let K : SVMSpace m n →L[ℝ] ℝ := Lu + z i • (Lc - Lg)
    have hcon : (svmPenalizedNLP A z pen α).ineqCon (Sum.inr (Sum.inl i)) =
        fun q ↦ K q - 1 := funext fun q ↦ by
      change q.2.2.1 i - (1 - z i * ((A *ᵥ q.1.ofLp) i - q.2.1)) =
        q.2.2.1 i + z i * ((Matrix.toEuclideanLin A q.1) i - q.2.1) - 1
      have hAi : (Matrix.toEuclideanLin A q.1) i = (A *ᵥ q.1.ofLp) i := rfl
      rw [hAi]; ring
    rw [hcon, (K.hasFDerivAt.sub_const 1).fderiv]
    have hKw : K w - 1 = 0 := by rw [← congrFun hcon w]; exact hj
    have hKint : K ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ), uInt, yInt) = 2 := by
      simp [K, Lc, Lg, Lu, svmProjC, svmProjGamma, svmProjU, uInt]
    have hvec : (-w.1, -w.2.1, uInt - w.2.2.1, yInt - w.2.2.2) =
        ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ), uInt, yInt) - w := by
      ext <;> simp
    have hdiff : K (-w.1, -w.2.1, uInt - w.2.2.1, yInt - w.2.2.2) =
        K ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ), uInt, yInt) - K w := by
      rw [hvec, K.map_sub]
    rw [hdiff, hKint]; linarith
  · rw [Optimization.NonlinearProgram.mem_activeSet_iff] at hj
    change w.2.2.2 i = 0 at hj
    let P2 : SVMSpace m n →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp (svmProjY m n)
    have hfd : HasFDerivAt ((svmPenalizedNLP A z pen α).ineqCon (Sum.inr (Sum.inr i))) P2 w :=
      P2.hasFDerivAt
    rw [hfd.fderiv]
    change yInt i - w.2.2.2 i > 0
    rw [hj, sub_zero]; simp [yInt]

/-- Every local minimizer of `svmPenalizedNLP A z pen α` with differentiable `pen` is a KKT
point. -/
theorem exists_isKKTPoint_of_isLocalMinOn_svmPenalizedNLP (A : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin m → ℝ) (pen : Fin m → ℝ → ℝ) (α : ℝ)
    {w : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    (hfeas : (svmPenalizedNLP A z pen α).IsFeasible w)
    (hmin : IsLocalMinOn (svmPenalizedNLP A z pen α).obj (svmPenalizedNLP A z pen α).feasibleSet w)
    (hpen : ∀ i, DifferentiableAt ℝ (pen i) (w.2.2.2 i)) :
    ∃ μ lam, (svmPenalizedNLP A z pen α).IsKKTPoint w μ lam := by
  have hobj_diff : DifferentiableAt ℝ (svmPenalizedNLP A z pen α).obj w := by
    have hobj_eq : (svmPenalizedNLP A z pen α).obj = fun q : SVMSpace m n ↦
        (1 / (2 * (m : ℝ))) * ⟪q.1, q.1⟫_ℝ + penaltyFun pen q.2.2.2 + α * ⟪q.2.2.1, q.2.2.2⟫_ℝ :=
      funext fun q ↦ by simp only [svmPenalizedNLP, real_inner_self_eq_norm_sq]
    rw [hobj_eq]
    have hc1 : ContDiff ℝ ⊤ (fun q : SVMSpace m n ↦ (1 / (2 * (m : ℝ))) * ⟪q.1, q.1⟫_ℝ) :=
      contDiff_const.mul ((isBoundedBilinearMap_inner (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin n))).contDiff.comp
        ((svmProjC m n).contDiff.prodMk (svmProjC m n).contDiff))
    have h1 : DifferentiableAt ℝ (fun q : SVMSpace m n ↦
        (1 / (2 * (m : ℝ))) * ⟪q.1, q.1⟫_ℝ) w :=
      hc1.differentiable (by decide) w
    have h2 : DifferentiableAt ℝ (fun q : SVMSpace m n ↦ penaltyFun pen q.2.2.2) w := by
      have hf := (hasFDerivAt_penaltyFun fun i ↦ (hpen i).hasDerivAt).comp w
        (svmProjY m n).hasFDerivAt
      exact hf.differentiableAt.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hc3 : ContDiff ℝ ⊤ (fun q : SVMSpace m n ↦ α * ⟪q.2.2.1, q.2.2.2⟫_ℝ) :=
      contDiff_const.mul ((isBoundedBilinearMap_inner (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin m))).contDiff.comp
        ((svmProjU m n).contDiff.prodMk (svmProjY m n).contDiff))
    have h3 : DifferentiableAt ℝ (fun q : SVMSpace m n ↦ α * ⟪q.2.2.1, q.2.2.2⟫_ℝ) w :=
      hc3.differentiable (by decide) w
    exact (h1.add h2).add h3
  have hineq : ∀ j, ContDiffAt ℝ 1 ((svmPenalizedNLP A z pen α).ineqCon j) w :=
    fun j ↦ ((contDiff_svmPenalizedNLP (k := ⊤) A z (fun _ ↦ id) α
      (fun _ ↦ contDiff_id)).2 j).of_le le_top |>.contDiffAt
  exact (svmPenalizedNLP A z pen α).exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasMFCQ
    hfeas hmin hobj_diff (fun i ↦ Fin.elim0 i) hineq (hasMFCQ_svmPenalizedNLP A z pen α w)

/-- Every `(c, γ)` lifts canonically via `svmHinge A z c γ` into `svmSlackSet A z`. -/
theorem svmHinge_mem_svmSlackSet (A : Matrix (Fin m) (Fin n) ℝ) (z : Fin m → ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    (c, γ, svmHinge A z c γ) ∈ svmSlackSet A z :=
  ⟨fun _ ↦ le_max_left _ _, fun _ ↦ le_max_right _ _⟩

/-- On `svmSlackSet A z`, the hinge vector `svmHinge A z c γ` never exceeds `‖u‖₀`. -/
theorem l0Norm_svmHinge_le_of_mem_svmSlackSet {A : Matrix (Fin m) (Fin n) ℝ} {z : Fin m → ℝ}
    {w : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)} (hw : w ∈ svmSlackSet A z) :
    EuclideanSpace.l0Norm (svmHinge A z w.1 w.2.1) ≤ EuclideanSpace.l0Norm w.2.2 := by
  classical
  rw [EuclideanSpace.l0Norm_def, EuclideanSpace.l0Norm_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ i, fun hu ↦ hi.2 ?_⟩
  have hle : svmHinge A z w.1 w.2.1 i ≤ w.2.2 i := by
    rw [svmHinge_apply]; exact max_le (hw.1 i) (hw.2 i)
  have hnn : 0 ≤ svmHinge A z w.1 w.2.1 i := by rw [svmHinge_apply]; exact le_max_left _ _
  linarith [hu]

/-- **Global-minimum equivalence for the SVM hinge-slack reformulation (L3034--3037)**:
when `0 ≤ ρ`, `(c*, γ*)` minimizes `svmOrigObj` iff `(c*, γ*, svmHinge A z c* γ*)` minimizes
`svmSlackObj` on `svmSlackSet A z`. -/
theorem isMinOn_svmOrig_iff_svmSlack (A : Matrix (Fin m) (Fin n) ℝ) (z : Fin m → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (cStar : EuclideanSpace ℝ (Fin n)) (γStar : ℝ) :
    IsMinOn (svmOrigObj A z ρ) Set.univ (cStar, γStar) ↔
      IsMinOn (svmSlackObj m ρ) (svmSlackSet A z) (cStar, γStar, svmHinge A z cStar γStar) := by
  refine ⟨fun hmin w hw ↦ ?_, fun hmin q _ ↦ ?_⟩
  · have horig := hmin (Set.mem_univ (w.1, w.2.1))
    have hmul : ρ * (EuclideanSpace.l0Norm (svmHinge A z w.1 w.2.1) : ℝ) ≤
        ρ * (EuclideanSpace.l0Norm w.2.2 : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (l0Norm_svmHinge_le_of_mem_svmSlackSet hw)) hρ
    change svmOrigObj A z ρ (cStar, γStar) ≤ svmOrigObj A z ρ (w.1, w.2.1) at horig
    change svmSlackObj m ρ (cStar, γStar, svmHinge A z cStar γStar) ≤ svmSlackObj m ρ w
    simp only [svmOrigObj_apply, svmSlackObj_apply] at horig ⊢
    linarith
  · have hle := hmin (svmHinge_mem_svmSlackSet A z q.1 q.2)
    change svmSlackObj m ρ (cStar, γStar, svmHinge A z cStar γStar) ≤
      svmSlackObj m ρ (q.1, q.2, svmHinge A z q.1 q.2) at hle
    change svmOrigObj A z ρ (cStar, γStar) ≤ svmOrigObj A z ρ q
    simpa only [svmOrigObj_apply, svmSlackObj_apply] using hle

/-- **Local-minimum equivalence for the SVM hinge-slack reformulation (L3034--3037)** at
`((c*, γ*), svmHinge A z c* γ*)`. -/
theorem isLocalMinOn_svmOrig_iff_svmSlack (A : Matrix (Fin m) (Fin n) ℝ) (z : Fin m → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (cStar : EuclideanSpace ℝ (Fin n)) (γStar : ℝ) :
    IsLocalMinOn (svmOrigObj A z ρ) Set.univ (cStar, γStar) ↔
      IsLocalMinOn (svmSlackObj m ρ) (svmSlackSet A z)
        (cStar, γStar, svmHinge A z cStar γStar) := by
  simp only [IsLocalMinOn, IsMinFilter, nhdsWithin_univ, eventually_nhdsWithin_iff]
  constructor
  · intro hmin
    have hcont : Continuous
        (fun w : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) ↦ (w.1, w.2.1)) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have htend : Tendsto
        (fun w : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) ↦ (w.1, w.2.1))
        (𝓝 (cStar, γStar, svmHinge A z cStar γStar)) (𝓝 (cStar, γStar)) := hcont.continuousAt
    filter_upwards [htend.eventually hmin] with w horig hw
    have hmul : ρ * (EuclideanSpace.l0Norm (svmHinge A z w.1 w.2.1) : ℝ) ≤
        ρ * (EuclideanSpace.l0Norm w.2.2 : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (l0Norm_svmHinge_le_of_mem_svmSlackSet hw)) hρ
    change svmSlackObj m ρ (cStar, γStar, svmHinge A z cStar γStar) ≤ svmSlackObj m ρ w
    change svmOrigObj A z ρ (cStar, γStar) ≤ svmOrigObj A z ρ (w.1, w.2.1) at horig
    simp only [svmOrigObj_apply, svmSlackObj_apply] at horig ⊢
    linarith
  · intro hmin
    have hhinge_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (q.1, q.2, svmHinge A z q.1 q.2)) := by
      refine continuous_fst.prodMk (continuous_snd.prodMk ?_)
      refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      have hAi : Continuous (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ (A *ᵥ q.1.ofLp) i) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
          (Matrix.toEuclideanLin A).toContinuousLinearMap).continuous.comp continuous_fst
      exact continuous_const.max
        (continuous_const.sub (continuous_const.mul (hAi.sub continuous_snd)))
    filter_upwards [(hhinge_cont.continuousAt (x := (cStar, γStar))).eventually hmin] with q hq
    have hle := hq (svmHinge_mem_svmSlackSet A z q.1 q.2)
    change svmSlackObj m ρ (cStar, γStar, svmHinge A z cStar γStar) ≤
      svmSlackObj m ρ (q.1, q.2, svmHinge A z q.1 q.2) at hle
    change svmOrigObj A z ρ (cStar, γStar) ≤ svmOrigObj A z ρ q
    simpa only [svmOrigObj_apply, svmSlackObj_apply] using hle

/-- Any global minimizer `(c*, γ*, u*) ∈ svmSlackSet A z` for `0 < ρ` has the same zero support as
`svmHinge A z c* γ*` and projects to a global minimizer `(c*, γ*)` of `svmOrigObj`. -/
theorem zeroIndices_eq_svmHinge_of_isMinOn_svmSlack (A : Matrix (Fin m) (Fin n) ℝ) (z : Fin m → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {w : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)}
    (hw : w ∈ svmSlackSet A z) (hmin : IsMinOn (svmSlackObj m ρ) (svmSlackSet A z) w) :
    zeroIndices w.2.2 = zeroIndices (svmHinge A z w.1 w.2.1) ∧
      IsMinOn (svmOrigObj A z ρ) Set.univ (w.1, w.2.1) := by
  classical
  have hle : svmSlackObj m ρ w ≤ svmSlackObj m ρ (w.1, w.2.1, svmHinge A z w.1 w.2.1) :=
    hmin (svmHinge_mem_svmSlackSet A z w.1 w.2.1)
  have hl0_ge : EuclideanSpace.l0Norm w.2.2 ≤ EuclideanSpace.l0Norm (svmHinge A z w.1 w.2.1) := by
    exact_mod_cast (by
      simp only [svmSlackObj_apply] at hle
      nlinarith : (EuclideanSpace.l0Norm w.2.2 : ℝ) ≤
        (EuclideanSpace.l0Norm (svmHinge A z w.1 w.2.1) : ℝ))
  have hsub : ∀ i : Fin m, i ∈ Finset.univ.filter (fun j : Fin m ↦ svmHinge A z w.1 w.2.1 j ≠ 0) →
      i ∈ Finset.univ.filter (fun j : Fin m ↦ w.2.2 j ≠ 0) := fun i hi ↦ by
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ i, fun hu ↦ hi.2 ?_⟩
    have h1 : svmHinge A z w.1 w.2.1 i ≤ w.2.2 i := by
      rw [svmHinge_apply]; exact max_le (hw.1 i) (hw.2 i)
    have h2 : 0 ≤ svmHinge A z w.1 w.2.1 i := by rw [svmHinge_apply]; exact le_max_left _ _
    linarith [hu]
  have hfeq : Finset.univ.filter (fun j : Fin m ↦ svmHinge A z w.1 w.2.1 j ≠ 0) =
      Finset.univ.filter (fun j : Fin m ↦ w.2.2 j ≠ 0) := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    simpa only [← EuclideanSpace.l0Norm_def] using hl0_ge
  have hzero : zeroIndices w.2.2 = zeroIndices (svmHinge A z w.1 w.2.1) := by
    ext i
    have hi := Finset.ext_iff.mp hfeq i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simpa [mem_zeroIndices_iff] using not_congr hi.symm
  have hl0_eq : EuclideanSpace.l0Norm w.2.2 = EuclideanSpace.l0Norm (svmHinge A z w.1 w.2.1) :=
    le_antisymm hl0_ge (l0Norm_svmHinge_le_of_mem_svmSlackSet hw)
  refine ⟨hzero, fun q _ ↦ ?_⟩
  have hmin_q := hmin (svmHinge_mem_svmSlackSet A z q.1 q.2)
  change svmSlackObj m ρ w ≤ svmSlackObj m ρ (q.1, q.2, svmHinge A z q.1 q.2) at hmin_q
  change svmOrigObj A z ρ (w.1, w.2.1) ≤ svmOrigObj A z ρ q
  simp only [svmOrigObj_apply, svmSlackObj_apply] at hmin_q ⊢
  rwa [← hl0_eq]

end SVM

end Papers.arxiv_2312_15706
