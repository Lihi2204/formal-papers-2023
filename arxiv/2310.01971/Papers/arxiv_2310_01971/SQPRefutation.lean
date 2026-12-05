module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen H. Fukuda, Kosuke Okabe, "A
   second-order sequential optimality condition for nonlinear second-order cone programming
   problems", arXiv:2310.01971, https://arxiv.org/abs/2310.01971, DOI:
   https://doi.org/10.1007/s10589-025-00649-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2310_01971.LojasiewiczAndInequality
public import Papers.arxiv_2310_01971.Problem
public import Papers.arxiv_2310_01971.SQPAlgorithm
public import Papers.arxiv_2310_01971.SQPSubproblemAndMerit
public import Papers.arxiv_2310_01971.SeparatingExample
public import Papers.arxiv_2310_01971.SequentialOptimality

import PaperLib.Optimization.Conic.LorentzJordan
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Refutation of Theorem 5.2 (`main.tex:1458-1475`) and Non-Vacuity Witness

Formalization of the Case-2 disproof of Theorem 5.2 (`main.tex`,
lines 1458–1478) and a non-vacuity witness for all standing and local assumptions of
Algorithm 3 (`alg:sqp`) and Theorem 5.2:

1. **`sqp_theorem52_counterexample`**: on the $C^2$ SOCP `akktNotAkkt2Example` from Section 4.3
   (`main.tex:1158-1188`), starting Algorithm 3 at `x⁰ = akktNotAkkt2Point = (1, 1)ᵀ`, `μ⁰ = 0`,
   `ω⁰ = akktNotAkkt2Mult = (1/2, -1/2)ᵀ`, `H_k = M_k = I₂`, `φ₀ = ψ₀ = 1/2`,
   `γ₀ = ρ₀ = ω_max = 1`, `κ = 1/2`, `ε_k = 1/(k + 2)` yields a valid trajectory
   `seq : akktNotAkkt2Example.IsSqpAKKT2Seq` satisfying every Theorem 5.2 assumption (a)–(d),
   converging to `x^* = (1, 1)ᵀ` with every step an `M`-iterate and `ρ_k = 2^{-k} → 0`. Yet
   `x^*` is feasible and satisfies neither `IsAKKT2` nor `IsCAKKT2`.
2. **`sqp_theorem52_hypotheses_nonvacuous`**: inhabits all standing `IsSqpAKKT2Seq` hypotheses
   and Theorem 5.2 assumptions (a)–(d) simultaneously on a non-degenerate
   `n = 2, p = 1, r = 1, d₀ = 1` strictly convex SOCP with an active equality constraint and an
   interior 2D Lorentz cone constraint at `x^* = (1, 0)ᵀ`, where V-iterates occur at every step
   and `P1.IsFeasible xStar ∧ P1.IsCAKKT2 xStar ∧ P1.IsAKKT2 xStar` holds.

## Main declarations

In `Papers.«arxiv-2310.01971»`:
- `sqp_theorem52_counterexample`
- `sqp_theorem52_hypotheses_nonvacuous`

## Source correspondence

Anchored to `main.tex`: Theorem 5.2 (lines 1458–1478) and Section
4.3 (lines 1158–1188).

## Formalization notes

1. **Theorem 5.2 (`main.tex:1458-1475`) is false as stated**: in the finite-V/O branch,
   `[YA22, Theorem 6]` yields only `∇Q(x^*) = 0`, which holds trivially at every feasible point
   (`Q(x^*) = 0` minimizes `Q ≥ 0`). On `akktNotAkkt2Example` (`main.tex:1158-1188`) starting at
   `x⁰ = x^* = (1, 1)ᵀ` with `ω⁰ = (1/2, -1/2)ᵀ`, all assumptions (a)–(d) of Theorem 5.2 hold,
   every step takes the `M`-iterate branch with `x^k ≡ x^*` and `ρ_k = 2^{-k} → 0`, yet `x^*`
   is feasible and satisfies neither `IsAKKT2` nor `IsCAKKT2` (`sqp_theorem52_counterexample`).
   There are no downstream results in `main.tex` that depend on Theorem 5.2.
-/

public section

namespace Papers.arxiv_2310_01971

open Filter Set Matrix Optimization ProperCone VariationalAnalysis
open scoped Topology BigOperators InnerProductSpace Gradient

section Theorem52Refutation

open SocpProblem

private lemma dotProduct_vecMulVec_mulVec_self_sq {m : ℕ} (v w : Fin m → ℝ) :
    w ⬝ᵥ (Matrix.vecMulVec v v *ᵥ w) = (v ⬝ᵥ w) ^ 2 := by
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    dotProduct_comm w v, sq]

private lemma dotProduct_transpose_mulVec_apply {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (u : Fin m → ℝ) (v : Fin k → ℝ) : v ⬝ᵥ (Aᵀ *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

private lemma eigenvalues_one_eq {m : ℕ} (h1 : (1 : Matrix (Fin m) (Fin m) ℝ).IsHermitian)
    (i : Fin m) : h1.eigenvalues i = 1 := by
  have heq := h1.eigenvalues_eq i
  rw [Matrix.one_mulVec, RCLike.re_to_real] at heq
  have hnorm : (h1.eigenvectorBasis i).ofLp ⬝ᵥ (h1.eigenvectorBasis i).ofLp = 1 := by
    have hn : ‖h1.eigenvectorBasis i‖ = 1 := h1.eigenvectorBasis.orthonormal.1 i
    rw [show (h1.eigenvectorBasis i).ofLp ⬝ᵥ (h1.eigenvectorBasis i).ofLp =
          ‖h1.eigenvectorBasis i‖ ^ 2 by rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq],
      hn, one_pow]
  simpa using heq.trans hnorm

private lemma sq_eigenvalue_ge_one_of_diag_add_one {a : ℝ} (ha : 0 ≤ a)
    (hM : (Matrix.diagonal ![1 + a, (1 : ℝ)]).IsHermitian) (i : Fin 2) :
    1 ≤ hM.eigenvalues i := by
  set v := hM.eigenvectorBasis i
  have heq := hM.eigenvalues_eq i
  rw [RCLike.re_to_real, star_trivial] at heq
  have hn : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have hn1 : ‖v‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
    rw [show v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 by rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq],
      hn1, one_pow]
  have hmul : v.ofLp ⬝ᵥ (Matrix.diagonal ![1 + a, (1 : ℝ)] *ᵥ v.ofLp) =
      (1 + a) * v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hsum : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two, sq] using hn
  rw [heq, hmul]
  nlinarith [sq_nonneg (v.ofLp 0)]

private lemma hasFDerivAt_ex_socCon (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (akktNotAkkt2Example.socCon 0)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j : Fin 2 ↦
          Fin.cases (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (fun _ ↦
            (2 * x 0 * (x 1) ^ 2) • (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0) +
              (2 * (x 0) ^ 2 * x 1) • (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1)) j)) x := by
  have hfn : akktNotAkkt2Example.socCon 0 =
      fun z ↦ WithLp.toLp 2 ![1, (z 0) ^ 2 * (z 1) ^ 2] :=
    funext fun z ↦ akktNotAkkt2Example_socCon 0 z
  rw [hfn]
  let toE := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  let p0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  refine toE.hasFDerivAt.comp x (hasFDerivAt_pi.mpr fun j ↦ Fin.cases
    (by simpa using hasFDerivAt_const (1 : ℝ) x) (fun k ↦ ?_) j)
  fin_cases k
  refine ((p0.hasFDerivAt.pow 2).mul (p1.hasFDerivAt.pow 2)).congr_fderiv ?_
  ext v; simp only [Nat.reduceSub, pow_one, add_apply, smul_apply, p0, p1, PiLp.proj_apply,
    Fin.cases_succ, smul_eq_mul]; ring

private lemma fderiv_ex_socCon_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (akktNotAkkt2Example.socCon 0) x v =
      WithLp.toLp 2
        (![0, 2 * x 0 * (x 1) ^ 2 * v 0 + 2 * (x 0) ^ 2 * x 1 * v 1] : Fin 2 → ℝ) := by
  rw [(hasFDerivAt_ex_socCon x).fderiv]; ext j; fin_cases j
  · simp [Fin.cases_zero]
  · change ((2 * x 0 * (x 1) ^ 2) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 +
      (2 * (x 0) ^ 2 * x 1) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) v = _; simp

private lemma proj_ex_mult_sub (ρ : ℝ) (hρ : 0 < ρ) :
    (euclideanLorentz 1).proj (akktNotAkkt2Mult 0 - ρ⁻¹ • akktNotAkkt2Example.socCon 0
      akktNotAkkt2Point) = akktNotAkkt2Mult 0 := by
  symm; rw [ProperCone.eq_proj_iff]
  refine ⟨akktNotAkkt2Example_isKKTPoint.2.1 0, ?_, ?_⟩
  · rw [show (akktNotAkkt2Mult 0 - ρ⁻¹ • akktNotAkkt2Example.socCon 0 akktNotAkkt2Point) -
        akktNotAkkt2Mult 0 = -(ρ⁻¹ • akktNotAkkt2Example.socCon 0 akktNotAkkt2Point) by abel,
      inner_neg_left, inner_smul_left, akktNotAkkt2Example_isKKTPoint.2.2.2 0]; simp
  · rw [ProperCone.mem_polar_iff_neg_mem_innerDual,
      (isSelfDual_euclideanLorentz 1).innerDual_eq,
      show -((akktNotAkkt2Mult 0 - ρ⁻¹ • akktNotAkkt2Example.socCon 0 akktNotAkkt2Point) -
        akktNotAkkt2Mult 0) = ρ⁻¹ • akktNotAkkt2Example.socCon 0 akktNotAkkt2Point by abel]
    exact (euclideanLorentz 1).smul_mem (akktNotAkkt2Example_isFeasible.2 0) (inv_pos.mpr hρ).le

/-- **Refutation of Theorem 5.2 (`main.tex:1458-1475`)**: on the $C^2$ SOCP `akktNotAkkt2Example`
from Section 4.3 (`main.tex:1158-1188`), starting Algorithm 3 (`alg:sqp`) at
`x⁰ = akktNotAkkt2Point = (1, 1)ᵀ`, `μ⁰ = 0`, `ω⁰ = akktNotAkkt2Mult = (1/2, -1/2)ᵀ` with
`H_k = M_k = I₂`, `φ₀ = ψ₀ = 1/2`, `γ₀ = ρ₀ = ω_max = 1`, `κ = 1/2`, and `ε_k = 1 / (k + 2)`
produces a valid trajectory `seq : akktNotAkkt2Example.IsSqpAKKT2Seq` satisfying every Theorem 5.2
assumption (a)–(d), converging to `x^* = (1, 1)ᵀ` with every step an `M`-iterate and
`ρ_k = 2^{-k} → 0`. Yet `x^*` is feasible and satisfies neither `IsAKKT2` nor `IsCAKKT2`. -/
theorem sqp_theorem52_counterexample :
    ∃ (seq : akktNotAkkt2Example.IsSqpAKKT2Seq)
      (S : Set (EuclideanSpace ℝ (Fin 2))) (ν₁ ν₂ : ℝ),
      akktNotAkkt2Example.IsC2 ∧
      IsCompact S ∧ (∀ k, seq.xSeq k ∈ S) ∧
      0 < ν₁ ∧ 0 < ν₂ ∧
      (∀ k (hM : (seq.MSeq k).IsHermitian) i, ν₁ ≤ hM.eigenvalues i) ∧
      (∀ k (hH : (seq.HSeq k).IsHermitian) i, hH.eigenvalues i ≤ ν₂) ∧
      Tendsto seq.xSeq atTop (𝓝 akktNotAkkt2Point) ∧
      HasGeneralizedLojasiewiczAt akktNotAkkt2Example.feasibilityMeasure akktNotAkkt2Point ∧
      (∀ k, akktNotAkkt2Example.epsZeroActiveSet (seq.xSeq k) (seq.εSeq k) =
          akktNotAkkt2Example.zeroActiveSet akktNotAkkt2Point ∧
        akktNotAkkt2Example.epsBdPosActiveSet (seq.xSeq k) (seq.εSeq k) =
          akktNotAkkt2Example.bdPosActiveSet akktNotAkkt2Point) ∧
      (∀ k, seq.kind k = .M) ∧
      ¬ ((akktNotAkkt2Example.IsAKKT2 akktNotAkkt2Point ∨
          akktNotAkkt2Example.IsCAKKT2 akktNotAkkt2Point) ∨
        (¬ akktNotAkkt2Example.IsFeasible akktNotAkkt2Point ∧
          akktNotAkkt2Example.IsStationaryFeasibilityMeasure akktNotAkkt2Point)) := by
  classical
  have hgrad0 : ∀ ρ : ℝ, 0 < ρ →
      akktNotAkkt2Example.sqpMeritGrad ρ 0 akktNotAkkt2Mult akktNotAkkt2Point = 0 := fun ρ hρ ↦ by
    rw [sqpMeritGrad_apply, Fin.sum_univ_one, proj_ex_mult_sub ρ hρ]
    have hL := akktNotAkkt2Example_isKKTPoint.2.2.1
    rw [akktNotAkkt2Example.lagrangianGrad_eq akktNotAkkt2Example_isC2, Fin.sum_univ_one] at hL
    have heq_zero : (fderiv ℝ akktNotAkkt2Example.eqCon akktNotAkkt2Point).adjoint
        (0 - ρ⁻¹ • akktNotAkkt2Example.eqCon akktNotAkkt2Point) = 0 := by
      apply ext_inner_right ℝ; intro v
      rw [ContinuousLinearMap.adjoint_inner_left,
        Subsingleton.elim (fderiv ℝ akktNotAkkt2Example.eqCon akktNotAkkt2Point v) 0,
        inner_zero_right, inner_zero_left]
    have heq_zero' : (fderiv ℝ akktNotAkkt2Example.eqCon akktNotAkkt2Point).adjoint 0 = 0 :=
      map_zero _
    simpa [heq_zero, heq_zero'] using hL
  have hρ_pos : ∀ k : ℕ, (0 : ℝ) < (1 / 2 : ℝ) ^ k := fun k ↦ by positivity
  have hε_pos : ∀ k : ℕ, (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := fun k ↦ by positivity
  have hactive : ∀ k : ℕ,
      akktNotAkkt2Example.epsZeroActiveSet akktNotAkkt2Point ((k : ℝ) + 2)⁻¹ =
        akktNotAkkt2Example.zeroActiveSet akktNotAkkt2Point ∧
      akktNotAkkt2Example.epsBdPosActiveSet akktNotAkkt2Point ((k : ℝ) + 2)⁻¹ =
        akktNotAkkt2Example.bdPosActiveSet akktNotAkkt2Point := by
    intro k
    have hne0 : akktNotAkkt2Example.socCon 0 akktNotAkkt2Point ≠ 0 := by
      intro h0; have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp at h00
    constructor
    · ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [mem_epsZeroActiveSet_iff, mem_zeroActiveSet_iff]
      have hn : ‖akktNotAkkt2Example.socCon 0 akktNotAkkt2Point‖ = Real.sqrt 2 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
          PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp; norm_num
      have hε_le : ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
        rw [← one_div, div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
        linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
      have hhalf_lt : (1 / 2 : ℝ) < Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      rw [hn]
      exact ⟨fun h ↦ absurd h (by linarith), fun h ↦ absurd h hne0⟩
    · ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [mem_epsBdPosActiveSet_iff, mem_bdPosActiveSet_iff, mem_boundaryPos_euclideanLorentz_iff]
      have htail : WithLp.toLp 2 (socTail (akktNotAkkt2Example.socCon 0 akktNotAkkt2Point).ofLp) =
          WithLp.toLp 2 (![1] : Fin 1 → ℝ) := by ext j; fin_cases j; simp [socTail_apply]
      have hnt : ‖WithLp.toLp 2 (![1] : Fin 1 → ℝ)‖ = 1 :=
        (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
          (by rw [PiLp.norm_sq_eq_of_L2]; simp)
      rw [htail, hnt]
      simp [(hε_pos k).le]
  have hneg_ge : ∀ ρ ε : ℝ, 0 ≤ ε →
      1 ≤ negPartQuadForm
        (akktNotAkkt2Example.sqpHessianApprox akktNotAkkt2Point 0 akktNotAkkt2Mult ρ ε) := by
    intro ρ ε hε
    let dVec : EuclideanSpace ℝ (Fin 2) := (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![1, -(1 : ℝ)]
    have hd_sphere : dVec ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      have hn : ‖WithLp.toLp 2 (![1, -(1 : ℝ)] : Fin 2 → ℝ)‖ = Real.sqrt 2 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
          PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp; norm_num
      rw [norm_smul, hn, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
    have hfd_d : fderiv ℝ (akktNotAkkt2Example.socCon 0) akktNotAkkt2Point dVec = 0 := by
      rw [fderiv_ex_socCon_apply]; ext j; fin_cases j <;> simp [dVec]
    have hjac_d : jacobianMatrix (akktNotAkkt2Example.socCon 0) akktNotAkkt2Point *ᵥ dVec.ofLp =
        0 := by
      rw [jacobianMatrix_mulVec, hfd_d, WithLp.ofLp_zero]
    have hhess_d : dVec.ofLp ⬝ᵥ (akktNotAkkt2Example.lagrangianHessian akktNotAkkt2Point 0
        akktNotAkkt2Mult *ᵥ dVec.ofLp) = -1 := by
      have hobj0 : Optimization.hessianMatrix akktNotAkkt2Example.obj akktNotAkkt2Point = 0 := by
        have hobj_fn : akktNotAkkt2Example.obj = fun z ↦ -(z 0) - z 1 :=
          funext fun z ↦ akktNotAkkt2Example_obj z
        have hfd : fderiv ℝ akktNotAkkt2Example.obj = fun _ ↦
            -(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) -
              PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1 := funext fun z ↦ by
          rw [hobj_fn]
          exact (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.neg).sub
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).fderiv
        ext a b; rw [Optimization.hessianMatrix_apply, hfd, fderiv_const_apply]; simp
      have hsoc0 : Optimization.hessianMatrix (fun z ↦ akktNotAkkt2Example.socCon 0 z 0)
          akktNotAkkt2Point = 0 := by
        have hs0 : (fun z ↦ akktNotAkkt2Example.socCon 0 z 0) = fun _ ↦ (1 : ℝ) :=
          funext fun z ↦ by simp
        ext a b; rw [Optimization.hessianMatrix_apply, hs0]; simp
      have hsoc1 : Optimization.hessianMatrix (fun z ↦ akktNotAkkt2Example.socCon 0 z 1)
          akktNotAkkt2Point = Matrix.of ![![2, 4], ![4, 2]] := by
        let p0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
        let p1 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
        have hs1 : (fun z ↦ akktNotAkkt2Example.socCon 0 z 1) =
            fun z ↦ (z 0) ^ 2 * (z 1) ^ 2 := funext fun z ↦ by simp
        have hfd1 : fderiv ℝ (fun z ↦ akktNotAkkt2Example.socCon 0 z 1) =
            fun z ↦ (2 * z 0 * (z 1) ^ 2) • p0 + (2 * (z 0) ^ 2 * z 1) • p1 := funext fun z ↦ by
          rw [hs1]
          exact (((p0.hasFDerivAt.pow 2).mul (p1.hasFDerivAt.pow 2)).congr_fderiv (by
            ext v; simp only [Nat.reduceSub, pow_one, add_apply, smul_apply, p0, p1,
              PiLp.proj_apply, smul_eq_mul]; ring)).fderiv
        have ha : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * z 0 * (z 1) ^ 2)
            ((2 : ℝ) • p0 + (4 : ℝ) • p1) akktNotAkkt2Point :=
          ((p0.hasFDerivAt.const_mul 2).mul (p1.hasFDerivAt.pow 2)).congr_fderiv (by
            ext v; simp only [Nat.reduceSub, pow_one, add_apply, smul_apply, p0, p1,
              PiLp.proj_apply, akktNotAkkt2Point_ofLp, smul_eq_mul]; ring)
        have hb : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * (z 0) ^ 2 * z 1)
            ((4 : ℝ) • p0 + (2 : ℝ) • p1) akktNotAkkt2Point :=
          (((p0.hasFDerivAt.pow 2).const_mul 2).mul p1.hasFDerivAt).congr_fderiv (by
            ext v; simp only [Nat.reduceSub, pow_one, add_apply, smul_apply, p0, p1,
              PiLp.proj_apply, akktNotAkkt2Point_ofLp, smul_eq_mul]; ring)
        ext a b; rw [Optimization.hessianMatrix_apply, hfd1,
          ((ha.smul_const p0).fun_add (hb.smul_const p1)).fderiv]
        fin_cases a <;> fin_cases b <;>
          simp [p0, p1, Matrix.of_apply, PiLp.proj_apply, EuclideanSpace.single]
      rw [akktNotAkkt2Example.lagrangianHessian_eq akktNotAkkt2Example_isC2, hobj0,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_sub, Fin.sum_univ_one,
        Fin.sum_univ_two, hsoc0, hsoc1]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.neg_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, dVec, WithLp.ofLp_smul, Pi.smul_apply,
        akktNotAkkt2Mult_apply]
      ring_nf
      rw [show (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num]
      norm_num
    have hP_d : dVec.ofLp ⬝ᵥ
        (akktNotAkkt2Example.sqpHessianApprox akktNotAkkt2Point 0 akktNotAkkt2Mult ρ ε *ᵥ
          dVec.ofLp) = -1 := by
      rw [akktNotAkkt2Example.sqpHessianApprox_eq]
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.sum_univ_one]
      have hif0 : ∀ (Q : Prop) [Decidable Q] (M : Matrix (Fin 2) (Fin 2) ℝ),
          dVec.ofLp ⬝ᵥ (M *ᵥ dVec.ofLp) = 0 →
          dVec.ofLp ⬝ᵥ ((if Q then M else 0) *ᵥ dVec.ofLp) = 0 := by
        intro Q _ M hM; split_ifs <;> simp [hM]
      rw [hhess_d, hif0 _ _ (by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec, hjac_d, Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero,
            mul_zero]),
        hif0 _ _ (by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, hjac_d,
            Matrix.mulVec_zero, dotProduct_zero, mul_zero]),
        hif0 _ _ (by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_mulVec_self_sq,
            dotProduct_comm _ dVec.ofLp, dotProduct_transpose_mulVec_apply, hjac_d, dotProduct_zero,
            zero_pow (by norm_num), mul_zero])]
      ring
    have hsup : -(dVec.ofLp ⬝ᵥ
        (akktNotAkkt2Example.sqpHessianApprox akktNotAkkt2Point 0 akktNotAkkt2Mult ρ ε *ᵥ
          dVec.ofLp)) ≤ negPartQuadForm
        (akktNotAkkt2Example.sqpHessianApprox akktNotAkkt2Point 0 akktNotAkkt2Mult ρ ε) := by
      rw [negPartQuadForm_def]
      exact le_csSup (bddAbove_negPartQuadForm_set _)
        (Set.mem_insert_of_mem (0 : ℝ) ⟨dVec, hd_sphere, rfl⟩)
    rw [hP_d, neg_neg] at hsup; exact hsup
  have hkind_M : ∀ k : ℕ, akktNotAkkt2Example.vomfKind (1 / 2) akktNotAkkt2Point 0 akktNotAkkt2Mult
      0 akktNotAkkt2Mult ((1 / 2 : ℝ) ^ k) ((k : ℝ) + 2)⁻¹ (1 / 2) (1 / 2)
      ((1 / 2 : ℝ) ^ k) = .M := fun k ↦ by
    have hrV0 : akktNotAkkt2Example.feasViolation akktNotAkkt2Point = 0 :=
      (akktNotAkkt2Example.feasViolation_eq_zero_iff_isFeasible _).mpr
        akktNotAkkt2Example_isFeasible
    have hrO_ge : 1 ≤ akktNotAkkt2Example.akkt2OptimalityMeasure akktNotAkkt2Point 0
        akktNotAkkt2Mult ((1 / 2 : ℝ) ^ k) ((k : ℝ) + 2)⁻¹ := by
      have h3 := (akktNotAkkt2Example.akkt2OptimalityMeasure_bounds akktNotAkkt2Point 0
        akktNotAkkt2Mult ((1 / 2 : ℝ) ^ k) ((k : ℝ) + 2)⁻¹).2.2
      exact (hneg_ge ((1 / 2 : ℝ) ^ k) ((k : ℝ) + 2)⁻¹ (hε_pos k).le).trans h3
    have hnotV : ¬ akktNotAkkt2Example.vomfPhi (1 / 2) akktNotAkkt2Point 0 akktNotAkkt2Mult
        ((1 / 2 : ℝ) ^ k) ((k : ℝ) + 2)⁻¹ ≤ (1 / 2 : ℝ) * (1 / 2) := by
      rw [vomfPhi_apply, hrV0, zero_add]; linarith
    have hnotO : ¬ akktNotAkkt2Example.vomfPsi (1 / 2) akktNotAkkt2Point 0 akktNotAkkt2Mult
        ((1 / 2 : ℝ) ^ k) ((k : ℝ) + 2)⁻¹ ≤ (1 / 2 : ℝ) * (1 / 2) := by
      rw [vomfPsi_apply, hrV0, mul_zero, zero_add]; linarith
    have hM_le : ‖akktNotAkkt2Example.sqpMeritGrad ((1 / 2 : ℝ) ^ k) 0 akktNotAkkt2Mult
        akktNotAkkt2Point‖ ≤ (1 / 2 : ℝ) ^ k := by
      rw [hgrad0 _ (hρ_pos k), norm_zero]; exact (hρ_pos k).le
    rw [vomfKind_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnotV,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnotO,
      ite_eq_left_iff.mpr fun h ↦ absurd hM_le h]
  let seq : akktNotAkkt2Example.IsSqpAKKT2Seq :=
    { τ := 1 / 2, α := 1 / 2, β := 1 / 2, κ := 1 / 2, μMax := 1, ωMax := 1,
      hτ := by norm_num, hα := by norm_num, hβ := by norm_num, hκ := by norm_num,
      hμMax := by norm_num, hωMax := by norm_num,
      xSeq := fun _ ↦ akktNotAkkt2Point,
      μSeq := fun _ ↦ 0, μBarSeq := fun _ ↦ 0,
      ωSeq := fun _ ↦ akktNotAkkt2Mult, ωBarSeq := fun _ ↦ akktNotAkkt2Mult,
      ρSeq := fun k ↦ (1 / 2 : ℝ) ^ k,
      φSeq := fun _ ↦ 1 / 2, ψSeq := fun _ ↦ 1 / 2,
      γSeq := fun k ↦ (1 / 2 : ℝ) ^ k,
      εSeq := fun k ↦ ((k : ℝ) + 2)⁻¹,
      stepSeq := fun _ ↦ 1,
      HSeq := fun _ ↦ 1, MSeq := fun _ ↦ 1,
      hφ0 := by norm_num, hψ0 := by norm_num, hγ0 := by norm_num, hρ0 := by norm_num,
      hμBar0 := rfl, hωBar0 := rfl,
      hω0 := akktNotAkkt2Example_isKKTPoint.2.1,
      hε_pos := hε_pos,
      hε_tendsto := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun k ↦ by dsimp; push_cast; rw [one_div]; ring_nf,
      hHsym := fun _ ↦ Matrix.isSymm_one,
      hM_eq := fun k ↦ by
        ext a b
        have h0 : (jacobianMatrix akktNotAkkt2Example.eqCon akktNotAkkt2Point)ᵀ *
            jacobianMatrix akktNotAkkt2Example.eqCon akktNotAkkt2Point = 0 := by
          ext i j; simp [Matrix.mul_apply]
        simp
      , hstep := fun k ↦ Or.inl ⟨by rw [hgrad0 _ (hρ_pos k), norm_zero], rfl,
        Subsingleton.elim _ _,
        funext fun i ↦ by fin_cases i; exact (proj_ex_mult_sub _ (hρ_pos k)).symm⟩,
      hvomf := fun k ↦ by
        rw [vomfUpdate_def, hkind_M k]
        refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun i ↦ ?_)
          (Prod.ext rfl (Prod.ext rfl (by ring))))
        obtain rfl : i = 0 := Subsingleton.elim i 0
        have hmem : (euclideanLorentz 1).proj (akktNotAkkt2Mult 0 -
            ((1 / 2 : ℝ) ^ k)⁻¹ • akktNotAkkt2Example.socCon 0 akktNotAkkt2Point) ∈
            socBoxSet 1 1 := by
          rw [proj_ex_mult_sub _ (hρ_pos k), mem_socBoxSet_iff]
          refine ⟨akktNotAkkt2Example_isKKTPoint.2.1 0, fun l ↦ ?_⟩
          fin_cases l <;> norm_num [akktNotAkkt2Mult_apply]
        dsimp only
        rw [projBoxSoc_eq_proj_of_proj_mem zero_le_one hmem, proj_ex_mult_sub _ (hρ_pos k)],
      hrho := fun k ↦ by
        have hle : ‖akktNotAkkt2Example.sqpMeritGrad ((1 / 2 : ℝ) ^ k) 0 akktNotAkkt2Mult
            akktNotAkkt2Point‖ ≤ (1 / 2 : ℝ) ^ k := by
          rw [hgrad0 _ (hρ_pos k), norm_zero]; exact (hρ_pos k).le
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
        ring }
  refine ⟨seq, {akktNotAkkt2Point}, 1, 1, akktNotAkkt2Example_isC2, isCompact_singleton,
    fun _ ↦ Set.mem_singleton _, one_pos, one_pos, ?_, ?_, tendsto_const_nhds,
    akktNotAkkt2Example_hasGeneralizedLojasiewiczAt, hactive,
    fun k ↦ by rw [seq.kind_def]; exact hkind_M k, ?_⟩
  · intro k hM i
    exact (eigenvalues_one_eq hM i).ge
  · intro k hH i
    exact (eigenvalues_one_eq hH i).le
  · rintro ((hA | hC) | ⟨hnf, _⟩)
    · exact akktNotAkkt2Example_not_isAKKT2 hA
    · exact akktNotAkkt2Example_not_isCAKKT2 hC
    · exact hnf akktNotAkkt2Example_isFeasible

/-- Non-vacuity of all standing `IsSqpAKKT2Seq` and Theorem 5.2(a)–(d) hypotheses on a
non-degenerate `n = 2, p = 1, r = 1, d₀ = 1` strictly convex SOCP with an active equality
constraint and an interior 2D Lorentz cone constraint at `x^* = (1, 0)ᵀ`. -/
theorem sqp_theorem52_hypotheses_nonvacuous :
    let P1 : SocpProblem 2 1 1 (fun _ ↦ 1) :=
      { obj := fun x ↦ (1 / 2 : ℝ) * ((x 0 - 1) ^ 2 + (x 1) ^ 2),
        eqCon := fun x ↦ WithLp.toLp 2 ![x 0 - 1],
        socCon := fun _ x ↦ x }
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    ∃ (seq : P1.IsSqpAKKT2Seq) (S : Set (EuclideanSpace ℝ (Fin 2))) (ν₁ ν₂ : ℝ),
      P1.IsC2 ∧ P1.IsLocalMin xStar ∧
      IsCompact S ∧ (∀ k, seq.xSeq k ∈ S) ∧
      0 < ν₁ ∧ 0 < ν₂ ∧
      (∀ k (hM : (seq.MSeq k).IsHermitian) i, ν₁ ≤ hM.eigenvalues i) ∧
      (∀ k (hH : (seq.HSeq k).IsHermitian) i, hH.eigenvalues i ≤ ν₂) ∧
      Tendsto seq.xSeq atTop (𝓝 xStar) ∧
      HasGeneralizedLojasiewiczAt P1.feasibilityMeasure xStar ∧
      (∀ k, P1.epsZeroActiveSet (seq.xSeq k) (seq.εSeq k) = P1.zeroActiveSet xStar ∧
        P1.epsBdPosActiveSet (seq.xSeq k) (seq.εSeq k) = P1.bdPosActiveSet xStar) ∧
      (P1.IsFeasible xStar ∧ P1.IsCAKKT2 xStar ∧ P1.IsAKKT2 xStar) := by
  classical
  let P1 : SocpProblem 2 1 1 (fun _ ↦ 1) :=
    { obj := fun x ↦ (1 / 2 : ℝ) * ((x 0 - 1) ^ 2 + (x 1) ^ 2),
      eqCon := fun x ↦ WithLp.toLp 2 ![x 0 - 1],
      socCon := fun _ x ↦ x }
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hp0 : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).contDiff (n := 2)
  have hp1 : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).contDiff (n := 2)
  have hC2 : P1.IsC2 := by
    rw [isC2_iff]
    refine ⟨contDiff_const.mul (((hp0.sub contDiff_const).pow 2).add (hp1.pow 2)), ?_,
      fun _ ↦ contDiff_id⟩
    let toE1 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap
    refine toE1.contDiff.comp (contDiff_pi.mpr fun j ↦ ?_)
    fin_cases j; exact hp0.sub contDiff_const
  have hfeas : P1.IsFeasible xStar := by
    rw [isFeasible_iff]
    refine ⟨by ext j; fin_cases j; simp [P1, xStar], fun i ↦ ?_⟩
    fin_cases i; rw [mem_euclideanLorentz_iff]
    have ht : WithLp.toLp 2 (socTail xStar.ofLp) = 0 := by
      ext j; fin_cases j; simp [socTail_apply, xStar]
    rw [ht, norm_zero]; simp [P1, xStar]
  have hlocMin : P1.IsLocalMin xStar := by
    refine ⟨hfeas, Eventually.of_forall fun z ↦ ?_⟩
    change (1 / 2 : ℝ) * ((xStar 0 - 1) ^ 2 + (xStar 1) ^ 2) ≤
      (1 / 2 : ℝ) * ((z 0 - 1) ^ 2 + (z 1) ^ 2)
    have h0 : xStar 0 - 1 = 0 := by simp [xStar]
    have h1 : xStar 1 = 0 := by simp [xStar]
    rw [h0, h1]; norm_num; positivity
  have hgradObj0 : gradient P1.obj xStar = 0 := by
    let p0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
    let p1 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hfd : HasFDerivAt P1.obj (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) xStar := by
      have h1 := (((p0.hasFDerivAt (x := xStar).sub_const 1).pow 2).add
        (p1.hasFDerivAt (x := xStar).pow 2)).const_mul (1 / 2 : ℝ)
      refine h1.congr_fderiv ?_
      ext v; simp [p0, p1, xStar]
    rw [hfd.hasGradientAt.gradient, map_zero]
  have hLgrad0 : P1.lagrangianGrad xStar 0 0 = 0 := by
    rw [P1.lagrangianGrad_eq hC2, hgradObj0, map_zero, add_zero, Fin.sum_univ_one,
      Pi.zero_apply, map_zero, sub_zero]
  have hjacobEq : jacobianMatrix P1.eqCon xStar = Matrix.of ![![(1 : ℝ), 0]] := by
    let p0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
    let toE1 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap
    have hfd : HasFDerivAt P1.eqCon
        (toE1.comp (ContinuousLinearMap.pi fun _ : Fin 1 ↦ p0)) xStar := by
      refine toE1.hasFDerivAt.comp xStar (hasFDerivAt_pi.mpr fun j ↦ ?_)
      fin_cases j; exact p0.hasFDerivAt.sub_const 1
    ext i j; fin_cases i; fin_cases j
    · rw [jacobianMatrix_def, euclideanCLMToMatrix_apply, hfd.fderiv]; simp [toE1, p0]
    · rw [jacobianMatrix_def, euclideanCLMToMatrix_apply, hfd.fderiv]; simp [toE1, p0]
  have hJtJ : (jacobianMatrix P1.eqCon xStar)ᵀ * jacobianMatrix P1.eqCon xStar =
      Matrix.diagonal ![1, (0 : ℝ)] := by
    rw [hjacobEq]; ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply]
  have hmerit0 : ∀ ρ : ℝ, 0 < ρ → P1.sqpMeritGrad ρ 0 0 xStar = 0 := fun ρ hρ ↦ by
    rw [sqpMeritGrad_apply, hgradObj0, zero_sub]
    have heq0 : P1.eqCon xStar = 0 := hfeas.1
    rw [heq0, smul_zero, sub_zero, map_zero, neg_zero, zero_sub, Fin.sum_univ_one,
      Pi.zero_apply, zero_sub]
    have hpol : -xStar ∈ (euclideanLorentz 1).polar := by
      rw [ProperCone.mem_polar_iff_neg_mem_innerDual,
        (isSelfDual_euclideanLorentz 1).innerDual_eq, neg_neg]
      exact hfeas.2 0
    have hpol' : -(ρ⁻¹ • xStar) ∈ (euclideanLorentz 1).polar := by
      rw [← smul_neg]
      exact (euclideanLorentz 1).polar.smul_mem hpol (inv_nonneg.mpr hρ.le)
    change -((fderiv ℝ (P1.socCon 0) xStar).adjoint
      ((euclideanLorentz 1).proj (-(ρ⁻¹ • P1.socCon 0 xStar)))) = 0
    have hs0 : P1.socCon 0 xStar = xStar := rfl
    rw [hs0, (euclideanLorentz 1).proj_eq_zero_iff.mpr hpol', map_zero, neg_zero]
  have hhessObj : Optimization.hessianMatrix P1.obj xStar = 1 := by
    let p0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
    let p1 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hfd : fderiv ℝ P1.obj = fun z ↦ (z 0 - 1) • p0 + (z 1) • p1 := funext fun z ↦
      (((((p0.hasFDerivAt.sub_const 1).pow 2).add (p1.hasFDerivAt.pow 2)).const_mul
        (1 / 2 : ℝ)).congr_fderiv (by
          ext v; simp only [Nat.reduceSub, pow_one, add_apply, smul_apply, p0, p1,
            PiLp.proj_apply, smul_eq_mul]; ring)).fderiv
    have hfd2 : fderiv ℝ (fderiv ℝ P1.obj) xStar =
        p0.smulRight p0 + p1.smulRight p1 := by
      rw [hfd]
      exact (((p0.hasFDerivAt.sub_const 1).smul_const p0).fun_add
        (p1.hasFDerivAt.smul_const p1)).fderiv
    ext a b; rw [Optimization.hessianMatrix_apply, hfd2]
    fin_cases a <;> fin_cases b <;>
      simp [p0, p1, ContinuousLinearMap.smulRight_apply]
  have hhessL0 : P1.lagrangianHessian xStar 0 0 = 1 := by
    rw [P1.lagrangianHessian_eq hC2, hhessObj]
    simp
  have hρ_pos : ∀ k : ℕ, (0 : ℝ) < (1 / 2 : ℝ) ^ k := fun k ↦ by positivity
  have hε_pos : ∀ k : ℕ, (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := fun k ↦ by positivity
  have hactive : ∀ k : ℕ,
      P1.epsZeroActiveSet xStar ((k : ℝ) + 2)⁻¹ = P1.zeroActiveSet xStar ∧
      P1.epsBdPosActiveSet xStar ((k : ℝ) + 2)⁻¹ = P1.bdPosActiveSet xStar := by
    intro k
    have hn : ‖xStar‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2,
        Fin.sum_univ_two]
      simp [xStar]
    have hne0 : xStar ≠ 0 := by
      intro h0; have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp [xStar] at h00
    have hε_le : ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
      rw [← one_div, div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
      linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    have htail0 : WithLp.toLp 2 (socTail xStar.ofLp) = 0 := by
      ext j; fin_cases j; simp [socTail_apply, xStar]
    have hx_int : xStar ∈ interior (euclideanLorentz 1 : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [mem_interior_euclideanLorentz_iff, htail0, norm_zero]
      simp [xStar]
    constructor
    · ext i; fin_cases i
      rw [mem_epsZeroActiveSet_iff, mem_zeroActiveSet_iff]
      change ‖xStar‖ ≤ ((k : ℝ) + 2)⁻¹ ↔ xStar = 0
      rw [hn]; exact ⟨fun h ↦ absurd h (by linarith), fun h ↦ absurd h hne0⟩
    · ext i; fin_cases i
      rw [mem_epsBdPosActiveSet_iff, mem_bdPosActiveSet_iff, mem_boundaryPos_iff]
      change (|xStar 0 - ‖WithLp.toLp 2 (socTail xStar.ofLp)‖| ≤ ((k : ℝ) + 2)⁻¹ ∧ 0 < xStar 0) ↔
        xStar ∈ euclideanLorentz 1 ∧ xStar ≠ 0 ∧
          xStar ∉ interior (euclideanLorentz 1 : Set (EuclideanSpace ℝ (Fin 2)))
      rw [htail0, norm_zero]
      have hx0 : xStar 0 = 1 := by simp [xStar]
      rw [hx0]
      refine ⟨fun h ↦ by linarith [abs_of_pos (by norm_num : (0 : ℝ) < 1 - 0) ▸ h.1],
        fun h ↦ (h.2.2 hx_int).elim⟩
  have hkind_V : ∀ k : ℕ, P1.vomfKind (1 / 2) xStar 0 0 0 0 ((1 / 2 : ℝ) ^ k)
      ((k : ℝ) + 2)⁻¹ ((1 / 2 : ℝ) ^ k) 1 1 = .V := fun k ↦ by
    have hrV0 : P1.feasViolation xStar = 0 :=
      (P1.feasViolation_eq_zero_iff_isFeasible xStar).mpr hfeas
    have hn : ‖xStar‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2,
        Fin.sum_univ_two]
      simp [xStar]
    have hε_le : ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
      rw [← one_div, div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
      linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    have htail0 : WithLp.toLp 2 (socTail xStar.ofLp) = 0 := by
      ext j; fin_cases j; simp [socTail_apply, xStar]
    have hnot0 : 0 ∉ P1.epsZeroActiveSet xStar ((k : ℝ) + 2)⁻¹ := by
      rw [mem_epsZeroActiveSet_iff]; change ¬ ‖xStar‖ ≤ _; rw [hn]; linarith
    have hnotB : 0 ∉ P1.epsBdPosActiveSet xStar ((k : ℝ) + 2)⁻¹ := by
      rw [mem_epsBdPosActiveSet_iff]; change ¬ (|xStar 0 - ‖WithLp.toLp 2 (socTail xStar.ofLp)‖| ≤
        ((k : ℝ) + 2)⁻¹ ∧ 0 < xStar 0)
      rw [htail0, norm_zero, show xStar 0 = 1 by simp [xStar]]
      intro h; norm_num at h; linarith
    have hnotBB : 0 ∉ P1.epsBdBothActiveSet xStar 0 ((k : ℝ) + 2)⁻¹ :=
      fun h ↦ hnotB ((mem_epsBdBothActiveSet_iff P1).mp h).1
    have hP_eq : P1.sqpHessianApprox xStar 0 0 ((1 / 2 : ℝ) ^ k) ((k : ℝ) + 2)⁻¹ =
        Matrix.diagonal ![1 + (2 : ℝ) ^ k, (1 : ℝ)] := by
      rw [P1.sqpHessianApprox_eq, hhessL0]
      simp_rw [Fin.sum_univ_one]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotBB,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot0,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnotB,
        sub_zero, add_zero, add_zero]
      ext a b
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
      have hrow : (jacobianMatrix P1.eqCon xStar).row 0 = ![1, 0] := by
        rw [hjacobEq]; ext j; fin_cases j <;> simp
      rw [hrow]
      have hinv : (1 : ℝ) / (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ k := by
        rw [one_div, ← inv_pow]; norm_num
      rw [hinv]
      fin_cases a <;> fin_cases b <;> simp [smul_eq_mul]
    have hneg0 : negPartQuadForm (P1.sqpHessianApprox xStar 0 0 ((1 / 2 : ℝ) ^ k)
        ((k : ℝ) + 2)⁻¹) = 0 := by
      rw [hP_eq]
      refine le_antisymm ?_ (negPartQuadForm_nonneg _)
      rw [negPartQuadForm_def]
      refine csSup_le (Set.insert_nonempty _ _) ?_
      rintro y (rfl | ⟨dVec, _, rfl⟩)
      · exact le_rfl
      · have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
        have hdot : dVec.ofLp ⬝ᵥ (Matrix.diagonal ![1 + (2 : ℝ) ^ k, (1 : ℝ)] *ᵥ dVec.ofLp) =
            (1 + (2 : ℝ) ^ k) * dVec.ofLp 0 ^ 2 + dVec.ofLp 1 ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one]; ring
        dsimp only; rw [hdot]; nlinarith [sq_nonneg (dVec.ofLp 0), sq_nonneg (dVec.ofLp 1)]
    have hrO0 : P1.akkt2OptimalityMeasure xStar 0 0 ((1 / 2 : ℝ) ^ k) ((k : ℝ) + 2)⁻¹ = 0 := by
      rw [akkt2OptimalityMeasure_apply, hLgrad0, norm_zero, Fin.sum_univ_one, hneg0, zero_add,
        add_zero]
      have hj0 : socJordanMul (P1.socCon 0 xStar).ofLp
          ((0 : Fin 1 → EuclideanSpace ℝ (Fin 2)) 0).ofLp = 0 := by
        ext j; (fin_cases j <;> simp [socJordanMul_def]); rfl
      rw [hj0]; simp
    have hPhi0 : P1.vomfPhi (1 / 2) xStar 0 0 ((1 / 2 : ℝ) ^ k) ((k : ℝ) + 2)⁻¹ ≤
        (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      rw [vomfPhi_apply, hrV0, hrO0, mul_zero, add_zero]; positivity
    rw [vomfKind_def, ite_eq_left_iff.mpr fun h ↦ absurd hPhi0 h]
  let seq : P1.IsSqpAKKT2Seq :=
    { τ := 1 / 2, α := 1 / 2, β := 1 / 2, κ := 1 / 2, μMax := 1, ωMax := 1,
      hτ := by norm_num, hα := by norm_num, hβ := by norm_num, hκ := by norm_num,
      hμMax := by norm_num, hωMax := by norm_num,
      xSeq := fun _ ↦ xStar,
      μSeq := fun _ ↦ 0, μBarSeq := fun _ ↦ 0,
      ωSeq := fun _ _ ↦ 0, ωBarSeq := fun _ _ ↦ 0,
      ρSeq := fun k ↦ (1 / 2 : ℝ) ^ k,
      φSeq := fun k ↦ (1 / 2 : ℝ) ^ k,
      ψSeq := fun _ ↦ 1,
      γSeq := fun _ ↦ 1,
      εSeq := fun k ↦ ((k : ℝ) + 2)⁻¹,
      stepSeq := fun _ ↦ 1,
      HSeq := fun _ ↦ 1,
      MSeq := fun k ↦ Matrix.diagonal ![1 + (2 : ℝ) ^ k, (1 : ℝ)],
      hφ0 := by norm_num, hψ0 := by norm_num, hγ0 := by norm_num, hρ0 := by norm_num,
      hμBar0 := rfl, hωBar0 := rfl,
      hω0 := fun _ ↦ (euclideanLorentz 1).zero_mem,
      hε_pos := hε_pos,
      hε_tendsto := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun k ↦ by dsimp; push_cast; rw [one_div]; ring_nf,
      hHsym := fun _ ↦ Matrix.isSymm_one,
      hM_eq := fun k ↦ by
        rw [hJtJ, ← inv_pow, show (1 / 2 : ℝ)⁻¹ = (2 : ℝ) by norm_num]
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul],
      hstep := fun k ↦ Or.inl ⟨by simpa [norm_zero] using hmerit0 _ (hρ_pos k), rfl,
        by simp [hfeas.1], funext fun i ↦ by
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          have hpol : -xStar ∈ (euclideanLorentz 1).polar := by
            rw [ProperCone.mem_polar_iff_neg_mem_innerDual,
              (isSelfDual_euclideanLorentz 1).innerDual_eq, neg_neg]
            exact hfeas.2 0
          have hpol' : -(((1 / 2 : ℝ) ^ k)⁻¹ • xStar) ∈ (euclideanLorentz 1).polar := by
            rw [← smul_neg]
            exact (euclideanLorentz 1).polar.smul_mem hpol (inv_nonneg.mpr (hρ_pos k).le)
          change (0 : EuclideanSpace ℝ (Fin 2)) = (euclideanLorentz 1).proj (0 -
            ((1 / 2 : ℝ) ^ k)⁻¹ • P1.socCon 0 xStar)
          rw [zero_sub, show P1.socCon 0 xStar = xStar from rfl,
            (euclideanLorentz 1).proj_eq_zero_iff.mpr hpol']⟩,
      hvomf := fun k ↦ by
        have hkV : P1.vomfKind (1 / 2) xStar 0 (fun _ ↦ 0) 0 (fun _ ↦ 0) ((1 / 2 : ℝ) ^ k)
            ((k : ℝ) + 2)⁻¹ ((1 / 2 : ℝ) ^ k) 1 1 = .V := hkind_V k
        rw [vomfUpdate_def, hkV]
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl rfl)))
        dsimp only; rw [pow_succ']
      hrho := fun k ↦ by
        have hle : ‖P1.sqpMeritGrad ((1 / 2 : ℝ) ^ k) 0 (fun _ ↦ 0) xStar‖ ≤ 1 := by
          simpa [norm_zero] using congrArg norm (hmerit0 _ (hρ_pos k)) |>.trans_le (by norm_num)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
        ring }
  have hLoj : HasGeneralizedLojasiewiczAt P1.feasibilityMeasure xStar := by
    let ϑ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ |z 0 - 1|
    have hQ0 : P1.feasibilityMeasure xStar = 0 :=
      (P1.feasibilityMeasure_eq_zero_iff_isFeasible xStar).mpr hfeas
    have hϑ_cont : Continuous ϑ :=
      (((PiLp.continuous_apply 2 _ 0).sub continuous_const).abs)
    have hϑ_lim : Tendsto ϑ (𝓝 xStar) (𝓝 0) := by
      have hv : ϑ xStar = 0 := by simp [ϑ, xStar]
      simpa [hv] using hϑ_cont.tendsto xStar
    refine ⟨1 / 2, ϑ, by norm_num, hϑ_lim, fun z hz ↦ ?_⟩
    rw [hQ0, sub_zero, abs_of_nonneg (P1.feasibilityMeasure_nonneg z)]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz0 : |z 0 - 1| < 1 / 2 := by
      have h := PiLp.norm_apply_le (z - xStar) 0
      rw [Real.norm_eq_abs, PiLp.sub_apply] at h
      simpa [xStar] using h.trans_lt hz
    have hz1 : |z 1| < 1 / 2 := by
      have h := PiLp.norm_apply_le (z - xStar) 1
      rw [Real.norm_eq_abs, PiLp.sub_apply] at h
      simpa [xStar] using h.trans_lt hz
    have hz0_gt : 1 / 2 < z 0 := by linarith [(abs_lt.mp hz0).1]
    have hpol : -z ∈ (euclideanLorentz 1).polar := by
      rw [mem_polar_euclideanLorentz_iff]
      have htail : WithLp.toLp 2 (socTail (-z).ofLp) = WithLp.toLp 2 ![-(z 1)] := by
        ext j; fin_cases j; simp [socTail_apply]
      have hn1 : ‖WithLp.toLp 2 (![-(z 1)] : Fin 1 → ℝ)‖ = |z 1| :=
        (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
          (by rw [PiLp.norm_sq_eq_of_L2]; simp)
      rw [htail, hn1]; simp only [PiLp.neg_apply, neg_neg]; linarith
    have hproj0 : (euclideanLorentz 1).proj (-(P1.socCon 0 z)) = 0 :=
      (euclideanLorentz 1).proj_eq_zero_iff.mpr hpol
    have hQz : P1.feasibilityMeasure z = (1 / 2 : ℝ) * |z 0 - 1| ^ 2 := by
      rw [SocpProblem.feasibilityMeasure_def, Fin.sum_univ_one, hproj0, norm_zero,
        zero_pow (by norm_num), mul_zero, add_zero]
      have hneq : ‖P1.eqCon z‖ ^ 2 = (z 0 - 1) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [P1]
      rw [hneq, sq_abs]
    have hgrad_z : gradient P1.feasibilityMeasure z = WithLp.toLp 2 ![z 0 - 1, 0] := by
      rw [(P1.hasGradientAt_feasibilityMeasure hC2 z).gradient, Fin.sum_univ_one, hproj0, map_zero,
        sub_zero]
      let p0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
      let toE1 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap
      have hfd : HasFDerivAt P1.eqCon
          (toE1.comp (ContinuousLinearMap.pi fun _ : Fin 1 ↦ p0)) z := by
        refine toE1.hasFDerivAt.comp z (hasFDerivAt_pi.mpr fun j ↦ ?_)
        fin_cases j; exact p0.hasFDerivAt.sub_const 1
      apply ext_inner_right ℝ; intro v
      rw [ContinuousLinearMap.adjoint_inner_left, hfd.fderiv, PiLp.inner_apply, Fin.sum_univ_one,
        PiLp.inner_apply, Fin.sum_univ_two]
      simp [P1, toE1, p0, mul_comm]
    have hgn : |z 0 - 1| ≤ ‖gradient P1.feasibilityMeasure z‖ := by
      calc |z 0 - 1| = ‖(gradient P1.feasibilityMeasure z) 0‖ := by
            rw [hgrad_z, Real.norm_eq_abs]; simp
        _ ≤ ‖gradient P1.feasibilityMeasure z‖ := PiLp.norm_apply_le _ 0
    rw [hQz]
    have h1 : (1 / 2 : ℝ) * |z 0 - 1| ^ 2 ≤ |z 0 - 1| * |z 0 - 1| := by
      rw [sq]; nlinarith [abs_nonneg (z 0 - 1)]
    exact h1.trans (mul_le_mul_of_nonneg_left hgn (abs_nonneg _))
  have hCAKKT2 : P1.IsCAKKT2 xStar := by
    have hc1 : P1.IsCAKKTSeqAt xStar (fun _ ↦ xStar) (fun _ ↦ 0) (fun _ _ ↦ 0) := by
      refine ⟨tendsto_const_nhds, fun _ _ ↦ (euclideanLorentz 1).zero_mem, ?_, ?_, ?_⟩
      · simpa only [show (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 2))) = 0 from rfl, hLgrad0]
          using tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (Fin 2)))
      · intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
        have hj0 : socJordanMul (P1.socCon 0 xStar).ofLp (0 : Fin 2 → ℝ) = 0 := by
          ext j; (fin_cases j <;> simp [socJordanMul_def]); rfl
        simp [hj0]
      · intro j; obtain rfl : j = 0 := Subsingleton.elim j 0
        simp
    have hc2 : P1.IsSecondOrderPosSemidefSeqAt xStar (fun _ ↦ xStar) (fun _ ↦ 0)
        (fun _ _ ↦ 0) := by
      refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ le_rfl,
        tendsto_const_nhds, Eventually.of_forall fun _ dVec ↦ ?_⟩
      dsimp only
      rw [show (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 2))) = 0 from rfl,
        P1.dotProduct_akkt2Matrix_mulVec, hhessL0, P1.sigmaTermAt_eq]
      simp only [WithLp.ofLp_zero, Pi.zero_apply, zero_div, zero_smul, ite_self,
        Finset.sum_const_zero, neg_zero, add_zero, zero_mul, Matrix.one_mulVec,
        Matrix.zero_mulVec, dotProduct_zero]
      rw [show dVec.ofLp ⬝ᵥ dVec.ofLp = ‖dVec‖ ^ 2 by
        rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]]
      exact sq_nonneg _
    exact ⟨hfeas, fun _ ↦ xStar, fun _ ↦ 0, fun _ _ ↦ 0, hc1, hc2⟩
  refine ⟨seq, {xStar}, 1, 1, hC2, hlocMin, isCompact_singleton, fun _ ↦ Set.mem_singleton _,
    one_pos, one_pos, ?_, ?_, tendsto_const_nhds, hLoj, hactive,
    ⟨hfeas, hCAKKT2, hCAKKT2.isAKKT2 hC2⟩⟩
  · intro k hM i
    exact sq_eigenvalue_ge_one_of_diag_add_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k) hM i
  · intro k hH i
    exact (eigenvalues_one_eq hH i).le

end Theorem52Refutation

end Papers.arxiv_2310_01971
