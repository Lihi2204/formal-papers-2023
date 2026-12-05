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

public import Papers.arxiv_2310_01971.LojasiewiczAndInequality
public import Papers.arxiv_2310_01971.SequentialOptimality

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Augmented Lagrangian Method and Convergence to AKKT2 Points

Formalization of Section 5.1 (`main.tex`, lines 1196–1315) of
Fukuda and Okabe (`arXiv:2310.01971`):

1. **Augmented Lagrangian, gradient, and approximate generalized Hessian (`main.tex:1201-1250`)**:
   `SocpProblem.augLagrangian`, `SocpProblem.augLagrangianGrad`, exact gradient formula
   `SocpProblem.hasGradientAt_augLagrangian`, Lagrangian gradient identification
   `SocpProblem.augLagrangianGrad_eq_lagrangianGrad`, canonical projection Clarke subgradient
   `SocpProblem.augLagrangianProjSubgrad` (`V_i ∈ ∂Π_{K_i}(-g_i(x))`), approximate
   second-order matrix `SocpProblem.augLagrangianApproxHessian`, and quadratic-form expansion
   `SocpProblem.dotProduct_augLagrangianApproxHessian_mulVec`.
2. **Algorithm 1 (`main.tex:1252-1277`)**:
   conic feasibility residual `SocpProblem.augLagConicResidual`, combined `ℓ_∞` feasibility and
   complementarity measure `SocpProblem.augLagFeasMeasure`, primal–dual sequence specification
   `SocpProblem.IsAugLagAKKT2Seq`, and the disproof
   `SocpProblem.augLag_theorem51_printed_counterexample` when Step 2 lacks a uniform descent
   bound.
3. **Global convergence to AKKT2 points (`main.tex:1279-1315`)**:
   `SocpProblem.IsAugLagAKKT2Seq.isFeasible_of_accumulationPoint`,
   `SocpProblem.IsAugLagAKKT2Seq.isAKKTSeqAt_of_accumulationPoint`,
   `SocpProblem.IsAugLagAKKT2Seq.isSecondOrderPosSemidefSeqAt_of_accumulationPoint`, and
   `SocpProblem.IsAugLagAKKT2Seq.isAKKT2_of_accumulationPoint`, covering both unbounded and bounded
   penalty parameter sequences `{ρ_k}`.

## Main declarations

In `Papers.arxiv_2310_01971.SocpProblem`:
- `augLagrangian`, `augLagrangianGrad`, `hasGradientAt_augLagrangian`,
  `augLagrangianGrad_eq_lagrangianGrad`, `augLagrangianGrad_ne_lagrangianGrad_printed_eqMult`.
- `augLagrangianProjSubgrad`, `augLagrangianProjSubgrad_mem_clarkeJacobian`,
  `augLagrangianApproxHessian`, `dotProduct_augLagrangianApproxHessian_mulVec`.
- `augLagConicResidual`, `augLagFeasMeasure`, `IsAugLagAKKT2Seq`.
- `IsAugLagAKKT2Seq.isFeasible_of_accumulationPoint`,
  `IsAugLagAKKT2Seq.isAKKTSeqAt_of_accumulationPoint`,
  `IsAugLagAKKT2Seq.isSecondOrderPosSemidefSeqAt_of_accumulationPoint`,
  `IsAugLagAKKT2Seq.isAKKT2_of_accumulationPoint`,
  `augLag_theorem51_printed_counterexample`.

## Source correspondence

Anchored to `main.tex`:
- Section 5.1 (`main.tex:1201-1250`): `augLagrangian`, `augLagrangianGrad`,
  `augLagrangianProjSubgrad` (`V_i`), `augLagrangianApproxHessian` (`\bar{∇}_x^2 L_ρ`).
- Algorithm 1 (`main.tex:1252-1277`): `augLagConicResidual` (`v_i^k`),
  `augLagFeasMeasure`, `IsAugLagAKKT2Seq`.
- Theorem 5.1 (`main.tex:1279-1315`): `IsAugLagAKKT2Seq.isAKKT2_of_accumulationPoint`.

## Formalization notes

1. On `main.tex:1226` and `1273`, under the paper's Lagrangian convention
   `L(x, μ, ω) = f(x) + ⟪h(x), μ⟫ - ∑_i ⟪g_i(x), ω_i⟫` (`main.tex:335`) paired with
   `‖\hat{μ}^k - ρ_k h(x)‖^2` in `L_{ρ_k}` (`main.tex:1204`), the printed equality multiplier
   formula/update `μ^k := \hat{μ}^k - ρ_k h(x^k)` has the opposite sign:
   `SocpProblem.augLagrangianGrad_ne_lagrangianGrad_printed_eqMult` proves that it fails
   `∇_x L_{ρ_k}(x^k, \hat{μ}^k, \hat{ω}^k) = ∇_x L(x^k, μ^k, ω^k)` on a $C^2$ feasible SOCP
   (`P0.IsFeasible 0`, with iterate `x0`), whereas
   `SocpProblem.augLagrangianGrad_eq_lagrangianGrad` establishes the sharp repair
   `μ^k = ρ_k h(x^k) - \hat{μ}^k = -(\hat{μ}^k - ρ_k h(x^k))`.
2. On `main.tex:1257` and `1279-1281`, Step 2 of Algorithm 1 states only `"Find an appropriate`
   `minimizer x^k of L_{ρ_k}(x, \hat{μ}^k, \hat{ω}^k), which satisfies Eq. (5.1)"`.
   Without a uniform sublevel/descent upper bound
   `∃ M₀ : ℝ, ∀ k, L_{ρ_k}(x^k, \hat{μ}^k, \hat{ω}^k) ≤ M₀` (for instance via approximate global
   minimization), Theorem 5.1 fails even on a $C^2$ feasible SOCP with strict local minimizers
   of `L_{ρ_k}` (`SocpProblem.augLag_theorem51_printed_counterexample`). `IsAugLagAKKT2Seq` repairs
   Theorem 5.1 by making this uniform bound `∃ M₀` explicit.
-/

@[expose] public section

namespace Papers.arxiv_2310_01971

open Filter Set Matrix Optimization ProperCone VariationalAnalysis
open scoped Topology BigOperators InnerProductSpace Gradient

namespace SocpProblem

private lemma euclideanCLMToMatrix_one (m : ℕ) :
    euclideanCLMToMatrix m m (1 : EuclideanSpace ℝ (Fin m) →L[ℝ] _) = 1 := by
  ext i j
  rw [euclideanCLMToMatrix_apply]
  change (EuclideanSpace.single j (1 : ℝ)).ofLp i = (1 : Matrix (Fin m) (Fin m) ℝ) i j
  rw [PiLp.single_apply, Matrix.one_apply]

private lemma dotProduct_vecMulVec_mulVec_self {m : ℕ} (v w : Fin m → ℝ) :
    w ⬝ᵥ (Matrix.vecMulVec v v *ᵥ w) = (v ⬝ᵥ w) ^ 2 := by
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    dotProduct_comm w v, sq]

private lemma dotProduct_transpose_mulVec {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (u : Fin m → ℝ) (v : Fin k → ℝ) : v ⬝ᵥ (Aᵀ *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

private lemma inner_eq_head_add_socTail {m : ℕ} (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪x, y⟫_ℝ = x 0 * y 0 +
      ⟪WithLp.toLp 2 (socTail x.ofLp), WithLp.toLp 2 (socTail y.ofLp)⟫_ℝ := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, socTail_apply, mul_comm]

private lemma norm_sq_eq_head_sq_add_socTail_sq {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖x‖ ^ 2 = x 0 ^ 2 + ‖WithLp.toLp 2 (socTail x.ofLp)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_head_add_socTail, real_inner_self_eq_norm_sq]
  ring

private lemma toLp_socTail_neg {m : ℕ} (z : EuclideanSpace ℝ (Fin (m + 1))) :
    WithLp.toLp 2 (socTail (-z).ofLp) = -WithLp.toLp 2 (socTail z.ofLp) := by
  ext j; rfl

private lemma continuous_toLp_socTail {m : ℕ} :
    Continuous (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ WithLp.toLp 2 (socTail z.ofLp)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ j.succ)

/-! ### 1. Augmented Lagrangian, Gradient, and Approximate Generalized Hessian -/

section AugLagrangianDefs

variable {n p r : ℕ} {d : Fin r → ℕ} (P : SocpProblem n p r d)

/-- Augmented Lagrangian function `L_ρ(x, μ, ω)` (`main.tex:1201-1208`):
`f(x) + (1 / (2ρ)) (‖μ - ρ h(x)‖² + ∑_i (‖Π_{K_i}(ω_i - ρ g_i(x))‖² - ‖ω_i‖²))`. -/
noncomputable def augLagrangian (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) : ℝ :=
  P.obj x + (1 / (2 * ρ)) * (‖μ - ρ • P.eqCon x‖ ^ 2 +
    ∑ i : Fin r, (‖(euclideanLorentz (d i)).proj (ω i - ρ • P.socCon i x)‖ ^ 2 - ‖ω i‖ ^ 2))

/-- Definitional unfolding of `SocpProblem.augLagrangian`. -/
theorem augLagrangian_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.augLagrangian ρ x μ ω = P.obj x + (1 / (2 * ρ)) * (‖μ - ρ • P.eqCon x‖ ^ 2 +
      ∑ i : Fin r,
        (‖(euclideanLorentz (d i)).proj (ω i - ρ • P.socCon i x)‖ ^ 2 - ‖ω i‖ ^ 2)) := rfl

@[simp, grind =] theorem augLagrangian_apply (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.augLagrangian ρ x μ ω = P.obj x + (1 / (2 * ρ)) * (‖μ - ρ • P.eqCon x‖ ^ 2 +
      ∑ i : Fin r,
        (‖(euclideanLorentz (d i)).proj (ω i - ρ • P.socCon i x)‖ ^ 2 - ‖ω i‖ ^ 2)) := rfl

/-- Gradient `∇_x L_ρ(x, μ, ω)` of the augmented Lagrangian with respect to `x`
(`main.tex:1214-1217`). -/
noncomputable def augLagrangianGrad (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) : EuclideanSpace ℝ (Fin n) :=
  gradient P.obj x - (fderiv ℝ P.eqCon x).adjoint (μ - ρ • P.eqCon x) -
    ∑ i : Fin r, (fderiv ℝ (P.socCon i) x).adjoint
      ((euclideanLorentz (d i)).proj (ω i - ρ • P.socCon i x))

/-- Definitional unfolding of `SocpProblem.augLagrangianGrad`. -/
theorem augLagrangianGrad_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.augLagrangianGrad ρ x μ ω =
      gradient P.obj x - (fderiv ℝ P.eqCon x).adjoint (μ - ρ • P.eqCon x) -
        ∑ i : Fin r, (fderiv ℝ (P.socCon i) x).adjoint
          ((euclideanLorentz (d i)).proj (ω i - ρ • P.socCon i x)) := rfl

@[simp, grind =] theorem augLagrangianGrad_apply (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.augLagrangianGrad ρ x μ ω =
      gradient P.obj x - (fderiv ℝ P.eqCon x).adjoint (μ - ρ • P.eqCon x) -
        ∑ i : Fin r, (fderiv ℝ (P.socCon i) x).adjoint
          ((euclideanLorentz (d i)).proj (ω i - ρ • P.socCon i x)) := rfl

/-- Exact gradient formula for `z ↦ P.augLagrangian ρ z μ ω` whenever `P` is `C^2` and `ρ ≠ 0`. -/
theorem hasGradientAt_augLagrangian (hP : P.IsC2) {ρ : ℝ} (hρ : ρ ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    HasGradientAt (fun z ↦ P.augLagrangian ρ z μ ω) (P.augLagrangianGrad ρ x μ ω) x := by
  have heq : (fun z ↦ P.augLagrangian ρ z μ ω) = fun z ↦
      P.obj z + (1 / (2 * ρ)) * ‖μ - ρ • P.eqCon z‖ ^ 2 +
        ∑ i : Fin r, ((1 / ρ) * ((1 / 2 : ℝ) *
            ‖(euclideanLorentz (d i)).proj (ω i - ρ • P.socCon i z)‖ ^ 2) -
          (1 / (2 * ρ)) * ‖ω i‖ ^ 2) := by
    ext z
    simp only [augLagrangian_apply, mul_add, Finset.mul_sum, mul_sub]
    ring_nf
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  have hEq : HasFDerivAt (fun z ↦ (1 / (2 * ρ)) * ‖μ - ρ • P.eqCon z‖ ^ 2)
      (-((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
        ((fderiv ℝ P.eqCon x).adjoint (μ - ρ • P.eqCon x)))) x := by
    have hns : (fun z ↦ (1 / (2 * ρ)) * ‖μ - ρ • P.eqCon z‖ ^ 2) =
        fun z ↦ (1 / (2 * ρ)) * ⟪μ - ρ • P.eqCon z, μ - ρ • P.eqCon z⟫_ℝ := by
      ext z; rw [real_inner_self_eq_norm_sq]
    have hinner : HasFDerivAt (fun z ↦ μ - ρ • P.eqCon z)
        (-(ρ • fderiv ℝ P.eqCon x)) x :=
      ((hP.differentiable_eqCon x).hasFDerivAt.const_smul ρ).const_sub μ
    have hfd := (hinner.inner ℝ hinner).const_mul (1 / (2 * ρ))
    rw [hns]
    refine hfd.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, smul_eq_mul, neg_apply, InnerProductSpace.toDual_apply_apply]
    rw [inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, ContinuousLinearMap.adjoint_inner_left,
      real_inner_comm (fderiv ℝ P.eqCon x v) (μ - ρ • P.eqCon x)]
    field_simp [hρ]
    ring
  have hSoc : ∀ i : Fin r, HasFDerivAt
      (fun z ↦ (1 / ρ) * ((1 / 2 : ℝ) *
          ‖(euclideanLorentz (d i)).proj (ω i - ρ • P.socCon i z)‖ ^ 2) -
        (1 / (2 * ρ)) * ‖ω i‖ ^ 2)
      (-((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
        ((fderiv ℝ (P.socCon i) x).adjoint
          ((euclideanLorentz (d i)).proj (ω i - ρ • P.socCon i x))))) x := fun i ↦ by
    have hproj := (hasGradientAt_halfNormProjSq (isSelfDual_euclideanLorentz (d i))
      (ω i - ρ • P.socCon i x)).hasFDerivAt
    have haff : HasFDerivAt (fun z ↦ ω i - ρ • P.socCon i z)
        (-(ρ • fderiv ℝ (P.socCon i) x)) x :=
      ((hP.differentiable_socCon i x).hasFDerivAt.const_smul ρ).const_sub (ω i)
    have hcomp := ((hproj.comp x haff).const_mul (1 / ρ)).sub_const ((1 / (2 * ρ)) * ‖ω i‖ ^ 2)
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, neg_apply,
      InnerProductSpace.toDual_apply_apply]
    change (1 / ρ) * ⟪(euclideanLorentz (d i)).proj (ω i - ρ • P.socCon i x),
        -(ρ • fderiv ℝ (P.socCon i) x v)⟫_ℝ =
      -(⟪(fderiv ℝ (P.socCon i) x).adjoint
        ((euclideanLorentz (d i)).proj (ω i - ρ • P.socCon i x)), v⟫_ℝ)
    rw [inner_neg_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_left]
    field_simp [hρ]
  have hTot := ((hP.differentiable_obj x).hasGradientAt.hasFDerivAt.add hEq).add
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hSoc i)
  refine hTot.congr_fderiv ?_
  ext v
  simp only [augLagrangianGrad_apply, add_apply, sub_apply, sum_apply, neg_apply, map_sub,
    map_sum, Finset.sum_neg_distrib]
  abel

/-- Identity relating `augLagrangianGrad` to `lagrangianGrad` at updated multipliers. -/
theorem augLagrangianGrad_eq_lagrangianGrad (hP : P.IsC2) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.augLagrangianGrad ρ x μ ω =
      P.lagrangianGrad x (ρ • P.eqCon x - μ)
        (fun i ↦ (euclideanLorentz (d i)).proj (ω i - ρ • P.socCon i x)) := by
  rw [augLagrangianGrad_apply, P.lagrangianGrad_eq hP]
  have hneg : ρ • P.eqCon x - μ = -(μ - ρ • P.eqCon x) := by abel
  rw [hneg, map_neg]
  abel

/-- Canonical Clarke subgradient matrix `V_i ∈ ∂Π_{K_i}(-g_i(x))` used in the approximate
generalized Hessian of `L_ρ` (`main.tex:1234-1248`). -/
noncomputable def augLagrangianProjSubgrad (i : Fin r) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℝ :=
  euclideanCLMToMatrix (d i + 1) (d i + 1) (canonicalNegProjJacobian (P.socCon i x))

/-- Definitional unfolding of `SocpProblem.augLagrangianProjSubgrad`. -/
theorem augLagrangianProjSubgrad_def (i : Fin r) (x : EuclideanSpace ℝ (Fin n)) :
    P.augLagrangianProjSubgrad i x =
      euclideanCLMToMatrix (d i + 1) (d i + 1) (canonicalNegProjJacobian (P.socCon i x)) := rfl

/-- First branch of `V_i` (`main.tex:1237-1238`): `V_i = I` when `-g_i(x) ∈ bd(K_i) ∪ int(K_i)`. -/
theorem augLagrangianProjSubgrad_of_neg_mem {i : Fin r} {x : EuclideanSpace ℝ (Fin n)}
    (hg : -(P.socCon i x) ∈ euclideanLorentz (d i)) :
    P.augLagrangianProjSubgrad i x = 1 := by
  rw [augLagrangianProjSubgrad_def, canonicalNegProjJacobian_of_neg_mem hg,
    euclideanCLMToMatrix_one]

/-- Second branch of `V_i` (`main.tex:1239-1240`): `V_i = 0` when `-g_i(x) ∈ int(-K_i)`. -/
theorem augLagrangianProjSubgrad_of_mem_interior {i : Fin r} {x : EuclideanSpace ℝ (Fin n)}
    (hg : P.socCon i x ∈ interior (euclideanLorentz (d i) : Set _)) :
    P.augLagrangianProjSubgrad i x = 0 := by
  rw [augLagrangianProjSubgrad_def, canonicalNegProjJacobian_of_mem_interior hg, map_zero]

/-- Third branch of `V_i` (`main.tex:1241-1245`): `V_i = M_i(-[g_i]_0 / ‖ḡ_i‖, -ḡ_i / ‖ḡ_i‖)`
otherwise. -/
theorem augLagrangianProjSubgrad_of_not_neg_mem_not_interior {i : Fin r}
    {x : EuclideanSpace ℝ (Fin n)} (h1 : -(P.socCon i x) ∉ euclideanLorentz (d i))
    (h2 : P.socCon i x ∉ interior (euclideanLorentz (d i) : Set _)) :
    let rVal := ‖WithLp.toLp 2 (socTail (P.socCon i x).ofLp)‖
    P.augLagrangianProjSubgrad i x =
      Matrix.lorentzProjJacobian (-((P.socCon i x) 0 / rVal))
        (-(rVal⁻¹ • socTail (P.socCon i x).ofLp)) := by
  dsimp only
  rw [augLagrangianProjSubgrad_def, canonicalNegProjJacobian_of_not_neg_mem_not_interior h1 h2,
    euclideanCLMToMatrix_lorentzProjJacobianCLM]

/-- `V_i` belongs to the Clarke generalized Jacobian `∂Π_{K_i}(-g_i(x))` (`main.tex:1250`). -/
theorem augLagrangianProjSubgrad_mem_clarkeJacobian (i : Fin r)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.augLagrangianProjSubgrad i x ∈
      euclideanCLMToMatrix (d i + 1) (d i + 1) ''
        clarkeJacobian (euclideanLorentz (d i)).proj (-(P.socCon i x)) :=
  ⟨canonicalNegProjJacobian (P.socCon i x), mem_clarkeJacobian_proj_neg_canonical (P.socCon i x),
    rfl⟩

/-- Approximate second-order matrix `\bar{∇}_x^2 L_ρ(x, μ, ω)` (`main.tex:1225-1229`). -/
noncomputable def augLagrangianApproxHessian (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) : Matrix (Fin n) (Fin n) ℝ :=
  P.lagrangianHessian x (ρ • P.eqCon x - μ)
      (fun i ↦ (euclideanLorentz (d i)).proj (ω i - ρ • P.socCon i x)) +
    ρ • ∑ j : Fin p, Matrix.vecMulVec ((jacobianMatrix P.eqCon x).row j)
      ((jacobianMatrix P.eqCon x).row j) +
    ρ • ∑ i : Fin r, (jacobianMatrix (P.socCon i) x)ᵀ *
      P.augLagrangianProjSubgrad i x * jacobianMatrix (P.socCon i) x

/-- Definitional unfolding of `SocpProblem.augLagrangianApproxHessian`. -/
theorem augLagrangianApproxHessian_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.augLagrangianApproxHessian ρ x μ ω =
      P.lagrangianHessian x (ρ • P.eqCon x - μ)
          (fun i ↦ (euclideanLorentz (d i)).proj (ω i - ρ • P.socCon i x)) +
        ρ • ∑ j : Fin p, Matrix.vecMulVec ((jacobianMatrix P.eqCon x).row j)
          ((jacobianMatrix P.eqCon x).row j) +
        ρ • ∑ i : Fin r, (jacobianMatrix (P.socCon i) x)ᵀ *
          P.augLagrangianProjSubgrad i x * jacobianMatrix (P.socCon i) x := rfl

@[simp, grind =] theorem augLagrangianApproxHessian_apply (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.augLagrangianApproxHessian ρ x μ ω =
      P.lagrangianHessian x (ρ • P.eqCon x - μ)
          (fun i ↦ (euclideanLorentz (d i)).proj (ω i - ρ • P.socCon i x)) +
        ρ • ∑ j : Fin p, Matrix.vecMulVec ((jacobianMatrix P.eqCon x).row j)
          ((jacobianMatrix P.eqCon x).row j) +
        ρ • ∑ i : Fin r, (jacobianMatrix (P.socCon i) x)ᵀ *
          P.augLagrangianProjSubgrad i x * jacobianMatrix (P.socCon i) x := rfl

/-- Quadratic-form expansion of `dVecᵀ (\bar{∇}_x^2 L_ρ(x, μ, ω)) dVec`. -/
theorem dotProduct_augLagrangianApproxHessian_mulVec (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (dVec : EuclideanSpace ℝ (Fin n)) :
    dVec.ofLp ⬝ᵥ (P.augLagrangianApproxHessian ρ x μ ω *ᵥ dVec.ofLp) =
      dVec.ofLp ⬝ᵥ (P.lagrangianHessian x (ρ • P.eqCon x - μ)
        (fun i ↦ (euclideanLorentz (d i)).proj (ω i - ρ • P.socCon i x)) *ᵥ dVec.ofLp) +
      ρ * ∑ j : Fin p, ((fderiv ℝ P.eqCon x dVec).ofLp j) ^ 2 +
      ρ * ∑ i : Fin r, ((fderiv ℝ (P.socCon i) x dVec).ofLp ⬝ᵥ
        (P.augLagrangianProjSubgrad i x *ᵥ (fderiv ℝ (P.socCon i) x dVec).ofLp)) := by
  rw [augLagrangianApproxHessian_apply]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_sum, smul_eq_mul]
  congr 1
  · congr 1
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct_vecMulVec_mulVec_self]
    congr 2
    change (jacobianMatrix P.eqCon x *ᵥ dVec.ofLp) j = (fderiv ℝ P.eqCon x dVec).ofLp j
    rw [jacobianMatrix_mulVec]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec,
      jacobianMatrix_mulVec, dotProduct_comm]

end AugLagrangianDefs

/-- Counterexample showing that under `L(x, μ, ω) = f(x) + ⟪h(x), μ⟫ - ∑_i ⟪g_i(x), ω_i⟫`
(`main.tex:335`), the printed equality multiplier formula `μ^k := μ̂^k - ρ_k h(x^k)`
(`main.tex:1226, 1273`) fails `∇_x L_{ρ_k}(x^k, μ̂^k, ω̂^k) = ∇_x L(x^k, μ^k, ω^k)` on a genuine
$C^2$ feasible SOCP (`P0.IsFeasible 0`), where the exact gradient evaluates to `+x0` and the
printed-formula Lagrangian gradient evaluates to `-x0`. -/
theorem augLagrangianGrad_ne_lagrangianGrad_printed_eqMult :
    let P0 : SocpProblem 1 1 1 (fun _ ↦ 0) :=
      { obj := fun _ ↦ 0
        eqCon := fun x ↦ x
        socCon := fun _ _ ↦ EuclideanSpace.single 0 (1 : ℝ) }
    let x0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let ω0 : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    P0.IsC2 ∧ P0.IsFeasible 0 ∧
      P0.augLagrangianGrad 1 x0 0 ω0 ≠
        P0.lagrangianGrad x0 (0 - (1 : ℝ) • P0.eqCon x0) ω0 := by
  intro P0 x0 ω0
  have hC2 : P0.IsC2 := ⟨contDiff_const, contDiff_id, fun _ ↦ contDiff_const⟩
  have hFeas : P0.IsFeasible 0 := by
    refine ⟨rfl, fun _ ↦ ?_⟩
    rw [mem_euclideanLorentz_zero_iff]
    simp [P0]
  refine ⟨hC2, hFeas, fun heq ↦ ?_⟩
  have hObj : gradient P0.obj x0 = 0 := by
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm (fderiv ℝ P0.obj x0) = 0
    rw [show P0.obj = fun _ ↦ (0 : ℝ) from rfl, fderiv_fun_const, Pi.zero_apply, map_zero]
  have hEqFd : fderiv ℝ P0.eqCon x0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
    fderiv_fun_id
  have hSocFd : fderiv ℝ (P0.socCon 0) x0 = 0 := by
    rw [show P0.socCon 0 = fun _ ↦ EuclideanSpace.single 0 (1 : ℝ) from rfl, fderiv_fun_const,
      Pi.zero_apply]
  have hLhs : P0.augLagrangianGrad 1 x0 0 ω0 = x0 := by
    rw [augLagrangianGrad_apply, hObj, hEqFd, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, Fin.sum_univ_one, hSocFd, map_zero]
    simp [P0, x0]
  have hRhs : P0.lagrangianGrad x0 (0 - (1 : ℝ) • P0.eqCon x0) ω0 = -x0 := by
    rw [P0.lagrangianGrad_eq hC2, hObj, hEqFd, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, Fin.sum_univ_one, hSocFd, map_zero]
    simp [P0, x0]
  rw [hLhs, hRhs] at heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
  simp [x0] at h0
  linarith

/-! ### 2. Algorithm 1 (`main.tex:1252-1277`) -/

section AlgorithmDefs

variable {n p r : ℕ} {d : Fin r → ℕ} (P : SocpProblem n p r d)

/-- Conic feasibility/complementarity residual `v_i = Π_{K_i}(ω̂_i / ρ - g_i(x)) - ω̂_i / ρ`
(`main.tex:1268`). -/
noncomputable def augLagConicResidual (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ωHat : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) (i : Fin r) :
    EuclideanSpace ℝ (Fin (d i + 1)) :=
  (euclideanLorentz (d i)).proj (ρ⁻¹ • ωHat i - P.socCon i x) - ρ⁻¹ • ωHat i

/-- Definitional unfolding of `SocpProblem.augLagConicResidual`. -/
theorem augLagConicResidual_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ωHat : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) (i : Fin r) :
    P.augLagConicResidual ρ x ωHat i =
      (euclideanLorentz (d i)).proj (ρ⁻¹ • ωHat i - P.socCon i x) - ρ⁻¹ • ωHat i := rfl

@[simp, grind =] theorem augLagConicResidual_apply (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ωHat : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) (i : Fin r) :
    P.augLagConicResidual ρ x ωHat i =
      (euclideanLorentz (d i)).proj (ρ⁻¹ • ωHat i - P.socCon i x) - ρ⁻¹ • ωHat i := rfl

private lemma norm_euclideanSpace_le_sqrt_mul_piNorm {m : ℕ}
    (v : EuclideanSpace ℝ (Fin m)) : ‖v‖ ≤ Real.sqrt m * ‖v.ofLp‖ := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt m * ‖v.ofLp‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc ∑ j : Fin m, ‖v j‖ ^ 2
        ≤ ∑ _j : Fin m, ‖v.ofLp‖ ^ 2 := Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v.ofLp j) 2
      _ = (m : ℝ) * ‖v.ofLp‖ ^ 2 := by simp
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg v),
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at habs

/-- Combined feasibility and complementarity `ℓ_∞` measure
`max {‖h(x)‖_∞, max_i ‖v_i‖_∞}` controlling the penalty update in Step 3 of Algorithm 1
(`main.tex:1272`). Here `.ofLp` equips `Fin _ → ℝ` with the `ℓ_∞` sup norm (`0` when empty). -/
noncomputable def augLagFeasMeasure (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ωHat : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) : ℝ :=
  max ‖(P.eqCon x).ofLp‖ (⨆ i : Fin r, ‖(P.augLagConicResidual ρ x ωHat i).ofLp‖)

/-- Definitional unfolding of `SocpProblem.augLagFeasMeasure`. -/
theorem augLagFeasMeasure_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ωHat : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.augLagFeasMeasure ρ x ωHat =
      max ‖(P.eqCon x).ofLp‖ (⨆ i : Fin r, ‖(P.augLagConicResidual ρ x ωHat i).ofLp‖) := rfl

@[simp, grind =] theorem augLagFeasMeasure_apply (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ωHat : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.augLagFeasMeasure ρ x ωHat =
      max ‖(P.eqCon x).ofLp‖ (⨆ i : Fin r, ‖(P.augLagConicResidual ρ x ωHat i).ofLp‖) := rfl

theorem augLagFeasMeasure_nonneg (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ωHat : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    0 ≤ P.augLagFeasMeasure ρ x ωHat :=
  le_max_of_le_left (norm_nonneg _)

theorem piNorm_eqCon_le_augLagFeasMeasure (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ωHat : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    ‖(P.eqCon x).ofLp‖ ≤ P.augLagFeasMeasure ρ x ωHat :=
  le_max_left _ _

theorem piNorm_augLagConicResidual_le_augLagFeasMeasure (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ωHat : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) (i : Fin r) :
    ‖(P.augLagConicResidual ρ x ωHat i).ofLp‖ ≤ P.augLagFeasMeasure ρ x ωHat :=
  (le_ciSup (f := fun j : Fin r ↦ ‖(P.augLagConicResidual ρ x ωHat j).ofLp‖)
    (Set.toFinite _).bddAbove i).trans (le_max_right _ _)

theorem norm_eqCon_le_augLagFeasMeasure (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ωHat : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    ‖P.eqCon x‖ ≤ Real.sqrt p * P.augLagFeasMeasure ρ x ωHat :=
  (norm_euclideanSpace_le_sqrt_mul_piNorm _).trans
    (mul_le_mul_of_nonneg_left (P.piNorm_eqCon_le_augLagFeasMeasure ρ x ωHat)
      (Real.sqrt_nonneg _))

theorem norm_augLagConicResidual_le_augLagFeasMeasure (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ωHat : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) (i : Fin r) :
    ‖P.augLagConicResidual ρ x ωHat i‖ ≤ Real.sqrt (d i + 1) * P.augLagFeasMeasure ρ x ωHat := by
  simpa only [Nat.cast_add, Nat.cast_one] using (norm_euclideanSpace_le_sqrt_mul_piNorm _).trans
    (mul_le_mul_of_nonneg_left (P.piNorm_augLagConicResidual_le_augLagFeasMeasure ρ x ωHat i)
      (Real.sqrt_nonneg _))

/-- Sequence specification for Algorithm 1 (`main.tex:1252-1277`):
records algorithmic parameters `(γ, τ, εSeq)`, safeguarded multipliers `(μHatSeq, ωHatSeq)`,
penalties `ρSeq`, primal iterates `xSeq` satisfying the approximate first- and second-order
subproblem conditions (Eq. (5.1)) together with the uniform augmented-Lagrangian
boundedness condition `∃ M₀, ∀ k, L_{ρ_k}(x^k, \hat{μ}^k, \hat{ω}^k) ≤ M₀` repairing Step 2's
`"appropriate minimizer"` requirement (see `augLag_theorem51_printed_counterexample`), multiplier
updates `(μSeq, ωSeq)`, and `ℓ_∞` penalty parameter updates (`main.tex:1272`, where `ρSeq 1`
captures `‖v^0‖ := +∞` at `main.tex:1256`). -/
def IsAugLagAKKT2Seq (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (μHatSeq μSeq : ℕ → EuclideanSpace ℝ (Fin p))
    (ωHatSeq ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (ρSeq εSeq : ℕ → ℝ) (γ τ : ℝ) : Prop :=
  1 < γ ∧ 0 < ρSeq 0 ∧ τ ∈ Set.Ioo (0 : ℝ) 1 ∧
  (∀ k, 0 ≤ εSeq k) ∧ Tendsto εSeq atTop (𝓝 0) ∧
  (∀ k i, ωHatSeq k i ∈ euclideanLorentz (d i)) ∧
  (∃ C : ℝ, ∀ k, ‖μHatSeq k‖ ≤ C ∧ ∀ i, ‖ωHatSeq k i‖ ≤ C) ∧
  (∃ M₀ : ℝ, ∀ k, P.augLagrangian (ρSeq k) (xSeq k) (μHatSeq k) (ωHatSeq k) ≤ M₀) ∧
  (∀ k, ‖P.augLagrangianGrad (ρSeq k) (xSeq k) (μHatSeq k) (ωHatSeq k)‖ ≤ εSeq k) ∧
  (∀ k (dVec : EuclideanSpace ℝ (Fin n)), 0 ≤ dVec.ofLp ⬝ᵥ
    ((P.augLagrangianApproxHessian (ρSeq k) (xSeq k) (μHatSeq k) (ωHatSeq k) +
      εSeq k • 1) *ᵥ dVec.ofLp)) ∧
  (∀ k, μSeq k = ρSeq k • P.eqCon (xSeq k) - μHatSeq k) ∧
  (∀ k i, ωSeq k i = (euclideanLorentz (d i)).proj (ωHatSeq k i - ρSeq k • P.socCon i (xSeq k))) ∧
  (∀ k ≥ 1, ρSeq (k + 1) =
    if P.augLagFeasMeasure (ρSeq k) (xSeq k) (ωHatSeq k) ≤
        τ * P.augLagFeasMeasure (ρSeq (k - 1)) (xSeq (k - 1)) (ωHatSeq (k - 1)) then
      ρSeq k
    else γ * ρSeq k) ∧
  (ρSeq 1 = ρSeq 0 ∨ ρSeq 1 = γ * ρSeq 0)

/-- Definitional unfolding of `SocpProblem.IsAugLagAKKT2Seq`. -/
theorem isAugLagAKKT2Seq_def (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (μHatSeq μSeq : ℕ → EuclideanSpace ℝ (Fin p))
    (ωHatSeq ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (ρSeq εSeq : ℕ → ℝ) (γ τ : ℝ) :
    P.IsAugLagAKKT2Seq xSeq μHatSeq μSeq ωHatSeq ωSeq ρSeq εSeq γ τ =
      (1 < γ ∧ 0 < ρSeq 0 ∧ τ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ k, 0 ≤ εSeq k) ∧ Tendsto εSeq atTop (𝓝 0) ∧
      (∀ k i, ωHatSeq k i ∈ euclideanLorentz (d i)) ∧
      (∃ C : ℝ, ∀ k, ‖μHatSeq k‖ ≤ C ∧ ∀ i, ‖ωHatSeq k i‖ ≤ C) ∧
      (∃ M₀ : ℝ, ∀ k, P.augLagrangian (ρSeq k) (xSeq k) (μHatSeq k) (ωHatSeq k) ≤ M₀) ∧
      (∀ k, ‖P.augLagrangianGrad (ρSeq k) (xSeq k) (μHatSeq k) (ωHatSeq k)‖ ≤ εSeq k) ∧
      (∀ k (dVec : EuclideanSpace ℝ (Fin n)), 0 ≤ dVec.ofLp ⬝ᵥ
        ((P.augLagrangianApproxHessian (ρSeq k) (xSeq k) (μHatSeq k) (ωHatSeq k) +
          εSeq k • 1) *ᵥ dVec.ofLp)) ∧
      (∀ k, μSeq k = ρSeq k • P.eqCon (xSeq k) - μHatSeq k) ∧
      (∀ k i, ωSeq k i =
        (euclideanLorentz (d i)).proj (ωHatSeq k i - ρSeq k • P.socCon i (xSeq k))) ∧
      (∀ k ≥ 1, ρSeq (k + 1) =
        if P.augLagFeasMeasure (ρSeq k) (xSeq k) (ωHatSeq k) ≤
            τ * P.augLagFeasMeasure (ρSeq (k - 1)) (xSeq (k - 1)) (ωHatSeq (k - 1)) then
          ρSeq k
        else γ * ρSeq k) ∧
      (ρSeq 1 = ρSeq 0 ∨ ρSeq 1 = γ * ρSeq 0)) := rfl

@[simp, grind =] theorem isAugLagAKKT2Seq_iff (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (μHatSeq μSeq : ℕ → EuclideanSpace ℝ (Fin p))
    (ωHatSeq ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    (ρSeq εSeq : ℕ → ℝ) (γ τ : ℝ) :
    P.IsAugLagAKKT2Seq xSeq μHatSeq μSeq ωHatSeq ωSeq ρSeq εSeq γ τ ↔
      (1 < γ ∧ 0 < ρSeq 0 ∧ τ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ k, 0 ≤ εSeq k) ∧ Tendsto εSeq atTop (𝓝 0) ∧
      (∀ k i, ωHatSeq k i ∈ euclideanLorentz (d i)) ∧
      (∃ C : ℝ, ∀ k, ‖μHatSeq k‖ ≤ C ∧ ∀ i, ‖ωHatSeq k i‖ ≤ C) ∧
      (∃ M₀ : ℝ, ∀ k, P.augLagrangian (ρSeq k) (xSeq k) (μHatSeq k) (ωHatSeq k) ≤ M₀) ∧
      (∀ k, ‖P.augLagrangianGrad (ρSeq k) (xSeq k) (μHatSeq k) (ωHatSeq k)‖ ≤ εSeq k) ∧
      (∀ k (dVec : EuclideanSpace ℝ (Fin n)), 0 ≤ dVec.ofLp ⬝ᵥ
        ((P.augLagrangianApproxHessian (ρSeq k) (xSeq k) (μHatSeq k) (ωHatSeq k) +
          εSeq k • 1) *ᵥ dVec.ofLp)) ∧
      (∀ k, μSeq k = ρSeq k • P.eqCon (xSeq k) - μHatSeq k) ∧
      (∀ k i, ωSeq k i =
        (euclideanLorentz (d i)).proj (ωHatSeq k i - ρSeq k • P.socCon i (xSeq k))) ∧
      (∀ k ≥ 1, ρSeq (k + 1) =
        if P.augLagFeasMeasure (ρSeq k) (xSeq k) (ωHatSeq k) ≤
            τ * P.augLagFeasMeasure (ρSeq (k - 1)) (xSeq (k - 1)) (ωHatSeq (k - 1)) then
          ρSeq k
        else γ * ρSeq k) ∧
      (ρSeq 1 = ρSeq 0 ∨ ρSeq 1 = γ * ρSeq 0)) := Iff.rfl

end AlgorithmDefs

/-! ### 3. Global Convergence to AKKT2 Points (`main.tex:1279-1315`) -/

section ConvergenceProofs

variable {n p r : ℕ} {d : Fin r → ℕ}

private lemma exists_strictMono_nat_rec {R : ℕ → ℕ → Prop}
    (hstep : ∀ N m : ℕ, ∃ k : ℕ, N < k ∧ R m k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, R m (φ m) := by
  choose step hgt hR using hstep
  refine ⟨Nat.rec (step 0 0) (fun m prev ↦ step prev (m + 1)),
    strictMono_nat_of_lt_succ fun m ↦ hgt _ (m + 1), fun m ↦ ?_⟩
  cases m with | zero => exact hR 0 0 | succ m => exact hR _ (m + 1)

private lemma IsAugLagAKKT2Seq.pos_and_le_succ {P : SocpProblem n p r d}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {μHatSeq μSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {ωHatSeq ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    {ρSeq εSeq : ℕ → ℝ} {γ τ : ℝ}
    (h : P.IsAugLagAKKT2Seq xSeq μHatSeq μSeq ωHatSeq ωSeq ρSeq εSeq γ τ) :
    (∀ k, 0 < ρSeq k) ∧ (∀ k, ρSeq k ≤ ρSeq (k + 1)) := by
  obtain ⟨hγ, hρ0, _, _, _, _, _, _, _, _, _, _, hupd, hinit⟩ := h
  have hstep : ∀ k, 0 < ρSeq k → 0 < ρSeq (k + 1) ∧ ρSeq k ≤ ρSeq (k + 1) := fun k hk ↦ by
    cases k with
    | zero =>
      rcases hinit with h1 | h1
      · rw [h1]; exact ⟨hk, le_rfl⟩
      · rw [h1]; exact ⟨mul_pos (by linarith) hk, le_mul_of_one_le_left hk.le hγ.le⟩
    | succ k =>
      rw [hupd (k + 1) (by omega)]
      split_ifs
      · exact ⟨hk, le_rfl⟩
      · exact ⟨mul_pos (by linarith) hk, le_mul_of_one_le_left hk.le hγ.le⟩
  have hpos : ∀ k, 0 < ρSeq k := fun k ↦ by
    induction k with
    | zero => exact hρ0
    | succ k ih => exact (hstep k ih).1
  exact ⟨hpos, fun k ↦ (hstep k (hpos k)).2⟩

private lemma monotone_penalty {P : SocpProblem n p r d}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {μHatSeq μSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {ωHatSeq ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    {ρSeq εSeq : ℕ → ℝ} {γ τ : ℝ}
    (h : P.IsAugLagAKKT2Seq xSeq μHatSeq μSeq ωHatSeq ωSeq ρSeq εSeq γ τ) :
    Monotone ρSeq :=
  monotone_nat_of_le_succ (IsAugLagAKKT2Seq.pos_and_le_succ h).2

private lemma tendsto_lagrangianGrad {P : SocpProblem n p r d} (hP : P.IsC2)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {μHatSeq μSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {ωHatSeq ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    {ρSeq εSeq : ℕ → ℝ} {γ τ : ℝ}
    (h : P.IsAugLagAKKT2Seq xSeq μHatSeq μSeq ωHatSeq ωSeq ρSeq εSeq γ τ) :
    Tendsto (fun k ↦ P.lagrangianGrad (xSeq k) (μSeq k) (ωSeq k)) atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, hε_lim, _, _, _, hgrad, _, hμ, hω, _, _⟩ := h
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ ?_) hε_lim)
  have heq : P.lagrangianGrad (xSeq k) (μSeq k) (ωSeq k) =
      P.augLagrangianGrad (ρSeq k) (xSeq k) (μHatSeq k) (ωHatSeq k) := by
    rw [P.augLagrangianGrad_eq_lagrangianGrad hP, ← hμ k]
    exact congrArg _ (funext fun i ↦ hω k i)
  rw [heq]
  exact hgrad k

private lemma eventually_penalty_eq_of_bddAbove {P : SocpProblem n p r d}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {μHatSeq μSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {ωHatSeq ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    {ρSeq εSeq : ℕ → ℝ} {γ τ : ℝ}
    (h : P.IsAugLagAKKT2Seq xSeq μHatSeq μSeq ωHatSeq ωSeq ρSeq εSeq γ τ)
    (hbdd : BddAbove (Set.range ρSeq)) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, ρSeq (k + 1) = ρSeq k := by
  obtain ⟨R, hR⟩ := hbdd
  have hmono := monotone_penalty h
  obtain ⟨hγ, hρ0, _, _, _, _, _, _, _, _, _, _, hupd, _⟩ := h
  by_contra hnot
  push Not at hnot
  obtain ⟨ψ, hψm, hψ⟩ := exists_strictMono_nat_rec (R := fun _ k ↦ 1 ≤ k ∧ ρSeq (k + 1) ≠ ρSeq k)
    fun N _ ↦ by
      obtain ⟨k, hkN, hkne⟩ := hnot (N + 1) (by omega)
      exact ⟨k, by omega, ⟨by omega, hkne⟩⟩
  have hpow : ∀ m : ℕ, γ ^ m * ρSeq 0 ≤ ρSeq (ψ m + 1) := fun m ↦ by
    induction m with
    | zero =>
      rw [pow_zero, one_mul]
      exact hmono (Nat.zero_le _)
    | succ m ih =>
      have hlt : ψ m < ψ (m + 1) := hψm (Nat.lt_succ_self m)
      have hle1 : ρSeq (ψ m + 1) ≤ ρSeq (ψ (m + 1)) := hmono (by omega)
      have hstep := hupd (ψ (m + 1)) (hψ (m + 1)).1
      split_ifs at hstep with hcond
      · exact absurd hstep (hψ (m + 1)).2
      · rw [hstep, pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih.trans hle1) (by linarith)
  have hlim : Tendsto (fun m : ℕ ↦ γ ^ m * ρSeq 0) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hγ).atTop_mul_const hρ0
  obtain ⟨m, hm⟩ := (tendsto_atTop.mp hlim (R + 1)).exists
  have hleR : ρSeq (ψ m + 1) ≤ R := hR ⟨ψ m + 1, rfl⟩
  linarith [hpow m]

private lemma tendsto_augLagFeasMeasure_of_bddAbove {P : SocpProblem n p r d}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {μHatSeq μSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {ωHatSeq ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    {ρSeq εSeq : ℕ → ℝ} {γ τ : ℝ}
    (h : P.IsAugLagAKKT2Seq xSeq μHatSeq μSeq ωHatSeq ωSeq ρSeq εSeq γ τ)
    (hbdd : BddAbove (Set.range ρSeq)) :
    Tendsto (fun k ↦ P.augLagFeasMeasure (ρSeq k) (xSeq k) (ωHatSeq k)) atTop (𝓝 0) := by
  obtain ⟨K, hK1, hconst⟩ := eventually_penalty_eq_of_bddAbove h hbdd
  obtain ⟨hρ_pos, _⟩ := IsAugLagAKKT2Seq.pos_and_le_succ h
  obtain ⟨hγ, _, hτ, _, _, _, _, _, _, _, _, _, hupd, _⟩ := h
  let F : ℕ → ℝ := fun k ↦ P.augLagFeasMeasure (ρSeq k) (xSeq k) (ωHatSeq k)
  have hdec : ∀ k ≥ K, F k ≤ τ * F (k - 1) := fun k hk ↦ by
    have heq := hconst k hk
    rw [hupd k (by omega)] at heq
    split_ifs at heq with hcond
    · exact hcond
    · exfalso
      have hne : γ * ρSeq k ≠ ρSeq k :=
        ne_of_gt (lt_mul_of_one_lt_left (hρ_pos k) hγ)
      exact hne heq
  have hpow : ∀ m : ℕ, F (K + m) ≤ τ ^ m * F K := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := hdec (K + m + 1) (by omega)
      have hsub : K + m + 1 - 1 = K + m := by omega
      rw [hsub] at h1
      calc F (K + m + 1) ≤ τ * F (K + m) := h1
        _ ≤ τ * (τ ^ m * F K) := mul_le_mul_of_nonneg_left ih hτ.1.le
        _ = τ ^ (m + 1) * F K := by rw [pow_succ', mul_assoc]
  have hshift : Tendsto (fun m : ℕ ↦ F (K + m)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ P.augLagFeasMeasure_nonneg _ _ _) hpow
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hτ.1.le hτ.2).mul_const (F K) |>.trans (by simp))
  exact (tendsto_add_atTop_iff_nat K).mp (hshift.congr fun m ↦ by dsimp [F]; rw [Nat.add_comm])

private lemma isFeasible_of_not_bddAbove {P : SocpProblem n p r d} (hP : P.IsC2)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {μHatSeq μSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {ωHatSeq ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    {ρSeq εSeq : ℕ → ℝ} {γ τ : ℝ}
    (h : P.IsAugLagAKKT2Seq xSeq μHatSeq μSeq ωHatSeq ωSeq ρSeq εSeq γ τ)
    (hunbdd : ¬ BddAbove (Set.range ρSeq))
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hx : Tendsto (xSeq ∘ φ) atTop (𝓝 xStar)) :
    P.IsFeasible xStar := by
  obtain ⟨hρ_pos, _⟩ := IsAugLagAKKT2Seq.pos_and_le_succ h
  have hmono := monotone_penalty h
  obtain ⟨_, _, _, _, _, _, ⟨C, hC⟩, ⟨M₀, hM₀⟩, _, _, _, _, _, _⟩ := h
  have hρ_lim : Tendsto ρSeq atTop atTop :=
    tendsto_atTop_atTop_of_monotone hmono fun b ↦ by
      by_contra hnot; push Not at hnot
      exact hunbdd ⟨b, fun _ ⟨k, hk⟩ ↦ hk ▸ (hnot k).le⟩
  have hρφ_lim : Tendsto (ρSeq ∘ φ) atTop atTop := hρ_lim.comp hφ.tendsto_atTop
  have hobj_lim : Tendsto (fun m ↦ P.obj (xSeq (φ m))) atTop (𝓝 (P.obj xStar)) :=
    (hP.continuous_obj.tendsto xStar).comp hx
  obtain ⟨B, hB⟩ := bddBelow_iff_subset_Ici.mp hobj_lim.bddBelow_range
  have hC_nn : 0 ≤ C := (norm_nonneg (μHatSeq 0)).trans (hC 0).1
  have hbound : ∀ m : ℕ,
      ‖(ρSeq (φ m))⁻¹ • μHatSeq (φ m) - P.eqCon (xSeq (φ m))‖ ^ 2 +
        ∑ i : Fin r, ‖(euclideanLorentz (d i)).proj
          ((ρSeq (φ m))⁻¹ • ωHatSeq (φ m) i - P.socCon i (xSeq (φ m)))‖ ^ 2 ≤
      (2 * (M₀ - B)) / ρSeq (φ m) + ((r : ℝ) * C ^ 2) / (ρSeq (φ m)) ^ 2 := fun m ↦ by
    set ρ := ρSeq (φ m)
    have hρ : 0 < ρ := hρ_pos (φ m)
    have hL := hM₀ (φ m)
    rw [augLagrangian_apply] at hL
    have hB_le : B ≤ P.obj (xSeq (φ m)) := hB ⟨m, rfl⟩
    have hsum_ω : ∑ i : Fin r, ‖ωHatSeq (φ m) i‖ ^ 2 ≤ (r : ℝ) * C ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) ((hC (φ m)).2 i) 2).trans_eq (by simp)
    have hmul : ‖μHatSeq (φ m) - ρ • P.eqCon (xSeq (φ m))‖ ^ 2 +
        ∑ i : Fin r, ‖(euclideanLorentz (d i)).proj
          (ωHatSeq (φ m) i - ρ • P.socCon i (xSeq (φ m)))‖ ^ 2 ≤
        2 * ρ * (M₀ - B) + (r : ℝ) * C ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr hL) (by positivity : 0 ≤ 2 * ρ)
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul, Finset.sum_sub_distrib] at h1
      nlinarith
    have hscale1 : ‖ρ⁻¹ • μHatSeq (φ m) - P.eqCon (xSeq (φ m))‖ ^ 2 =
        ‖μHatSeq (φ m) - ρ • P.eqCon (xSeq (φ m))‖ ^ 2 / ρ ^ 2 := by
      have hv : ρ⁻¹ • μHatSeq (φ m) - P.eqCon (xSeq (φ m)) =
          ρ⁻¹ • (μHatSeq (φ m) - ρ • P.eqCon (xSeq (φ m))) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
      rw [hv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), mul_pow, inv_pow,
        div_eq_mul_inv, mul_comm]
    have hscale2 : ∀ i : Fin r, ‖(euclideanLorentz (d i)).proj
        (ρ⁻¹ • ωHatSeq (φ m) i - P.socCon i (xSeq (φ m)))‖ ^ 2 =
        ‖(euclideanLorentz (d i)).proj
          (ωHatSeq (φ m) i - ρ • P.socCon i (xSeq (φ m)))‖ ^ 2 / ρ ^ 2 := fun i ↦ by
      have hv : ρ⁻¹ • ωHatSeq (φ m) i - P.socCon i (xSeq (φ m)) =
          ρ⁻¹ • (ωHatSeq (φ m) i - ρ • P.socCon i (xSeq (φ m))) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
      rw [hv, (euclideanLorentz (d i)).proj_smul_of_nonneg (inv_nonneg.mpr hρ.le), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), mul_pow, inv_pow, div_eq_mul_inv, mul_comm]
    simp_rw [hscale1, hscale2, ← Finset.sum_div, ← add_div]
    calc (‖μHatSeq (φ m) - ρ • P.eqCon (xSeq (φ m))‖ ^ 2 +
            ∑ i : Fin r, ‖(euclideanLorentz (d i)).proj
              (ωHatSeq (φ m) i - ρ • P.socCon i (xSeq (φ m)))‖ ^ 2) / ρ ^ 2
        ≤ (2 * ρ * (M₀ - B) + (r : ℝ) * C ^ 2) / ρ ^ 2 :=
          div_le_div_of_nonneg_right hmul (sq_nonneg ρ)
      _ = (2 * (M₀ - B)) / ρ + ((r : ℝ) * C ^ 2) / ρ ^ 2 := by field_simp [hρ.ne']
  have h_rhs_lim : Tendsto (fun m ↦
      (2 * (M₀ - B)) / ρSeq (φ m) + ((r : ℝ) * C ^ 2) / (ρSeq (φ m)) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop hρφ_lim).add
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num) |>.comp hρφ_lim))
  have h_sum_lim : Tendsto (fun m ↦
      ‖(ρSeq (φ m))⁻¹ • μHatSeq (φ m) - P.eqCon (xSeq (φ m))‖ ^ 2 +
        ∑ i : Fin r, ‖(euclideanLorentz (d i)).proj
          ((ρSeq (φ m))⁻¹ • ωHatSeq (φ m) i - P.socCon i (xSeq (φ m)))‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      hbound h_rhs_lim
  have hμ_inv_lim : Tendsto (fun m ↦ (ρSeq (φ m))⁻¹ • μHatSeq (φ m)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) (tendsto_const_nhds.div_atTop hρφ_lim : Tendsto (fun m ↦ C / ρSeq (φ m)) _ _))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hρ_pos (φ m)).le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hC (φ m)).1 (hρ_pos (φ m)).le
  refine ⟨?_, fun i ↦ ?_⟩
  · have hdiff_sq : Tendsto (fun m ↦
        ‖(ρSeq (φ m))⁻¹ • μHatSeq (φ m) - P.eqCon (xSeq (φ m))‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun m ↦ le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) h_sum_lim
    have hdiff : Tendsto (fun m ↦
        (ρSeq (φ m))⁻¹ • μHatSeq (φ m) - P.eqCon (xSeq (φ m))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| by
        simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
          (Real.continuous_sqrt.tendsto 0).comp hdiff_sq
    have heq_lim := (hP.continuous_eqCon.tendsto xStar).comp hx
    have h0 := hμ_inv_lim.sub hdiff
    simp only [sub_sub_cancel, zero_sub, neg_zero] at h0
    exact tendsto_nhds_unique heq_lim h0
  · have hproj_sq : Tendsto (fun m ↦ ‖(euclideanLorentz (d i)).proj
        ((ρSeq (φ m))⁻¹ • ωHatSeq (φ m) i - P.socCon i (xSeq (φ m)))‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun m ↦ (Finset.single_le_sum
        (f := fun j : Fin r ↦ ‖(euclideanLorentz (d j)).proj
          ((ρSeq (φ m))⁻¹ • ωHatSeq (φ m) j - P.socCon j (xSeq (φ m)))‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _)))
        h_sum_lim
    have hω_inv_lim : Tendsto (fun m ↦ (ρSeq (φ m))⁻¹ • ωHatSeq (φ m) i) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun m ↦ ?_) (tendsto_const_nhds.div_atTop hρφ_lim : Tendsto (fun m ↦ C / ρSeq (φ m)) _ _))
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hρ_pos (φ m)).le), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right ((hC (φ m)).2 i) (hρ_pos (φ m)).le
    have harg_lim : Tendsto (fun m ↦
        (ρSeq (φ m))⁻¹ • ωHatSeq (φ m) i - P.socCon i (xSeq (φ m))) atTop
        (𝓝 (-(P.socCon i xStar))) := by
      simpa using hω_inv_lim.sub ((hP.continuous_socCon i).tendsto xStar |>.comp hx)
    have hproj_lim : Tendsto (fun m ↦ ‖(euclideanLorentz (d i)).proj
        ((ρSeq (φ m))⁻¹ • ωHatSeq (φ m) i - P.socCon i (xSeq (φ m)))‖ ^ 2) atTop
        (𝓝 (‖(euclideanLorentz (d i)).proj (-(P.socCon i xStar))‖ ^ 2)) :=
      (((continuous_norm.comp
        (euclideanLorentz (d i)).lipschitzWith_one_proj.continuous).pow 2).tendsto _).comp harg_lim
    have hnorm0 : ‖(euclideanLorentz (d i)).proj (-(P.socCon i xStar))‖ = 0 :=
      sq_eq_zero_iff.mp (tendsto_nhds_unique hproj_lim hproj_sq)
    have hpol := (euclideanLorentz (d i)).proj_eq_zero_iff.mp (norm_eq_zero.mp hnorm0)
    rw [ProperCone.mem_polar_iff_neg_mem_innerDual,
      (isSelfDual_euclideanLorentz (d i)).innerDual_eq, neg_neg] at hpol
    exact hpol

private lemma isFeasible_of_bddAbove {P : SocpProblem n p r d} (hP : P.IsC2)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {μHatSeq μSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {ωHatSeq ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    {ρSeq εSeq : ℕ → ℝ} {γ τ : ℝ}
    (h : P.IsAugLagAKKT2Seq xSeq μHatSeq μSeq ωHatSeq ωSeq ρSeq εSeq γ τ)
    (hbdd : BddAbove (Set.range ρSeq))
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hx : Tendsto (xSeq ∘ φ) atTop (𝓝 xStar)) :
    P.IsFeasible xStar := by
  have hF_lim := (tendsto_augLagFeasMeasure_of_bddAbove h hbdd).comp hφ.tendsto_atTop
  refine ⟨?_, fun i ↦ ?_⟩
  · have hnorm_lim : Tendsto (fun m ↦ ‖P.eqCon (xSeq (φ m))‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ P.norm_eqCon_le_augLagFeasMeasure _ _ _)
        (by simpa only [Function.comp_apply, mul_zero] using hF_lim.const_mul (Real.sqrt p))
    exact tendsto_nhds_unique ((hP.continuous_eqCon.tendsto xStar).comp hx)
      (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim)
  · have hv_norm_lim : Tendsto (fun m ↦
        ‖P.augLagConicResidual (ρSeq (φ m)) (xSeq (φ m)) (ωHatSeq (φ m)) i‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun m ↦ P.norm_augLagConicResidual_le_augLagFeasMeasure _ _ _ i)
        (by simpa only [Function.comp_apply, mul_zero] using hF_lim.const_mul (Real.sqrt (d i + 1)))
    have hv_lim : Tendsto (fun m ↦
        P.augLagConicResidual (ρSeq (φ m)) (xSeq (φ m)) (ωHatSeq (φ m)) i) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hv_norm_lim
    have hmem : ∀ m : ℕ, P.socCon i (xSeq (φ m)) +
        P.augLagConicResidual (ρSeq (φ m)) (xSeq (φ m)) (ωHatSeq (φ m)) i ∈
          (euclideanLorentz (d i) : Set _) := fun m ↦ by
      have heq : P.socCon i (xSeq (φ m)) +
          P.augLagConicResidual (ρSeq (φ m)) (xSeq (φ m)) (ωHatSeq (φ m)) i =
          (euclideanLorentz (d i)).proj
            (-((ρSeq (φ m))⁻¹ • ωHatSeq (φ m) i - P.socCon i (xSeq (φ m)))) := by
        rw [augLagConicResidual_apply,
          ProperCone.proj_neg_eq_proj_sub_self (isSelfDual_euclideanLorentz (d i))]
        abel
      rw [heq]
      exact (euclideanLorentz (d i)).proj_mem _
    have hsum_lim : Tendsto (fun m ↦ P.socCon i (xSeq (φ m)) +
        P.augLagConicResidual (ρSeq (φ m)) (xSeq (φ m)) (ωHatSeq (φ m)) i) atTop
        (𝓝 (P.socCon i xStar)) := by
      simpa using ((hP.continuous_socCon i).tendsto xStar |>.comp hx).add hv_lim
    exact (euclideanLorentz (d i)).isClosed.mem_of_tendsto hsum_lim (Eventually.of_forall hmem)

/-- Every accumulation point of a sequence generated by Algorithm 1 is feasible
(`main.tex:1284, 1314`). -/
theorem IsAugLagAKKT2Seq.isFeasible_of_accumulationPoint {P : SocpProblem n p r d} (hP : P.IsC2)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {μHatSeq μSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {ωHatSeq ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    {ρSeq εSeq : ℕ → ℝ} {γ τ : ℝ}
    (h : P.IsAugLagAKKT2Seq xSeq μHatSeq μSeq ωHatSeq ωSeq ρSeq εSeq γ τ)
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hx : Tendsto (xSeq ∘ φ) atTop (𝓝 xStar)) :
    P.IsFeasible xStar := by
  by_cases hbdd : BddAbove (Set.range ρSeq)
  · exact isFeasible_of_bddAbove hP h hbdd hφ hx
  · exact isFeasible_of_not_bddAbove hP h hbdd hφ hx

private lemma bdPos_branch_complementarity {m : ℕ}
    {u : EuclideanSpace ℝ (Fin (m + 1))}
    (hext : ¬ ‖WithLp.toLp 2 (socTail u.ofLp)‖ ≤ u 0 ∧
      ¬ ‖WithLp.toLp 2 (socTail u.ofLp)‖ ≤ -u 0) :
    let ω := (euclideanLorentz m).proj u
    ω ∈ (euclideanLorentz m).boundaryPos ∧
      ‖WithLp.toLp 2 (socTail ω.ofLp)‖⁻¹ • WithLp.toLp 2 (socTail ω.ofLp) =
        ‖WithLp.toLp 2 (socTail u.ofLp)‖⁻¹ • WithLp.toLp 2 (socTail u.ofLp) := by
  intro ω
  dsimp only [ω]
  rw [euclideanLorentz_proj_eq u,
    ite_eq_right_iff.mpr fun h ↦ absurd h hext.1,
    ite_eq_right_iff.mpr fun h ↦ absurd (by linarith : ‖WithLp.toLp 2 (socTail u.ofLp)‖ ≤ -u 0)
      hext.2]
  set ru := ‖WithLp.toLp 2 (socTail u.ofLp)‖
  set α : ℝ := (u 0 + ru) / 2
  have hru : 0 < ru := by linarith [not_le.mp hext.1, not_le.mp hext.2]
  have hα : 0 < α := half_pos (by linarith [not_le.mp hext.2])
  set unit := ru⁻¹ • WithLp.toLp 2 (socTail u.ofLp)
  have hunit : ‖unit‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hru.le), inv_mul_cancel₀ hru.ne']
  set w := α • socCoordEquiv m (WithLp.toLp 2 (1, unit))
  have hw_tail : WithLp.toLp 2 (socTail w.ofLp) = α • unit := by
    ext j; simp [w, socTail_apply]
  have hw_norm : ‖WithLp.toLp 2 (socTail w.ofLp)‖ = α := by
    rw [hw_tail, norm_smul, Real.norm_of_nonneg hα.le, hunit, mul_one]
  have hw0 : w 0 = α := by simp [w]
  refine ⟨?_, ?_⟩
  · rw [mem_boundaryPos_euclideanLorentz_iff, hw_norm, hw0]
    refine ⟨rfl, fun h0 ↦ hα.ne' ?_⟩
    have h00 : w 0 = 0 := by rw [h0]; rfl
    rwa [hw0] at h00
  · rw [hw_norm, hw_tail, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]

private lemma isAKKTComplementarityAt_of_not_bddAbove {P : SocpProblem n p r d}
    (hP : P.IsC2) {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {μHatSeq μSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {ωHatSeq ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    {ρSeq εSeq : ℕ → ℝ} {γ τ : ℝ}
    (h : P.IsAugLagAKKT2Seq xSeq μHatSeq μSeq ωHatSeq ωSeq ρSeq εSeq γ τ)
    (hunbdd : ¬ BddAbove (Set.range ρSeq))
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hx : Tendsto (xSeq ∘ φ) atTop (𝓝 xStar)) :
    P.IsAKKTComplementarityAt xStar (ωSeq ∘ φ) := by
  obtain ⟨hρ_pos, _⟩ := IsAugLagAKKT2Seq.pos_and_le_succ h
  have hmono := monotone_penalty h
  obtain ⟨_, _, _, _, _, _, ⟨C, hC⟩, _, _, _, _, hω, _, _⟩ := h
  have hC_nn : 0 ≤ C := (norm_nonneg (μHatSeq 0)).trans (hC 0).1
  have hρ_lim : Tendsto ρSeq atTop atTop :=
    tendsto_atTop_atTop_of_monotone hmono fun b ↦ by
      by_contra hnot; push Not at hnot
      exact hunbdd ⟨b, fun _ ⟨k, hk⟩ ↦ hk ▸ (hnot k).le⟩
  have hρφ_lim : Tendsto (ρSeq ∘ φ) atTop atTop := hρ_lim.comp hφ.tendsto_atTop
  refine ⟨fun i hiI ↦ ?_, fun i hiB ε hε ↦ ?_⟩
  · have hint := mem_interior_euclideanLorentz_iff.mp hiI
    set η : ℝ := (P.socCon i xStar 0 - ‖WithLp.toLp 2 (socTail (P.socCon i xStar).ofLp)‖) / 2
    have hη : 0 < η := half_pos (sub_pos.mpr hint)
    have hdiff_lim : Tendsto (fun m ↦ P.socCon i (xSeq (φ m)) 0 -
        ‖WithLp.toLp 2 (socTail (P.socCon i (xSeq (φ m))).ofLp)‖) atTop
        (𝓝 (P.socCon i xStar 0 - ‖WithLp.toLp 2 (socTail (P.socCon i xStar).ofLp)‖)) := by
      have hg := ((hP.continuous_socCon i).tendsto xStar).comp hx
      exact (((PiLp.continuous_apply 2 _ 0).tendsto _).comp hg).sub
        (((continuous_norm.comp continuous_toLp_socTail).tendsto _).comp hg)
    have hev_gap : ∀ᶠ m in atTop, η ≤ P.socCon i (xSeq (φ m)) 0 -
        ‖WithLp.toLp 2 (socTail (P.socCon i (xSeq (φ m))).ofLp)‖ :=
      hdiff_lim.eventually (le_mem_nhds (half_lt_self (sub_pos.mpr hint)))
    have hev_ρ : ∀ᶠ m in atTop, 2 * C / η ≤ ρSeq (φ m) :=
      hρφ_lim.eventually (eventually_ge_atTop _)
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [hev_gap, hev_ρ] with m hgap hρm
    dsimp only [Function.comp_apply]
    rw [hω (φ m) i, proj_eq_zero_iff, mem_polar_euclideanLorentz_iff]
    set u := ωHatSeq (φ m) i - ρSeq (φ m) • P.socCon i (xSeq (φ m))
    have htail_u : WithLp.toLp 2 (socTail u.ofLp) =
        WithLp.toLp 2 (socTail (ωHatSeq (φ m) i).ofLp) -
          ρSeq (φ m) • WithLp.toLp 2 (socTail (P.socCon i (xSeq (φ m))).ofLp) := by
      ext j; simp [u, socTail_apply]
    have htail_ω : ‖WithLp.toLp 2 (socTail (ωHatSeq (φ m) i).ofLp)‖ ≤ C := by
      set tω := WithLp.toLp 2 (socTail (ωHatSeq (φ m) i).ofLp)
      have h1 : ‖tω‖ ^ 2 ≤ ‖ωHatSeq (φ m) i‖ ^ 2 := by
        rw [norm_sq_eq_head_sq_add_socTail_sq]
        linarith [sq_nonneg (ωHatSeq (φ m) i 0)]
      have habs := sq_le_sq.mp (h1.trans (pow_le_pow_left₀ (norm_nonneg _) ((hC (φ m)).2 i) 2))
      rwa [abs_of_nonneg (norm_nonneg tω), abs_of_nonneg hC_nn] at habs
    have hhead_ω : ωHatSeq (φ m) i 0 ≤ C := by
      have h1 := PiLp.norm_apply_le (ωHatSeq (φ m) i) 0
      rw [Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans (h1.trans ((hC (φ m)).2 i))
    have hρ_nn := (hρ_pos (φ m)).le
    have h1 : ‖WithLp.toLp 2 (socTail u.ofLp)‖ ≤
        C + ρSeq (φ m) * ‖WithLp.toLp 2 (socTail (P.socCon i (xSeq (φ m))).ofLp)‖ := by
      rw [htail_u]
      refine (norm_sub_le _ _).trans (add_le_add htail_ω ?_)
      rw [norm_smul, Real.norm_of_nonneg hρ_nn]
    have h2 : 2 * C ≤ ρSeq (φ m) * η := (div_le_iff₀ hη).mp hρm
    have h3 : ρSeq (φ m) * η ≤ ρSeq (φ m) * (P.socCon i (xSeq (φ m)) 0 -
        ‖WithLp.toLp 2 (socTail (P.socCon i (xSeq (φ m))).ofLp)‖) :=
      mul_le_mul_of_nonneg_left hgap hρ_nn
    have hu0 : -u 0 = ρSeq (φ m) * P.socCon i (xSeq (φ m)) 0 - ωHatSeq (φ m) i 0 := by
      simp [u]
    rw [hu0]
    linarith
  · obtain ⟨_, hg0_star, hr_star, _⟩ := P.pos_head_and_norm_tail_of_mem_bdPosActiveSet hiB
    have hω_inv_lim : Tendsto (fun m ↦ (ρSeq (φ m))⁻¹ • ωHatSeq (φ m) i) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun m ↦ ?_) (tendsto_const_nhds.div_atTop hρφ_lim : Tendsto (fun m ↦ C / ρSeq (φ m)) _ _))
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hρ_pos (φ m)).le), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right ((hC (φ m)).2 i) (hρ_pos (φ m)).le
    have hz_lim : Tendsto (fun m ↦
        (ρSeq (φ m))⁻¹ • ωHatSeq (φ m) i - P.socCon i (xSeq (φ m))) atTop
        (𝓝 (-(P.socCon i xStar))) := by
      simpa using hω_inv_lim.sub ((hP.continuous_socCon i).tendsto xStar |>.comp hx)
    have hdir_lim : Tendsto (fun m ↦
        ‖WithLp.toLp 2 (socTail
          ((ρSeq (φ m))⁻¹ • ωHatSeq (φ m) i - P.socCon i (xSeq (φ m))).ofLp)‖⁻¹ •
          WithLp.toLp 2 (socTail
            ((ρSeq (φ m))⁻¹ • ωHatSeq (φ m) i - P.socCon i (xSeq (φ m))).ofLp)) atTop
        (𝓝 (-(‖WithLp.toLp 2 (socTail (P.socCon i xStar).ofLp)‖⁻¹ •
          WithLp.toLp 2 (socTail (P.socCon i xStar).ofLp)))) := by
      have htail_lim := (continuous_toLp_socTail.tendsto _).comp hz_lim
      have hnorm_lim := (continuous_norm.tendsto _).comp htail_lim
      have hnorm_star : ‖WithLp.toLp 2 (socTail (-(P.socCon i xStar)).ofLp)‖ =
          ‖WithLp.toLp 2 (socTail (P.socCon i xStar).ofLp)‖ := by
        rw [toLp_socTail_neg, norm_neg]
      have hinv := hnorm_lim.inv₀ (by rw [hnorm_star]; exact hr_star.ne')
      have hsmul := hinv.smul htail_lim
      rw [hnorm_star, toLp_socTail_neg, smul_neg] at hsmul
      exact hsmul
    have hhead_lim : Tendsto (fun m ↦
        ((ρSeq (φ m))⁻¹ • ωHatSeq (φ m) i - P.socCon i (xSeq (φ m))) 0) atTop
        (𝓝 (-P.socCon i xStar 0)) :=
      ((PiLp.continuous_apply 2 _ 0).tendsto _).comp hz_lim
    filter_upwards [hhead_lim.eventually (gt_mem_nhds (neg_lt_zero.mpr hg0_star)),
      hdir_lim.eventually (Metric.ball_mem_nhds _ hε)] with m hm0 hdir
    dsimp only [Function.comp_apply]
    rw [hω (φ m) i]
    set u := ωHatSeq (φ m) i - ρSeq (φ m) • P.socCon i (xSeq (φ m))
    have hρm : 0 < ρSeq (φ m) := hρ_pos (φ m)
    have hz_eq : (ρSeq (φ m))⁻¹ • ωHatSeq (φ m) i - P.socCon i (xSeq (φ m)) =
        (ρSeq (φ m))⁻¹ • u := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hρm.ne', one_smul]
    have hu0_neg : u 0 < 0 := by
      rw [hz_eq, PiLp.smul_apply, smul_eq_mul] at hm0
      nlinarith [inv_pos.mpr hρm]
    have hnot1 : ¬ ‖WithLp.toLp 2 (socTail u.ofLp)‖ ≤ u 0 :=
      not_le.mpr (hu0_neg.trans_le (norm_nonneg _))
    by_cases h2 : ‖WithLp.toLp 2 (socTail u.ofLp)‖ ≤ -u 0
    · left
      rw [(euclideanLorentz (d i)).proj_eq_zero_iff.mpr (mem_polar_euclideanLorentz_iff.mpr h2),
        norm_zero]
      exact hε
    · right
      obtain ⟨hbd, hunit_eq⟩ := bdPos_branch_complementarity ⟨hnot1, h2⟩
      refine ⟨hbd, ?_⟩
      rw [hunit_eq]
      have hscale_unit : ‖WithLp.toLp 2 (socTail ((ρSeq (φ m))⁻¹ • u).ofLp)‖⁻¹ •
          WithLp.toLp 2 (socTail ((ρSeq (φ m))⁻¹ • u).ofLp) =
          ‖WithLp.toLp 2 (socTail u.ofLp)‖⁻¹ • WithLp.toLp 2 (socTail u.ofLp) := by
        have htu : WithLp.toLp 2 (socTail ((ρSeq (φ m))⁻¹ • u).ofLp) =
            (ρSeq (φ m))⁻¹ • WithLp.toLp 2 (socTail u.ofLp) := by
          ext j; simp [socTail_apply]
        rw [htu, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρm.le), mul_inv, smul_smul]
        congr 1
        field_simp [hρm.ne']
      rw [hz_eq, hscale_unit] at hdir
      simpa [Metric.mem_ball] using hdir

private lemma isAKKTComplementarityAt_of_bddAbove {P : SocpProblem n p r d}
    (hP : P.IsC2) {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {μHatSeq μSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {ωHatSeq ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    {ρSeq εSeq : ℕ → ℝ} {γ τ : ℝ}
    (h : P.IsAugLagAKKT2Seq xSeq μHatSeq μSeq ωHatSeq ωSeq ρSeq εSeq γ τ)
    (hbdd : BddAbove (Set.range ρSeq))
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hx : Tendsto (xSeq ∘ φ) atTop (𝓝 xStar)) :
    P.IsAKKTComplementarityAt xStar (ωSeq ∘ φ) := by
  have hF_lim := (tendsto_augLagFeasMeasure_of_bddAbove h hbdd).comp hφ.tendsto_atTop
  obtain ⟨hρ_pos, _⟩ := IsAugLagAKKT2Seq.pos_and_le_succ h
  obtain ⟨R, hR⟩ := hbdd
  obtain ⟨_, _, _, _, _, _, ⟨C, hC⟩, _, _, _, _, hω, _, _⟩ := h
  have hR_pos : 0 < R := (hρ_pos 0).trans_le (hR ⟨0, rfl⟩)
  have hC_nn : 0 ≤ C := (norm_nonneg (μHatSeq 0)).trans (hC 0).1
  have hv_norm_lim : ∀ i : Fin r, Tendsto (fun m ↦
      ‖P.augLagConicResidual (ρSeq (φ m)) (xSeq (φ m)) (ωHatSeq (φ m)) i‖) atTop (𝓝 0) :=
    fun i ↦ squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ P.norm_augLagConicResidual_le_augLagFeasMeasure _ _ _ i)
      (by simpa only [Function.comp_apply, mul_zero] using
        hF_lim.const_mul (Real.sqrt (d i + 1)))
  have hω_bdd : ∀ i : Fin r, ∃ Bω : ℝ, 0 ≤ Bω ∧ ∀ m : ℕ, ‖ωSeq (φ m) i‖ ≤ Bω := fun i ↦ by
    have hg_lim := ((hP.continuous_socCon i).tendsto xStar).comp hx
    obtain ⟨Bg, hBg⟩ := bddAbove_iff_subset_Iic.mp
      ((continuous_norm.tendsto _).comp hg_lim).bddAbove_range
    refine ⟨C + R * max Bg 0, by positivity, fun m ↦ ?_⟩
    rw [hω (φ m) i]
    have h0 : (euclideanLorentz (d i)).proj (0 : EuclideanSpace ℝ (Fin (d i + 1))) = 0 :=
      (euclideanLorentz (d i)).proj_eq_zero_iff.mpr ((euclideanLorentz (d i)).polar.zero_mem)
    have hlip := (euclideanLorentz (d i)).lipschitzWith_one_proj.dist_le_mul
      (ωHatSeq (φ m) i - ρSeq (φ m) • P.socCon i (xSeq (φ m))) 0
    rw [h0, dist_zero_right, dist_zero_right, NNReal.coe_one, one_mul] at hlip
    refine hlip.trans ((norm_sub_le _ _).trans (add_le_add ((hC (φ m)).2 i) ?_))
    rw [norm_smul, Real.norm_of_nonneg (hρ_pos (φ m)).le]
    exact mul_le_mul (hR ⟨φ m, rfl⟩) ((hBg ⟨m, rfl⟩).trans (le_max_left _ _))
      (norm_nonneg _) hR_pos.le
  have hinner_lim : ∀ i : Fin r,
      Tendsto (fun m ↦ ⟪P.socCon i (xSeq (φ m)), ωSeq (φ m) i⟫_ℝ) atTop (𝓝 0) := fun i ↦ by
    obtain ⟨Bω, _, hω_bdd_i⟩ := hω_bdd i
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) ((hv_norm_lim i).mul_const Bω |>.trans (by simp)))
    set ρ := ρSeq (φ m)
    have hρ : 0 < ρ := hρ_pos (φ m)
    set z := ρ⁻¹ • ωHatSeq (φ m) i - P.socCon i (xSeq (φ m))
    set p := (euclideanLorentz (d i)).proj z
    have hω_eq : ωSeq (φ m) i = ρ • p := by
      have hz : ωHatSeq (φ m) i - ρ • P.socCon i (xSeq (φ m)) = ρ • z := by
        dsimp [z]; rw [smul_sub, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
      rw [hω (φ m) i, hz, (euclideanLorentz (d i)).proj_smul_of_nonneg hρ.le]
    have hv_eq : P.augLagConicResidual ρ (xSeq (φ m)) (ωHatSeq (φ m)) i =
        p - ρ⁻¹ • ωHatSeq (φ m) i := rfl
    have horth := (euclideanLorentz (d i)).inner_sub_proj_self z
    have hzsub : z - p =
        -(P.socCon i (xSeq (φ m)) + P.augLagConicResidual ρ (xSeq (φ m)) (ωHatSeq (φ m)) i) := by
      rw [hv_eq]; dsimp [z, p]; abel
    rw [hzsub, inner_neg_left, inner_add_left] at horth
    have horth' : ⟪P.socCon i (xSeq (φ m)), p⟫_ℝ =
        -⟪P.augLagConicResidual ρ (xSeq (φ m)) (ωHatSeq (φ m)) i, p⟫_ℝ := by linarith
    have hinner_eq : ⟪P.socCon i (xSeq (φ m)), ωSeq (φ m) i⟫_ℝ =
        -⟪P.augLagConicResidual ρ (xSeq (φ m)) (ωHatSeq (φ m)) i, ωSeq (φ m) i⟫_ℝ := by
      rw [hω_eq, inner_smul_right, inner_smul_right, horth', mul_neg]
    rw [hinner_eq, Real.norm_eq_abs, abs_neg]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hω_bdd_i m) (norm_nonneg _))
  refine ⟨fun i hiI ↦ ?_, fun i hiB ε hε ↦ ?_⟩
  · have hint := mem_interior_euclideanLorentz_iff.mp hiI
    set η : ℝ := (P.socCon i xStar 0 - ‖WithLp.toLp 2 (socTail (P.socCon i xStar).ofLp)‖) / 2
    have hη : 0 < η := half_pos (sub_pos.mpr hint)
    have hdiff_lim : Tendsto (fun m ↦ P.socCon i (xSeq (φ m)) 0 -
        ‖WithLp.toLp 2 (socTail (P.socCon i (xSeq (φ m))).ofLp)‖) atTop
        (𝓝 (P.socCon i xStar 0 - ‖WithLp.toLp 2 (socTail (P.socCon i xStar).ofLp)‖)) := by
      have hg := ((hP.continuous_socCon i).tendsto xStar).comp hx
      exact (((PiLp.continuous_apply 2 _ 0).tendsto _).comp hg).sub
        (((continuous_norm.comp continuous_toLp_socTail).tendsto _).comp hg)
    have hev_gap : ∀ᶠ m in atTop, η ≤ P.socCon i (xSeq (φ m)) 0 -
        ‖WithLp.toLp 2 (socTail (P.socCon i (xSeq (φ m))).ofLp)‖ :=
      hdiff_lim.eventually (le_mem_nhds (half_lt_self (sub_pos.mpr hint)))
    have hmem : ∀ m, ωSeq (φ m) i ∈ euclideanLorentz (d i) := fun m ↦ by
      rw [hω (φ m) i]; exact (euclideanLorentz (d i)).proj_mem _
    have hhead_lim : Tendsto (fun m ↦ ωSeq (φ m) i 0) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun m ↦
          (norm_nonneg _).trans (mem_euclideanLorentz_iff.mp (hmem m))) ?_
        ((hinner_lim i).div_const η |>.trans (by simp))
      filter_upwards [hev_gap] with m hgap
      have hω_cone := mem_euclideanLorentz_iff.mp (hmem m)
      have hω0_nn : 0 ≤ ωSeq (φ m) i 0 := (norm_nonneg _).trans hω_cone
      have hcs := abs_real_inner_le_norm (WithLp.toLp 2 (socTail (P.socCon i (xSeq (φ m))).ofLp))
        (WithLp.toLp 2 (socTail (ωSeq (φ m) i).ofLp))
      have hcs' : -(‖WithLp.toLp 2 (socTail (P.socCon i (xSeq (φ m))).ofLp)‖ *
          ‖WithLp.toLp 2 (socTail (ωSeq (φ m) i).ofLp)‖) ≤
          ⟪WithLp.toLp 2 (socTail (P.socCon i (xSeq (φ m))).ofLp),
            WithLp.toLp 2 (socTail (ωSeq (φ m) i).ofLp)⟫_ℝ :=
        neg_le_of_abs_le hcs
      have hg_nn : 0 ≤ ‖WithLp.toLp 2 (socTail (P.socCon i (xSeq (φ m))).ofLp)‖ :=
        norm_nonneg _
      have hlow : η * ωSeq (φ m) i 0 ≤ ⟪P.socCon i (xSeq (φ m)), ωSeq (φ m) i⟫_ℝ := by
        rw [inner_eq_head_add_socTail]; nlinarith
      exact (le_div_iff₀ hη).mpr (by linarith)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) (hhead_lim.const_mul 2 |>.trans (by simp)))
    have hω_cone := mem_euclideanLorentz_iff.mp (hmem m)
    have hω0_nn : 0 ≤ ωSeq (φ m) i 0 := (norm_nonneg _).trans hω_cone
    have hsq : ‖ωSeq (φ m) i‖ ^ 2 ≤ (2 * ωSeq (φ m) i 0) ^ 2 := by
      have htail_sq : ‖WithLp.toLp 2 (socTail (ωSeq (φ m) i).ofLp)‖ ^ 2 ≤ (ωSeq (φ m) i 0) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hω_cone 2
      rw [norm_sq_eq_head_sq_add_socTail_sq]; nlinarith
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg (ωSeq (φ m) i)),
      abs_of_nonneg (by positivity : 0 ≤ 2 * ωSeq (φ m) i 0)] at habs
  · obtain ⟨_, hg0_star, hr_star, htail_star⟩ := P.pos_head_and_norm_tail_of_mem_bdPosActiveSet hiB
    have hg_lim := ((hP.continuous_socCon i).tendsto xStar).comp hx
    have hcross_lim : Tendsto (fun m ↦ ⟪P.socCon i xStar, ωSeq (φ m) i⟫_ℝ) atTop (𝓝 0) := by
      obtain ⟨Bω, _, hω_bdd_i⟩ := hω_bdd i
      have hdiff_lim : Tendsto (fun m ↦
          ⟪P.socCon i xStar - P.socCon i (xSeq (φ m)), ωSeq (φ m) i⟫_ℝ) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun m ↦ ?_) ((tendsto_zero_iff_norm_tendsto_zero.mp
            (sub_self (P.socCon i xStar) ▸ tendsto_const_nhds.sub hg_lim)).mul_const Bω |>.trans
              (by simp)))
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hω_bdd_i m) (norm_nonneg _))
      simpa [inner_sub_left] using hdiff_lim.add (hinner_lim i)
    have hnot_cone : ∀ᶠ m in atTop,
        ¬ ‖WithLp.toLp 2 (socTail (ωHatSeq (φ m) i - ρSeq (φ m) • P.socCon i (xSeq (φ m))).ofLp)‖ ≤
          (ωHatSeq (φ m) i - ρSeq (φ m) • P.socCon i (xSeq (φ m))) 0 := by
      have hg0_lim : Tendsto (fun m ↦ P.socCon i (xSeq (φ m)) 0) atTop (𝓝 (P.socCon i xStar 0)) :=
        ((PiLp.continuous_apply 2 _ 0).tendsto _).comp hg_lim
      filter_upwards [hg0_lim.eventually (lt_mem_nhds (half_lt_self hg0_star)),
        (hv_norm_lim i).eventually (gt_mem_nhds (half_pos hg0_star))] with m hm_g hm_v hcone
      set ρ := ρSeq (φ m)
      have hρ : 0 < ρ := hρ_pos (φ m)
      set u := ωHatSeq (φ m) i - ρ • P.socCon i (xSeq (φ m))
      have hproj_u : (euclideanLorentz (d i)).proj u = u := by
        rw [euclideanLorentz_proj_eq u, ite_eq_left_iff.mpr fun h ↦ absurd hcone h]
      have hv_eq : P.augLagConicResidual ρ (xSeq (φ m)) (ωHatSeq (φ m)) i =
          -P.socCon i (xSeq (φ m)) := by
        have hz : ρ⁻¹ • ωHatSeq (φ m) i - P.socCon i (xSeq (φ m)) = ρ⁻¹ • u := by
          dsimp [u]; rw [smul_sub, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
        rw [augLagConicResidual_apply, hz,
          (euclideanLorentz (d i)).proj_smul_of_nonneg (inv_nonneg.mpr hρ.le), hproj_u]
        dsimp [u]; rw [smul_sub, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]; abel
      rw [hv_eq, norm_neg] at hm_v
      have hle := PiLp.norm_apply_le (P.socCon i (xSeq (φ m))) 0
      rw [Real.norm_eq_abs] at hle
      linarith [(le_abs_self _).trans hle]
    have hprod_lim : Tendsto (fun m ↦ 2 * ⟪P.socCon i xStar, ωSeq (φ m) i⟫_ℝ) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hcross_lim
    set r_star := ‖WithLp.toLp 2 (socTail (P.socCon i xStar).ofLp)‖
    set thresh : ℝ := r_star * (ε / 2) * ε ^ 2
    have hthresh : 0 < thresh := by positivity
    filter_upwards [hnot_cone, hprod_lim.eventually (gt_mem_nhds hthresh)]
      with m hnot1 hprod
    dsimp only [Function.comp_apply]
    rw [hω (φ m) i]
    set u := ωHatSeq (φ m) i - ρSeq (φ m) • P.socCon i (xSeq (φ m))
    by_cases h2 : ‖WithLp.toLp 2 (socTail u.ofLp)‖ ≤ -u 0
    · left
      rw [(euclideanLorentz (d i)).proj_eq_zero_iff.mpr (mem_polar_euclideanLorentz_iff.mpr h2),
        norm_zero]
      exact hε
    · obtain ⟨hbd, _⟩ := bdPos_branch_complementarity ⟨hnot1, h2⟩
      rw [hω (φ m) i] at hprod
      generalize hωk_def : (euclideanLorentz (d i)).proj u = ωk
      rw [hωk_def] at hbd hprod
      obtain ⟨htail_ω, hω_ne0⟩ := mem_boundaryPos_euclideanLorentz_iff.mp hbd
      have hω0_pos : 0 < ωk 0 := by
        refine lt_of_le_of_ne ((norm_nonneg (WithLp.toLp 2 (socTail ωk.ofLp))).trans htail_ω.le)
          fun h0 ↦ hω_ne0 ?_
        have hsq0 : ‖ωk‖ ^ 2 = 0 := by
          rw [norm_sq_eq_head_sq_add_socTail_sq, htail_ω, ← h0]; ring
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hrω_pos : 0 < ‖WithLp.toLp 2 (socTail ωk.ofLp)‖ := htail_ω ▸ hω0_pos
      set w_g := r_star⁻¹ • WithLp.toLp 2 (socTail (P.socCon i xStar).ofLp)
      set w_ω := ‖WithLp.toLp 2 (socTail ωk.ofLp)‖⁻¹ • WithLp.toLp 2 (socTail ωk.ofLp)
      have hwg_norm : ‖w_g‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_star.le), inv_mul_cancel₀ hr_star.ne']
      have hwω_norm : ‖w_ω‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrω_pos.le), inv_mul_cancel₀ hrω_pos.ne']
      have hdist_sq : dist w_ω (-w_g) ^ 2 = 2 + 2 * ⟪w_g, w_ω⟫_ℝ := by
        rw [dist_eq_norm, sub_neg_eq_add, ← real_inner_self_eq_norm_sq, inner_add_left,
          inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          hwg_norm, hwω_norm, real_inner_comm w_ω w_g]
        ring
      have hinner_id : 2 * ⟪P.socCon i xStar, ωk⟫_ℝ = r_star * ωk 0 * dist w_ω (-w_g) ^ 2 := by
        have htg : WithLp.toLp 2 (socTail (P.socCon i xStar).ofLp) = r_star • w_g := by
          dsimp [w_g]; rw [smul_smul, mul_inv_cancel₀ hr_star.ne', one_smul]
        have htω : WithLp.toLp 2 (socTail ωk.ofLp) = ωk 0 • w_ω := by
          dsimp [w_ω]; rw [htail_ω, smul_smul, mul_inv_cancel₀ hω0_pos.ne', one_smul]
        rw [inner_eq_head_add_socTail, htg, htω, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, htail_star, hdist_sq]
        ring
      rw [hinner_id] at hprod
      have hdiv : ωk 0 * dist w_ω (-w_g) ^ 2 < (ε / 2) * ε ^ 2 :=
        (mul_lt_mul_iff_of_pos_left hr_star).mp (by dsimp [thresh] at hprod; linarith)
      by_cases hsmall : ωk 0 < ε / 2
      · left
        have hsq : ‖ωk‖ ^ 2 ≤ (2 * ωk 0) ^ 2 := by
          rw [norm_sq_eq_head_sq_add_socTail_sq, htail_ω]
          nlinarith
        have habs := sq_le_sq.mp hsq
        rw [abs_of_nonneg (norm_nonneg ωk),
          abs_of_nonneg (by positivity : 0 ≤ 2 * ωk 0)] at habs
        linarith
      · right
        refine ⟨hbd, ?_⟩
        push Not at hsmall
        have hdsq_lt : dist w_ω (-w_g) ^ 2 < ε ^ 2 := by
          have h1 : (ε / 2) * dist w_ω (-w_g) ^ 2 ≤ ωk 0 * dist w_ω (-w_g) ^ 2 :=
            mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
          exact (mul_lt_mul_iff_of_pos_left (half_pos hε)).mp (h1.trans_lt hdiv)
        have hd_abs := sq_lt_sq.mp hdsq_lt
        rwa [abs_of_nonneg dist_nonneg, abs_of_pos hε] at hd_abs

/-- Every accumulation point of a sequence generated by Algorithm 1 admits a subsequence satisfying
the first-order AKKT conditions (`main.tex:1284, 1314`). -/
theorem IsAugLagAKKT2Seq.isAKKTSeqAt_of_accumulationPoint {P : SocpProblem n p r d} (hP : P.IsC2)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {μHatSeq μSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {ωHatSeq ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    {ρSeq εSeq : ℕ → ℝ} {γ τ : ℝ}
    (h : P.IsAugLagAKKT2Seq xSeq μHatSeq μSeq ωHatSeq ωSeq ρSeq εSeq γ τ)
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hx : Tendsto (xSeq ∘ φ) atTop (𝓝 xStar)) :
    P.IsAKKTSeqAt xStar (xSeq ∘ φ) (μSeq ∘ φ) (ωSeq ∘ φ) := by
  have hgrad_lim := tendsto_lagrangianGrad hP h
  have ⟨_, _, _, _, _, _, _, _, _, _, _, hω, _, _⟩ := h
  refine ⟨hx, fun m i ↦ ?_, hgrad_lim.comp hφ.tendsto_atTop, ?_⟩
  · dsimp only [Function.comp_apply]
    rw [hω (φ m) i]
    exact (euclideanLorentz (d i)).proj_mem _
  · by_cases hbdd : BddAbove (Set.range ρSeq)
    · exact isAKKTComplementarityAt_of_bddAbove hP h hbdd hφ hx
    · exact isAKKTComplementarityAt_of_not_bddAbove hP h hbdd hφ hx

/-- Every accumulation point of a sequence generated by Algorithm 1 satisfies the second-order
positive-semidefiniteness condition (`main.tex:1286-1314`). -/
theorem IsAugLagAKKT2Seq.isSecondOrderPosSemidefSeqAt_of_accumulationPoint
    {P : SocpProblem n p r d} (hP : P.IsC2)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {μHatSeq μSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {ωHatSeq ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    {ρSeq εSeq : ℕ → ℝ} {γ τ : ℝ}
    (h : P.IsAugLagAKKT2Seq xSeq μHatSeq μSeq ωHatSeq ωSeq ρSeq εSeq γ τ)
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hx : Tendsto (xSeq ∘ φ) atTop (𝓝 xStar)) :
    P.IsSecondOrderPosSemidefSeqAt xStar (xSeq ∘ φ) (μSeq ∘ φ) (ωSeq ∘ φ) := by
  classical
  have hxStar := h.isFeasible_of_accumulationPoint hP hφ hx
  obtain ⟨hρ_pos, _⟩ := IsAugLagAKKT2Seq.pos_and_le_succ h
  have ⟨_, _, _, hε0, hε_lim, hωHat, _, _, _, hhess, hμ, hω, _, _⟩ := h
  obtain ⟨θSub, γSub, δSub, hδ0, hδ_lim, hbound⟩ :=
    P.exists_secondOrder_projSubdiff_bound_of_mul (ωSeq := ωSeq ∘ φ) hP hxStar hx
      (Eventually.of_forall fun m ↦ (hρ_pos (φ m)).le)
      (Eventually.of_forall fun m i _ ↦ by
        dsimp only [Function.comp_apply]
        rw [hω (φ m) i]
        exact mul_proj_neg_zero_le_proj_sub_smul_zero (hωHat (φ m) i) (hρ_pos (φ m)).le)
      (Eventually.of_forall fun m i ↦ P.augLagrangianProjSubgrad_mem_clarkeJacobian i (xSeq (φ m)))
  refine ⟨fun m _ ↦ ρSeq (φ m), θSub, γSub, fun m ↦ δSub m + εSeq (φ m),
    fun m ↦ add_nonneg (hδ0 m) (hε0 (φ m)),
    by simpa using hδ_lim.add (hε_lim.comp hφ.tendsto_atTop),
    hbound.mono fun m hm dVec ↦ ?_⟩
  rw [P.dotProduct_akkt2Matrix_mulVec]
  have hsub := hhess (φ m) dVec
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, P.dotProduct_augLagrangianApproxHessian_mulVec,
    show dVec.ofLp ⬝ᵥ dVec.ofLp = ‖dVec‖ ^ 2 by
      rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]] at hsub
  have hμ_eq : ρSeq (φ m) • P.eqCon (xSeq (φ m)) - μHatSeq (φ m) = (μSeq ∘ φ) m :=
    (hμ (φ m)).symm
  have hω_eq : (fun i ↦ (euclideanLorentz (d i)).proj
      (ωHatSeq (φ m) i - ρSeq (φ m) • P.socCon i (xSeq (φ m)))) = (ωSeq ∘ φ) m :=
    funext fun i ↦ (hω (φ m) i).symm
  rw [hμ_eq, hω_eq] at hsub
  simp only [Finset.mul_sum] at hsub
  have hcone := hm dVec
  dsimp only [Function.comp_apply] at hsub hcone ⊢
  linarith

/-- **Theorem 5.1 (`main.tex:1279-1315`)**: every accumulation point of a sequence generated by
Algorithm 1 satisfies the AKKT2 conditions, whether `{ρ_k}` is unbounded or
bounded. -/
theorem IsAugLagAKKT2Seq.isAKKT2_of_accumulationPoint {P : SocpProblem n p r d} (hP : P.IsC2)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {μHatSeq μSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {ωHatSeq ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    {ρSeq εSeq : ℕ → ℝ} {γ τ : ℝ}
    (h : P.IsAugLagAKKT2Seq xSeq μHatSeq μSeq ωHatSeq ωSeq ρSeq εSeq γ τ)
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hx : Tendsto (xSeq ∘ φ) atTop (𝓝 xStar)) :
    P.IsAKKT2 xStar :=
  ⟨h.isFeasible_of_accumulationPoint hP hφ hx,
    xSeq ∘ φ, μSeq ∘ φ, ωSeq ∘ φ,
    h.isAKKTSeqAt_of_accumulationPoint hP hφ hx,
    h.isSecondOrderPosSemidefSeqAt_of_accumulationPoint hP hφ hx⟩

end ConvergenceProofs

/-- Counterexample refuting Algorithm 1 / Theorem 5.1 (`main.tex:1252-1281`) when Step 2's
`"appropriate minimizer"` condition does not enforce a uniform augmented-Lagrangian upper bound
`∃ M₀, ∀ k, L_{ρ_k}(x^k, \hat{μ}^k, \hat{ω}^k) ≤ M₀` (`IsAugLagAKKT2Seq`).

On the $C^2$ feasible SOCP (`n = 1`, `p = 1`, `r = 0`) with `f(x) = 0` and
`h(x) = 1 + x₀² + 2 x₀³` (feasible and locally minimized at `xFeas = -1`), setting
`γ = 2`, `τ = 1 / 2`, `ε_k = 1 / (k + 1)`, `x^k ≡ 0`, `\hat{μ}^k ≡ 0`, `ρ_0 = ρ_1 = 1`, and
`ρ_k = 2^(k - 1)` (`k ≥ 1`) satisfies every literal condition of Algorithm 1 — including strict
local minimization of `L_{ρ_k}` at `x^k`, Eq. (5.1), the `ℓ_∞` Step-3 penalty update,
and `ρ_1 = ρ_0` from `‖v^0‖ := +∞` — yet `x^k → 0`, which is infeasible and not AKKT2. -/
theorem augLag_theorem51_printed_counterexample :
    ∃ (P : SocpProblem 1 1 0 Fin.elim0)
      (xSeq : ℕ → EuclideanSpace ℝ (Fin 1))
      (μHatSeq μSeq : ℕ → EuclideanSpace ℝ (Fin 1))
      (ωHatSeq ωSeq : ℕ → (i : Fin 0) → EuclideanSpace ℝ (Fin (Fin.elim0 i + 1)))
      (ρSeq εSeq : ℕ → ℝ) (γ τ : ℝ) (xStar xFeas : EuclideanSpace ℝ (Fin 1)),
      P.IsC2 ∧ P.IsFeasible xFeas ∧ P.IsLocalMin xFeas ∧
      1 < γ ∧ 0 < ρSeq 0 ∧ τ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ k, 0 < εSeq k) ∧ Tendsto εSeq atTop (𝓝 0) ∧
      (∀ k i, ωHatSeq k i ∈ euclideanLorentz (Fin.elim0 i)) ∧
      (∃ C : ℝ, ∀ k, ‖μHatSeq k‖ ≤ C ∧ ∀ i, ‖ωHatSeq k i‖ ≤ C) ∧
      (∀ k, _root_.IsLocalMin
        (fun x ↦ P.augLagrangian (ρSeq k) x (μHatSeq k) (ωHatSeq k)) (xSeq k)) ∧
      (∀ k, ‖P.augLagrangianGrad (ρSeq k) (xSeq k) (μHatSeq k) (ωHatSeq k)‖ ≤ εSeq k) ∧
      (∀ k (dVec : EuclideanSpace ℝ (Fin 1)), 0 ≤ dVec.ofLp ⬝ᵥ
        ((P.augLagrangianApproxHessian (ρSeq k) (xSeq k) (μHatSeq k) (ωHatSeq k) +
          εSeq k • 1) *ᵥ dVec.ofLp)) ∧
      (∀ k, μSeq k = ρSeq k • P.eqCon (xSeq k) - μHatSeq k) ∧
      (∀ k i, ωSeq k i =
        (euclideanLorentz (Fin.elim0 i)).proj (ωHatSeq k i - ρSeq k • P.socCon i (xSeq k))) ∧
      (∀ k ≥ 1, ρSeq (k + 1) =
        if P.augLagFeasMeasure (ρSeq k) (xSeq k) (ωHatSeq k) ≤
            τ * P.augLagFeasMeasure (ρSeq (k - 1)) (xSeq (k - 1)) (ωHatSeq (k - 1)) then
          ρSeq k
        else γ * ρSeq k) ∧
      ρSeq 1 = ρSeq 0 ∧ Tendsto xSeq atTop (𝓝 xStar) ∧
      ¬ P.IsFeasible xStar ∧ ¬ P.IsAKKT2 xStar := by
  classical
  let P0 : SocpProblem 1 1 0 Fin.elim0 :=
    { obj := fun _ ↦ 0
      eqCon := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 + x 0 ^ 2 + 2 * x 0 ^ 3)
      socCon := fun i ↦ i.elim0 }
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let μHatSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let ωHatSeq : ℕ → (i : Fin 0) → EuclideanSpace ℝ (Fin (Fin.elim0 i + 1)) := fun _ i ↦ i.elim0
  let ρSeq : ℕ → ℝ := fun k ↦ if k = 0 then 1 else (2 : ℝ) ^ (k - 1)
  let εSeq : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  let μSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ ρSeq k • P0.eqCon (xSeq k) - μHatSeq k
  let ωSeq : ℕ → (i : Fin 0) → EuclideanSpace ℝ (Fin (Fin.elim0 i + 1)) := fun k i ↦
    (euclideanLorentz (Fin.elim0 i)).proj (ωHatSeq k i - ρSeq k • P0.socCon i (xSeq k))
  let xFeas : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)
  let p0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  let toE := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap
  have hp0 : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) := p0.contDiff (n := 2)
  have hP0_c2 : P0.IsC2 := ⟨contDiff_const,
    toE.contDiff.comp (contDiff_pi.mpr fun _ ↦
      (contDiff_const.add (hp0.pow 2)).add (contDiff_const.mul (hp0.pow 3))), fun i ↦ i.elim0⟩
  have hρ_pos : ∀ k, 0 < ρSeq k := fun k ↦ by dsimp [ρSeq]; split_ifs <;> positivity
  have hε_pos : ∀ k, 0 < εSeq k := fun k ↦ by dsimp [εSeq]; positivity
  have hfd_comp : ∀ z : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ (fun x ↦ P0.eqCon x 0) z = (2 * z 0 + 6 * z 0 ^ 2) • p0 := fun z ↦
    ((((hasFDerivAt_const (1 : ℝ) z).add (p0.hasFDerivAt.pow 2)).add
      ((p0.hasFDerivAt.pow 3).const_mul 2)).congr_fderiv (by ext v; simp [p0]; ring)).fderiv
  have hfd_eq0 : fderiv ℝ P0.eqCon 0 = 0 := by
    have hf : HasFDerivAt P0.eqCon (toE.comp (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))) 0 :=
      toE.hasFDerivAt.comp 0 (hasFDerivAt_pi.mpr fun _ ↦
        (((hasFDerivAt_const (1 : ℝ) 0).add (p0.hasFDerivAt.pow 2)).add
          ((p0.hasFDerivAt.pow 3).const_mul 2)).congr_fderiv (by ext v; simp [p0]))
    rw [hf.fderiv]
    ext v j; simp [toE]
  have hfeasM : ∀ k, P0.augLagFeasMeasure (ρSeq k) (xSeq k) (ωHatSeq k) = 1 := fun k ↦ by
    have hinf : ‖(P0.eqCon (xSeq k)).ofLp‖ = 1 := by rw [Pi.norm_def]; simp [P0, xSeq]
    rw [augLagFeasMeasure_apply, hinf, Real.iSup_of_isEmpty, max_eq_left zero_le_one]
  have hFeas : P0.IsFeasible xFeas :=
    ⟨by ext j; fin_cases j; simp [P0, xFeas]; norm_num, fun i ↦ i.elim0⟩
  refine ⟨P0, xSeq, μHatSeq, μSeq, ωHatSeq, ωSeq, ρSeq, εSeq, 2, 1 / 2, 0, xFeas,
    hP0_c2, hFeas, ⟨hFeas, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩,
    by norm_num, by norm_num [ρSeq], ⟨by norm_num, by norm_num⟩, hε_pos,
    by simpa [εSeq, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
    fun _ i ↦ i.elim0, ⟨0, fun k ↦ ⟨by simp [μHatSeq], fun i ↦ i.elim0⟩⟩, fun k ↦ ?_,
    fun k ↦ ?_, fun k dVec ↦ ?_, fun _ ↦ rfl, fun _ _ ↦ rfl, fun k hk ↦ ?_,
    by norm_num [ρSeq], tendsto_const_nhds,
    fun h0 ↦ by have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0.1; simp [P0] at h1,
    fun h0 ↦ by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0.1.1; simp [P0] at h1⟩
  · refine Metric.eventually_nhds_iff.mpr ⟨1 / 4, by norm_num, fun y hy ↦ ?_⟩
    have hy0 : |y 0| < 1 / 4 := (Real.norm_eq_abs (y 0) ▸ PiLp.norm_apply_le y 0).trans_lt
      (by simpa [dist_zero_right, xSeq] using hy)
    have h1y : 1 ≤ 1 + y 0 ^ 2 + 2 * y 0 ^ 3 := by nlinarith [sq_nonneg (y 0), (abs_lt.mp hy0).1]
    have hsq : 1 ≤ (1 + y 0 ^ 2 + 2 * y 0 ^ 3) ^ 2 := by nlinarith
    have heq_x : ‖0 - ρSeq k • P0.eqCon (xSeq k)‖ ^ 2 = ρSeq k ^ 2 := by
      rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (hρ_pos k).le, mul_pow,
        EuclideanSpace.norm_sq_eq]; simp [P0, xSeq]
    have heq_y : ‖0 - ρSeq k • P0.eqCon y‖ ^ 2 = ρSeq k ^ 2 * (1 + y 0 ^ 2 + 2 * y 0 ^ 3) ^ 2 := by
      rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (hρ_pos k).le, mul_pow,
        EuclideanSpace.norm_sq_eq]; simp [P0, Real.norm_eq_abs, sq_abs]
    simp only [augLagrangian_apply, P0, xSeq, μHatSeq, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero, zero_add] at heq_x heq_y ⊢
    rw [heq_x, heq_y]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg _) hsq)
      (one_div_nonneg.mpr (mul_nonneg zero_le_two (hρ_pos k).le))
  · have hobj0 : gradient P0.obj 0 = 0 := by
      change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm (fderiv ℝ P0.obj 0) = 0
      simp [P0]
    simp [augLagrangianGrad_apply, xSeq, hobj0, hfd_eq0, Finset.univ_eq_empty, (hε_pos k).le]
  · have hhess_obj : Optimization.hessianMatrix P0.obj 0 = 0 := by
      ext a b; rw [Optimization.hessianMatrix_apply]; simp [P0]
    have hhess_eq : Optimization.hessianMatrix (fun z ↦ P0.eqCon z 0) 0 =
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      have hfd2 : HasFDerivAt (fun z ↦ (2 * z 0 + 6 * z 0 ^ 2) • p0)
          ((2 • p0).smulRight p0) 0 :=
        (((p0.hasFDerivAt.const_mul 2).add ((p0.hasFDerivAt.pow 2).const_mul 6)).congr_fderiv
          (by ext v; simp [p0])).smul_const p0
      ext a b; rw [Optimization.hessianMatrix_apply, funext hfd_comp, hfd2.fderiv]
      fin_cases a; fin_cases b; simp [p0, EuclideanSpace.single]
    have hμ0 : μSeq k 0 = ρSeq k := by simp [μSeq, xSeq, μHatSeq, P0]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, P0.dotProduct_augLagrangianApproxHessian_mulVec]
    simp only [xSeq, hfd_eq0, zero_apply, WithLp.ofLp_zero, Pi.zero_apply,
      sq, Finset.sum_const_zero, mul_zero, add_zero, Finset.univ_eq_empty,
      Finset.sum_empty, P0.lagrangianHessian_eq hP0_c2, hhess_obj, zero_add, sub_zero,
      Fin.sum_univ_one, ← show μSeq k = ρSeq k • P0.eqCon 0 - μHatSeq k from rfl, hμ0,
      hhess_eq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hd_nn : 0 ≤ dVec.ofLp ⬝ᵥ dVec.ofLp := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    nlinarith [hρ_pos k, hε_pos k]
  · rw [hfeasM k, hfeasM (k - 1), ite_eq_right_iff.mpr fun hc ↦ absurd hc (by norm_num)]
    cases k with
    | zero => omega
    | succ m => simp [ρSeq, pow_succ']

end SocpProblem

end Papers.arxiv_2310_01971
