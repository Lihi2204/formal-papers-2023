module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damien Scieur, "Adaptive Quasi-Newton and
   Anderson Acceleration Framework with Explicit Global (Accelerated) Convergence Rates",
   arXiv:2305.19179 (v2), https://arxiv.org/abs/2305.19179. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19179.StochasticConvergence
public import Papers.arxiv_2305_19179.SubproblemsAndLinks

/-!
# Counterexample for Stochastic Global Lower Bound without Convexity (`arXiv:2305.19179v2`)

Concrete compiling counterexample on `EuclideanSpace ℝ (Fin 2)` showing that Proposition 9
(`missingproofs.tex:292-298`) fails if the convexity assumption (`ConvexOn ℝ Set.univ f`, used at
`missingproofs.tex:338` and made explicit in `global_lower_bound_xplus_stoch`) is omitted.

## Main declarations

* `erratum_global_lower_bound_xplus_stoch_without_convex`: on the nonconvex saddle quadratic
  `f(u_0, u_1) = u_0 u_1` (`L = 1`-Lipschitz Hessian, uniform random coordinate directions on
  `Fin 2`), all printed hypotheses of Proposition 9 hold at `x = 0` with `M_bound = 2`, `δ = 1/100`,
  `κ = 1`, yet the claimed upper bound fails at `w = (1/10, -1/10)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_19179

open Matrix InnerProductSpace MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

section ErratumProp9WithoutConvexity

/-- Local uniform probability measure space on `Fin 2` for the Proposition 9 counterexample. -/
@[instance_reducible]
local instance instErratumProp9MeasureSpace : MeasureSpace (Fin 2) :=
  uniformFinMeasureSpace 2

private def saddleQ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private lemma saddleQ_isSymm : saddleQ.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [saddleQ]

private def saddleF : EuclideanSpace ℝ (Fin 2) → ℝ :=
  quadObj 0 0 saddleQ

private lemma saddleF_apply (u : EuclideanSpace ℝ (Fin 2)) :
    saddleF u = u 0 * u 1 := by
  rw [saddleF, quadObj_def]
  simp only [zero_add, inner_zero_left, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec, Fin.sum_univ_two, saddleQ,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

private lemma saddleF_not_convexOn : ¬ ConvexOn ℝ Set.univ saddleF := by
  intro hc
  have h1 : (WithLp.toLp 2 ![(1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) ∈ (Set.univ : Set _) :=
    Set.mem_univ _
  have h2 : (WithLp.toLp 2 ![(-1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ (Set.univ : Set _) :=
    Set.mem_univ _
  have hineq := hc.2 h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid : (1 / 2 : ℝ) • (WithLp.toLp 2 ![(1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) +
      (1 / 2 : ℝ) • (WithLp.toLp 2 ![(-1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i; fin_cases i <;> simp
  rw [hmid, saddleF_apply, saddleF_apply, saddleF_apply] at hineq
  norm_num at hineq

private lemma saddleF_hessian_norm : ‖hessianMatrix saddleF 0‖ = 1 := by
  have hM : hessianMatrix saddleF 0 = saddleQ := by
    ext i j
    rw [hessianMatrix_apply, saddleF, hessianOperator_quadObj 0 0 saddleQ_isSymm 0]
    simp [Matrix.toEuclideanCLM_apply, Matrix.ofLp_toLpLin, PiLp.ofLp_single,
      Matrix.toLin'_apply, Matrix.mulVec_single, MulOpposite.op_one, Pi.smul_apply,
      Matrix.col_apply, one_smul]
  rw [hM]
  have hnorm_le : ‖saddleQ‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, saddleQ]
    linarith
  have hnorm_ge : 1 ≤ ‖saddleQ‖ := by
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have h := norm_toEuclideanLin_le saddleQ e0
    have h1 : ‖saddleQ.toEuclideanLin e0‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e0, Matrix.toLpLin_apply, Fin.sum_univ_two, saddleQ]
    have h2 : ‖e0‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e0, Fin.sum_univ_two]
    rw [h1, h2, mul_one] at h
    exact h
  exact le_antisymm hnorm_le hnorm_ge

/-- **Erratum (`missingproofs.tex:292-298`, Proposition 9):** without the convexity hypothesis
`ConvexOn ℝ Set.univ f` (used at line `338` and made explicit in `global_lower_bound_xplus_stoch`),
Proposition 9 fails on the nonconvex saddle quadratic `f(u₀, u₁) = u₀ u₁` at `x = 0` with
uniform coordinate directions on `Fin 2`. -/
theorem erratum_global_lower_bound_xplus_stoch_without_convex :
    ∃ (L M_bound δ κ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (y z : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)) (x_plus : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (α : Fin 2 → EuclideanSpace ℝ (Fin 1)) (M_ω : Fin 2 → ℝ)
      (w : EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure (volume : Measure (Fin 2)) ∧
      0 < L ∧ 0 ≤ δ ∧ 0 ≤ κ ∧
      TauCeti.HasLipschitzHessian L f ∧
      ¬ ConvexOn ℝ Set.univ f ∧
      HasRandomProjectorMean (Fin 2) 2 1 (fun ω ↦ gramProj (dirMatrix (y ω) (z ω))) ∧
      (∀ ω, ReqBoundedEpsilon (dirMatrix (y ω) (z ω)) (errorVector (y ω) (z ω) x) δ) ∧
      (∀ ω, ReqBoundedCond (dirMatrix (y ω) (z ω)) κ) ∧
      (∀ ω, 0 ≤ M_ω ω) ∧
      (∀ ω, M_ω ω ≤ M_bound) ∧
      (∀ ω, BacktrackAccept f (y ω) (z ω) x (M_ω ω) (α ω) (x_plus ω)) ∧
      Integrable (fun ω ↦ f (x_plus ω)) ∧
      (1 - (1 : ℝ) / 2) * f x + ((1 : ℝ) / 2) * f w +
        ((1 : ℝ) / 2) * ((M_bound + L) / 6) * ‖w - x‖ ^ 3 +
        ((1 : ℝ) / 2) * (‖w - x‖ ^ 2 / 2) *
          (δ * ((L * κ + M_bound * κ ^ 2) / 2) + (((2 : ℝ) - 1) / 2) * ‖hessianMatrix f x‖) <
        ∫ ω : Fin 2, f (x_plus ω) := by
  have : IsProbabilityMeasure (volume : Measure (Fin 2)) :=
    isProbabilityMeasure_uniformFin (by norm_num)
  let y : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ orthoRandomY (0 : EuclideanSpace ℝ (Fin 2)) (1 / 100) (coordDirMatrix ω)
  let z : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ orthoRandomZ (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hD : ∀ ω : Fin 2, dirMatrix (y ω) (z ω) = coordDirMatrix ω := fun ω ↦
    dirMatrix_orthoRandom (isOrthonormalCols_coordDirMatrix ω) (0 : EuclideanSpace ℝ (Fin 2))
      (by norm_num : (0 : ℝ) < 1 / 100)
  have hL : TauCeti.HasLipschitzHessian 1 saddleF := by
    have h0 := hasLipschitzHessian_zero_quadObj 0 (0 : EuclideanSpace ℝ (Fin 2)) saddleQ_isSymm
    rw [TauCeti.hasLipschitzHessian_iff] at h0 ⊢
    refine ⟨by norm_num, h0.2.1, h0.2.2.1, fun u v ↦ ?_⟩
    have hle := h0.2.2.2 u v
    have hnn : (0 : ℝ) ≤ 1 * ‖u - v‖ := by positivity
    exact hle.trans (by linarith only [hnn])
  have hmean : HasRandomProjectorMean (Fin 2) 2 1 (fun ω ↦ gramProj (dirMatrix (y ω) (z ω))) := by
    simpa [hD] using hasRandomProjectorMean_coordDirMatrix (d := 2) (by norm_num)
  have hε : ∀ ω : Fin 2,
      ReqBoundedEpsilon (dirMatrix (y ω) (z ω)) (errorVector (y ω) (z ω) 0) (1 / 100) := by
    intro ω
    have hor := orthoRandom_props (by norm_num : 0 < 1)
      (isOrthonormalCols_coordDirMatrix ω) (0 : EuclideanSpace ℝ (Fin 2))
      (by norm_num : (0 : ℝ) < 1 / 100)
    have hD_pos : 0 < ‖coordDirMatrix ω‖ := by
      have h1 : condNumber (coordDirMatrix ω) = 1 := hor.2.2.1
      rw [condNumber_def] at h1
      by_contra hle
      have h0 : ‖coordDirMatrix ω‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      rw [h0, mul_zero] at h1
      exact zero_ne_one h1
    rw [reqBoundedEpsilon_iff]
    refine ⟨by norm_num, ?_⟩
    have hdiv : ‖errorVector (y ω) (z ω) 0‖ / ‖dirMatrix (y ω) (z ω)‖ = 1 / 100 := by
      have h := hor.2.1
      rw [Nat.cast_one, Real.sqrt_one, one_mul] at h
      rw [hD ω]
      exact h
    have hD_ne : ‖dirMatrix (y ω) (z ω)‖ ≠ 0 := by
      rw [hD ω]; exact hD_pos.ne'
    have heq : ‖errorVector (y ω) (z ω) 0‖ = (1 / 100 : ℝ) * ‖dirMatrix (y ω) (z ω)‖ :=
      (div_eq_iff hD_ne).mp hdiv
    rw [heq]
  have hκ : ∀ ω : Fin 2, ReqBoundedCond (dirMatrix (y ω) (z ω)) 1 := by
    intro ω
    have hor := orthoRandom_props (by norm_num : 0 < 1)
      (isOrthonormalCols_coordDirMatrix ω) (0 : EuclideanSpace ℝ (Fin 2))
      (by norm_num : (0 : ℝ) < 1 / 100)
    rw [hD ω]
    exact hor.2.2.2
  have hacc : ∀ ω : Fin 2, BacktrackAccept saddleF (y ω) (z ω) 0 2 0 0 := by
    intro ω
    rw [backtrackAccept_iff]
    refine ⟨by simp, ?_, ?_⟩
    · intro β _
      have hgrad0 : gradient saddleF 0 = 0 := by
        rw [saddleF, gradient_quadObj 0 (0 : EuclideanSpace ℝ (Fin 2)) saddleQ_isSymm 0]
        simp
      have hG : gradDiffMatrix saddleF (y ω) (z ω) = saddleQ * dirMatrix (y ω) (z ω) :=
        gradDiffMatrix_quadObj 0 (0 : EuclideanSpace ℝ (Fin 2)) saddleQ_isSymm (y ω) (z ω)
      have hDG : (dirMatrix (y ω) (z ω))ᵀ * gradDiffMatrix saddleF (y ω) (z ω) = 0 := by
        rw [hG, hD ω]
        ext i j; fin_cases i; fin_cases j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases ω <;>
          simp [coordDirMatrix_def, saddleQ, Matrix.mul_apply]
      have hGD : (gradDiffMatrix saddleF (y ω) (z ω))ᵀ * dirMatrix (y ω) (z ω) = 0 := by
        have h := congrArg Matrix.transpose hDG
        simpa [Matrix.transpose_mul] using h
      have hquad : 0 ≤ ⟪β, (type1Matrix (dirMatrix (y ω) (z ω)) (gradDiffMatrix saddleF (y ω) (z ω))
          (errorVector (y ω) (z ω) 0) 2).toEuclideanLin β⟫_ℝ := by
        rw [type1Matrix_def, hDG, hGD, zero_add, zero_add]
        simp only [Matrix.toLpLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Pi.smul_apply,
          smul_eq_mul, Fin.sum_univ_one]
        have hcoeff : 0 ≤ (1 / 2 : ℝ) * (2 * ‖dirMatrix (y ω) (z ω)‖ *
            ‖errorVector (y ω) (z ω) 0‖) := by positivity
        have heq : (1 / 2 : ℝ) * (2 * ‖dirMatrix (y ω) (z ω)‖ *
              ‖errorVector (y ω) (z ω) 0‖ * β.ofLp 0) * β.ofLp 0 =
            ((1 / 2 : ℝ) * (2 * ‖dirMatrix (y ω) (z ω)‖ * ‖errorVector (y ω) (z ω) 0‖)) *
              (β.ofLp 0) ^ 2 := by ring
        rw [heq]
        exact mul_nonneg hcoeff (sq_nonneg _)
      simp only [Set.mem_ofPred_eq, type1Model_def, hgrad0, map_zero, inner_zero_left,
        inner_zero_right, norm_zero, zero_pow (by norm_num : 3 ≠ 0), mul_zero, add_zero]
      have hcub : 0 ≤ (2 / 6 : ℝ) * ‖(dirMatrix (y ω) (z ω)).toEuclideanLin β‖ ^ 3 := by
        positivity
      have hquad2 : 0 ≤ ((1 : ℝ) / 2) * ⟪β, (type1Matrix (dirMatrix (y ω) (z ω))
          (gradDiffMatrix saddleF (y ω) (z ω)) (errorVector (y ω) (z ω) 0) 2).toEuclideanLin β⟫_ℝ :=
        mul_nonneg (by norm_num) hquad
      linarith only [hquad2, hcub]
    · rw [type1Model_def]
      simp
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 10 : ℝ), -(1 / 10)]
  refine ⟨1, 2, 1 / 100, 1, saddleF, y, z, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 2, w,
    inferInstance, by norm_num, by norm_num, by norm_num,
    hL, saddleF_not_convexOn, hmean, hε, hκ, fun _ ↦ by norm_num, fun _ ↦ le_rfl, hacc,
    Integrable.of_finite, ?_⟩
  have hf0 : saddleF 0 = 0 := by rw [saddleF_apply]; simp
  have hfw : saddleF w = -(1 / 100) := by rw [saddleF_apply]; norm_num [w]
  have hnorm_sq : ‖w - 0‖ ^ 2 = 1 / 50 := by
    rw [sub_zero, EuclideanSpace.norm_sq_eq]
    norm_num [w, Fin.sum_univ_two]
  have hnorm_le : ‖w - 0‖ ≤ 3 / 20 := by
    have hnn : 0 ≤ ‖w - 0‖ := norm_nonneg _
    nlinarith [hnorm_sq]
  have hnorm_cube : ‖w - 0‖ ^ 3 ≤ (1 / 50) * (3 / 20) := by
    have hnn : 0 ≤ ‖w - 0‖ := norm_nonneg _
    calc ‖w - 0‖ ^ 3 = ‖w - 0‖ ^ 2 * ‖w - 0‖ := by ring
      _ ≤ (1 / 50) * (3 / 20) := by rw [hnorm_sq]; gcongr
  have hint0 : (∫ _ : Fin 2, saddleF 0) = 0 := by rw [hf0, integral_zero]
  rw [hf0, hfw, hnorm_sq, saddleF_hessian_norm, hint0]
  linarith

end ErratumProp9WithoutConvexity

end Papers.arxiv_2305_19179
