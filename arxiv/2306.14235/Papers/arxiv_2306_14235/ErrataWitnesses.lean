module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshit Goyal, Andrew Lamperski, "An
   algorithm for bilevel optimization with traffic equilibrium constraints: convergence rate
   analysis", arXiv:2306.14235v1, https://arxiv.org/abs/2306.14235v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14235.MainConvergence
public import Papers.arxiv_2306_14235.TrafficApplications
public import Papers.arxiv_2306_14235.UnconstrainedWitness

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Source Discrepancy Witnesses for `arXiv:2306.14235`

Formalizes four standard-Lean-axiom counterexamples and discrepancy witnesses documenting the
verified mathematical discrepancies in Goyal & Lamperski (`arXiv:2306.14235v1`):

1. **Lemma 9 (`lemma:Convg_wrt-k`, `output.tex:635, 905`)**: `lemma9_paper_bound_counterexample`
   and `lemma9_paper_bound_false` refute the printed `+ C_1^D (1 - γ/4)^k` decay term on
   `unconstrainedData` (sharply repaired to `+ C_1^D (1 - (1 - γ/4)^k)` in
   `GradientErrorBounds.lean`).
2. **Lemma 6 proof `U_*` bound (`output.tex:1833–1836`)**: `bilinearData` and
   `lemma6_proof_UStar_bound_false` refute the printed Lipschitz bound on `U_*` omitting the
   `B(h*(y))` contribution (sharply repaired in `HypergradSmoothness.lean`).
3. **Example 1 cross-Hessian transpose (`output.tex:1261`)**:
   `toyExample_crossHessianYH_transpose_false` witnesses `(yᵀ h) I + y hᵀ ≠ (yᵀ h) I + h yᵀ`.
4. **Remark 5(b) transpose (`output.tex:1068`)**: `remark5b_transpose_mismatch` witnesses that
   `B_i(p) = Λ_i Λ_iᵀ` is singular of dimension `2 × 2`, whereas `Λ_iᵀ Λ_i` is `1 × 1` positive
   definite.
-/

public section

namespace Papers.arxiv_2306_14235

open Filter Set Topology
open scoped InnerProductSpace Matrix

section Remark5bErratum

/-- **Remark 5(b) (`output.tex:1068`) transpose discrepancy**: for `p = (1/2, 1/2) ∈ ℋ_i`, the
factorization `B_i(p) = Λ Λᵀ` yields a singular `2 × 2` covariance matrix (`det B_i(p) = 0`),
whereas `Λᵀ Λ` is `1 × 1` positive definite (`0 < det (Λᵀ Λ)`) and has incompatible dimension
`Fintype.card (Fin 2) ≠ Fintype.card (Fin 1)`. -/
theorem remark5b_transpose_mismatch :
    let p : BlockSpace (fun _ : Unit ↦ Fin 2) () :=
      WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    p ∈ simplexBlock (fun _ : Unit ↦ Fin 2) () ∧
      ∃ V : Matrix (Fin 2) (Fin (Fintype.card (Fin 2) - 1)) ℝ,
        V.IsOrthonormalCols ∧
          let Λ : Matrix (Fin 2) (Fin (Fintype.card (Fin 2) - 1)) ℝ :=
            Matrix.diagonal (fun j ↦ Real.sqrt (p.ofLp j)) * V
          BBlock p = Λ * Λᵀ ∧ (BBlock p).det = 0 ∧ (Λᵀ * Λ).PosDef ∧
            0 < (Λᵀ * Λ).det ∧ Fintype.card (Fin 2) ≠ Fintype.card (Fin 1) := by
  dsimp only
  let p : BlockSpace (fun _ : Unit ↦ Fin 2) () :=
    WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
  have hp : p ∈ simplexBlock (fun _ : Unit ↦ Fin 2) () :=
    mem_simplexBlock_iff.mpr ⟨fun _ ↦ by norm_num, by simp [p]⟩
  obtain ⟨V, hV, _, _, hB⟩ := exists_factor_BBlock hp
  refine ⟨hp, V, hV, ?_⟩
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun j ↦ Real.sqrt (p.ofLp j))
  let Λ : Matrix (Fin 2) (Fin (Fintype.card (Fin 2) - 1)) ℝ := D * V
  have hDD : D * D = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext j₁ j₂
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, p]
    by_cases h12 : j₁ = j₂
    · subst h12; simp only [↓reduceIte, mul_one, Real.sqrt_inv, one_div]
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    · simp [h12]
  have hLtL : Λᵀ * Λ = (1 / 2 : ℝ) • (1 : Matrix (Fin (Fintype.card (Fin 2) - 1))
      (Fin (Fintype.card (Fin 2) - 1)) ℝ) := by
    have hVtV : Vᵀ * V = 1 := Matrix.isOrthonormalCols_iff.mp hV
    calc Λᵀ * Λ = (Vᵀ * Dᵀ) * (D * V) := by simp only [Λ, Matrix.transpose_mul]
      _ = Vᵀ * (D * D) * V := by simp only [D, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = (1 / 2 : ℝ) • (Vᵀ * V) := by rw [hDD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = (1 / 2 : ℝ) • 1 := by rw [hVtV]
  have hBdet : (BBlock p).det = 0 := by rw [Matrix.det_fin_two]; simp [BBlock_apply, p]; ring
  have hPD : (Λᵀ * Λ).PosDef := by rw [hLtL]; exact Matrix.PosDef.one.smul (by norm_num)
  exact ⟨hB, hBdet, hPD, hPD.det_pos, by decide⟩

end Remark5bErratum

section ToyExampleErratum

/-- **Example 1 (`output.tex:1261`) cross-Hessian transpose discrepancy**: at
`h = (1/3, 2/3) ∈ ℋ` and `y = (1, 0) ∈ 𝒞`, `∇_y ∇_h g(h, y) = (yᵀ h) I + y hᵀ` differs from the
transposed formula `(yᵀ h) I + h yᵀ` written in `output.tex:1261`. -/
theorem toyExample_crossHessianYH_transpose_false :
    let h : LowerSpace Unit (fun _ ↦ Fin 2) :=
      WithLp.toLp 2 (fun p : Σ _ : Unit, Fin 2 ↦ if p.2 = 0 then (1 / 3 : ℝ) else 2 / 3)
    let y : UpperSpace (Σ _ : Unit, Fin 2) :=
      WithLp.toLp 2 (fun p : Σ _ : Unit, Fin 2 ↦ if p.2 = 0 then (1 : ℝ) else 0)
    h ∈ simplexProd Unit (fun _ ↦ Fin 2) ∧
      y ∈ toyExampleC Unit (fun _ ↦ Fin 2) ∧
      crossHessianYH (fun z ↦ toyExampleG (fstLower z) (sndUpper z)) h y ≠
        (∑ p, h.ofLp p * y.ofLp p) • (1 : Matrix (Σ _ : Unit, Fin 2) (Σ _ : Unit, Fin 2) ℝ) +
          Matrix.vecMulVec h.ofLp y.ofLp := by
  dsimp only
  let h : LowerSpace Unit (fun _ ↦ Fin 2) :=
    WithLp.toLp 2 (fun p : Σ _ : Unit, Fin 2 ↦ if p.2 = 0 then (1 / 3 : ℝ) else 2 / 3)
  let y : UpperSpace (Σ _ : Unit, Fin 2) :=
    WithLp.toLp 2 (fun p : Σ _ : Unit, Fin 2 ↦ if p.2 = 0 then (1 : ℝ) else 0)
  have hh : h ∈ simplexProd Unit (fun _ ↦ Fin 2) := by
    rw [mem_simplexProd_iff]
    intro i; cases i
    refine ⟨fun j ↦ by fin_cases j <;> norm_num [h], by
      simp [h, Fin.sum_univ_two]; norm_num⟩
  have hy : y ∈ toyExampleC Unit (fun _ ↦ Fin 2) := by
    rw [mem_toyExampleC_iff]
    refine (sq_le_sq₀ (norm_nonneg y) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, Fintype.sum_unique, Fin.sum_univ_two]
    simp [y]
  refine ⟨hh, hy, fun heq ↦ ?_⟩
  rw [crossHessianYH_toyExampleG] at heq
  have hent := congr_fun (congr_fun heq ⟨(), 0⟩) ⟨(), 1⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.isValue, zero_ne_one, ↓reduceIte,
    mul_zero, zero_add] at hent
  norm_num at hent

end ToyExampleErratum

section Lemma6ProofErratum

private def bilinearCoordLowerCLM (p : Σ _ : Unit, Fin 2) :
    LowerSpace Unit (fun _ ↦ Fin 2) →L[ℝ] ℝ where
  toFun h := h.ofLp p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 _ p

private def bilinearCoordUpperCLM : UpperSpace Unit →L[ℝ] ℝ where
  toFun y := y.ofLp ()
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 _ ()

private noncomputable def bilinearG (z : JointSpace Unit (fun _ ↦ Fin 2) Unit) : ℝ :=
  (sndUpper z).ofLp () * ((fstLower z).ofLp ⟨(), 0⟩ - (fstLower z).ofLp ⟨(), 1⟩)

private lemma bilinearG_joinZY (h : LowerSpace Unit (fun _ ↦ Fin 2)) (y : UpperSpace Unit) :
    bilinearG (joinZY h y) = y.ofLp () * (h.ofLp ⟨(), 0⟩ - h.ofLp ⟨(), 1⟩) := by
  simp [bilinearG]

private lemma contDiff_bilinearG : ContDiff ℝ 2 bilinearG := by
  let tCLM : JointSpace Unit (fun _ ↦ Fin 2) Unit →L[ℝ] ℝ :=
    bilinearCoordUpperCLM.comp sndUpperCLM
  let cCLM (p : Σ _ : Unit, Fin 2) : JointSpace Unit (fun _ ↦ Fin 2) Unit →L[ℝ] ℝ :=
    (bilinearCoordLowerCLM p).comp fstLowerCLM
  have heq : bilinearG = fun z ↦ tCLM z * (cCLM ⟨(), 0⟩ z - cCLM ⟨(), 1⟩ z) := by
    ext z
    change (sndUpper z).ofLp () * ((fstLower z).ofLp ⟨(), 0⟩ - (fstLower z).ofLp ⟨(), 1⟩) =
      (sndUpperCLM z).ofLp () * ((fstLowerCLM z).ofLp ⟨(), 0⟩ - (fstLowerCLM z).ofLp ⟨(), 1⟩)
    rw [sndUpperCLM_apply, fstLowerCLM_apply]
  rw [heq]
  exact tCLM.contDiff.mul ((cCLM ⟨(), 0⟩).contDiff.sub (cCLM ⟨(), 1⟩).contDiff)

private lemma gradH_bilinearG (h : LowerSpace Unit (fun _ ↦ Fin 2)) (y : UpperSpace Unit) :
    gradH bilinearG h y = WithLp.toLp 2 (fun p : Σ _ : Unit, Fin 2 ↦
      if p.2 = 0 then y.ofLp () else -y.ofLp ()) := by
  let v : LowerSpace Unit (fun _ ↦ Fin 2) := WithLp.toLp 2 (fun p : Σ _ : Unit, Fin 2 ↦
    if p.2 = 0 then y.ofLp () else -y.ofLp ())
  rw [gradH_eq_gradient bilinearG (contDiff_bilinearG.differentiable (by simp)).differentiableAt]
  have hinner : (fun h' : LowerSpace Unit (fun _ ↦ Fin 2) ↦ bilinearG (joinZY h' y)) =
      fun h' ↦ ⟪v, h'⟫_ℝ := by
    ext h'
    rw [bilinearG_joinZY, PiLp.inner_apply, Fintype.sum_sigma, Fintype.sum_unique,
      Fin.sum_univ_two]
    simp [v, RCLike.inner_apply]; ring
  rw [hinner]
  exact (hasGradientAt_iff_hasFDerivAt.mpr
    (InnerProductSpace.toDual ℝ (LowerSpace Unit (fun _ ↦ Fin 2)) v).hasFDerivAt).gradient

private lemma hessianH_bilinearG (h : LowerSpace Unit (fun _ ↦ Fin 2)) (y : UpperSpace Unit) :
    hessianH bilinearG h y = 0 := by
  let c : LowerSpace Unit (fun _ ↦ Fin 2) := WithLp.toLp 2 (fun p : Σ _ : Unit, Fin 2 ↦
    if p.2 = 0 then y.ofLp () else -y.ofLp ())
  have hconst : (fun h' ↦ gradH bilinearG h' y) = Function.const _ c :=
    funext fun h' ↦ gradH_bilinearG h' y
  ext p q; rw [hessianH_apply, hconst, fderiv_const]; simp

private lemma crossHessianYH_bilinearG (h : LowerSpace Unit (fun _ ↦ Fin 2))
    (y : UpperSpace Unit) :
    crossHessianYH bilinearG h y = Matrix.of (fun (p : Σ _ : Unit, Fin 2) (_ : Unit) ↦
      if p.2 = 0 then (1 : ℝ) else -1) := by
  let L_toLp : ((Σ _ : Unit, Fin 2) → ℝ) →L[ℝ] LowerSpace Unit (fun _ ↦ Fin 2) :=
    ((EuclideanSpace.equiv (Σ _ : Unit, Fin 2) ℝ).symm :
      ((Σ _ : Unit, Fin 2) → ℝ) →L[ℝ] LowerSpace Unit (fun _ ↦ Fin 2))
  have hcoord (p : Σ _ : Unit, Fin 2) :
      HasFDerivAt (fun y' : UpperSpace Unit ↦ if p.2 = 0 then y'.ofLp () else -y'.ofLp ())
        ((if p.2 = 0 then (1 : ℝ) else -1) • bilinearCoordUpperCLM) y := by
    have hfun : (fun y' : UpperSpace Unit ↦ if p.2 = 0 then y'.ofLp () else -y'.ofLp ()) =
        ((if p.2 = 0 then (1 : ℝ) else -1) • bilinearCoordUpperCLM) :=
      funext fun y' ↦ by by_cases hp : p.2 = 0 <;> simp [hp] <;> rfl
    rw [hfun]; exact ((if p.2 = 0 then (1 : ℝ) else -1) • bilinearCoordUpperCLM).hasFDerivAt
  have hfd : HasFDerivAt (fun y' ↦ gradH bilinearG h y')
      (L_toLp.comp (ContinuousLinearMap.pi fun p ↦
        (if p.2 = 0 then (1 : ℝ) else -1) • bilinearCoordUpperCLM)) y :=
    (L_toLp.hasFDerivAt.comp y (hasFDerivAt_pi.mpr hcoord)).congr_of_eventuallyEq
      (Eventually.of_forall fun y' ↦ gradH_bilinearG h y')
  ext p a; cases a; rw [crossHessianYH_apply, hfd.fderiv]
  change (if p.2 = 0 then (1 : ℝ) else -1) * (EuclideanSpace.single () (1 : ℝ)).ofLp () =
    if p.2 = 0 then (1 : ℝ) else -1
  simp

private lemma spectralNorm_colUnit_le (A : Matrix (Σ _ : Unit, Fin 2) Unit ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hsum : ∑ p : Σ _ : Unit, Fin 2, A p () ^ 2 ≤ C ^ 2) :
    Matrix.spectralNorm A ≤ C := by
  refine (Matrix.spectralNorm_le_iff hC).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))).mp ?_
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 =
      (∑ p : Σ _ : Unit, Fin 2, A p () ^ 2) * (x.ofLp () ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fintype.sum_unique,
      Real.norm_eq_abs, sq_abs, mul_pow]
  have hx : ‖x‖ ^ 2 = x.ofLp () ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_unique, Real.norm_eq_abs, sq_abs]
  rw [hsq, mul_pow, hx]
  exact mul_le_mul_of_nonneg_right hsum (sq_nonneg _)

/-- Bilinear `ProblemData` instance with `τ_g^h = τ_g^y = 0` but nonconstant `B(h*(y))`, used
to refute the omitted `B(h*(y))` term in the Lemma 6 proof (`output.tex:1833–1836`). -/
noncomputable def bilinearData : ProblemData Unit (fun _ ↦ Fin 2) Unit where
  f := 0
  g := bilinearG
  C := Metric.closedBall 0 1
  Uh := Set.univ
  Uy := Set.univ
  η := 1; Lf := 1; Ωf := 0; Lg := 0; Ωg := 2; τgh := 0; τgy := 0; ρgh := 0; ρgy := 0; Λgyh := 2
  hC_nonempty := ⟨0, by simp⟩
  hC_closed := Metric.isClosed_closedBall
  hC_convex := convex_closedBall 0 1
  hUh_open := isOpen_univ
  hUh_cov := Set.subset_univ _
  hUy_open := isOpen_univ
  hUy_cov := Set.subset_univ _
  hf_diff := differentiableOn_const 0
  hg_contDiff := contDiff_bilinearG.contDiffOn
  hg_convex := fun y _ ↦ ⟨convex_nonnegOrthant, fun h₁ _ h₂ _ a b _ _ _ ↦ by
    simp only [bilinearG_joinZY, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩
  hη_pos := by norm_num
  hLf_pos := by norm_num
  hΩf_nonneg := by norm_num
  hLg_nonneg := by norm_num
  hΩg_pos := by norm_num
  hτgh_nonneg := by norm_num
  hτgy_nonneg := by norm_num
  hρgh_nonneg := by norm_num
  hρgy_nonneg := by norm_num
  hΛgyh_pos := by norm_num
  hU1 := fun _ _ _ _ _ _ _ _ ↦ by simp
  hU2 := fun _ _ _ _ ↦ by simp
  hL1 := fun _ _ _ _ _ _ ↦ by rw [gradH_bilinearG, gradH_bilinearG, sub_self, norm_zero, zero_mul]
  hL2 := fun h _ y hy ↦ by
    have hball : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hy1 : |y.ofLp ()| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp <| by
      rw [← show ‖y‖ ^ 2 = |y.ofLp ()| ^ 2 by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_unique, Real.norm_eq_abs, sq_abs]]
      exact pow_le_pow_left₀ (norm_nonneg y) hball 2
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [gradH_bilinearG, EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, Fintype.sum_unique,
      Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, norm_neg, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_abs (y.ofLp ()), abs_nonneg (y.ofLp ())]
  hL3_cross := fun _ _ _ _ _ _ ↦ by
    rw [crossHessianYH_bilinearG, crossHessianYH_bilinearG, sub_self,
      Matrix.spectralNorm_zero, zero_mul]
  hL3_hess := fun _ _ _ _ _ _ ↦ by
    rw [hessianH_bilinearG, hessianH_bilinearG, sub_self, Matrix.spectralNorm_zero, zero_mul]
  hL4 := fun _ _ _ _ ↦ by rw [hessianH_bilinearG, Matrix.spectralNorm_zero]
  hL5 := fun _ _ _ _ ↦ spectralNorm_colUnit_le _ (by norm_num) <| by
    rw [crossHessianYH_bilinearG, Fintype.sum_sigma, Fintype.sum_unique, Fin.sum_univ_two]
    simp; norm_num
  hL6_cross := fun _ _ _ _ _ _ ↦ by
    rw [crossHessianYH_bilinearG, crossHessianYH_bilinearG, sub_self,
      Matrix.spectralNorm_zero, zero_mul]
  hL6_hess := fun _ _ _ _ _ _ ↦ by
    rw [hessianH_bilinearG, hessianH_bilinearG, sub_self, Matrix.spectralNorm_zero, zero_mul]

private lemma bilinearData_C_eq : bilinearData.C = Metric.closedBall 0 1 := by
  dsimp [bilinearData]

private lemma bilinearData_g_eq : bilinearData.g = bilinearG := by
  dsimp [bilinearData]

private lemma bilinearData_η_eq : bilinearData.η = 1 := by
  dsimp [bilinearData]

private lemma bilinearData_τgh_eq : bilinearData.τgh = 0 := by
  dsimp [bilinearData]

private lemma bilinearData_τgy_eq : bilinearData.τgy = 0 := by
  dsimp [bilinearData]

private lemma bilinearData_Uy_eq : bilinearData.Uy = Set.univ := by
  dsimp [bilinearData]

private lemma hStar_eq_of_const_gradGEta {h : LowerSpace Unit (fun _ ↦ Fin 2)}
    (y : UpperSpace Unit) (hpos : h ∈ posSimplexProd Unit (fun _ ↦ Fin 2))
    (c : ℝ) (hc : ∀ j : Fin 2, (gradGEta bilinearData h y).ofLp ⟨(), j⟩ = c) :
    h = hStar bilinearData y := by
  refine (hStar_isMin_unique bilinearData (bilinearData_Uy_eq ▸ Set.mem_univ _)
    ((isLowerOpt_iff_variational bilinearData (bilinearData_Uy_eq ▸ Set.mem_univ _) hpos).mpr
      fun h' hh' ↦ ?_))
  have hs' := mem_simplexProd_iff.mp hh'
  have hs := mem_simplexProd_iff.mp (mem_posSimplexProd_iff.mp hpos).1
  rw [inner_lowerSpace_eq_sum_blockVec]
  refine (Finset.sum_eq_zero fun i _ ↦ ?_).ge
  cases i
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, blockVec_apply, PiLp.sub_apply,
    hc, ← Finset.sum_mul, Finset.sum_sub_distrib, (hs' ()).2, (hs ()).2, sub_self, zero_mul]

private lemma hStar_bilinear_zero :
    (hStar bilinearData 0).ofLp ⟨(), 0⟩ = 1 / 2 ∧
      (hStar bilinearData 0).ofLp ⟨(), 1⟩ = 1 / 2 := by
  let h₁ : LowerSpace Unit (fun _ ↦ Fin 2) := barycenterSimplexProd Unit (fun _ ↦ Fin 2)
  have hpos : h₁ ∈ posSimplexProd Unit (fun _ ↦ Fin 2) :=
    mem_posSimplexProd_iff.mpr ⟨barycenterSimplexProd_mem_simplexProd, fun p ↦ by
      simp [h₁, barycenterSimplexProd_apply]⟩
  have heq := hStar_eq_of_const_gradGEta 0 hpos (Real.log (1 / 2 : ℝ)) fun j ↦ by
    rw [gradGEta_apply, bilinearData_g_eq, bilinearData_η_eq, gradH_bilinearG]
    simp [h₁, barycenterSimplexProd_apply]
  rw [← heq]; simp [h₁, barycenterSimplexProd_apply]

private lemma hStar_bilinear_one :
    (hStar bilinearData (WithLp.toLp 2 (fun _ : Unit ↦ (1 : ℝ)))).ofLp ⟨(), 0⟩ =
        Real.exp (-1) / (Real.exp (-1) + Real.exp 1) ∧
      (hStar bilinearData (WithLp.toLp 2 (fun _ : Unit ↦ (1 : ℝ)))).ofLp ⟨(), 1⟩ =
        Real.exp 1 / (Real.exp (-1) + Real.exp 1) := by
  let y₂ : UpperSpace Unit := WithLp.toLp 2 (fun _ : Unit ↦ (1 : ℝ))
  let den : ℝ := Real.exp (-1) + Real.exp 1
  have hden : 0 < den := add_pos (Real.exp_pos _) (Real.exp_pos _)
  let h₂ : LowerSpace Unit (fun _ ↦ Fin 2) := WithLp.toLp 2 fun p : Σ _ : Unit, Fin 2 ↦
    if p.2 = 0 then Real.exp (-1) / den else Real.exp 1 / den
  have hpos : h₂ ∈ posSimplexProd Unit (fun _ ↦ Fin 2) := by
    refine mem_posSimplexProd_iff.mpr ⟨mem_simplexProd_iff.mpr fun i ↦ ⟨fun j ↦ ?_, ?_⟩, ?_⟩
    · cases i; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · change 0 ≤ Real.exp (-1) / den; positivity
      · change 0 ≤ Real.exp 1 / den; positivity
    · cases i; simp only [Fin.sum_univ_two, h₂, Fin.isValue, ↓reduceIte, one_ne_zero, ← add_div]
      exact div_self hden.ne'
    · intro ⟨i, j⟩; cases i; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · change 0 < Real.exp (-1) / den; positivity
      · change 0 < Real.exp 1 / den; positivity
  have heq := hStar_eq_of_const_gradGEta y₂ hpos (-Real.log den) fun j ↦ by
    rw [gradGEta_apply, bilinearData_g_eq, bilinearData_η_eq, gradH_bilinearG, one_mul]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · change (1 : ℝ) + Real.log (Real.exp (-1) / den) = -Real.log den
      rw [Real.log_div (Real.exp_pos _).ne' hden.ne', Real.log_exp]; ring
    · change -(1 : ℝ) + Real.log (Real.exp 1 / den) = -Real.log den
      rw [Real.log_div (Real.exp_pos _).ne' hden.ne', Real.log_exp]; ring
  rw [← heq]; simp [h₂, den]

/-- **Lemma 6 proof `U_*` bound failure (`output.tex:1833–1836`)**: on `bilinearData`
(`τ_g^h = τ_g^y = 0`), the bound `ᾱ (τ_g^y + τ_g^h C₀) ‖y₁ - y₂‖` written in the proof of Lemma 6
vanishes (`0`), whereas `‖U_*(y₁) - U_*(y₂)‖ > 0` due to the `B(h*(y))` variation. -/
theorem lemma6_proof_UStar_bound_false :
    let y₁ : UpperSpace Unit := 0
    let y₂ : UpperSpace Unit := WithLp.toLp 2 (fun _ : Unit ↦ (1 : ℝ))
    y₁ ∈ bilinearData.C ∧ y₂ ∈ bilinearData.C ∧
      bilinearData.barAlpha * (bilinearData.τgy + bilinearData.τgh * bilinearData.C0Const) *
          ‖y₁ - y₂‖ <
        Matrix.spectralNorm
          (UStar bilinearData bilinearData.barAlpha y₁ -
            UStar bilinearData bilinearData.barAlpha y₂) := by
  dsimp only
  let y₁ : UpperSpace Unit := 0
  let y₂ : UpperSpace Unit := WithLp.toLp 2 (fun _ : Unit ↦ (1 : ℝ))
  have hy₁ : y₁ ∈ bilinearData.C := by rw [bilinearData_C_eq]; simp [y₁]
  have hy₂ : y₂ ∈ bilinearData.C := by
    rw [bilinearData_C_eq, Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg y₂) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_unique]; simp [y₂]
  have hLHS : bilinearData.barAlpha *
      (bilinearData.τgy + bilinearData.τgh * bilinearData.C0Const) * ‖y₁ - y₂‖ = 0 := by
    rw [bilinearData_τgy_eq, bilinearData_τgh_eq]; ring
  refine ⟨hy₁, hy₂, ?_⟩
  rw [hLHS]
  let A := UStar bilinearData bilinearData.barAlpha y₁ -
    UStar bilinearData bilinearData.barAlpha y₂
  have hB_entry (y : UpperSpace Unit) :
      (UStar bilinearData bilinearData.barAlpha y) ⟨(), 0⟩ () =
        -bilinearData.barAlpha * (2 * (hStar bilinearData y).ofLp ⟨(), 0⟩ *
          (hStar bilinearData y).ofLp ⟨(), 1⟩) := by
    have hs := (mem_simplexProd_iff.mp (hStar_mem_simplexProd bilinearData y)) ()
    have hsum : (hStar bilinearData y).ofLp ⟨(), 0⟩ + (hStar bilinearData y).ofLp ⟨(), 1⟩ = 1 :=
      by simpa [Fin.sum_univ_two] using hs.2
    rw [UStar_def, UMat_def, bilinearData_g_eq, crossHessianYH_bilinearG]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_sigma,
      Fintype.sum_unique, Fin.sum_univ_two, BMat_apply, ↓reduceDIte, BBlock_apply,
      blockVec_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.zero_ne_one, one_ne_zero]
    have h01 : (hStar bilinearData y).ofLp ⟨(), 0⟩ -
        (hStar bilinearData y).ofLp ⟨(), 0⟩ * (hStar bilinearData y).ofLp ⟨(), 0⟩ =
        (hStar bilinearData y).ofLp ⟨(), 0⟩ * (hStar bilinearData y).ofLp ⟨(), 1⟩ := by
      have h1 : 1 - (hStar bilinearData y).ofLp ⟨(), 0⟩ = (hStar bilinearData y).ofLp ⟨(), 1⟩ := by
        linarith
      calc (hStar bilinearData y).ofLp ⟨(), 0⟩ -
            (hStar bilinearData y).ofLp ⟨(), 0⟩ * (hStar bilinearData y).ofLp ⟨(), 0⟩
          = (hStar bilinearData y).ofLp ⟨(), 0⟩ * (1 - (hStar bilinearData y).ofLp ⟨(), 0⟩) := by
            ring
        _ = (hStar bilinearData y).ofLp ⟨(), 0⟩ * (hStar bilinearData y).ofLp ⟨(), 1⟩ := by rw [h1]
    rw [h01]; ring
  have hA_ne : A ⟨(), 0⟩ () ≠ 0 := by
    dsimp only [A]
    rw [Matrix.sub_apply, hB_entry y₁, hB_entry y₂, hStar_bilinear_zero.1, hStar_bilinear_zero.2,
      hStar_bilinear_one.1, hStar_bilinear_one.2]
    have hprod : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos 1).ne']
    have hden_pos : 0 < Real.exp (-1) + Real.exp 1 := add_pos (Real.exp_pos _) (Real.exp_pos _)
    have hgt2 : 2 < Real.exp (-1) + Real.exp 1 := by
      have hsq : 0 < (Real.exp 1 - 1) ^ 2 / Real.exp 1 :=
        div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr one_pos).ne'))
          (Real.exp_pos 1)
      have hid : (Real.exp 1 - 1) ^ 2 / Real.exp 1 = Real.exp (-1) + Real.exp 1 - 2 := by
        rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']; ring
      linarith
    have hlt : 2 * (Real.exp (-1) / (Real.exp (-1) + Real.exp 1) *
        (Real.exp 1 / (Real.exp (-1) + Real.exp 1))) < 2 * ((1 / 2 : ℝ) * (1 / 2 : ℝ)) := by
      have h1 : 2 * (Real.exp (-1) / (Real.exp (-1) + Real.exp 1) *
          (Real.exp 1 / (Real.exp (-1) + Real.exp 1))) = 2 / (Real.exp (-1) + Real.exp 1) ^ 2 := by
        rw [div_mul_div_comm, hprod, mul_div_assoc', mul_one, ← sq]
      have h4 : (4 : ℝ) < (Real.exp (-1) + Real.exp 1) ^ 2 := by nlinarith
      rw [h1, show (2 : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ)) = 1 / 2 by norm_num]
      exact (div_lt_div_iff₀ (sq_pos_of_pos hden_pos) (by norm_num)).mpr (by linarith)
    intro heq
    have hα : bilinearData.barAlpha ≠ 0 := bilinearData.barAlpha_pos.ne'
    have hdiff : -bilinearData.barAlpha * (2 * (1 / 2 : ℝ) * (1 / 2 : ℝ) -
        2 * (Real.exp (-1) / (Real.exp (-1) + Real.exp 1) *
          (Real.exp 1 / (Real.exp (-1) + Real.exp 1)))) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h0 | h0
    · exact hα (neg_eq_zero.mp h0)
    · linarith
  let e0 : UpperSpace Unit := EuclideanSpace.single () (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg e0) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_unique]; simp [e0]
  have hAx_ne : A.toEuclideanLin e0 ≠ 0 := fun hz ↦ hA_ne <| by
    have h0 := congrArg (fun v : LowerSpace Unit (fun _ ↦ Fin 2) ↦ v.ofLp ⟨(), 0⟩) hz
    simpa [e0, Matrix.toLpLin_apply, Matrix.mulVec_single_one] using h0
  have hsp := Matrix.norm_toEuclideanLin_le_spectralNorm A e0
  rw [he0_norm, mul_one] at hsp
  exact lt_of_lt_of_le (norm_pos_iff.mpr hAx_ne) hsp

end Lemma6ProofErratum

section Lemma9Erratum

private lemma BBlock_mul_diagInv_mul_BBlock {ι : Type*} {β : ι → Type*} {i : ι}
    [∀ k, Fintype (β k)] [DecidableEq (β i)] {p : BlockSpace β i}
    (hp : p ∈ simplexBlock β i) (hp_pos : ∀ j, p.ofLp j ≠ 0) :
    BBlock p * Matrix.diagonal (fun j ↦ (p.ofLp j)⁻¹) * BBlock p = BBlock p := by
  have hsum : ∑ j : β i, p.ofLp j = 1 := (mem_simplexBlock_iff.mp hp).2
  have hBD : BBlock p * Matrix.diagonal (fun j ↦ (p.ofLp j)⁻¹) =
      Matrix.of fun j₁ j ↦ (if j₁ = j then (1 : ℝ) else 0) - p.ofLp j₁ := by
    ext j₁ j; rw [Matrix.mul_diagonal, BBlock_apply]
    by_cases hj : j₁ = j
    · subst hj; simp [sub_mul, mul_inv_cancel₀ (hp_pos j₁)]
    · simp [hj, mul_assoc, mul_inv_cancel₀ (hp_pos j)]
  rw [hBD]; ext j₁ j₂; rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  have hcol : ∑ j : β i, BBlock p j j₂ = 0 := by
    simp only [BBlock_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, ← Finset.sum_mul, hsum, one_mul, sub_self]
  rw [hcol, mul_zero, sub_zero]

private lemma BMat_mul_diagInv_mul_BMat {ι : Type*} {β : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] {h : LowerSpace ι β}
    (hh : h ∈ posSimplexProd ι β) : BMat h * diagInv h * BMat h = BMat h := by
  have hm := mem_posSimplexProd_iff.mp hh
  have hdiag : diagInv h =
      Matrix.blockDiagonal' (fun i ↦ Matrix.diagonal (fun j ↦ ((blockVec h i).ofLp j)⁻¹)) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    by_cases hi : i₁ = i₂
    · subst hi; simp [diagInv_apply, Matrix.blockDiagonal'_apply, Matrix.diagonal_apply]
    · simp [diagInv_apply, Matrix.blockDiagonal'_apply, hi]
  rw [BMat_def, hdiag, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  congr 1; funext i; rw [simplexProd_def] at hm
  exact BBlock_mul_diagInv_mul_BBlock (hm.1 i) fun j ↦ by
    rw [blockVec_apply]; exact (hm.2 ⟨i, j⟩).ne'

private lemma spectralNorm_diagInv_le {ι : Type*} {β : ι → Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
    {Ωg η : ℝ} {h : LowerSpace ι β} (hh : h ∈ interiorSimplexProd ι β Ωg η) :
    Matrix.spectralNorm (diagInv h) ≤ 1 / nuMin ι β Ωg η := by
  have hν : 0 < nuMin ι β Ωg η := nuMin_pos ι β
  rw [interiorSimplexProd_def, mem_nuMinSimplexProd_iff] at hh
  rw [diagInv_def]
  refine spectralNorm_diagonal_le _ (one_div_nonneg.mpr hν.le) fun p ↦ ?_
  rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hν (hh.2 p))), one_div]
  exact inv_anti₀ hν (hh.2 p)

private lemma sin_sq_half_sub_eq (a b : ℝ) :
    4 * Real.sin ((a - b) / 2) ^ 2 =
      (Real.cos b - Real.cos a) ^ 2 + (Real.sin b - Real.sin a) ^ 2 := by
  have hcos : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
    have h1 : Real.cos (a - b) = 2 * Real.cos ((a - b) / 2) ^ 2 - 1 := by
      have h2 := Real.cos_two_mul ((a - b) / 2)
      rwa [show 2 * ((a - b) / 2) = a - b by ring] at h2
    linarith [Real.sin_sq_add_cos_sq ((a - b) / 2)]
  rw [Real.cos_sub] at hcos
  linarith [Real.cos_sq_add_sin_sq b, Real.cos_sq_add_sin_sq a]

private lemma sqrt_two_le_Λgyh_helper
    (P : ProblemData (Fin 2) (fun _ ↦ Fin 2) Unit)
    (unconstrainedG : JointSpace (Fin 2) (fun _ ↦ Fin 2) Unit → ℝ)
    (hPg : P.g = unconstrainedG) (hPC : P.C = Set.univ)
    (hgradG : ∀ h y, gradH unconstrainedG h y = WithLp.toLp 2 (fun p : Σ _ : Fin 2, Fin 2 ↦
      (if p.1 = 0 then Real.cos (y.ofLp ()) else Real.sin (y.ofLp ())) *
        (if p.2 = 0 then 1 else -1))) :
    Real.sqrt 2 ≤ P.Λgyh := by
  let h0 := barycenterSimplexProd (Fin 2) (fun _ ↦ Fin 2)
  have hL5 := P.hL5 h0 barycenterSimplexProd_mem_simplexProd 0 (hPC ▸ Set.mem_univ _)
  let e0 : UpperSpace Unit := EuclideanSpace.single () (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg e0) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_unique]; simp [e0]
  have hsp := (Matrix.norm_toEuclideanLin_le_spectralNorm (crossHessianYH P.g h0 0) e0).trans
    (by simpa [he0] using hL5)
  have hcol (p : Σ _ : Fin 2, Fin 2) :
      ((crossHessianYH P.g h0 0).toEuclideanLin e0).ofLp p =
        (if p.1 = 0 then (0 : ℝ) else 1) * (if p.2 = 0 then 1 else -1) := by
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fintype.sum_unique]
    dsimp only [e0]
    rw [PiLp.single_apply]
    simp only [↓reduceIte, mul_one]
    rw [hPg, crossHessianYH_apply]
    let uCLM : UpperSpace Unit →L[ℝ] ℝ :=
      { toFun := fun y ↦ y.ofLp (), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := PiLp.continuous_apply 2 _ () }
    let L2 : ((Σ _ : Fin 2, Fin 2) → ℝ) →L[ℝ] LowerSpace (Fin 2) (fun _ ↦ Fin 2) :=
      ((EuclideanSpace.equiv (Σ _ : Fin 2, Fin 2) ℝ).symm :
        ((Σ _ : Fin 2, Fin 2) → ℝ) →L[ℝ] LowerSpace (Fin 2) (fun _ ↦ Fin 2))
    have hcoord (q : Σ _ : Fin 2, Fin 2) :
        HasFDerivAt (fun y' : UpperSpace Unit ↦
            (if q.1 = 0 then Real.cos (y'.ofLp ()) else Real.sin (y'.ofLp ())) *
              (if q.2 = 0 then 1 else -1))
          (((if q.1 = 0 then (0 : ℝ) else 1) * (if q.2 = 0 then 1 else -1)) • uCLM) 0 := by
      have ht : HasDerivAt
          (fun t : ℝ ↦ (if q.1 = 0 then Real.cos t else Real.sin t) *
            (if q.2 = 0 then 1 else -1))
          ((if q.1 = 0 then (0 : ℝ) else 1) * (if q.2 = 0 then 1 else -1)) 0 := by
        by_cases hq : q.1 = 0
        · simp only [hq, ↓reduceIte]
          simpa using (Real.hasDerivAt_cos 0).mul_const (if q.2 = 0 then (1 : ℝ) else -1)
        · simp only [hq, ↓reduceIte]
          simpa using (Real.hasDerivAt_sin 0).mul_const (if q.2 = 0 then (1 : ℝ) else -1)
      exact ht.comp_hasFDerivAt 0 uCLM.hasFDerivAt
    have hfd : HasFDerivAt (fun y' ↦ gradH unconstrainedG h0 y')
        (L2.comp (ContinuousLinearMap.pi fun q ↦
          ((if q.1 = 0 then (0 : ℝ) else 1) * (if q.2 = 0 then 1 else -1)) • uCLM)) 0 :=
      (L2.hasFDerivAt.comp 0 (hasFDerivAt_pi.mpr hcoord)).congr_of_eventuallyEq
        (Eventually.of_forall fun y' ↦ hgradG h0 y')
    rw [hfd.fderiv]
    change ((if p.1 = 0 then (0 : ℝ) else 1) * (if p.2 = 0 then 1 else -1)) *
        (EuclideanSpace.single () (1 : ℝ)).ofLp () =
      (if p.1 = 0 then (0 : ℝ) else 1) * (if p.2 = 0 then 1 else -1)
    simp
  have hnorm2 : ‖(crossHessianYH P.g h0 0).toEuclideanLin e0‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [hcol]; norm_num
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) P.hΛgyh_pos.le).mp
    (by rw [Real.sq_sqrt (by norm_num), ← hnorm2]; exact pow_le_pow_left₀ (norm_nonneg _) hsp 2)

private lemma lemma9_body_helper
    (P : ProblemData (Fin 2) (fun _ ↦ Fin 2) Unit)
    (sigmaFn : ℝ → ℝ)
    (unconstrainedG unconstrainedF : JointSpace (Fin 2) (fun _ ↦ Fin 2) Unit → ℝ)
    (hPC : P.C = Set.univ) (hPf : P.f = unconstrainedF) (hPg : P.g = unconstrainedG)
    (hPη : P.η = 1) (hPUy : P.Uy = Set.univ)
    (hhess : ∀ h y, hessianH unconstrainedG h y = 0)
    (hgradG : ∀ h y, gradH unconstrainedG h y = WithLp.toLp 2 (fun p : Σ _ : Fin 2, Fin 2 ↦
      (if p.1 = 0 then Real.cos (y.ofLp ()) else Real.sin (y.ofLp ())) *
        (if p.2 = 0 then 1 else -1)))
    (hgradHF : ∀ h y, gradH unconstrainedF h y = WithLp.toLp 2 (fun p : Σ _ : Fin 2, Fin 2 ↦
      (if p.1 = 0 then -Real.sin (y.ofLp ()) else Real.cos (y.ofLp ())) *
        (if p.2 = 0 then 1 else -1)))
    (hdiff0 : ∀ y, (hStar P y).ofLp ⟨0, 0⟩ - (hStar P y).ofLp ⟨0, 1⟩ =
      sigmaFn (Real.cos (y.ofLp ())))
    (hdiff1 : ∀ y, (hStar P y).ofLp ⟨1, 0⟩ - (hStar P y).ofLp ⟨1, 1⟩ =
      sigmaFn (Real.sin (y.ofLp ())))
    (hsig_sub : ∀ {u₁ u₂ : ℝ}, |u₁| ≤ 1 → |u₂| ≤ 1 →
      (1 / 9 : ℝ) * |u₁ - u₂| ≤ |sigmaFn u₁ - sigmaFn u₂|)
    (hgradF0 : ∀ y, gradient (FObj P) y = 0)
    (hgradYF : ∀ y, 1 / 9 ≤ (gradY unconstrainedF (hStar P y) y).ofLp () ∧
      (gradY unconstrainedF (hStar P y) y).ofLp () ≤ 1)
    {aStep bStep : ℝ} {D : ℕ}
    {h0 : LowerSpace (Fin 2) (fun _ ↦ Fin 2)} {y0 : UpperSpace Unit}
    (ha_pos : 0 < aStep) (ha_le : aStep ≤ P.barAlpha) (hD : D0Nat P aStep ≤ D)
    (hb_pos : 0 < bStep)
    (hb_le : bStep ≤ nuMin (Fin 2) (fun _ ↦ Fin 2) P.Ωg P.η * gammaConst P aStep D /
      (3 * Real.sqrt 2 * P.C0Const))
    (hy0 : y0 ∈ P.C)
    (hh0 : h0 ∈ interiorSimplexProd (Fin 2) (fun _ ↦ Fin 2) P.Ωg P.η) :
    ∃ k : ℕ,
      (1 - gammaConst P aStep D / 4) ^ k *
          errH P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 0 0 +
        C1DConst P D aStep * (1 - gammaConst P aStep D / 4) ^ k +
        (gammaConst P aStep D / 4) * ∑ ℓ ∈ Finset.range k,
          (1 - gammaConst P aStep D / 4) ^ (k - 1 - ℓ) *
            ‖gradient (FObj P) (algoY P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 ℓ) +
              zNormal P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 ℓ‖ ^ 2 <
        errH P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 k 0 := by
  by_contra hnot; push Not at hnot
  set αstep : ℕ → ℝ := fun _ ↦ aStep
  set βstep : ℕ → ℝ := fun _ ↦ bStep
  set γ : ℝ := gammaConst P aStep D
  set ν : ℝ := nuMin (Fin 2) (fun _ ↦ Fin 2) P.Ωg P.η
  have hα_lmi : aStep ≤ 1 / (2 * (P.Lg ^ 2 / P.η + P.η)) := ha_le.trans P.barAlpha_le_lmi_bound
  have hα1 : P.η * aStep ≤ 1 := (eta_mul_le_half P hα_lmi).trans (by norm_num)
  have hα_tilde : aStep ≤ P.tildeAlpha := ha_le.trans (P.barAlpha_def ▸ min_le_left _ _)
  have h1a_pos : 0 < 1 - aStep := by
    have h := one_sub_eta_mul_pos P hα_lmi; rwa [hPη, one_mul] at h
  have h1a_le1 : 1 - aStep ≤ 1 := by linarith
  have hγ_pos : 0 < γ := gammaConst_pos P ha_pos ha_le hD
  have hγ_lt1 : γ < 1 := gammaConst_lt_one P ha_le D
  have hr_pos : 0 < 1 - γ / 4 := by linarith
  have hr_lt1 : 1 - γ / 4 < 1 := by linarith
  have herr_nn (k : ℕ) : 0 ≤ errH P D αstep βstep h0 y0 k 0 := by
    have h := (errH_le P D αstep βstep hy0 hh0 (fun _ ↦ ha_pos.le) (fun _ ↦ hα1) (k := k)
      ha_pos hα_tilde 0).1
    linarith [sq_nonneg ‖hStar P (algoY P D αstep βstep h0 y0 k) -
      algoH P D αstep βstep h0 y0 k 0‖]
  have hle_pow (k : ℕ) : errH P D αstep βstep h0 y0 k 0 ≤
      (1 - γ / 4) ^ k * (errH P D αstep βstep h0 y0 0 0 + C1DConst P D aStep) := by
    have hk := hnot k
    have hsum0 : ∑ ℓ ∈ Finset.range k, (1 - γ / 4) ^ (k - 1 - ℓ) *
        ‖gradient (FObj P) (algoY P D αstep βstep h0 y0 ℓ) +
          zNormal P D αstep βstep h0 y0 ℓ‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun ℓ _ ↦ by
        rw [hgradF0, zNormal_eq_zero_of_C_eq_univ P D αstep βstep h0 y0 ℓ hPC hb_pos,
          add_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
    rw [hsum0, mul_zero, add_zero] at hk
    linarith
  have htend_err : Tendsto (fun k : ℕ ↦ errH P D αstep βstep h0 y0 k 0) atTop (𝓝 0) := by
    have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_mul] using hpow0.mul_const _) herr_nn hle_pow
  have htend_sqrt : Tendsto (fun k : ℕ ↦ Real.sqrt (errH P D αstep βstep h0 y0 k 0))
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using htend_err.sqrt
  have hpow_le : (1 - P.η * aStep) ^ D ≤ 1 := by
    rw [hPη, one_mul]; exact pow_le_one₀ h1a_pos.le h1a_le1
  have hdist_kD (k : ℕ) : ‖hStar P (algoY P D αstep βstep h0 y0 k) -
      algoH P D αstep βstep h0 y0 k D‖ ≤
      Real.sqrt (2 * errH P D αstep βstep h0 y0 k 0) := by
    have h2 := errH_le P D αstep βstep hy0 hh0 (fun _ ↦ ha_pos.le) (fun _ ↦ hα1) ha_pos
      hα_tilde D (k := k)
    have hmul := mul_le_mul_of_nonneg_left hpow_le (herr_nn k)
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      ((by linarith [h2.1, h2.2, hmul] : _ ≤ 2 * errH P D αstep βstep h0 y0 k 0).trans_eq
        (Real.sq_sqrt (by linarith [herr_nn k])).symm)
  have htend_hdiff : Tendsto (fun k : ℕ ↦
      ‖hStar P (algoY P D αstep βstep h0 y0 (k + 1)) -
        hStar P (algoY P D αstep βstep h0 y0 k)‖) atTop (𝓝 0) := by
    have hle_k (k : ℕ) : ‖hStar P (algoY P D αstep βstep h0 y0 (k + 1)) -
        hStar P (algoY P D αstep βstep h0 y0 k)‖ ≤
        Real.sqrt (2 * errH P D αstep βstep h0 y0 (k + 1) 0) +
          Real.sqrt (2 * errH P D αstep βstep h0 y0 k 0) := by
      have h1 := (errH_le P D αstep βstep hy0 hh0 (fun _ ↦ ha_pos.le) (fun _ ↦ hα1) ha_pos
        hα_tilde 0 (k := k + 1)).1
      have hk1 : ‖hStar P (algoY P D αstep βstep h0 y0 (k + 1)) -
          algoH P D αstep βstep h0 y0 k D‖ ≤
          Real.sqrt (2 * errH P D αstep βstep h0 y0 (k + 1) 0) := by
        rw [← algoH0_succ P D αstep βstep h0 y0 k, ← algoH_zero P D αstep βstep h0 y0 (k + 1)]
        exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
          ((by linarith [h1] : _ ≤ 2 * errH P D αstep βstep h0 y0 (k + 1) 0).trans_eq
            (Real.sq_sqrt (by linarith [herr_nn (k + 1)])).symm)
      have htri : ‖hStar P (algoY P D αstep βstep h0 y0 (k + 1)) -
          hStar P (algoY P D αstep βstep h0 y0 k)‖ ≤
          ‖hStar P (algoY P D αstep βstep h0 y0 (k + 1)) - algoH P D αstep βstep h0 y0 k D‖ +
            ‖algoH P D αstep βstep h0 y0 k D - hStar P (algoY P D αstep βstep h0 y0 k)‖ := by
        rw [show hStar P (algoY P D αstep βstep h0 y0 (k + 1)) -
              hStar P (algoY P D αstep βstep h0 y0 k) =
            (hStar P (algoY P D αstep βstep h0 y0 (k + 1)) - algoH P D αstep βstep h0 y0 k D) +
              (algoH P D αstep βstep h0 y0 k D - hStar P (algoY P D αstep βstep h0 y0 k)) by abel]
        exact norm_add_le _ _
      exact htri.trans (add_le_add hk1 (by rw [norm_sub_rev]; exact hdist_kD k))
    have ht0 : Tendsto (fun k : ℕ ↦ Real.sqrt (2 * errH P D αstep βstep h0 y0 k 0))
        atTop (𝓝 0) := by
      simpa only [mul_zero, Real.sqrt_zero] using (htend_err.const_mul 2).sqrt
    have ht1 := (tendsto_add_atTop_iff_nat 1).mpr ht0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using ht1.add ht0) (fun _ ↦ norm_nonneg _) hle_k
  have hM_mul_U (y : UpperSpace Unit) :
      MStar P aStep y * UStar P aStep y = (1 - aStep) • UStar P aStep y := by
    have hM : MStar P aStep y = (1 - aStep) • (BMat (hStar P y) * diagInv (hStar P y)) := by
      rw [MStar_def, MMat_def, hPη, hPg, hhess, smul_zero, sub_zero, one_mul, Matrix.mul_smul]
    rw [hM, UStar_def, UMat_def, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      BMat_mul_diagInv_mul_BMat (hStar_mem_posSimplexProd P (hPUy ▸ Set.mem_univ y))]
  have hR_eq (y : UpperSpace Unit) : RStar P y = aStep⁻¹ • UStar P aStep y := by
    have hy_uy : y ∈ P.Uy := hPUy ▸ Set.mem_univ y
    have hfp := RStar_eq_jacStep P aStep hy_uy
    rw [jacStep_def] at hfp
    have hinv_cand : aStep⁻¹ • UStar P aStep y =
        MMat P aStep (hStar P y) (hStar P y) y * (aStep⁻¹ • UStar P aStep y) +
          UMat P aStep (hStar P y) (hStar P y) y := by
      rw [← MStar_def, ← UStar_def, Matrix.mul_smul, hM_mul_U y, smul_smul]
      calc aStep⁻¹ • UStar P aStep y
          = (aStep⁻¹ * (1 - aStep) + 1) • UStar P aStep y := by
              congr 1; field_simp [ha_pos.ne']; ring
        _ = (aStep⁻¹ * (1 - aStep)) • UStar P aStep y + UStar P aStep y := by
              rw [add_smul, one_smul]
    have hs_pos := hStar_mem_posSimplexProd P hy_uy
    exact (eq_inv_one_sub_MMat_mul_of_eq P ha_pos hs_pos (hPC ▸ Set.mem_univ y) hfp).trans
      (eq_inv_one_sub_MMat_mul_of_eq P ha_pos hs_pos (hPC ▸ Set.mem_univ y) hinv_cand).symm
  let Rref (y : UpperSpace Unit) (t : ℕ) : Matrix (Σ _ : Fin 2, Fin 2) Unit ℝ :=
    (1 - (1 - aStep) ^ t) • RStar P y
  have hRref_succ (y : UpperSpace Unit) (t : ℕ) :
      MStar P aStep y * Rref y t + UStar P aStep y = Rref y (t + 1) := by
    dsimp only [Rref]
    have hMR : MStar P aStep y * RStar P y = (1 - aStep) • RStar P y := by
      rw [hR_eq y, Matrix.mul_smul, hM_mul_U y, smul_comm]
    have hU : UStar P aStep y = aStep • RStar P y := by
      rw [hR_eq y, smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]
    rw [Matrix.mul_smul, hMR, hU, smul_smul, ← add_smul]
    congr 1; rw [pow_succ]; ring
  have hR_bound : ∀ t : ℕ, ∃ C : ℝ, ∀ k : ℕ,
      Matrix.spectralNorm (algoR P D αstep βstep h0 y0 k t -
        Rref (algoY P D αstep βstep h0 y0 k) t) ≤
        C * Real.sqrt (errH P D αstep βstep h0 y0 k 0) := by
    intro t; induction t with
    | zero => exact ⟨0, fun k ↦ by simp [algoR_zero, Rref, Matrix.spectralNorm_zero]⟩
    | succ t ih =>
        obtain ⟨C, hC⟩ := ih
        refine ⟨((1 - aStep) / ν) * C + CDeltaConst P aStep * P.C0Const + CUConst P aStep,
          fun k ↦ ?_⟩
        set yk := algoY P D αstep βstep h0 y0 k
        set hk0 := algoH0 P D αstep βstep h0 y0 k
        set ht := innerH P aStep yk hk0 t
        set ht1 := innerH P aStep yk hk0 (t + 1)
        have hyk_C : yk ∈ P.C := hPC ▸ Set.mem_univ yk
        have hhk0_int := algoH0_mem_interiorSimplexProd P D αstep βstep hy0 hh0
          (fun _ ↦ ha_pos.le) (fun _ ↦ hα1) k
        have hht_int := innerH_mem_interiorSimplexProd P ha_pos.le hα1 hyk_C hhk0_int t
        have hht1_simp : ht1 ∈ simplexProd (Fin 2) (fun _ ↦ Fin 2) := by
          have := innerH_mem_interiorSimplexProd P ha_pos.le hα1 hyk_C hhk0_int (t + 1)
          rw [interiorSimplexProd_def] at this; exact nuMinSimplexProd_subset_simplexProd _ this
        have hht_eq (s : ℕ) : algoH P D αstep βstep h0 y0 k s = innerH P aStep yk hk0 s :=
          algoH_def P D αstep βstep h0 y0 k s
        have hsplit : algoR P D αstep βstep h0 y0 k (t + 1) - Rref yk (t + 1) =
            MMat P aStep ht ht1 yk * (algoR P D αstep βstep h0 y0 k t - Rref yk t) +
              DeltaMat P aStep yk hk0 t * Rref yk t +
                (UMat P aStep ht ht1 yk - UStar P aStep yk) := by
          rw [algoR_succ, hht_eq t, hht_eq (t + 1), jacStep_def, ← hRref_succ yk t, DeltaMat_def]
          change MMat P aStep ht ht1 yk * algoR P D αstep βstep h0 y0 k t +
            UMat P aStep ht ht1 yk - (MStar P aStep yk * Rref yk t + UStar P aStep yk) = _
          simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
        have hM_bnd : Matrix.spectralNorm (MMat P aStep ht ht1 yk) ≤ (1 - aStep) / ν := by
          have hMeq : MMat P aStep ht ht1 yk = (1 - aStep) • (BMat ht1 * diagInv ht) := by
            rw [MMat_def, hPη, hPg, hhess, smul_zero, sub_zero, one_mul, Matrix.mul_smul]
          rw [hMeq, Matrix.spectralNorm_smul, abs_of_pos h1a_pos]
          have hm12 := mul_le_mul (spectralNorm_BMat_le_one hht1_simp)
            (spectralNorm_diagInv_le hht_int) (Matrix.spectralNorm_nonneg _) zero_le_one
          exact (mul_le_mul_of_nonneg_left ((Matrix.spectralNorm_mul_le _ _).trans hm12)
            h1a_pos.le).trans_eq (by ring)
        have hrpow_le : (1 - P.η * aStep) ^ ((t : ℝ) / 2) ≤ 1 := by
          rw [hPη, one_mul]; exact Real.rpow_le_one h1a_pos.le h1a_le1 (by positivity)
        have hkl_eq : klDivProd (hStar P yk) hk0 = errH P D αstep βstep h0 y0 k 0 := by
          rw [errH_def, algoH_zero]
        have hD_bnd : Matrix.spectralNorm (DeltaMat P aStep yk hk0 t) ≤
            CDeltaConst P aStep * Real.sqrt (errH P D αstep βstep h0 y0 k 0) := by
          have h1 := spectralNorm_DeltaMat_le P ha_pos ha_le hyk_C hhk0_int t
          rw [hkl_eq] at h1
          have hCnn := mul_nonneg (CDeltaConst_pos P ha_pos (one_sub_eta_mul_pos P hα_lmi)).le
            (Real.sqrt_nonneg (errH P D αstep βstep h0 y0 k 0))
          exact h1.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hrpow_le hCnn)
        have hRref_bnd : Matrix.spectralNorm (Rref yk t) ≤ P.C0Const := by
          dsimp only [Rref]; rw [Matrix.spectralNorm_smul]
          have hpow0 := pow_nonneg h1a_pos.le t
          have hpow1 : (1 - aStep) ^ t ≤ 1 := pow_le_one₀ h1a_pos.le h1a_le1
          have habs : |1 - (1 - aStep) ^ t| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
          exact (mul_le_mul habs (spectralNorm_RStar_le P hyk_C) (Matrix.spectralNorm_nonneg _)
            zero_le_one).trans_eq (one_mul _)
        have hU_bnd : Matrix.spectralNorm (UMat P aStep ht ht1 yk - UStar P aStep yk) ≤
            CUConst P aStep * Real.sqrt (errH P D αstep βstep h0 y0 k 0) := by
          have h1 := spectralNorm_UMat_sub_UStar_le P ha_pos ha_le hyk_C hhk0_int t
          rw [hkl_eq] at h1
          have hCnn := mul_nonneg (CUConst_pos P ha_pos (one_sub_eta_mul_pos P hα_lmi)).le
            (Real.sqrt_nonneg (errH P D αstep βstep h0 y0 k 0))
          exact h1.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hrpow_le hCnn)
        have hT1 := (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul hM_bnd (hC k)
          (Matrix.spectralNorm_nonneg _) (div_nonneg h1a_pos.le (nuMin_pos _ _).le))
        have hT2 := (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul hD_bnd hRref_bnd
          (Matrix.spectralNorm_nonneg _) (mul_nonneg
            (CDeltaConst_pos P ha_pos (one_sub_eta_mul_pos P hα_lmi)).le (Real.sqrt_nonneg _)))
        rw [hsplit]
        refine (Matrix.spectralNorm_add_le _ _).trans ?_
        refine (add_le_add (Matrix.spectralNorm_add_le _ _) hU_bnd).trans ?_
        linarith
  obtain ⟨CD, hCD⟩ := hR_bound D
  have htend_R : Tendsto (fun k : ℕ ↦ Matrix.spectralNorm
      (algoR P D αstep βstep h0 y0 k D - γ • RStar P (algoY P D αstep βstep h0 y0 k)))
      atTop (𝓝 0) := by
    have hRref_D (y : UpperSpace Unit) : Rref y D = γ • RStar P y := by
      dsimp only [Rref, γ]; rw [gammaConst_def, hPη, one_mul]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using htend_sqrt.const_mul CD)
      (fun _ ↦ Matrix.spectralNorm_nonneg _) (fun k ↦ by simpa only [hRref_D] using hCD k)
  have htend_grad : Tendsto (fun k : ℕ ↦
      ‖algoGradHat P D αstep βstep h0 y0 k -
        (1 - γ) • gradY unconstrainedF (hStar P (algoY P D αstep βstep h0 y0 k))
          (algoY P D αstep βstep h0 y0 k)‖) atTop (𝓝 0) := by
    have hgrad_bnd (k : ℕ) :
        ‖algoGradHat P D αstep βstep h0 y0 k -
          (1 - γ) • gradY unconstrainedF (hStar P (algoY P D αstep βstep h0 y0 k))
            (algoY P D αstep βstep h0 y0 k)‖ ≤
          P.Lf * Real.sqrt (2 * errH P D αstep βstep h0 y0 k 0) +
            P.Ωf * Matrix.spectralNorm (algoR P D αstep βstep h0 y0 k D -
              γ • RStar P (algoY P D αstep βstep h0 y0 k)) := by
      set yk := algoY P D αstep βstep h0 y0 k
      set hkD := algoH P D αstep βstep h0 y0 k D
      set RkD := algoR P D αstep βstep h0 y0 k D
      set hs := hStar P yk
      set Rs := RStar P yk
      have hyk_C : yk ∈ P.C := hPC ▸ Set.mem_univ yk
      have hhkD_simp : hkD ∈ simplexProd (Fin 2) (fun _ ↦ Fin 2) := by
        have h := algoH_mem_interiorSimplexProd P D αstep βstep hy0 hh0 (fun _ ↦ ha_pos.le)
          (fun _ ↦ hα1) k D
        rw [interiorSimplexProd_def] at h; exact nuMinSimplexProd_subset_simplexProd _ h
      have hs_simp := hStar_mem_simplexProd P yk
      have hhyp0 : gradY P.f hs yk + Rsᵀ.toEuclideanLin (gradH P.f hs yk) = 0 := by
        rw [← hyperGrad_def, ← gradient_FObj_eq_hyperGrad P (hPUy ▸ Set.mem_univ yk)]
        exact hgradF0 yk
      have hgrad_same : gradH P.f hkD yk = gradH P.f hs yk := by
        rw [hPf, hgradHF, hgradHF]
      have hid : algoGradHat P D αstep βstep h0 y0 k - (1 - γ) • gradY unconstrainedF hs yk =
          (gradY P.f hkD yk - gradY P.f hs yk) +
            (RkD - γ • Rs)ᵀ.toEuclideanLin (gradH P.f hs yk) := by
        rw [algoGradHat_def, hyperGrad_def, hgrad_same, ← hPf]
        have hgam : γ • gradY P.f hs yk = -(γ • Rs)ᵀ.toEuclideanLin (gradH P.f hs yk) := by
          rw [eq_neg_of_add_eq_zero_left hhyp0, smul_neg, Matrix.transpose_smul]
          ext a; simp [Matrix.toLpLin_apply]
        have hsub_lin : (RkD - γ • Rs)ᵀ.toEuclideanLin (gradH P.f hs yk) =
            RkDᵀ.toEuclideanLin (gradH P.f hs yk) -
              (γ • Rs)ᵀ.toEuclideanLin (gradH P.f hs yk) := by
          ext a; simp [Matrix.toLpLin_apply]
        rw [hsub_lin, sub_smul, one_smul, sub_eq_add_neg (gradY P.f hkD yk + _) _, neg_sub,
          hgam]; abel
      have hY_lip : ‖gradY P.f hkD yk - gradY P.f hs yk‖ ≤
          P.Lf * Real.sqrt (2 * errH P D αstep βstep h0 y0 k 0) := by
        have h1 : gradY P.f hkD yk - gradY P.f hs yk =
            sndUpper (gradient P.f (joinZY hkD yk) - gradient P.f (joinZY hs yk)) := by
          rw [gradY_def, gradY_def, ← sndUpperCLM_apply, ← sndUpperCLM_apply,
            ← (sndUpperCLM (ι := Fin 2) (β := fun _ ↦ Fin 2) (α := Unit)).map_sub,
            sndUpperCLM_apply]
        have hjn : ‖joinZY hkD yk - joinZY hs yk‖ = ‖hs - hkD‖ := by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          rw [← joinZY_sub, sub_self, norm_sq_joinZY, norm_zero, zero_pow two_ne_zero, add_zero,
            norm_sub_rev]
        rw [h1]
        refine (norm_sndUpper_le _).trans ((P.hU1 hkD hhkD_simp yk hyk_C hs hs_simp yk hyk_C).trans
          (by rw [hjn]; exact mul_le_mul_of_nonneg_left (hdist_kD k) P.hLf_pos.le))
      have hH_bnd : ‖gradH P.f hs yk‖ ≤ P.Ωf := by
        rw [gradH_def]; exact (norm_fstLower_le _).trans (P.hU2 hs hs_simp yk hyk_C)
      have hR_term : ‖(RkD - γ • Rs)ᵀ.toEuclideanLin (gradH P.f hs yk)‖ ≤
          P.Ωf * Matrix.spectralNorm (RkD - γ • Rs) := by
        have hsp := Matrix.norm_toEuclideanLin_le_spectralNorm (RkD - γ • Rs)ᵀ (gradH P.f hs yk)
        rw [Matrix.spectralNorm_transpose] at hsp
        exact hsp.trans ((mul_le_mul_of_nonneg_left hH_bnd
          (Matrix.spectralNorm_nonneg _)).trans_eq (mul_comm _ _))
      rw [hid]
      exact (norm_add_le _ _).trans (add_le_add hY_lip hR_term)
    have ht1 : Tendsto (fun k : ℕ ↦ P.Lf * Real.sqrt (2 * errH P D αstep βstep h0 y0 k 0))
        atTop (𝓝 0) := by
      simpa only [mul_zero, Real.sqrt_zero] using ((htend_err.const_mul 2).sqrt).const_mul P.Lf
    have ht2 : Tendsto (fun k : ℕ ↦ P.Ωf * Matrix.spectralNorm (algoR P D αstep βstep h0 y0 k D -
        γ • RStar P (algoY P D αstep βstep h0 y0 k))) atTop (𝓝 0) := by
      simpa only [mul_zero] using htend_R.const_mul P.Ωf
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using ht1.add ht2) (fun _ ↦ norm_nonneg _) hgrad_bnd
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt1
  have h1γ_le1 : 1 - γ ≤ 1 := by linarith
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend_grad ((1 / 18 : ℝ) * (1 - γ)) (by positivity)
  have hb_lt_6 : bStep ≤ 1 / 6 := by
    have hν_lt1 : ν < 1 := nuMin_lt_one (Fin 2) (fun _ ↦ Fin 2) P.hΩg_pos P.hη_pos
    have hsqν_lt1 : Real.sqrt ν < 1 := (sq_lt_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
      (by rw [Real.sq_sqrt (nuMin_pos _ _).le, one_pow]; exact hν_lt1)
    have hC0_ge : Real.sqrt 2 ≤ P.C0Const := by
      rw [ProblemData.C0Const_def, hPη, one_mul]
      have hΛ := sqrt_two_le_Λgyh_helper P unconstrainedG hPg hPC hgradG
      have hsqν_lt1' : Real.sqrt (nuMin (Fin 2) (fun _ ↦ Fin 2) P.Ωg 1) < 1 := by
        simpa only [← hPη] using hsqν_lt1
      exact (le_div_iff₀ (Real.sqrt_pos.mpr (nuMin_pos _ _))).mpr
        ((mul_le_of_le_one_right (Real.sqrt_nonneg 2) hsqν_lt1'.le).trans
          (hΛ.trans (by linarith [P.hΛgyh_pos] : P.Λgyh ≤ 4 * P.Λgyh)))
    have hden_ge6 : 6 ≤ 3 * Real.sqrt 2 * P.C0Const := by
      have hsq2 : 2 ≤ Real.sqrt 2 * P.C0Const :=
        calc (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
          _ ≤ Real.sqrt 2 * P.C0Const := mul_le_mul_of_nonneg_left hC0_ge (Real.sqrt_nonneg 2)
      linarith
    have hnum_le1 : ν * γ ≤ 1 := by nlinarith [(nuMin_pos (Fin 2) (fun _ ↦ Fin 2) : 0 < ν)]
    exact hb_le.trans (div_le_div₀ zero_le_one hnum_le1 (by norm_num) hden_ge6)
  have hstep_bnds (k : ℕ) (hk : K ≤ k) :
      (1 / 18 : ℝ) * bStep * (1 - γ) ≤
        (algoY P D αstep βstep h0 y0 k).ofLp () -
          (algoY P D αstep βstep h0 y0 (k + 1)).ofLp () ∧
      (algoY P D αstep βstep h0 y0 k).ofLp () -
          (algoY P D αstep βstep h0 y0 (k + 1)).ofLp () ≤ 1 / 4 := by
    have hgrad_close := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hgrad_close
    have hcoord_close : |(algoGradHat P D αstep βstep h0 y0 k).ofLp () -
        (1 - γ) * (gradY unconstrainedF (hStar P (algoY P D αstep βstep h0 y0 k))
          (algoY P D αstep βstep h0 y0 k)).ofLp ()| ≤ (1 / 18 : ℝ) * (1 - γ) := by
      have h1 : |(algoGradHat P D αstep βstep h0 y0 k -
          (1 - γ) • gradY unconstrainedF (hStar P (algoY P D αstep βstep h0 y0 k))
            (algoY P D αstep βstep h0 y0 k)).ofLp ()| ≤
          ‖algoGradHat P D αstep βstep h0 y0 k -
            (1 - γ) • gradY unconstrainedF (hStar P (algoY P D αstep βstep h0 y0 k))
              (algoY P D αstep βstep h0 y0 k)‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (algoGradHat P D αstep βstep h0 y0 k -
            (1 - γ) • gradY unconstrainedF (hStar P (algoY P D αstep βstep h0 y0 k))
              (algoY P D αstep βstep h0 y0 k)) ()
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1
      exact h1.trans hgrad_close.le
    have hgradY := hgradYF (algoY P D αstep βstep h0 y0 k)
    have hhat_lo : (1 / 18 : ℝ) * (1 - γ) ≤ (algoGradHat P D αstep βstep h0 y0 k).ofLp () := by
      have h1 := (abs_le.mp hcoord_close).1; nlinarith
    have hhat_hi : (algoGradHat P D αstep βstep h0 y0 k).ofLp () ≤ (19 / 18 : ℝ) * (1 - γ) := by
      have h1 := (abs_le.mp hcoord_close).2; nlinarith
    have hδ_eq : (algoY P D αstep βstep h0 y0 k).ofLp () -
        (algoY P D αstep βstep h0 y0 (k + 1)).ofLp () =
        bStep * (algoGradHat P D αstep βstep h0 y0 k).ofLp () := by
      have hsub := algoY_succ_sub_algoY P D αstep βstep h0 y0 k hb_pos.ne'
      rw [zNormal_eq_zero_of_C_eq_univ P D αstep βstep h0 y0 k hPC hb_pos, add_zero] at hsub
      have hc := congrArg (fun v : UpperSpace Unit ↦ v.ofLp ()) hsub
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, neg_mul] at hc; linarith
    rw [hδ_eq]
    refine ⟨by nlinarith, ?_⟩
    calc bStep * (algoGradHat P D αstep βstep h0 y0 k).ofLp ()
        ≤ bStep * ((19 / 18 : ℝ) * (1 - γ)) := mul_le_mul_of_nonneg_left hhat_hi hb_pos.le
      _ ≤ (1 / 6 : ℝ) * ((19 / 18 : ℝ) * 1) := mul_le_mul hb_lt_6
          (mul_le_mul_of_nonneg_left h1γ_le1 (by norm_num)) (by positivity) (by norm_num)
      _ ≤ 1 / 4 := by norm_num
  set c0 : ℝ := ((1 / 18 : ℝ) * bStep * (1 - γ)) / Real.pi
  have hc0_pos : 0 < c0 := div_pos (by positivity) Real.pi_pos
  have hnorm_lb (k : ℕ) (hk : K ≤ k) : Real.sqrt (2 / 81) * c0 ≤
      ‖hStar P (algoY P D αstep βstep h0 y0 (k + 1)) -
        hStar P (algoY P D αstep βstep h0 y0 k)‖ := by
    set h₁ := hStar P (algoY P D αstep βstep h0 y0 (k + 1))
    set h₀ := hStar P (algoY P D αstep βstep h0 y0 k)
    set t₁ := (algoY P D αstep βstep h0 y0 (k + 1)).ofLp ()
    set t₀ := (algoY P D αstep βstep h0 y0 k).ofLp ()
    have hsq_norm : (sigmaFn (Real.cos t₁) - sigmaFn (Real.cos t₀)) ^ 2 +
        (sigmaFn (Real.sin t₁) - sigmaFn (Real.sin t₀)) ^ 2 ≤ 2 * ‖h₁ - h₀‖ ^ 2 := by
      have hd0 := hdiff0 (algoY P D αstep βstep h0 y0 (k + 1))
      have hd0' := hdiff0 (algoY P D αstep βstep h0 y0 k)
      have hd1 := hdiff1 (algoY P D αstep βstep h0 y0 (k + 1))
      have hd1' := hdiff1 (algoY P D αstep βstep h0 y0 k)
      rw [show sigmaFn (Real.cos t₁) - sigmaFn (Real.cos t₀) =
          (h₁.ofLp ⟨0, 0⟩ - h₀.ofLp ⟨0, 0⟩) - (h₁.ofLp ⟨0, 1⟩ - h₀.ofLp ⟨0, 1⟩) by linarith,
        show sigmaFn (Real.sin t₁) - sigmaFn (Real.sin t₀) =
          (h₁.ofLp ⟨1, 0⟩ - h₀.ofLp ⟨1, 0⟩) - (h₁.ofLp ⟨1, 1⟩ - h₀.ofLp ⟨1, 1⟩) by linarith,
        EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg ((h₁.ofLp ⟨0, 0⟩ - h₀.ofLp ⟨0, 0⟩) +
          (h₁.ofLp ⟨0, 1⟩ - h₀.ofLp ⟨0, 1⟩)),
        sq_nonneg ((h₁.ofLp ⟨1, 0⟩ - h₀.ofLp ⟨1, 0⟩) + (h₁.ofLp ⟨1, 1⟩ - h₀.ofLp ⟨1, 1⟩))]
    have hs0 := hsig_sub (Real.abs_cos_le_one t₁) (Real.abs_cos_le_one t₀)
    have hs1 := hsig_sub (Real.abs_sin_le_one t₁) (Real.abs_sin_le_one t₀)
    have h0sq := pow_le_pow_left₀ (by positivity) hs0 2
    have h1sq := pow_le_pow_left₀ (by positivity) hs1 2
    rw [mul_pow, sq_abs, sq_abs] at h0sq h1sq
    have hbnds := hstep_bnds k hk
    change _ ≤ t₀ - t₁ ∧ t₀ - t₁ ≤ _ at hbnds
    have hsin_lb : c0 ≤ Real.sin ((t₀ - t₁) / 2) :=
      (show c0 ≤ 2 / Real.pi * ((t₀ - t₁) / 2) by
        dsimp only [c0]
        rw [show 2 / Real.pi * ((t₀ - t₁) / 2) = (t₀ - t₁) / Real.pi by ring]
        exact div_le_div_of_nonneg_right hbnds.1 Real.pi_pos.le).trans
        (Real.mul_le_sin (by nlinarith only [hbnds.1, hb_pos, h1γ_pos])
          (by linarith only [hbnds.2, Real.two_le_pi]))
    have hsin_sq_lb : 4 * c0 ^ 2 ≤
        (Real.cos t₁ - Real.cos t₀) ^ 2 + (Real.sin t₁ - Real.sin t₀) ^ 2 := by
      rw [← sin_sq_half_sub_eq t₀ t₁]; linarith only [pow_le_pow_left₀ hc0_pos.le hsin_lb 2]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
      (by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        linarith only [hsq_norm, h0sq, h1sq, hsin_sq_lb])
  have hle_lim : Real.sqrt (2 / 81) * c0 ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend_hdiff (eventually_atTop.mpr ⟨K, hnorm_lb⟩)
  have hpos_lim : 0 < Real.sqrt (2 / 81) * c0 := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hc0_pos
  linarith

/-- **Lemma 9 (`lemma:Convg_wrt-k`, `output.tex:635, 905`) counterexample on
`unconstrainedData`**: with concrete step sizes `aStep = unconstrainedData.barAlpha`,
`D = D0Nat unconstrainedData aStep`, `bStep = ν^{min} γ / (3 √2 C₀)`, initial point `y0 = 0 ∈ C`,
and `h0 = barycenterSimplexProd (Fin 2) (fun _ ↦ Fin 2) ∈ ℋ̃`, all standing and Lemma 9
assumptions hold jointly (`4 / 9 ≤ γ`, `0 < C_2^D ≤ 1 / 2`, and `0 < C_1^D`), yet there exists
`k : ℕ` where `ε_h^{k,0}` strictly exceeds the printed `+ C_1^D (1 - γ/4)^k` bound. -/
theorem lemma9_paper_bound_counterexample :
    let P := unconstrainedData
    let aStep : ℝ := P.barAlpha
    let D : ℕ := D0Nat P aStep
    let bStep : ℝ :=
      nuMin (Fin 2) (fun _ ↦ Fin 2) P.Ωg P.η * gammaConst P aStep D /
        (3 * Real.sqrt 2 * P.C0Const)
    let h0 : LowerSpace (Fin 2) (fun _ ↦ Fin 2) := barycenterSimplexProd (Fin 2) (fun _ ↦ Fin 2)
    let y0 : UpperSpace Unit := 0
    0 < aStep ∧ aStep ≤ P.barAlpha ∧ D0Nat P aStep ≤ D ∧
      4 / 9 ≤ gammaConst P aStep D ∧ 0 < C2DConst P D aStep ∧ C2DConst P D aStep ≤ 1 / 2 ∧
      0 < C1DConst P D aStep ∧ 0 < bStep ∧
      bStep ≤ nuMin (Fin 2) (fun _ ↦ Fin 2) P.Ωg P.η * gammaConst P aStep D /
        (3 * Real.sqrt 2 * P.C0Const) ∧
      y0 ∈ P.C ∧ h0 ∈ interiorSimplexProd (Fin 2) (fun _ ↦ Fin 2) P.Ωg P.η ∧
      ∃ k : ℕ,
        (1 - gammaConst P aStep D / 4) ^ k *
            errH P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 0 0 +
          C1DConst P D aStep * (1 - gammaConst P aStep D / 4) ^ k +
          (gammaConst P aStep D / 4) * ∑ ℓ ∈ Finset.range k,
            (1 - gammaConst P aStep D / 4) ^ (k - 1 - ℓ) *
              ‖gradient (FObj P) (algoY P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 ℓ) +
                zNormal P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 ℓ‖ ^ 2 <
          errH P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 k 0 := by
  dsimp only
  let P := unconstrainedData
  let aStep : ℝ := P.barAlpha
  let D : ℕ := D0Nat P aStep
  let bStep : ℝ :=
    nuMin (Fin 2) (fun _ ↦ Fin 2) P.Ωg P.η * gammaConst P aStep D /
      (3 * Real.sqrt 2 * P.C0Const)
  let h0 : LowerSpace (Fin 2) (fun _ ↦ Fin 2) := barycenterSimplexProd (Fin 2) (fun _ ↦ Fin 2)
  let y0 : UpperSpace Unit := 0
  have ha_pos : 0 < aStep := P.barAlpha_pos
  have ha_le : aStep ≤ P.barAlpha := le_rfl
  have hD : D0Nat P aStep ≤ D := le_rfl
  have hγ49 : 4 / 9 ≤ gammaConst P aStep D := four_ninths_le_gammaConst P ha_pos ha_le hD
  have hC2_pos : 0 < C2DConst P D aStep := C2DConst_pos P D ha_pos ha_le
  have hC2_half : C2DConst P D aStep ≤ 1 / 2 := C2DConst_le_half P ha_pos ha_le hD
  have hC1_pos : 0 < C1DConst P D aStep := by
    rw [C1DConst_def, unconstrainedData_Ωf_eq]
    have hlam : 0 < lambdaRate P aStep := lambdaRate_pos P (ha_le.trans P.barAlpha_le_lmi_bound)
    have hG1 : 0 < Gamma1Const P aStep := Gamma1Const_pos P ha_pos ha_le
    positivity
  have hb_pos : 0 < bStep := by
    have hν : 0 < nuMin (Fin 2) (fun _ ↦ Fin 2) P.Ωg P.η := nuMin_pos (Fin 2) (fun _ ↦ Fin 2)
    have hγ := gammaConst_pos P ha_pos ha_le hD
    have hC0 := P.C0Const_pos
    dsimp only [bStep]
    positivity
  have hb_le : bStep ≤ nuMin (Fin 2) (fun _ ↦ Fin 2) P.Ωg P.η * gammaConst P aStep D /
      (3 * Real.sqrt 2 * P.C0Const) := le_rfl
  have hy0 : y0 ∈ P.C := unconstrainedData_C_eq_univ ▸ Set.mem_univ _
  have hh0 : h0 ∈ interiorSimplexProd (Fin 2) (fun _ ↦ Fin 2) P.Ωg P.η :=
    barycenterSimplexProd_mem_interiorSimplexProd (Fin 2) (fun _ ↦ Fin 2)
      P.hΩg_pos.le P.hη_pos
  refine ⟨ha_pos, ha_le, hD, hγ49, hC2_pos, hC2_half, hC1_pos, hb_pos, hb_le, hy0, hh0, ?_⟩
  exact lemma9_body_helper P sigmaFn unconstrainedG unconstrainedF
    unconstrainedData_C_eq_univ unconstrainedData_f_eq unconstrainedData_g_eq
    unconstrainedData_η_eq unconstrainedData_Uy_eq_univ hessianH_unconstrainedG
    gradH_unconstrainedG gradH_unconstrainedF hStar_unconstrainedData_diff0
    hStar_unconstrainedData_diff1 (@sigmaFn_ge_of_sub) gradient_FObj_unconstrainedData_eq_zero
    gradY_unconstrainedF_hStar ha_pos ha_le hD hb_pos hb_le hy0 hh0

/-- **Refutation of printed Lemma 9 (`lemma:Convg_wrt-k`, `output.tex:635, 905`)**: under all
standing `ProblemData` assumptions and Lemma 9 step-size conditions, there exists no inner-loop
threshold `D0 ≥ T^0` making the printed bound `+ C_1^D (1 - γ/4)^k` hold for all `D ≥ D0`,
`k : ℕ`, and some `z^{ℓ+1} ∈ N_𝒞(y^{ℓ+1})`. -/
theorem lemma9_paper_bound_false :
    ¬ ∀ {ι : Type} {β : ι → Type} {α : Type}
        [Fintype ι] [Nonempty ι] [DecidableEq ι]
        [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
        [Fintype α] [Nonempty α] [DecidableEq α]
        (P : ProblemData ι β α)
        {aStep : ℝ}, 0 < aStep → aStep ≤ P.barAlpha →
        ∃ D0 : ℕ, T0Nat P aStep ≤ D0 ∧
          (∀ D : ℕ, D0 ≤ D →
            4 / 9 ≤ gammaConst P aStep D ∧ 0 < C2DConst P D aStep ∧
              C2DConst P D aStep ≤ 1 / 2) ∧
          ∀ {D : ℕ}, D0 ≤ D →
            ∀ (βstep : ℕ → ℝ), (∀ j, 0 < βstep j) →
              (∀ j, βstep j ≤
                nuMin ι β P.Ωg P.η * gammaConst P aStep D /
                  (3 * Real.sqrt 2 * P.C0Const)) →
              ∀ {h0 : LowerSpace ι β} {y0 : UpperSpace α},
                y0 ∈ P.C → h0 ∈ interiorSimplexProd ι β P.Ωg P.η →
                ∃ z : ℕ → UpperSpace α,
                  (∀ ℓ, z ℓ ∈ Optimization.normalCone P.C
                    (algoY P D (fun _ ↦ aStep) βstep h0 y0 (ℓ + 1))) ∧
                  ∀ k : ℕ,
                    errH P D (fun _ ↦ aStep) βstep h0 y0 k 0 ≤
                      (1 - gammaConst P aStep D / 4) ^ k *
                          errH P D (fun _ ↦ aStep) βstep h0 y0 0 0 +
                        C1DConst P D aStep * (1 - gammaConst P aStep D / 4) ^ k +
                        (gammaConst P aStep D / 4) * ∑ ℓ ∈ Finset.range k,
                          (1 - gammaConst P aStep D / 4) ^ (k - 1 - ℓ) *
                            ‖gradient (FObj P)
                                (algoY P D (fun _ ↦ aStep) βstep h0 y0 ℓ) + z ℓ‖ ^ 2 := by
  intro hclaim
  let P := unconstrainedData
  let aStep : ℝ := P.barAlpha
  obtain ⟨D0, _, _, hbound⟩ := hclaim P P.barAlpha_pos le_rfl
  let D : ℕ := max D0 (D0Nat P aStep)
  have hD0 : D0 ≤ D := le_max_left _ _
  have hD_nat : D0Nat P aStep ≤ D := le_max_right _ _
  let bStep : ℝ :=
    nuMin (Fin 2) (fun _ ↦ Fin 2) P.Ωg P.η * gammaConst P aStep D /
      (3 * Real.sqrt 2 * P.C0Const)
  have hb_pos : 0 < bStep := by
    have hν : 0 < nuMin (Fin 2) (fun _ ↦ Fin 2) P.Ωg P.η := nuMin_pos (Fin 2) (fun _ ↦ Fin 2)
    have hγ := gammaConst_pos P P.barAlpha_pos le_rfl hD_nat
    have hC0 := P.C0Const_pos
    dsimp only [bStep]
    positivity
  let h0 : LowerSpace (Fin 2) (fun _ ↦ Fin 2) := barycenterSimplexProd (Fin 2) (fun _ ↦ Fin 2)
  let y0 : UpperSpace Unit := 0
  have hy0 : y0 ∈ P.C := unconstrainedData_C_eq_univ ▸ Set.mem_univ _
  have hh0 : h0 ∈ interiorSimplexProd (Fin 2) (fun _ ↦ Fin 2) P.Ωg P.η :=
    barycenterSimplexProd_mem_interiorSimplexProd (Fin 2) (fun _ ↦ Fin 2)
      P.hΩg_pos.le P.hη_pos
  obtain ⟨z, hz, hk_le⟩ := hbound hD0 (fun _ ↦ bStep) (fun _ ↦ hb_pos) (fun _ ↦ le_rfl) hy0 hh0
  have hz_eq (ℓ : ℕ) : z ℓ = zNormal P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 ℓ := by
    have hzc : z ℓ = 0 := by
      have hmem := hz ℓ
      rw [unconstrainedData_C_eq_univ, Optimization.mem_normalCone_iff] at hmem
      have hle := hmem.2 (algoY P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 (ℓ + 1) + z ℓ)
        (Set.mem_univ _)
      rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hle
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    rw [hzc, zNormal_eq_zero_of_C_eq_univ P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 ℓ
      unconstrainedData_C_eq_univ hb_pos]
  obtain ⟨k, hk_lt⟩ := lemma9_body_helper P sigmaFn unconstrainedG unconstrainedF
    unconstrainedData_C_eq_univ unconstrainedData_f_eq unconstrainedData_g_eq
    unconstrainedData_η_eq unconstrainedData_Uy_eq_univ hessianH_unconstrainedG
    gradH_unconstrainedG gradH_unconstrainedF hStar_unconstrainedData_diff0
    hStar_unconstrainedData_diff1 (@sigmaFn_ge_of_sub) gradient_FObj_unconstrainedData_eq_zero
    gradY_unconstrainedF_hStar P.barAlpha_pos le_rfl hD_nat hb_pos le_rfl hy0 hh0
  have hk := hk_le k
  simp only [hz_eq] at hk
  linarith

end Lemma9Erratum

end Papers.arxiv_2306_14235
