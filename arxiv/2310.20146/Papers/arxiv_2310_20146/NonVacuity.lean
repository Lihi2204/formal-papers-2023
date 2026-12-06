module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "A Note on the Convergence of
   the OGAProx", arXiv:2310.20146 (v1), https://arxiv.org/abs/2310.20146v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20146.ConvexConcaveConvergence
public import Papers.arxiv_2310_20146.StronglyConvexConvergence
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt

/-!
# Joint Intended-Domain Non-Vacuity Witnesses on Infinite-Dimensional `ℓ²(ℕ, ℝ)`

Constructs concrete infinite-dimensional Hilbert-space saddle-point instances on
`lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2` for Hui Ouyang, *A Note on the Convergence of the
OGAProx* (`arXiv:2310.20146v1`), verifying joint satisfiability of all coupling, strong convexity,
saddle-point, parameter-admissibility, and nonzero initial-iterate hypotheses across all three
convergence regimes, all proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_20146.ell2CouplingPhi`,
  `Papers.arxiv_2310_20146.ell2CouplingPhi_def`,
  `Papers.arxiv_2310_20146.ell2CouplingPhi_apply`: quadratic-bilinear coupling functional
  `Φ(x, y) = (μ / 2) ‖x‖² + ⟪x, y⟫_ℝ - (L_yy / 2) ‖y‖²` on `ℓ²(ℕ, ℝ) × ℓ²(ℕ, ℝ)`.
* `Papers.arxiv_2310_20146.ell2RegG`,
  `Papers.arxiv_2310_20146.ell2RegG_def`,
  `Papers.arxiv_2310_20146.ell2RegG_apply`: quadratic regularizer `g(y) = (ν / 2) ‖y‖²` on
  `ℓ²(ℕ, ℝ)`.
* `Papers.arxiv_2310_20146.nonvacuity_ell2_stronglyConvexStronglyConcave`: joint intended-domain
  non-vacuity witness for the strongly convex–strongly concave regime (Theorem 3.7).
* `Papers.arxiv_2310_20146.nonvacuity_ell2_convexConcave`: joint intended-domain non-vacuity
  witness for the convex–concave regime (Theorem 3.4).
* `Papers.arxiv_2310_20146.nonvacuity_ell2_convexStronglyConcave`: joint intended-domain
  non-vacuity witness for the convex–strongly concave regime (Theorem 3.5).
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2310_20146

/-- Canonical quadratic-bilinear coupling functional
`Φ(x, y) := (μ / 2) ‖x‖² + ⟪x, y⟫_ℝ - (L_yy / 2) ‖y‖²` on `ℓ²(ℕ, ℝ) × ℓ²(ℕ, ℝ)`. -/
@[expose, nolint defsWithUnderscore]
def ell2CouplingPhi (μ L_yy : ℝ) (x y : lp (fun _ : ℕ ↦ ℝ) 2) : EReal :=
  (((μ / 2) * ‖x‖ ^ 2 + ⟪x, y⟫_ℝ - (L_yy / 2) * ‖y‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `ell2CouplingPhi`. -/
theorem ell2CouplingPhi_def (μ L_yy : ℝ) (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    ell2CouplingPhi μ L_yy x y =
      (((μ / 2) * ‖x‖ ^ 2 + ⟪x, y⟫_ℝ - (L_yy / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := rfl

/-- Evaluation formula for `ell2CouplingPhi`. -/
@[simp, grind =]
theorem ell2CouplingPhi_apply (μ L_yy : ℝ) (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    ell2CouplingPhi μ L_yy x y =
      (((μ / 2) * ‖x‖ ^ 2 + ⟪x, y⟫_ℝ - (L_yy / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := rfl

/-- Canonical quadratic regularizer `g(y) := (ν / 2) ‖y‖²` on `ℓ²(ℕ, ℝ)`. -/
@[expose, nolint defsWithUnderscore]
def ell2RegG (ν : ℝ) (y : lp (fun _ : ℕ ↦ ℝ) 2) : EReal :=
  (((ν / 2) * ‖y‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `ell2RegG`. -/
theorem ell2RegG_def (ν : ℝ) (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    ell2RegG ν y = (((ν / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := rfl

/-- Evaluation formula for `ell2RegG`. -/
@[simp, grind =]
theorem ell2RegG_apply (ν : ℝ) (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    ell2RegG ν y = (((ν / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := rfl

private lemma hilbert_quad_linear_isStronglyConvexWith {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (c : ℝ) (v : H) (r : ℝ) :
    VariationalAnalysis.IsStronglyConvexWith c
      (fun u : H ↦ (((c / 2) * ‖u‖ ^ 2 + ⟪u, v⟫_ℝ + r : ℝ) : EReal)) := by
  rw [VariationalAnalysis.isStronglyConvexWith_iff]
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hp hq ⊢
  have hlin : (c / 2) * ‖a • p.1 + b • q.1‖ ^ 2 + ⟪a • p.1 + b • q.1, v⟫_ℝ + r -
      (c / 2) * ‖a • p.1 + b • q.1‖ ^ 2 =
      a * ((c / 2) * ‖p.1‖ ^ 2 + ⟪p.1, v⟫_ℝ + r - (c / 2) * ‖p.1‖ ^ 2) +
        b * ((c / 2) * ‖q.1‖ ^ 2 + ⟪q.1, v⟫_ℝ + r - (c / 2) * ‖q.1‖ ^ 2) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linear_combination r * hab.symm
  nlinarith

private lemma ell2CouplingPhi_hasGradientAt_y (μ L_yy : ℝ)
    (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    HasGradientAt (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (ell2CouplingPhi μ L_yy x z).toReal)
      (x - L_yy • y) y := by
  have h1 : HasGradientAt (fun _ : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (μ / 2) * ‖x‖ ^ 2) 0 y :=
    hasGradientAt_const y ((μ / 2) * ‖x‖ ^ 2)
  have h2 : HasGradientAt (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ⟪x, z⟫_ℝ) x y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hclm : InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x = innerSL ℝ x := by
      ext v; rfl
    rw [hclm]
    exact (innerSL ℝ x).hasFDerivAt
  have hnsq : HasFDerivAt (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ‖z‖ ^ 2)
      (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ((2 : ℝ) • y)) y := by
    have hi := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
    convert hi using 1
    · ext z; exact (real_inner_self_eq_norm_sq z).symm
    · ext v
      simp [InnerProductSpace.toDual_apply_apply, two_smul, real_inner_comm]
  have h3 : HasGradientAt (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (L_yy / 2) * ‖z‖ ^ 2)
      (L_yy • y) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hnsq.const_mul (L_yy / 2) using 1
    ext v
    simp only [smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    ring
  have htot := (h1.add h2).sub h3
  have hfun : (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (ell2CouplingPhi μ L_yy x z).toReal) =
      ((fun _ : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (μ / 2) * ‖x‖ ^ 2) +
        (fun z ↦ ⟪x, z⟫_ℝ)) - (fun z ↦ (L_yy / 2) * ‖z‖ ^ 2) := by
    ext z; simp only [Pi.sub_apply, Pi.add_apply, ell2CouplingPhi_apply, EReal.toReal_coe]
  have hvec : x - L_yy • y = (0 + x) - L_yy • y := by abel
  rw [hfun, hvec, hasGradientAt_iff_hasFDerivAt]
  simp only [map_add, map_sub]
  exact htot

private lemma ell2Coupling_isOGAProxCoupling {μ ν L_yy : ℝ}
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hLy : 0 ≤ L_yy) :
    IsOGAProxCoupling (ell2CouplingPhi μ L_yy) (ell2RegG ν) ν 1 L_yy := by
  have hg_sconv : VariationalAnalysis.IsStronglyConvexWith ν (ell2RegG ν) := by
    have h := hilbert_quad_linear_isStronglyConvexWith (H := lp (fun _ : ℕ ↦ ℝ) 2) ν 0 0
    convert h using 1
    ext y; simp
  have hg_cont : Continuous (ell2RegG ν) :=
    EReal.continuous_coe_iff.2 (by fun_prop)
  have hphi_x_sconv : ∀ y, VariationalAnalysis.IsStronglyConvexWith μ
      (fun x ↦ ell2CouplingPhi μ L_yy x y) := by
    intro y
    have h := hilbert_quad_linear_isStronglyConvexWith μ y (-(L_yy / 2) * ‖y‖ ^ 2)
    convert h using 1
    ext x; simp [sub_eq_add_neg, add_assoc]
  have hphi_x_cont : ∀ y, Continuous (fun x ↦ ell2CouplingPhi μ L_yy x y) := fun y ↦
    EReal.continuous_coe_iff.2 (by fun_prop)
  have hphi_y_conc : ∀ x, ConcaveOn ℝ Set.univ
      (fun y ↦ (ell2CouplingPhi μ L_yy x y).toReal) := by
    intro x
    have hs := hilbert_quad_linear_isStronglyConvexWith L_yy (-x) (-((μ / 2) * ‖x‖ ^ 2))
    rw [VariationalAnalysis.isStronglyConvexWith_coe_iff] at hs
    have hconv : ConvexOn ℝ Set.univ (fun y ↦ -(ell2CouplingPhi μ L_yy x y).toReal) := by
      have hmono := (hs.mono hLy).convexOn (fun r ↦ by positivity)
      have heq : (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦
          (L_yy / 2) * ‖u‖ ^ 2 + ⟪u, -x⟫_ℝ + -((μ / 2) * ‖x‖ ^ 2)) =
          (fun y ↦ -(ell2CouplingPhi μ L_yy x y).toReal) := by
        ext y
        simp only [ell2CouplingPhi_apply, EReal.toReal_coe, inner_neg_right, real_inner_comm]
        ring
      rwa [heq] at hmono
    have hneg := hconv.neg
    exact ⟨hneg.1, fun a ha b hb u v hu hv huv ↦ by
      simpa only [Pi.neg_apply, neg_neg] using hneg.2 ha hb hu hv huv⟩
  have hgrad : ∀ x y : lp (fun _ : ℕ ↦ ℝ) 2,
      gradYPhi (ell2CouplingPhi μ L_yy) x y = x - L_yy • y := fun x y ↦
    (ell2CouplingPhi_hasGradientAt_y μ L_yy x y).gradient
  refine ⟨fun _ _ ↦ EReal.coe_ne_bot _, ⟨(0, 0), EReal.coe_ne_top _⟩,
    hν, zero_le_one, hLy,
    TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
    hg_cont.lowerSemicontinuous, hg_sconv,
    fun _ _ ↦ TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
    fun y _ ↦ (hphi_x_sconv y).convex_epigraph hμ,
    fun y _ ↦ (hphi_x_cont y).lowerSemicontinuous,
    ?_, fun _ _ _ ↦ EReal.coe_ne_top _,
    fun x _ ↦ hphi_y_conc x,
    fun x _ y ↦ (ell2CouplingPhi_hasGradientAt_y μ L_yy x y).differentiableAt,
    ?_⟩
  · have hdom : domPhiProj (ell2CouplingPhi μ L_yy) = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      exact ⟨0, EReal.coe_ne_top _⟩
    rw [hdom]
    exact isClosed_univ
  · intro x x' _ _ y y' _ _
    rw [hgrad, hgrad]
    calc ‖(x - L_yy • y) - (x' - L_yy • y')‖
        = ‖(x - x') - L_yy • (y - y')‖ := by congr 1; module
      _ ≤ ‖x - x'‖ + ‖L_yy • (y - y')‖ := norm_sub_le _ _
      _ = 1 * ‖x - x'‖ + L_yy * ‖y - y'‖ := by
          rw [one_mul, norm_smul, Real.norm_of_nonneg hLy]

private lemma ell2Coupling_isSaddlePointOn_zero {μ ν L_yy : ℝ}
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hLy : 0 ≤ L_yy) :
    IsSaddlePointOn Set.univ Set.univ
      (saddleObj (ell2CouplingPhi μ L_yy) (ell2RegG ν)) 0 0 := by
  rw [isSaddlePointOn_univ_iff_forall_le]
  intro x y
  simp only [saddleObj_apply, ell2CouplingPhi_apply, ell2RegG_apply, ← EReal.coe_sub,
    EReal.coe_le_coe_iff, norm_zero, inner_zero_left, inner_zero_right]
  constructor <;> nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]

private lemma lp_single_two_zero_one_ne_zero :
    (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) ≠ 0 := by
  intro h
  have h0 : (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) 0 =
      (0 : lp (fun _ : ℕ ↦ ℝ) 2) 0 :=
    congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0) h
  simp at h0

/-- **Joint intended-domain non-vacuity witness on infinite-dimensional `ℓ²(ℕ, ℝ)`** for the
strongly convex–strongly concave setting (Theorem 3.7): at `μ = 1, ν = 1, L_yx = 1, L_yy = 1,
α = 1, θ = 4 / 5` and nonzero initial point `z0 = lp.single 2 0 1`, all six hypotheses of
`theorem_stronglyconvexstronglyconcave` hold simultaneously on
`lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem nonvacuity_ell2_stronglyConvexStronglyConcave :
    let z0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    IsOGAProxCoupling (ell2CouplingPhi 1 1) (ell2RegG 1) 1 1 1 ∧
      (∀ y : lp (fun _ : ℕ ↦ ℝ) 2,
        VariationalAnalysis.IsStronglyConvexWith 1 (fun x ↦ ell2CouplingPhi 1 1 x y)) ∧
      IsSaddlePointOn Set.univ Set.univ
        (saddleObj (ell2CouplingPhi 1 1) (ell2RegG 1)) 0 0 ∧
      IsOGAProxStronglyConvexParams 1 1 1 1 1 (4 / 5) ∧
      z0 ≠ 0 ∧
      z0 ∈ domPhiProj (ell2CouplingPhi 1 1) ∧
      ell2RegG 1 z0 ≠ ⊤ := by
  dsimp only
  have hphi_sconv : ∀ y : lp (fun _ : ℕ ↦ ℝ) 2,
      VariationalAnalysis.IsStronglyConvexWith 1 (fun x ↦ ell2CouplingPhi 1 1 x y) := by
    intro y
    have h := hilbert_quad_linear_isStronglyConvexWith 1 y (-((1 : ℝ) / 2) * ‖y‖ ^ 2)
    convert h using 1
    ext x; simp [sub_eq_add_neg, add_assoc]
  have hparams : IsOGAProxStronglyConvexParams 1 1 1 1 1 (4 / 5) := by
    rw [isOGAProxStronglyConvexParams_def, ogaProxStrongThetaThreshold_def]
    norm_num
  exact ⟨ell2Coupling_isOGAProxCoupling zero_le_one zero_le_one zero_le_one,
    hphi_sconv,
    ell2Coupling_isSaddlePointOn_zero zero_le_one zero_le_one zero_le_one,
    hparams,
    lp_single_two_zero_one_ne_zero,
    ⟨0, EReal.coe_ne_top _⟩,
    EReal.coe_ne_top _⟩

/-- **Joint intended-domain non-vacuity witness on infinite-dimensional `ℓ²(ℕ, ℝ)`** for the
convex–concave regime (`μ = 0, ν = 0, L_yx = 1, L_yy = 1, c_α = 2, τ_0 = 1, σ_0 = 1 / 8`,
Theorem 3.4) at nonzero initial point `z0 = lp.single 2 0 1`. -/
theorem nonvacuity_ell2_convexConcave :
    let z0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    IsOGAProxCoupling (ell2CouplingPhi 0 1) (ell2RegG 0) 0 1 1 ∧
      IsOGAProxScheduleParams 0 1 1 2 1 (1 / 8) ∧
      IsSaddlePointOn Set.univ Set.univ
        (saddleObj (ell2CouplingPhi 0 1) (ell2RegG 0)) 0 0 ∧
      z0 ≠ 0 ∧
      z0 ∈ domPhiProj (ell2CouplingPhi 0 1) ∧
      ell2RegG 0 z0 ≠ ⊤ := by
  dsimp only
  have hparams : IsOGAProxScheduleParams 0 1 1 2 1 (1 / 8) := by
    rw [isOGAProxScheduleParams_def]
    norm_num
  exact ⟨ell2Coupling_isOGAProxCoupling le_rfl le_rfl zero_le_one,
    hparams,
    ell2Coupling_isSaddlePointOn_zero le_rfl le_rfl zero_le_one,
    lp_single_two_zero_one_ne_zero,
    ⟨0, EReal.coe_ne_top _⟩,
    EReal.coe_ne_top _⟩

/-- **Joint intended-domain non-vacuity witness on infinite-dimensional `ℓ²(ℕ, ℝ)`** for the
convex–strongly concave regime (`μ = 0, ν = 1, L_yx = 1, L_yy = 1, c_α = 2, τ_0 = 1 / 4,
σ_0 = 1 / 3`, Theorem 3.5) at nonzero initial point `z0 = lp.single 2 0 1`. -/
theorem nonvacuity_ell2_convexStronglyConcave :
    let z0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    IsOGAProxCoupling (ell2CouplingPhi 0 1) (ell2RegG 1) 1 1 1 ∧
      IsOGAProxConvexStronglyConcaveParams 1 1 1 2 (1 / 4) (1 / 3) ∧
      IsSaddlePointOn Set.univ Set.univ
        (saddleObj (ell2CouplingPhi 0 1) (ell2RegG 1)) 0 0 ∧
      z0 ≠ 0 ∧
      z0 ∈ domPhiProj (ell2CouplingPhi 0 1) ∧
      ell2RegG 1 z0 ≠ ⊤ := by
  dsimp only
  have hparams : IsOGAProxConvexStronglyConcaveParams 1 1 1 2 (1 / 4) (1 / 3) := by
    rw [isOGAProxConvexStronglyConcaveParams_def, isOGAProxScheduleParams_def]
    refine ⟨zero_lt_one, by norm_num, ?_⟩
    have : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg 13
    linarith
  exact ⟨ell2Coupling_isOGAProxCoupling le_rfl zero_le_one zero_le_one,
    hparams,
    ell2Coupling_isSaddlePointOn_zero le_rfl zero_le_one zero_le_one,
    lp_single_two_zero_one_ne_zero,
    ⟨0, EReal.coe_ne_top _⟩,
    EReal.coe_ne_top _⟩

end Papers.arxiv_2310_20146
