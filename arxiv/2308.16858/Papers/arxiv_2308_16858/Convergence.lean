module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Emilie Chouzenoux,
   Giorgia Franchini, Salla Latva-Aijo, Dominik Narnhofer, Jean-Christophe Pesquet, Sebastian J.
   Scott, Mahsa Yousefi, "Majorization-Minimization for sparse SVMs", arXiv:2308.16858 (v1),
   https://arxiv.org/abs/2308.16858. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.MajorizeMinimize
public import Papers.arxiv_2308_16858.DeterministicMM
public import Papers.arxiv_2308_16858.KLCoercivity
public import Papers.arxiv_2308_16858.StochasticHybrid

/-!
# Global Convergence for Gradient Descent, MM, Subspace MM, and Hybrid Schemes

This module formalizes the convergence theory of Benfenati et al.,
*Majorization-Minimization for sparse SVMs* (`arXiv:2308.16858v1`), across Sections 4.1, 4.2.3
(Theorem 1), and 4.3.1, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Constant-stepsize gradient descent (Section 4.1)**: `tendsto_svmGrad_zero_of_gd`,
   `tendsto_svmGrad_zero_of_gd_nonneg`, and finite-length KL convergence
   `summable_sub_and_tendsto_of_gd_kl`.
2. **Bounded-trajectory subspace MM & Theorem 1 Part 1 (Section 4.2.3)**:
   `exists_norm_le_of_isBounded`, `summable_sub_and_tendsto_of_svmSubspaceMM_kl`, and sharp
   bounded-trajectory convergence (`*_of_isBounded`) for `fullMMIterates`, `mm3MGIterates`,
   `gradMMIterates`, and `isoFullMMIterates` with hyperbolic and Welsh potentials, together with
   coercive global convergence (`thm1_*_hyperbolic`, `thm1_*_welsh`, `thm1_gd_hyperbolic`,
   `thm1_gd_welsh`) when both label classes are nonempty.
3. **Unique global minimizer convergence for the hyperbolic potential (Theorem 1 Part 2)**:
   As recorded in `KLCoercivity.lean` (`not_strongConvexOn_svmObjective_hyperbolic`), literal
   `StrongConvexOn` of `svmObjective` in the joint vector `θ = (w, β)` is false even on linearly
   separable two-class datasets. Global convergence of `fullMMIterates`, `mm3MGIterates`,
   `gradMMIterates`, `isoFullMMIterates`, and `gdIterates` to the unique global minimizer holds
   nonetheless via strict convexity in `w` and the two-class margin uniqueness argument
   (`exists_unique_isMinOn_svmObjective_hyperbolic` and `isMinOn_svmObjective_iff_svmGrad_eq_zero`).
4. **Hybrid warm-up convergence and joint non-vacuity witness (Section 4.3.1)**:
   `thm1_hybrid_unique_minimizer_*_hyperbolic`, `thm1_hybrid_stationary_mm3MG_welsh`, and the
   explicit 2-class 2D joint witness `exists_svm_mm_joint_convergence_witness`.

## Main declarations

- **Section 4.1 GD convergence**: `tendsto_svmGrad_zero_of_gd`, `tendsto_svmGrad_zero_of_gd_nonneg`,
  `summable_sub_and_tendsto_of_gd_kl`.
- **Section 4.2.3 helpers & bounded-trajectory convergence**: `exists_norm_le_of_isBounded`,
  `summable_sub_and_tendsto_of_svmSubspaceMM_kl`, `thm1_fullMM_hyperbolic_of_isBounded`,
  `thm1_mm3MG_hyperbolic_of_isBounded`, `thm1_gradMM_hyperbolic_of_isBounded`,
  `thm1_isoFullMM_hyperbolic_of_isBounded`, `thm1_fullMM_welsh_of_isBounded`,
  `thm1_mm3MG_welsh_of_isBounded`, `thm1_gradMM_welsh_of_isBounded`,
  `thm1_isoFullMM_welsh_of_isBounded`.
- **Section 4.2.3 coercive global convergence**: `thm1_fullMM_hyperbolic`, `thm1_mm3MG_hyperbolic`,
  `thm1_gradMM_hyperbolic`, `thm1_isoFullMM_hyperbolic`, `thm1_gd_hyperbolic`,
  `thm1_fullMM_welsh`, `thm1_mm3MG_welsh`, `thm1_gradMM_welsh`, `thm1_isoFullMM_welsh`,
  `thm1_gd_welsh`.
- **Section 4.2.3 unique global minimizer convergence**:
  `thm1_unique_minimizer_fullMM_hyperbolic`, `thm1_unique_minimizer_mm3MG_hyperbolic`,
  `thm1_unique_minimizer_gradMM_hyperbolic`, `thm1_unique_minimizer_isoFullMM_hyperbolic`,
  `thm1_unique_minimizer_gd_hyperbolic`.
- **Section 4.3.1 hybrid warm-up & joint witness**:
  `thm1_hybrid_unique_minimizer_fullMM_hyperbolic`, `thm1_hybrid_unique_minimizer_mm3MG_hyperbolic`,
  `thm1_hybrid_unique_minimizer_gradMM_hyperbolic`,
  `thm1_hybrid_unique_minimizer_isoFullMM_hyperbolic`, `thm1_hybrid_unique_minimizer_gd_hyperbolic`,
  `thm1_hybrid_stationary_mm3MG_welsh`, `exists_svm_mm_joint_convergence_witness`.

## Source correspondence

- Section 4.1 (unnumbered convergence claim following Eq. (23)): `tendsto_svmGrad_zero_of_gd`,
  `tendsto_svmGrad_zero_of_gd_nonneg`, `summable_sub_and_tendsto_of_gd_kl`, `thm1_gd_hyperbolic`,
  `thm1_gd_welsh`.
- Section 4.2.3, Theorem 1 (stationary convergence for hyperbolic and Welsh potentials):
  `thm1_*_hyperbolic_of_isBounded`, `thm1_*_welsh_of_isBounded`, `thm1_*_hyperbolic`,
  `thm1_*_welsh`.
- Section 4.2.3, Theorem 1 (unique global minimizer for hyperbolic potential):
  `thm1_unique_minimizer_*_hyperbolic`.
- Section 4.3.1 (hybrid warm-up convergence): `thm1_hybrid_unique_minimizer_*_hyperbolic`,
  `thm1_hybrid_stationary_mm3MG_welsh`.

## Mathematical notes

- Section 4.2.3, Theorem 1: Literal strong convexity `StrongConvexOn` of `svmObjective` in
  `θ = (w, β)` is false even on linearly separable two-class datasets with strictly positive
  parameters (`not_strongConvexOn_svmObjective_hyperbolic` in `KLCoercivity.lean`), and global
  coercivity and uniqueness additionally require both label classes to be nonempty
  (`exists_not_tendsto_cocompact_and_not_unique_min_one_class`). All global convergence theorems
  below state and prove the sharp repaired results under both label classes being nonempty, using
  strict convexity in `w` and the two-class margin argument rather than joint strong convexity.
-/

public section

open Filter Matrix Optimization Set VariationalAnalysis
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2308_16858

/-! ### 1. Section 4.1 Constant-Stepsize Gradient Descent Convergence -/

section GradientDescentConvergence

private lemma lipschitz_deriv_of_lipschitzWith_real {f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hlip : LipschitzWith ⟨a, ha⟩ f) (u v : ℝ) :
    |f u - f v| ≤ a * |u - v| := by
  have h := hlip.dist_le_mul u v
  rwa [Real.dist_eq, Real.dist_eq] at h

private lemma svmObjective_nonneg {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) {φ : ℝ → ℝ} (hφ : ∀ w : ℝ, 0 ≤ φ w) {η : ℝ} (hη : 0 ≤ η)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    0 ≤ svmObjective x y φ η θ := by
  rw [svmObjective_eq, regFunctional_def]
  have hdata : 0 ≤ ∑ k : Fin K, sqHingeLoss (y k * (⟪thetaW θ, x k⟫_ℝ + thetaBeta θ)) :=
    Finset.sum_nonneg fun _ _ ↦ sqHingeLoss_nonneg _
  have hpot : 0 ≤ ∑ i : Fin N, φ (thetaW θ i) :=
    Finset.sum_nonneg fun i _ ↦ hφ (thetaW θ i)
  have hquad : 0 ≤ (η / 2) * ‖thetaW θ‖ ^ 2 := by positivity
  linarith

/-- **Section 4.1 constant-stepsize GD convergence**: when `φ` is differentiable with
`a`-Lipschitz derivative, `0 ≤ η`, `svmGradLipConst x y a η ≤ μ`, `0 < α < 2 / μ`, and the
iterates remain bounded below by `B`, the objective is antitone, `∑ ‖∇Φ(θ^{(n)})‖^2 < ∞`,
`∇Φ(θ^{(n)}) → 0`, and every cluster point is stationary. -/
theorem tendsto_svmGrad_zero_of_gd {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {a η μ α B : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η)
    (hlip : ∀ u v : ℝ, |deriv φ u - deriv φ v| ≤ a * |u - v|)
    (hμ : svmGradLipConst x y a η ≤ μ) (hμ_pos : 0 < μ)
    (hα0 : 0 < α) (hαμ : α < 2 / μ)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1)))
    (hB : ∀ n : ℕ, B ≤ svmObjective x y φ η (gdIterates x y φ η α θ₀ n)) :
    Antitone (fun n ↦ svmObjective x y φ η (gdIterates x y φ η α θ₀ n)) ∧
      Summable (fun n ↦ ‖svmGrad x y φ η (gdIterates x y φ η α θ₀ n)‖ ^ 2) ∧
      Tendsto (fun n ↦ svmGrad x y φ η (gdIterates x y φ η α θ₀ n)) atTop (𝓝 0) ∧
      ∀ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        MapClusterPt θStar atTop (gdIterates x y φ η α θ₀) →
          svmGrad x y φ η θStar = 0 :=
  Optimization.tendsto_grad_zero_of_gd
    (hasGradientAt_svmObjective x y hφ η) (lipschitz_svmGrad x y ha hη hlip)
    (svmGradLipConst_nonneg x y ha hη) hμ hμ_pos hα0 hαμ
    (fun n ↦ by rw [gdIterates_succ, gdStep_def]) hB

/-- Specialization of `tendsto_svmGrad_zero_of_gd` for nonnegative potentials `φ ≥ 0` (so `B = 0`
lower bounds `svmObjective`). -/
theorem tendsto_svmGrad_zero_of_gd_nonneg {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (hφ_nn : ∀ w : ℝ, 0 ≤ φ w)
    {a η μ α : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η)
    (hlip : ∀ u v : ℝ, |deriv φ u - deriv φ v| ≤ a * |u - v|)
    (hμ : svmGradLipConst x y a η ≤ μ) (hμ_pos : 0 < μ)
    (hα0 : 0 < α) (hαμ : α < 2 / μ)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    Antitone (fun n ↦ svmObjective x y φ η (gdIterates x y φ η α θ₀ n)) ∧
      Summable (fun n ↦ ‖svmGrad x y φ η (gdIterates x y φ η α θ₀ n)‖ ^ 2) ∧
      Tendsto (fun n ↦ svmGrad x y φ η (gdIterates x y φ η α θ₀ n)) atTop (𝓝 0) ∧
      ∀ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        MapClusterPt θStar atTop (gdIterates x y φ η α θ₀) →
          svmGrad x y φ η θStar = 0 :=
  tendsto_svmGrad_zero_of_gd x y hφ ha hη hlip hμ hμ_pos hα0 hαμ θ₀
    fun n ↦ svmObjective_nonneg x y hφ_nn hη (gdIterates x y φ η α θ₀ n)

/-- **Finite-length KL convergence for constant-stepsize GD**: when `φ` is `C¹` with
`a`-Lipschitz derivative, `0 ≤ η`, `svmObjective` satisfies `IsSubdiffKLFun`, and the GD
trajectory is bounded for `0 < α < 2 / μ`, the iterates have finite length and converge to a
stationary point `θStar`. -/
theorem summable_sub_and_tendsto_of_gd_kl {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {a η μ α : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η)
    (hlip : ∀ u v : ℝ, |deriv φ u - deriv φ v| ≤ a * |u - v|)
    (hμ : svmGradLipConst x y a η ≤ μ) (hμ_pos : 0 < μ)
    (hα0 : 0 < α) (hαμ : α < 2 / μ)
    (hkl : IsSubdiffKLFun (fun θ : EuclideanSpace ℝ (Fin (N + 1)) ↦
      (svmObjective x y φ η θ : EReal)))
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1)))
    (hbdd : Bornology.IsBounded (range (gdIterates x y φ η α θ₀))) :
    Antitone (fun n ↦ svmObjective x y φ η (gdIterates x y φ η α θ₀ n)) ∧
      Summable (fun n ↦ ‖gdIterates x y φ η α θ₀ (n + 1) -
        gdIterates x y φ η α θ₀ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto (gdIterates x y φ η α θ₀) atTop (𝓝 θStar) ∧
        svmGrad x y φ η θStar = 0 :=
  Optimization.summable_sub_and_tendsto_of_gd_kl
    (hasGradientAt_svmObjective x y (hφ.differentiable one_ne_zero) η)
    (contDiff_svmObjective x y hφ η) (lipschitz_svmGrad x y ha hη hlip)
    hμ hμ_pos hα0 hαμ hkl (fun n ↦ by rw [gdIterates_succ, gdStep_def]) hbdd

end GradientDescentConvergence

/-! ### 2. Subspace MM KL Wrappers and Bounded-Trajectory Theorem 1 -/

section BoundedTrajectoryTheorem1

/-- Any bounded sequence in a seminormed group admits a uniform nonnegative norm bound `R`. -/
theorem exists_norm_le_of_isBounded {E : Type*} [SeminormedAddCommGroup E]
    {θ : ℕ → E} (hbdd : Bornology.IsBounded (range θ)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n : ℕ, ‖θ n‖ ≤ R := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  refine ⟨max R 0, le_max_right R 0, fun n ↦ ?_⟩
  have hmem : θ n ∈ Metric.closedBall (0 : E) R := hR ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem.trans (le_max_left R 0)

/-- Unified subspace-MM KL convergence wrapper for `svmObjective`: specializes
`Optimization.summable_sub_and_tendsto_of_subspaceMM_kl` to any curvature family `A` and
subspace schedule `D` satisfying tangent majorization, symmetry, uniform quadratic-form lower
bound `νMin > 0`, operator-norm upper bound `νMax`, and `-svmGrad ∈ range D`. -/
theorem summable_sub_and_tendsto_of_svmSubspaceMM_kl {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {a η : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η)
    (hlip : ∀ u v : ℝ, |deriv φ u - deriv φ v| ≤ a * |u - v|)
    (hkl : IsSubdiffKLFun (fun θ : EuclideanSpace ℝ (Fin (N + 1)) ↦
      (svmObjective x y φ η θ : EReal)))
    {A : EuclideanSpace ℝ (Fin (N + 1)) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    (D : ∀ n, Matrix (Fin (N + 1)) (κ n) ℝ)
    {νMin νMax : ℝ} (hνMin : 0 < νMin)
    {θ : ℕ → EuclideanSpace ℝ (Fin (N + 1))}
    (hmaj : ∀ n, IsTangentMajorant (svmObjective x y φ η)
      (quadMajorant (svmObjective x y φ η) (svmGrad x y φ η) A) (θ n))
    (hsymm : ∀ n, (A (θ n)).IsSymm)
    (hlb : ∀ n (v : EuclideanSpace ℝ (Fin (N + 1))),
      νMin * ‖v‖ ^ 2 ≤ ⟪v, (A (θ n)).toEuclideanLin v⟫_ℝ)
    (hub : ∀ n (v : EuclideanSpace ℝ (Fin (N + 1))),
      ‖(A (θ n)).toEuclideanLin v‖ ≤ νMax * ‖v‖)
    (hstep : ∀ n, θ (n + 1) = subspaceMMUpdate (θ n) (svmGrad x y φ η (θ n)) (A (θ n)) (D n))
    (hrange : ∀ n, -(svmGrad x y φ η (θ n)) ∈ LinearMap.range (D n).toEuclideanLin)
    (hbdd : Bornology.IsBounded (range θ)) :
    Antitone (fun n ↦ svmObjective x y φ η (θ n)) ∧
      Summable (fun n ↦ ‖θ (n + 1) - θ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto θ atTop (𝓝 θStar) ∧ svmGrad x y φ η θStar = 0 :=
  Optimization.summable_sub_and_tendsto_of_subspaceMM_kl
    (hasGradientAt_svmObjective x y (hφ.differentiable one_ne_zero) η)
    (contDiff_svmObjective x y hφ η) (lipschitz_svmGrad x y ha hη hlip)
    hkl D hνMin hmaj hsymm hlb hub hstep hrange hbdd

private lemma thm1_curvMatrix_hyperbolic_of_isBounded {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η) (hpos : 0 < lam ∨ 0 < η) (hε : 0 < ε)
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    (D : ∀ n, Matrix (Fin (N + 1)) (κ n) ℝ)
    {θ : ℕ → EuclideanSpace ℝ (Fin (N + 1))}
    (hstep : ∀ n, θ (n + 1) =
      subspaceMMUpdate (θ n) (svmGrad x y (hyperbolicPotential lam δ) η (θ n))
        (curvMatrix x y (hyperbolicPsi lam δ) η ε (θ n)) (D n))
    (hrange : ∀ n, -(svmGrad x y (hyperbolicPotential lam δ) η (θ n)) ∈
      LinearMap.range (D n).toEuclideanLin)
    (hbdd : Bornology.IsBounded (range θ)) :
    Antitone (fun n ↦ svmObjective x y (hyperbolicPotential lam δ) η (θ n)) ∧
      Summable (fun n ↦ ‖θ (n + 1) - θ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto θ atTop (𝓝 θStar) ∧
        svmGrad x y (hyperbolicPotential lam δ) η θStar = 0 := by
  obtain ⟨R, _, hR⟩ := exists_norm_le_of_isBounded hbdd
  have hwt_pos : 0 < lam / Real.sqrt (R ^ 2 + δ ^ 2) + η := by
    have hs_pos : 0 < Real.sqrt (R ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rcases hpos with hlam_pos | hη_pos
    · exact add_pos_of_pos_of_nonneg (div_pos hlam_pos hs_pos) hη
    · exact add_pos_of_nonneg_of_pos (div_nonneg hlam hs_pos.le) hη_pos
  exact summable_sub_and_tendsto_of_svmSubspaceMM_kl x y
    (contDiff_hyperbolicPotential lam hδ.ne') (div_nonneg hlam hδ.le) hη
    (lipschitz_deriv_of_lipschitzWith_real (div_nonneg hlam hδ.le)
      (lipschitzWith_deriv_hyperbolicPotential hlam hδ))
    (isSubdiffKLFun_svmObjective_hyperbolic x y lam hδ.ne' η)
    D (lt_min hwt_pos hε)
    (fun n ↦ isTangentMajorant_curvMatrix_hyperbolic x y hlam hδ hη hε.le (θ n))
    (fun n ↦ isSymm_curvMatrix x y _ η ε (θ n))
    (fun n v ↦ le_inner_toEuclideanLin_curvMatrix_hyperbolic_ball x y hlam hδ (hR n) v)
    (fun n v ↦ norm_toEuclideanLin_curvMatrix_hyperbolic_le x y hlam hδ hη hε.le (θ n) v)
    hstep hrange hbdd

private lemma thm1_isoCurvMatrix_hyperbolic_of_isBounded {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η) (hε : 0 < ε)
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    (D : ∀ n, Matrix (Fin (N + 1)) (κ n) ℝ)
    {θ : ℕ → EuclideanSpace ℝ (Fin (N + 1))}
    (hstep : ∀ n, θ (n + 1) =
      subspaceMMUpdate (θ n) (svmGrad x y (hyperbolicPotential lam δ) η (θ n))
        (isoCurvMatrix x y (hyperbolicPsi lam δ) η ε (θ n)) (D n))
    (hrange : ∀ n, -(svmGrad x y (hyperbolicPotential lam δ) η (θ n)) ∈
      LinearMap.range (D n).toEuclideanLin)
    (hbdd : Bornology.IsBounded (range θ)) :
    Antitone (fun n ↦ svmObjective x y (hyperbolicPotential lam δ) η (θ n)) ∧
      Summable (fun n ↦ ‖θ (n + 1) - θ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto θ atTop (𝓝 θStar) ∧
        svmGrad x y (hyperbolicPotential lam δ) η θStar = 0 :=
  summable_sub_and_tendsto_of_svmSubspaceMM_kl x y
    (contDiff_hyperbolicPotential lam hδ.ne') (div_nonneg hlam hδ.le) hη
    (lipschitz_deriv_of_lipschitzWith_real (div_nonneg hlam hδ.le)
      (lipschitzWith_deriv_hyperbolicPotential hlam hδ))
    (isSubdiffKLFun_svmObjective_hyperbolic x y lam hδ.ne' η)
    D hε
    (fun n ↦ isTangentMajorant_isoCurvMatrix_hyperbolic x y hlam hδ hη hε.le (θ n))
    (fun n ↦ isSymm_isoCurvMatrix x y _ η ε (θ n))
    (fun n v ↦ le_inner_toEuclideanLin_isoCurvMatrix x y _ η ε (θ n) v)
    (fun n v ↦ norm_toEuclideanLin_isoCurvMatrix_hyperbolic_le x y hlam hδ hε.le (θ n) v)
    hstep hrange hbdd

private lemma thm1_curvMatrix_welsh_of_isBounded {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η) (hpos : 0 < lam ∨ 0 < η) (hε : 0 < ε)
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    (D : ∀ n, Matrix (Fin (N + 1)) (κ n) ℝ)
    {θ : ℕ → EuclideanSpace ℝ (Fin (N + 1))}
    (hstep : ∀ n, θ (n + 1) =
      subspaceMMUpdate (θ n) (svmGrad x y (welshPotential lam δ) η (θ n))
        (curvMatrix x y (welshPsi lam δ) η ε (θ n)) (D n))
    (hrange : ∀ n, -(svmGrad x y (welshPotential lam δ) η (θ n)) ∈
      LinearMap.range (D n).toEuclideanLin)
    (hbdd : Bornology.IsBounded (range θ)) :
    Antitone (fun n ↦ svmObjective x y (welshPotential lam δ) η (θ n)) ∧
      Summable (fun n ↦ ‖θ (n + 1) - θ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto θ atTop (𝓝 θStar) ∧
        svmGrad x y (welshPotential lam δ) η θStar = 0 := by
  obtain ⟨R, _, hR⟩ := exists_norm_le_of_isBounded hbdd
  have hwt_pos : 0 < (lam / δ ^ 2) * Real.exp (-(R ^ 2) / (2 * δ ^ 2)) + η := by
    have hexp_pos : 0 < Real.exp (-(R ^ 2) / (2 * δ ^ 2)) := Real.exp_pos _
    rcases hpos with hlam_pos | hη_pos
    · exact add_pos_of_pos_of_nonneg (mul_pos (div_pos hlam_pos (sq_pos_iff.mpr hδ.ne')) hexp_pos)
        hη
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hlam (sq_nonneg δ)) hexp_pos.le)
        hη_pos
  exact summable_sub_and_tendsto_of_svmSubspaceMM_kl x y
    (contDiff_welshPotential lam hδ.ne') (div_nonneg hlam (sq_nonneg δ)) hη
    (lipschitz_deriv_of_lipschitzWith_real (div_nonneg hlam (sq_nonneg δ))
      (lipschitzWith_deriv_welshPotential hlam hδ))
    (isSubdiffKLFun_svmObjective_welsh x y lam hδ.ne' η)
    D (lt_min hwt_pos hε)
    (fun n ↦ isTangentMajorant_curvMatrix_welsh x y hlam hδ hη hε.le (θ n))
    (fun n ↦ isSymm_curvMatrix x y _ η ε (θ n))
    (fun n v ↦ le_inner_toEuclideanLin_curvMatrix_welsh_ball x y hlam (hR n) v)
    (fun n v ↦ norm_toEuclideanLin_curvMatrix_welsh_le x y hlam hη hε.le (θ n) v)
    hstep hrange hbdd

private lemma thm1_isoCurvMatrix_welsh_of_isBounded {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η) (hε : 0 < ε)
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    (D : ∀ n, Matrix (Fin (N + 1)) (κ n) ℝ)
    {θ : ℕ → EuclideanSpace ℝ (Fin (N + 1))}
    (hstep : ∀ n, θ (n + 1) =
      subspaceMMUpdate (θ n) (svmGrad x y (welshPotential lam δ) η (θ n))
        (isoCurvMatrix x y (welshPsi lam δ) η ε (θ n)) (D n))
    (hrange : ∀ n, -(svmGrad x y (welshPotential lam δ) η (θ n)) ∈
      LinearMap.range (D n).toEuclideanLin)
    (hbdd : Bornology.IsBounded (range θ)) :
    Antitone (fun n ↦ svmObjective x y (welshPotential lam δ) η (θ n)) ∧
      Summable (fun n ↦ ‖θ (n + 1) - θ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto θ atTop (𝓝 θStar) ∧
        svmGrad x y (welshPotential lam δ) η θStar = 0 :=
  summable_sub_and_tendsto_of_svmSubspaceMM_kl x y
    (contDiff_welshPotential lam hδ.ne') (div_nonneg hlam (sq_nonneg δ)) hη
    (lipschitz_deriv_of_lipschitzWith_real (div_nonneg hlam (sq_nonneg δ))
      (lipschitzWith_deriv_welshPotential hlam hδ))
    (isSubdiffKLFun_svmObjective_welsh x y lam hδ.ne' η)
    D hε
    (fun n ↦ isTangentMajorant_isoCurvMatrix_welsh x y hlam hδ hη hε.le (θ n))
    (fun n ↦ isSymm_isoCurvMatrix x y _ η ε (θ n))
    (fun n v ↦ le_inner_toEuclideanLin_isoCurvMatrix x y _ η ε (θ n) v)
    (fun n v ↦ norm_toEuclideanLin_isoCurvMatrix_welsh_le x y hlam hε.le (θ n) v)
    hstep hrange hbdd

/-- **Theorem 1 (bounded-trajectory Part 1, hyperbolic full MM)**: any bounded `fullMMIterates`
trajectory with `0 ≤ lam`, `0 < δ`, `0 ≤ η`, `0 < lam ∨ 0 < η`, and `0 < ε` has finite length
and converges to a stationary point. -/
theorem thm1_fullMM_hyperbolic_of_isBounded {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η) (hpos : 0 < lam ∨ 0 < η) (hε : 0 < ε)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1)))
    (hbdd : Bornology.IsBounded (range
      (fullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀))) :
    Antitone (fun n ↦ svmObjective x y (hyperbolicPotential lam δ) η
        (fullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n)) ∧
      Summable (fun n ↦
        ‖fullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ (n + 1) -
          fullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto (fullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀)
          atTop (𝓝 θStar) ∧
        svmGrad x y (hyperbolicPotential lam δ) η θStar = 0 :=
  thm1_curvMatrix_hyperbolic_of_isBounded x y hlam hδ hη hpos hε
    (fun _ ↦ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))
    (fun n ↦ fullMMIterates_succ_eq_subspaceMMUpdate_of_posDef x y _ η _ ε θ₀ n
      (posDef_curvMatrix_hyperbolic x y hlam hδ hη hpos hε _))
    (fun _ ↦ neg_svmGrad_mem_range_one x y _ η _) hbdd

/-- **Theorem 1 (bounded-trajectory Part 1, hyperbolic 3MG)**: any bounded `mm3MGIterates`
trajectory with `0 ≤ lam`, `0 < δ`, `0 ≤ η`, `0 < lam ∨ 0 < η`, and `0 < ε` has finite length
and converges to a stationary point. -/
theorem thm1_mm3MG_hyperbolic_of_isBounded {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η) (hpos : 0 < lam ∨ 0 < η) (hε : 0 < ε)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1)))
    (hbdd : Bornology.IsBounded (range
      (mm3MGIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀))) :
    Antitone (fun n ↦ svmObjective x y (hyperbolicPotential lam δ) η
        (mm3MGIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n)) ∧
      Summable (fun n ↦
        ‖mm3MGIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ (n + 1) -
          mm3MGIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto (mm3MGIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀)
          atTop (𝓝 θStar) ∧
        svmGrad x y (hyperbolicPotential lam δ) η θStar = 0 :=
  thm1_curvMatrix_hyperbolic_of_isBounded x y hlam hδ hη hpos hε
    (mm3MGMatrix x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀)
    (mm3MGIterates_succ_eq_subspaceMMUpdate x y _ η _ ε θ₀)
    (neg_svmGrad_mem_range_mm3MGMatrix x y _ η _ ε θ₀) hbdd

/-- **Theorem 1 (bounded-trajectory Part 1, hyperbolic Gradient-MM)**: any bounded
`gradMMIterates` trajectory with `0 ≤ lam`, `0 < δ`, `0 ≤ η`, `0 < lam ∨ 0 < η`, and `0 < ε`
has finite length and converges to a stationary point. -/
theorem thm1_gradMM_hyperbolic_of_isBounded {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η) (hpos : 0 < lam ∨ 0 < η) (hε : 0 < ε)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1)))
    (hbdd : Bornology.IsBounded (range
      (gradMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀))) :
    Antitone (fun n ↦ svmObjective x y (hyperbolicPotential lam δ) η
        (gradMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n)) ∧
      Summable (fun n ↦
        ‖gradMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ (n + 1) -
          gradMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto (gradMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀)
          atTop (𝓝 θStar) ∧
        svmGrad x y (hyperbolicPotential lam δ) η θStar = 0 :=
  thm1_curvMatrix_hyperbolic_of_isBounded x y hlam hδ hη hpos hε
    (fun n ↦ subspaceGradBasis (svmGrad x y (hyperbolicPotential lam δ) η
      (gradMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n)))
    (fun n ↦ gradMMIterates_succ_eq_subspaceMMUpdate_of_posDef x y _ η _ ε θ₀ n
      (posDef_curvMatrix_hyperbolic x y hlam hδ hη hpos hε _))
    (fun _ ↦ neg_svmGrad_mem_range_gradBasis x y _ η _) hbdd

/-- **Theorem 1 (bounded-trajectory Part 1, hyperbolic isotropic MM)**: any bounded
`isoFullMMIterates` trajectory with `0 ≤ lam`, `0 < δ`, `0 ≤ η`, and `0 < ε` has finite length
and converges to a stationary point. -/
theorem thm1_isoFullMM_hyperbolic_of_isBounded {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η) (hε : 0 < ε)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1)))
    (hbdd : Bornology.IsBounded (range
      (isoFullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀))) :
    Antitone (fun n ↦ svmObjective x y (hyperbolicPotential lam δ) η
        (isoFullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n)) ∧
      Summable (fun n ↦
        ‖isoFullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ (n + 1) -
          isoFullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto (isoFullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀)
          atTop (𝓝 θStar) ∧
        svmGrad x y (hyperbolicPotential lam δ) η θStar = 0 :=
  thm1_isoCurvMatrix_hyperbolic_of_isBounded x y hlam hδ hη hε
    (fun _ ↦ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))
    (isoFullMMIterates_succ_eq_subspaceMMUpdate x y _ η _ hε θ₀)
    (fun _ ↦ neg_svmGrad_mem_range_one x y _ η _) hbdd

/-- **Theorem 1 (bounded-trajectory Part 1, Welsh full MM)**: any bounded `fullMMIterates`
trajectory with `0 ≤ lam`, `0 < δ`, `0 ≤ η`, `0 < lam ∨ 0 < η`, and `0 < ε` has finite length
and converges to a stationary point. -/
theorem thm1_fullMM_welsh_of_isBounded {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η) (hpos : 0 < lam ∨ 0 < η) (hε : 0 < ε)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1)))
    (hbdd : Bornology.IsBounded (range
      (fullMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀))) :
    Antitone (fun n ↦ svmObjective x y (welshPotential lam δ) η
        (fullMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ n)) ∧
      Summable (fun n ↦
        ‖fullMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ (n + 1) -
          fullMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto (fullMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀)
          atTop (𝓝 θStar) ∧
        svmGrad x y (welshPotential lam δ) η θStar = 0 :=
  thm1_curvMatrix_welsh_of_isBounded x y hlam hδ hη hpos hε
    (fun _ ↦ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))
    (fun n ↦ fullMMIterates_succ_eq_subspaceMMUpdate_of_posDef x y _ η _ ε θ₀ n
      (posDef_curvMatrix_welsh x y hlam hδ hη hpos hε _))
    (fun _ ↦ neg_svmGrad_mem_range_one x y _ η _) hbdd

/-- **Theorem 1 (bounded-trajectory Part 1, Welsh 3MG)**: any bounded `mm3MGIterates` trajectory
with `0 ≤ lam`, `0 < δ`, `0 ≤ η`, `0 < lam ∨ 0 < η`, and `0 < ε` has finite length and
converges to a stationary point. -/
theorem thm1_mm3MG_welsh_of_isBounded {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η) (hpos : 0 < lam ∨ 0 < η) (hε : 0 < ε)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1)))
    (hbdd : Bornology.IsBounded (range
      (mm3MGIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀))) :
    Antitone (fun n ↦ svmObjective x y (welshPotential lam δ) η
        (mm3MGIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ n)) ∧
      Summable (fun n ↦
        ‖mm3MGIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ (n + 1) -
          mm3MGIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto (mm3MGIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀)
          atTop (𝓝 θStar) ∧
        svmGrad x y (welshPotential lam δ) η θStar = 0 :=
  thm1_curvMatrix_welsh_of_isBounded x y hlam hδ hη hpos hε
    (mm3MGMatrix x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀)
    (mm3MGIterates_succ_eq_subspaceMMUpdate x y _ η _ ε θ₀)
    (neg_svmGrad_mem_range_mm3MGMatrix x y _ η _ ε θ₀) hbdd

/-- **Theorem 1 (bounded-trajectory Part 1, Welsh Gradient-MM)**: any bounded `gradMMIterates`
trajectory with `0 ≤ lam`, `0 < δ`, `0 ≤ η`, `0 < lam ∨ 0 < η`, and `0 < ε` has finite length
and converges to a stationary point. -/
theorem thm1_gradMM_welsh_of_isBounded {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η) (hpos : 0 < lam ∨ 0 < η) (hε : 0 < ε)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1)))
    (hbdd : Bornology.IsBounded (range
      (gradMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀))) :
    Antitone (fun n ↦ svmObjective x y (welshPotential lam δ) η
        (gradMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ n)) ∧
      Summable (fun n ↦
        ‖gradMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ (n + 1) -
          gradMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto (gradMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀)
          atTop (𝓝 θStar) ∧
        svmGrad x y (welshPotential lam δ) η θStar = 0 :=
  thm1_curvMatrix_welsh_of_isBounded x y hlam hδ hη hpos hε
    (fun n ↦ subspaceGradBasis (svmGrad x y (welshPotential lam δ) η
      (gradMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ n)))
    (fun n ↦ gradMMIterates_succ_eq_subspaceMMUpdate_of_posDef x y _ η _ ε θ₀ n
      (posDef_curvMatrix_welsh x y hlam hδ hη hpos hε _))
    (fun _ ↦ neg_svmGrad_mem_range_gradBasis x y _ η _) hbdd

/-- **Theorem 1 (bounded-trajectory Part 1, Welsh isotropic MM)**: any bounded
`isoFullMMIterates` trajectory with `0 ≤ lam`, `0 < δ`, `0 ≤ η`, and `0 < ε` has finite length
and converges to a stationary point. -/
theorem thm1_isoFullMM_welsh_of_isBounded {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η) (hε : 0 < ε)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1)))
    (hbdd : Bornology.IsBounded (range
      (isoFullMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀))) :
    Antitone (fun n ↦ svmObjective x y (welshPotential lam δ) η
        (isoFullMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ n)) ∧
      Summable (fun n ↦
        ‖isoFullMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ (n + 1) -
          isoFullMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto (isoFullMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀)
          atTop (𝓝 θStar) ∧
        svmGrad x y (welshPotential lam δ) η θStar = 0 :=
  thm1_isoCurvMatrix_welsh_of_isBounded x y hlam hδ hη hε
    (fun _ ↦ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))
    (isoFullMMIterates_succ_eq_subspaceMMUpdate x y _ η _ hε θ₀)
    (fun _ ↦ neg_svmGrad_mem_range_one x y _ η _) hbdd

end BoundedTrajectoryTheorem1

/-! ### 3. Section 4.2.3 Coercive Global Convergence (Theorem 1 Part 1 & GD) -/

section CoerciveGlobalConvergence

/-- **Theorem 1 (Part 1, hyperbolic full MM)**: when `((0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η))`,
`0 < δ`, `0 < ε`, and both label classes are nonempty, `fullMMIterates` has finite length and
converges globally from any initialization `θ₀` to a stationary point. -/
theorem thm1_fullMM_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hpar : (0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η)) (hδ : 0 < δ) (hε : 0 < ε)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    Antitone (fun n ↦ svmObjective x y (hyperbolicPotential lam δ) η
        (fullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n)) ∧
      Summable (fun n ↦
        ‖fullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ (n + 1) -
          fullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto (fullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀)
          atTop (𝓝 θStar) ∧
        svmGrad x y (hyperbolicPotential lam δ) η θStar = 0 := by
  have hlam : 0 ≤ lam := hpar.elim (fun h ↦ h.1.le) And.left
  have hη : 0 ≤ η := hpar.elim And.right (fun h ↦ h.2.le)
  have h0 : 0 < lam ∨ 0 < η := hpar.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.2)
  have hanti := antitone_fullMMIterates x y
    (fun _ ↦ isTangentMajorant_curvMatrix_hyperbolic x y hlam hδ hη hε.le _)
    (fun _ ↦ posDef_curvMatrix_hyperbolic x y hlam hδ hη h0 hε _)
    (θ₀ := θ₀)
  exact thm1_fullMM_hyperbolic_of_isBounded x y hlam hδ hη h0 hε θ₀
    (isBounded_of_tendsto_cocompact_antitone
      (tendsto_cocompact_svmObjective_hyperbolic x y hpar hδ hpos hneg) hanti)

/-- **Theorem 1 (Part 1, hyperbolic 3MG)**: global finite-length convergence of `mm3MGIterates` to
a stationary point under two-class coercivity. -/
theorem thm1_mm3MG_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hpar : (0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η)) (hδ : 0 < δ) (hε : 0 < ε)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    Antitone (fun n ↦ svmObjective x y (hyperbolicPotential lam δ) η
        (mm3MGIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n)) ∧
      Summable (fun n ↦
        ‖mm3MGIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ (n + 1) -
          mm3MGIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto (mm3MGIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀)
          atTop (𝓝 θStar) ∧
        svmGrad x y (hyperbolicPotential lam δ) η θStar = 0 := by
  have hlam : 0 ≤ lam := hpar.elim (fun h ↦ h.1.le) And.left
  have hη : 0 ≤ η := hpar.elim And.right (fun h ↦ h.2.le)
  have h0 : 0 < lam ∨ 0 < η := hpar.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.2)
  have hanti := antitone_mm3MGIterates x y
    (fun _ ↦ isTangentMajorant_curvMatrix_hyperbolic x y hlam hδ hη hε.le _)
    (fun _ ↦ posDef_curvMatrix_hyperbolic x y hlam hδ hη h0 hε _)
    (θ₀ := θ₀)
  exact thm1_mm3MG_hyperbolic_of_isBounded x y hlam hδ hη h0 hε θ₀
    (isBounded_of_tendsto_cocompact_antitone
      (tendsto_cocompact_svmObjective_hyperbolic x y hpar hδ hpos hneg) hanti)

/-- **Theorem 1 (Part 1, hyperbolic Gradient-MM)**: global finite-length convergence of
`gradMMIterates` to a stationary point under two-class coercivity. -/
theorem thm1_gradMM_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hpar : (0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η)) (hδ : 0 < δ) (hε : 0 < ε)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    Antitone (fun n ↦ svmObjective x y (hyperbolicPotential lam δ) η
        (gradMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n)) ∧
      Summable (fun n ↦
        ‖gradMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ (n + 1) -
          gradMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto (gradMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀)
          atTop (𝓝 θStar) ∧
        svmGrad x y (hyperbolicPotential lam δ) η θStar = 0 := by
  have hlam : 0 ≤ lam := hpar.elim (fun h ↦ h.1.le) And.left
  have hη : 0 ≤ η := hpar.elim And.right (fun h ↦ h.2.le)
  have h0 : 0 < lam ∨ 0 < η := hpar.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.2)
  have hanti := antitone_gradMMIterates x y
    (fun _ ↦ isTangentMajorant_curvMatrix_hyperbolic x y hlam hδ hη hε.le _)
    (fun _ ↦ posDef_curvMatrix_hyperbolic x y hlam hδ hη h0 hε _)
    (θ₀ := θ₀)
  exact thm1_gradMM_hyperbolic_of_isBounded x y hlam hδ hη h0 hε θ₀
    (isBounded_of_tendsto_cocompact_antitone
      (tendsto_cocompact_svmObjective_hyperbolic x y hpar hδ hpos hneg) hanti)

/-- **Theorem 1 (Part 1, hyperbolic isotropic MM)**: global finite-length convergence of
`isoFullMMIterates` to a stationary point under two-class coercivity. -/
theorem thm1_isoFullMM_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hpar : (0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η)) (hδ : 0 < δ) (hε : 0 < ε)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    Antitone (fun n ↦ svmObjective x y (hyperbolicPotential lam δ) η
        (isoFullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n)) ∧
      Summable (fun n ↦
        ‖isoFullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ (n + 1) -
          isoFullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto (isoFullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀)
          atTop (𝓝 θStar) ∧
        svmGrad x y (hyperbolicPotential lam δ) η θStar = 0 := by
  have hlam : 0 ≤ lam := hpar.elim (fun h ↦ h.1.le) And.left
  have hη : 0 ≤ η := hpar.elim And.right (fun h ↦ h.2.le)
  have hanti := antitone_isoFullMMIterates x y hε
    (fun _ ↦ isTangentMajorant_isoCurvMatrix_hyperbolic x y hlam hδ hη hε.le _)
    (θ₀ := θ₀)
  exact thm1_isoFullMM_hyperbolic_of_isBounded x y hlam hδ hη hε θ₀
    (isBounded_of_tendsto_cocompact_antitone
      (tendsto_cocompact_svmObjective_hyperbolic x y hpar hδ hpos hneg) hanti)

/-- **Global finite-length GD convergence (hyperbolic potential)**: under two-class coercivity
and `0 < α < 2 / svmGradLipConst x y (lam / δ) η`, `gdIterates` has finite length and converges to
a stationary point. -/
theorem thm1_gd_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η α : ℝ}
    (hpar : (0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η)) (hδ : 0 < δ)
    (hα0 : 0 < α) (hαμ : α < 2 / svmGradLipConst x y (lam / δ) η)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    Antitone (fun n ↦ svmObjective x y (hyperbolicPotential lam δ) η
        (gdIterates x y (hyperbolicPotential lam δ) η α θ₀ n)) ∧
      Summable (fun n ↦ ‖gdIterates x y (hyperbolicPotential lam δ) η α θ₀ (n + 1) -
        gdIterates x y (hyperbolicPotential lam δ) η α θ₀ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto (gdIterates x y (hyperbolicPotential lam δ) η α θ₀) atTop (𝓝 θStar) ∧
        svmGrad x y (hyperbolicPotential lam δ) η θStar = 0 := by
  have hlam : 0 ≤ lam := hpar.elim (fun h ↦ h.1.le) And.left
  have hη : 0 ≤ η := hpar.elim And.right (fun h ↦ h.2.le)
  have hμ_pos : 0 < svmGradLipConst x y (lam / δ) η := by
    rw [svmGradLipConst_def]
    have hnorm : 0 ≤ 2 * ‖designMatrixCLM x y‖ ^ 2 := by positivity
    rcases hpar with ⟨hlam_pos, hη_nn⟩ | ⟨hlam_nn, hη_pos⟩
    · have := div_pos hlam_pos hδ
      linarith
    · have := div_nonneg hlam_nn hδ.le
      linarith
  have hαμ_le : α * svmGradLipConst x y (lam / δ) η ≤ 2 :=
    ((lt_div_iff₀ hμ_pos).mp hαμ).le
  have hlip := lipschitz_deriv_of_lipschitzWith_real (div_nonneg hlam hδ.le)
    (lipschitzWith_deriv_hyperbolicPotential hlam hδ)
  have hdiff : Differentiable ℝ (hyperbolicPotential lam δ) :=
    fun w ↦ (hasDerivAt_hyperbolicPotential lam hδ.ne' w).differentiableAt
  have hanti := antitone_gdIterates x y hdiff (div_nonneg hlam hδ.le) hη hlip le_rfl
    hα0.le hαμ_le θ₀
  have hbdd := isBounded_of_tendsto_cocompact_antitone
    (tendsto_cocompact_svmObjective_hyperbolic x y hpar hδ hpos hneg) hanti
  exact summable_sub_and_tendsto_of_gd_kl x y (contDiff_hyperbolicPotential lam hδ.ne')
    (div_nonneg hlam hδ.le) hη hlip le_rfl hμ_pos hα0 hαμ
    (isSubdiffKLFun_svmObjective_hyperbolic x y lam hδ.ne' η) θ₀ hbdd

/-- **Theorem 1 (Part 1, Welsh full MM)**: when `0 ≤ lam`, `0 < δ`, `0 < η`, `0 < ε`, and both
label classes are nonempty, `fullMMIterates` has finite length and converges globally from any
initialization `θ₀` to a stationary point. -/
theorem thm1_fullMM_welsh {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 < η) (hε : 0 < ε)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    Antitone (fun n ↦ svmObjective x y (welshPotential lam δ) η
        (fullMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ n)) ∧
      Summable (fun n ↦
        ‖fullMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ (n + 1) -
          fullMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto (fullMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀)
          atTop (𝓝 θStar) ∧
        svmGrad x y (welshPotential lam δ) η θStar = 0 := by
  have hanti := antitone_fullMMIterates x y
    (fun _ ↦ isTangentMajorant_curvMatrix_welsh x y hlam hδ hη.le hε.le _)
    (fun _ ↦ posDef_curvMatrix_welsh x y hlam hδ hη.le (Or.inr hη) hε _)
    (θ₀ := θ₀)
  exact thm1_fullMM_welsh_of_isBounded x y hlam hδ hη.le (Or.inr hη) hε θ₀
    (isBounded_of_tendsto_cocompact_antitone
      (tendsto_cocompact_svmObjective_welsh x y hlam hδ hη hpos hneg) hanti)

/-- **Theorem 1 (Part 1, Welsh 3MG)**: global finite-length convergence of `mm3MGIterates` to a
stationary point under two-class coercivity. -/
theorem thm1_mm3MG_welsh {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 < η) (hε : 0 < ε)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    Antitone (fun n ↦ svmObjective x y (welshPotential lam δ) η
        (mm3MGIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ n)) ∧
      Summable (fun n ↦
        ‖mm3MGIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ (n + 1) -
          mm3MGIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto (mm3MGIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀)
          atTop (𝓝 θStar) ∧
        svmGrad x y (welshPotential lam δ) η θStar = 0 := by
  have hanti := antitone_mm3MGIterates x y
    (fun _ ↦ isTangentMajorant_curvMatrix_welsh x y hlam hδ hη.le hε.le _)
    (fun _ ↦ posDef_curvMatrix_welsh x y hlam hδ hη.le (Or.inr hη) hε _)
    (θ₀ := θ₀)
  exact thm1_mm3MG_welsh_of_isBounded x y hlam hδ hη.le (Or.inr hη) hε θ₀
    (isBounded_of_tendsto_cocompact_antitone
      (tendsto_cocompact_svmObjective_welsh x y hlam hδ hη hpos hneg) hanti)

/-- **Theorem 1 (Part 1, Welsh Gradient-MM)**: global finite-length convergence of
`gradMMIterates` to a stationary point under two-class coercivity. -/
theorem thm1_gradMM_welsh {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 < η) (hε : 0 < ε)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    Antitone (fun n ↦ svmObjective x y (welshPotential lam δ) η
        (gradMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ n)) ∧
      Summable (fun n ↦
        ‖gradMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ (n + 1) -
          gradMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto (gradMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀)
          atTop (𝓝 θStar) ∧
        svmGrad x y (welshPotential lam δ) η θStar = 0 := by
  have hanti := antitone_gradMMIterates x y
    (fun _ ↦ isTangentMajorant_curvMatrix_welsh x y hlam hδ hη.le hε.le _)
    (fun _ ↦ posDef_curvMatrix_welsh x y hlam hδ hη.le (Or.inr hη) hε _)
    (θ₀ := θ₀)
  exact thm1_gradMM_welsh_of_isBounded x y hlam hδ hη.le (Or.inr hη) hε θ₀
    (isBounded_of_tendsto_cocompact_antitone
      (tendsto_cocompact_svmObjective_welsh x y hlam hδ hη hpos hneg) hanti)

/-- **Theorem 1 (Part 1, Welsh isotropic MM)**: global finite-length convergence of
`isoFullMMIterates` to a stationary point under two-class coercivity. -/
theorem thm1_isoFullMM_welsh {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 < η) (hε : 0 < ε)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    Antitone (fun n ↦ svmObjective x y (welshPotential lam δ) η
        (isoFullMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ n)) ∧
      Summable (fun n ↦
        ‖isoFullMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ (n + 1) -
          isoFullMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto (isoFullMMIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε θ₀)
          atTop (𝓝 θStar) ∧
        svmGrad x y (welshPotential lam δ) η θStar = 0 := by
  have hanti := antitone_isoFullMMIterates x y hε
    (fun _ ↦ isTangentMajorant_isoCurvMatrix_welsh x y hlam hδ hη.le hε.le _)
    (θ₀ := θ₀)
  exact thm1_isoFullMM_welsh_of_isBounded x y hlam hδ hη.le hε θ₀
    (isBounded_of_tendsto_cocompact_antitone
      (tendsto_cocompact_svmObjective_welsh x y hlam hδ hη hpos hneg) hanti)

/-- **Global finite-length GD convergence (Welsh potential)**: under two-class coercivity and
`0 < α < 2 / svmGradLipConst x y (lam / δ ^ 2) η`, `gdIterates` has finite length and converges to
a stationary point. -/
theorem thm1_gd_welsh {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η α : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 < η)
    (hα0 : 0 < α) (hαμ : α < 2 / svmGradLipConst x y (lam / δ ^ 2) η)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    Antitone (fun n ↦ svmObjective x y (welshPotential lam δ) η
        (gdIterates x y (welshPotential lam δ) η α θ₀ n)) ∧
      Summable (fun n ↦ ‖gdIterates x y (welshPotential lam δ) η α θ₀ (n + 1) -
        gdIterates x y (welshPotential lam δ) η α θ₀ n‖) ∧
      ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
        Tendsto (gdIterates x y (welshPotential lam δ) η α θ₀) atTop (𝓝 θStar) ∧
        svmGrad x y (welshPotential lam δ) η θStar = 0 := by
  have hμ_pos : 0 < svmGradLipConst x y (lam / δ ^ 2) η := by
    rw [svmGradLipConst_def]
    have hnorm : 0 ≤ 2 * ‖designMatrixCLM x y‖ ^ 2 := by positivity
    have hpot : 0 ≤ lam / δ ^ 2 := div_nonneg hlam (sq_nonneg δ)
    linarith
  have hαμ_le : α * svmGradLipConst x y (lam / δ ^ 2) η ≤ 2 :=
    ((lt_div_iff₀ hμ_pos).mp hαμ).le
  have hlip := lipschitz_deriv_of_lipschitzWith_real (div_nonneg hlam (sq_nonneg δ))
    (lipschitzWith_deriv_welshPotential hlam hδ)
  have hdiff : Differentiable ℝ (welshPotential lam δ) :=
    fun w ↦ (hasDerivAt_welshPotential lam hδ.ne' w).differentiableAt
  have hanti := antitone_gdIterates x y hdiff (div_nonneg hlam (sq_nonneg δ)) hη.le hlip le_rfl
    hα0.le hαμ_le θ₀
  have hbdd := isBounded_of_tendsto_cocompact_antitone
    (tendsto_cocompact_svmObjective_welsh x y hlam hδ hη hpos hneg) hanti
  exact summable_sub_and_tendsto_of_gd_kl x y (contDiff_welshPotential lam hδ.ne')
    (div_nonneg hlam (sq_nonneg δ)) hη.le hlip le_rfl hμ_pos hα0 hαμ
    (isSubdiffKLFun_svmObjective_welsh x y lam hδ.ne' η) θ₀ hbdd

end CoerciveGlobalConvergence

/-! ### 4. Section 4.2.3 Unique Global Minimizer Convergence (Theorem 1 Part 2) -/

section UniqueMinimizerConvergence

private lemma unique_minimizer_tendsto_of_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η : ℝ}
    (hpar : (0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η)) (hδ : 0 < δ)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1)
    (iter : EuclideanSpace ℝ (Fin (N + 1)) → ℕ → EuclideanSpace ℝ (Fin (N + 1)))
    (hconv : ∀ θ₀ : EuclideanSpace ℝ (Fin (N + 1)),
      Antitone (fun n ↦ svmObjective x y (hyperbolicPotential lam δ) η (iter θ₀ n)) ∧
        Summable (fun n ↦ ‖iter θ₀ (n + 1) - iter θ₀ n‖) ∧
        ∃ θ : EuclideanSpace ℝ (Fin (N + 1)),
          Tendsto (iter θ₀) atTop (𝓝 θ) ∧
            svmGrad x y (hyperbolicPotential lam δ) η θ = 0) :
    ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
      IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θStar ∧
      (∀ θ, IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θ → θ = θStar) ∧
      ∀ θ₀ : EuclideanSpace ℝ (Fin (N + 1)),
        Antitone (fun n ↦ svmObjective x y (hyperbolicPotential lam δ) η (iter θ₀ n)) ∧
          Summable (fun n ↦ ‖iter θ₀ (n + 1) - iter θ₀ n‖) ∧
          Tendsto (iter θ₀) atTop (𝓝 θStar) := by
  have hlam : 0 ≤ lam := hpar.elim (fun h ↦ h.1.le) And.left
  have hη : 0 ≤ η := hpar.elim And.right (fun h ↦ h.2.le)
  obtain ⟨θStar, hmin, huniq⟩ :=
    exists_unique_isMinOn_svmObjective_hyperbolic x y hpar hδ hpos hneg
  refine ⟨θStar, hmin, huniq, fun θ₀ ↦ ?_⟩
  obtain ⟨hanti, hsumm, θ, hlim, hgrad0⟩ := hconv θ₀
  have hmin_θ : IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θ :=
    (isMinOn_svmObjective_iff_svmGrad_eq_zero x y (convexOn_hyperbolicPotential hlam hδ)
      (fun w ↦ (hasDerivAt_hyperbolicPotential lam hδ.ne' w).differentiableAt) hη θ).mpr hgrad0
  obtain rfl := huniq θ hmin_θ
  exact ⟨hanti, hsumm, hlim⟩

/-- **Theorem 1 (Part 2, hyperbolic full MM)**: unique global minimizer convergence from every
initialization `θ₀`. Literal joint strong convexity `StrongConvexOn` in `θ = (w, β)` is false
(`not_strongConvexOn_svmObjective_hyperbolic`); uniqueness instead comes from strict convexity in
`w` plus the two-class margin argument (`exists_unique_isMinOn_svmObjective_hyperbolic`). -/
theorem thm1_unique_minimizer_fullMM_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hpar : (0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η)) (hδ : 0 < δ) (hε : 0 < ε)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1) :
    ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
      IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θStar ∧
      (∀ θ, IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θ → θ = θStar) ∧
      ∀ θ₀ : EuclideanSpace ℝ (Fin (N + 1)),
        Antitone (fun n ↦ svmObjective x y (hyperbolicPotential lam δ) η
            (fullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n)) ∧
          Summable (fun n ↦
            ‖fullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀
                (n + 1) -
              fullMMIterates x y (hyperbolicPotential lam δ) η
                (hyperbolicPsi lam δ) ε θ₀ n‖) ∧
          Tendsto (fullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀)
            atTop (𝓝 θStar) :=
  unique_minimizer_tendsto_of_hyperbolic x y hpar hδ hpos hneg _
    (thm1_fullMM_hyperbolic x y hpar hδ hε hpos hneg)

/-- **Theorem 1 (Part 2, hyperbolic 3MG)**: unique global minimizer convergence from every
initialization `θ₀` (established via `exists_unique_isMinOn_svmObjective_hyperbolic`, since
literal `StrongConvexOn` in `(w, β)` fails per `not_strongConvexOn_svmObjective_hyperbolic`). -/
theorem thm1_unique_minimizer_mm3MG_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hpar : (0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η)) (hδ : 0 < δ) (hε : 0 < ε)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1) :
    ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
      IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θStar ∧
      (∀ θ, IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θ → θ = θStar) ∧
      ∀ θ₀ : EuclideanSpace ℝ (Fin (N + 1)),
        Antitone (fun n ↦ svmObjective x y (hyperbolicPotential lam δ) η
            (mm3MGIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n)) ∧
          Summable (fun n ↦
            ‖mm3MGIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ (n + 1) -
              mm3MGIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n‖) ∧
          Tendsto (mm3MGIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀)
            atTop (𝓝 θStar) :=
  unique_minimizer_tendsto_of_hyperbolic x y hpar hδ hpos hneg _
    (thm1_mm3MG_hyperbolic x y hpar hδ hε hpos hneg)

/-- **Theorem 1 (Part 2, hyperbolic Gradient-MM)**: unique global minimizer convergence from every
initialization `θ₀` (without joint strong convexity, which fails per
`not_strongConvexOn_svmObjective_hyperbolic`). -/
theorem thm1_unique_minimizer_gradMM_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hpar : (0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η)) (hδ : 0 < δ) (hε : 0 < ε)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1) :
    ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
      IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θStar ∧
      (∀ θ, IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θ → θ = θStar) ∧
      ∀ θ₀ : EuclideanSpace ℝ (Fin (N + 1)),
        Antitone (fun n ↦ svmObjective x y (hyperbolicPotential lam δ) η
            (gradMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n)) ∧
          Summable (fun n ↦
            ‖gradMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀
                (n + 1) -
              gradMMIterates x y (hyperbolicPotential lam δ) η
                (hyperbolicPsi lam δ) ε θ₀ n‖) ∧
          Tendsto (gradMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀)
            atTop (𝓝 θStar) :=
  unique_minimizer_tendsto_of_hyperbolic x y hpar hδ hpos hneg _
    (thm1_gradMM_hyperbolic x y hpar hδ hε hpos hneg)

/-- **Theorem 1 (Part 2, hyperbolic isotropic MM)**: unique global minimizer convergence from
every initialization `θ₀` (without joint strong convexity, which fails per
`not_strongConvexOn_svmObjective_hyperbolic`). -/
theorem thm1_unique_minimizer_isoFullMM_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hpar : (0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η)) (hδ : 0 < δ) (hε : 0 < ε)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1) :
    ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
      IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θStar ∧
      (∀ θ, IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θ → θ = θStar) ∧
      ∀ θ₀ : EuclideanSpace ℝ (Fin (N + 1)),
        Antitone (fun n ↦ svmObjective x y (hyperbolicPotential lam δ) η
            (isoFullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n)) ∧
          Summable (fun n ↦
            ‖isoFullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀
                (n + 1) -
              isoFullMMIterates x y (hyperbolicPotential lam δ) η
                (hyperbolicPsi lam δ) ε θ₀ n‖) ∧
          Tendsto (isoFullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀)
            atTop (𝓝 θStar) :=
  unique_minimizer_tendsto_of_hyperbolic x y hpar hδ hpos hneg _
    (thm1_isoFullMM_hyperbolic x y hpar hδ hε hpos hneg)

/-- **Theorem 1 (Part 2, hyperbolic constant-stepsize GD)**: unique global minimizer convergence
from every initialization `θ₀` for `0 < α < 2 / svmGradLipConst x y (lam / δ) η` (established
via `exists_unique_isMinOn_svmObjective_hyperbolic`, since literal `StrongConvexOn` in `(w, β)`
fails per `not_strongConvexOn_svmObjective_hyperbolic`). -/
theorem thm1_unique_minimizer_gd_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η α : ℝ}
    (hpar : (0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η)) (hδ : 0 < δ)
    (hα0 : 0 < α) (hαμ : α < 2 / svmGradLipConst x y (lam / δ) η)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1) :
    ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
      IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θStar ∧
      (∀ θ, IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θ → θ = θStar) ∧
      ∀ θ₀ : EuclideanSpace ℝ (Fin (N + 1)),
        Antitone (fun n ↦ svmObjective x y (hyperbolicPotential lam δ) η
            (gdIterates x y (hyperbolicPotential lam δ) η α θ₀ n)) ∧
          Summable (fun n ↦ ‖gdIterates x y (hyperbolicPotential lam δ) η α θ₀ (n + 1) -
            gdIterates x y (hyperbolicPotential lam δ) η α θ₀ n‖) ∧
          Tendsto (gdIterates x y (hyperbolicPotential lam δ) η α θ₀) atTop (𝓝 θStar) :=
  unique_minimizer_tendsto_of_hyperbolic x y hpar hδ hpos hneg _
    (thm1_gd_hyperbolic x y hpar hδ hα0 hαμ hpos hneg)

end UniqueMinimizerConvergence

/-! ### 5. Section 4.3.1 Hybrid Warm-Up Instantiations & Joint 2D Witness -/

section HybridConvergenceAndWitness

/-- **Section 4.3.1 hybrid warm-up convergence (hyperbolic full MM)**: for any warm-up sequence
`warmupIter` and horizon `ι`, `hybridIterates warmupIter (fullMMIterates ...) ι` converges to the
unique global minimizer of `svmObjective` with hyperbolic potential. -/
theorem thm1_hybrid_unique_minimizer_fullMM_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hpar : (0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η)) (hδ : 0 < δ) (hε : 0 < ε)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1)
    (warmupIter : ℕ → EuclideanSpace ℝ (Fin (N + 1))) (ι : ℕ) :
    ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
      IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θStar ∧
      (∀ θ, IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θ → θ = θStar) ∧
      Tendsto (hybridIterates warmupIter
          (fullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε) ι)
        atTop (𝓝 θStar) := by
  obtain ⟨θStar, hmin, huniq, hdet⟩ :=
    thm1_unique_minimizer_fullMM_hyperbolic x y hpar hδ hε hpos hneg
  exact exists_unique_minimizer_tendsto_hybridIterates x y (hyperbolicPotential lam δ) η
    warmupIter _ ⟨θStar, hmin, huniq, fun θ₀ ↦ (hdet θ₀).2.2⟩ ι

/-- **Section 4.3.1 hybrid warm-up convergence (hyperbolic 3MG)**: convergence of any warm-up
followed by 3MG to the unique global minimizer. -/
theorem thm1_hybrid_unique_minimizer_mm3MG_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hpar : (0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η)) (hδ : 0 < δ) (hε : 0 < ε)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1)
    (warmupIter : ℕ → EuclideanSpace ℝ (Fin (N + 1))) (ι : ℕ) :
    ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
      IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θStar ∧
      (∀ θ, IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θ → θ = θStar) ∧
      Tendsto (hybridIterates warmupIter
          (mm3MGIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε) ι)
        atTop (𝓝 θStar) := by
  obtain ⟨θStar, hmin, huniq, hdet⟩ :=
    thm1_unique_minimizer_mm3MG_hyperbolic x y hpar hδ hε hpos hneg
  exact exists_unique_minimizer_tendsto_hybridIterates x y (hyperbolicPotential lam δ) η
    warmupIter _ ⟨θStar, hmin, huniq, fun θ₀ ↦ (hdet θ₀).2.2⟩ ι

/-- **Section 4.3.1 hybrid warm-up convergence (hyperbolic Gradient-MM)**: convergence of any
warm-up followed by Gradient-MM to the unique global minimizer. -/
theorem thm1_hybrid_unique_minimizer_gradMM_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hpar : (0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η)) (hδ : 0 < δ) (hε : 0 < ε)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1)
    (warmupIter : ℕ → EuclideanSpace ℝ (Fin (N + 1))) (ι : ℕ) :
    ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
      IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θStar ∧
      (∀ θ, IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θ → θ = θStar) ∧
      Tendsto (hybridIterates warmupIter
          (gradMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε) ι)
        atTop (𝓝 θStar) := by
  obtain ⟨θStar, hmin, huniq, hdet⟩ :=
    thm1_unique_minimizer_gradMM_hyperbolic x y hpar hδ hε hpos hneg
  exact exists_unique_minimizer_tendsto_hybridIterates x y (hyperbolicPotential lam δ) η
    warmupIter _ ⟨θStar, hmin, huniq, fun θ₀ ↦ (hdet θ₀).2.2⟩ ι

/-- **Section 4.3.1 hybrid warm-up convergence (hyperbolic isotropic MM)**: convergence of any
warm-up followed by `isoFullMMIterates` to the unique global minimizer. -/
theorem thm1_hybrid_unique_minimizer_isoFullMM_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hpar : (0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η)) (hδ : 0 < δ) (hε : 0 < ε)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1)
    (warmupIter : ℕ → EuclideanSpace ℝ (Fin (N + 1))) (ι : ℕ) :
    ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
      IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θStar ∧
      (∀ θ, IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θ → θ = θStar) ∧
      Tendsto (hybridIterates warmupIter
          (isoFullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε) ι)
        atTop (𝓝 θStar) := by
  obtain ⟨θStar, hmin, huniq, hdet⟩ :=
    thm1_unique_minimizer_isoFullMM_hyperbolic x y hpar hδ hε hpos hneg
  exact exists_unique_minimizer_tendsto_hybridIterates x y (hyperbolicPotential lam δ) η
    warmupIter _ ⟨θStar, hmin, huniq, fun θ₀ ↦ (hdet θ₀).2.2⟩ ι

/-- **Section 4.3.1 hybrid warm-up convergence (hyperbolic constant-stepsize GD)**: convergence
of any warm-up followed by GD (`0 < α < 2 / svmGradLipConst x y (lam / δ) η`) to the unique global
minimizer. -/
theorem thm1_hybrid_unique_minimizer_gd_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η α : ℝ}
    (hpar : (0 < lam ∧ 0 ≤ η) ∨ (0 ≤ lam ∧ 0 < η)) (hδ : 0 < δ)
    (hα0 : 0 < α) (hαμ : α < 2 / svmGradLipConst x y (lam / δ) η)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1)
    (warmupIter : ℕ → EuclideanSpace ℝ (Fin (N + 1))) (ι : ℕ) :
    ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
      IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θStar ∧
      (∀ θ, IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θ → θ = θStar) ∧
      Tendsto (hybridIterates warmupIter
          (gdIterates x y (hyperbolicPotential lam δ) η α) ι)
        atTop (𝓝 θStar) := by
  obtain ⟨θStar, hmin, huniq, hdet⟩ :=
    thm1_unique_minimizer_gd_hyperbolic x y hpar hδ hα0 hαμ hpos hneg
  exact exists_unique_minimizer_tendsto_hybridIterates x y (hyperbolicPotential lam δ) η
    warmupIter _ ⟨θStar, hmin, huniq, fun θ₀ ↦ (hdet θ₀).2.2⟩ ι

/-- **Section 4.3.1 hybrid warm-up convergence (Welsh 3MG)**: for any warm-up sequence
`warmupIter` and horizon `ι`, `hybridIterates warmupIter (mm3MGIterates ...) ι` converges to a
stationary point of `svmObjective` with the nonconvex Welsh potential. -/
theorem thm1_hybrid_stationary_mm3MG_welsh {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 < η) (hε : 0 < ε)
    (hpos : ∃ kPos : Fin K, y kPos = 1) (hneg : ∃ kNeg : Fin K, y kNeg = -1)
    (warmupIter : ℕ → EuclideanSpace ℝ (Fin (N + 1))) (ι : ℕ) :
    ∃ θStar : EuclideanSpace ℝ (Fin (N + 1)),
      Tendsto (hybridIterates warmupIter
          (mm3MGIterates x y (welshPotential lam δ) η (welshPsi lam δ) ε) ι)
        atTop (𝓝 θStar) ∧
      svmGrad x y (welshPotential lam δ) η θStar = 0 :=
  exists_stationary_tendsto_hybridIterates x y (welshPotential lam δ) η warmupIter _
    (fun θ₀ ↦ (thm1_mm3MG_welsh x y hlam hδ hη hε hpos hneg θ₀).2.2) ι

/-- **Joint non-vacuity witness**: on the explicit 2-class 2D dataset (`K = 2, N = 2`,
`x 0 = !₂[1, 0]`, `x 1 = !₂[-1, 0]`, `y 0 = 1`, `y 1 = -1`) with parameters `lam = δ = η = ε = 1`,
the initial point `θ₀ = 0 : EuclideanSpace ℝ (Fin 3)` is non-stationary (`svmGrad ... θ₀ 0 = -4`),
all standing and local Theorem 1 hypotheses hold simultaneously, and `fullMMIterates`,
`mm3MGIterates`, `gradMMIterates`, `isoFullMMIterates`, and `hybridIterates` (with `sgIterates`
warm-up) all converge (with finite-length deterministic tails) to the unique global minimizer
`θStar`. -/
theorem exists_svm_mm_joint_convergence_witness :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y : Fin 2 → ℝ) (lam δ η ε : ℝ)
      (θ₀ θStar : EuclideanSpace ℝ (Fin 3)) (α : ℝ) (κ : ℕ → Fin 2) (ι : ℕ),
      (∀ k, y k ∈ ({-1, 1} : Set ℝ)) ∧
      (∃ kPos : Fin 2, y kPos = 1) ∧
      (∃ kNeg : Fin 2, y kNeg = -1) ∧
      0 < lam ∧ 0 < δ ∧ 0 < η ∧ 0 < ε ∧ 0 < α ∧
      svmGrad x y (hyperbolicPotential lam δ) η θ₀ ≠ 0 ∧
      IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θStar ∧
      (∀ θ, IsMinOn (svmObjective x y (hyperbolicPotential lam δ) η) Set.univ θ → θ = θStar) ∧
      (Antitone (fun n ↦ svmObjective x y (hyperbolicPotential lam δ) η
          (fullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n)) ∧
        Summable (fun n ↦
          ‖fullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ (n + 1) -
            fullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n‖) ∧
        Tendsto (fullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀)
          atTop (𝓝 θStar)) ∧
      (Antitone (fun n ↦ svmObjective x y (hyperbolicPotential lam δ) η
          (mm3MGIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n)) ∧
        Summable (fun n ↦
          ‖mm3MGIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ (n + 1) -
            mm3MGIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n‖) ∧
        Tendsto (mm3MGIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀)
          atTop (𝓝 θStar)) ∧
      (Antitone (fun n ↦ svmObjective x y (hyperbolicPotential lam δ) η
          (gradMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n)) ∧
        Summable (fun n ↦
          ‖gradMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ (n + 1) -
            gradMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n‖) ∧
        Tendsto (gradMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀)
          atTop (𝓝 θStar)) ∧
      (Antitone (fun n ↦ svmObjective x y (hyperbolicPotential lam δ) η
          (isoFullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n)) ∧
        Summable (fun n ↦
          ‖isoFullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀
              (n + 1) -
            isoFullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀ n‖) ∧
        Tendsto (isoFullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε θ₀)
          atTop (𝓝 θStar)) ∧
      Tendsto (hybridIterates
          (sgIterates x y (hyperbolicPotential lam δ) η α κ θ₀)
          (fullMMIterates x y (hyperbolicPotential lam δ) η (hyperbolicPsi lam δ) ε) ι)
        atTop (𝓝 θStar) := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0]]
  let y : Fin 2 → ℝ := ![1, -1]
  let θ₀ : EuclideanSpace ℝ (Fin 3) := 0
  let α : ℝ := 1 / 4
  let κ : ℕ → Fin 2 := fun n ↦ ⟨n % 2, Nat.mod_lt n (by norm_num)⟩
  let ι : ℕ := 2
  have hpar : ((0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1) ∨ ((0 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1) :=
    Or.inl ⟨one_pos, zero_le_one⟩
  have hpos : ∃ kPos : Fin 2, y kPos = 1 := ⟨0, rfl⟩
  have hneg : ∃ kNeg : Fin 2, y kNeg = -1 := ⟨1, rfl⟩
  obtain ⟨θStar, hmin, huniq, hfull⟩ :=
    thm1_unique_minimizer_fullMM_hyperbolic x y hpar one_pos one_pos hpos hneg
  obtain ⟨θ₁, hmin₁, _, hmm3⟩ :=
    thm1_unique_minimizer_mm3MG_hyperbolic x y hpar one_pos one_pos hpos hneg
  obtain ⟨θ₂, hmin₂, _, hgradmm⟩ :=
    thm1_unique_minimizer_gradMM_hyperbolic x y hpar one_pos one_pos hpos hneg
  obtain ⟨θ₃, hmin₃, _, hisomm⟩ :=
    thm1_unique_minimizer_isoFullMM_hyperbolic x y hpar one_pos one_pos hpos hneg
  obtain ⟨θ₄, hmin₄, _, hhyb⟩ :=
    thm1_hybrid_unique_minimizer_fullMM_hyperbolic x y hpar one_pos one_pos hpos hneg
      (sgIterates x y (hyperbolicPotential 1 1) 1 α κ θ₀) ι
  have hθ₁ : θ₁ = θStar := huniq θ₁ hmin₁
  have hθ₂ : θ₂ = θStar := huniq θ₂ hmin₂
  have hθ₃ : θ₃ = θStar := huniq θ₃ hmin₃
  have hθ₄ : θ₄ = θStar := huniq θ₄ hmin₄
  rw [hθ₁] at hmm3
  rw [hθ₂] at hgradmm
  rw [hθ₃] at hisomm
  rw [hθ₄] at hhyb
  have hgrad_ne : svmGrad x y (hyperbolicPotential 1 1) 1 θ₀ ≠ 0 := by
    intro h0
    have hcoord0 : svmGrad x y (hyperbolicPotential 1 1) 1 θ₀ (0 : Fin 2).castSucc = 0 :=
      congr_fun (congr_arg WithLp.ofLp h0) (0 : Fin 2).castSucc
    rw [svmGrad_apply_castSucc, Fin.sum_univ_two,
      deriv_hyperbolicPotential 1 (by norm_num : (1 : ℝ) ≠ 0)] at hcoord0
    have hL0 : designMatrixCLM x y θ₀ = 0 := map_zero _
    rw [hL0] at hcoord0
    dsimp [θ₀] at hcoord0
    simp [x, y, dataFidelityGrad_apply] at hcoord0
  have hy_mem : ∀ k : Fin 2, y k ∈ ({-1, 1} : Set ℝ) := by
    rw [Fin.forall_fin_two]
    exact ⟨by simp [y], by simp [y]⟩
  exact ⟨x, y, 1, 1, 1, 1, θ₀, θStar, α, κ, ι,
    hy_mem, hpos, hneg, one_pos, one_pos, one_pos, one_pos, by norm_num,
    hgrad_ne, hmin, huniq, hfull θ₀, hmm3 θ₀, hgradmm θ₀, hisomm θ₀, hhyb⟩

end HybridConvergenceAndWitness

end Papers.arxiv_2308_16858
