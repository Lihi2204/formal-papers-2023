module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Yuxiao Chen, Heng Yang,
   Marco Pavone, "Verification and Synthesis of Robust Control Barrier Functions: Multilevel
   Polynomial Optimization and Semidefinite Relaxation", arXiv:2303.10081,
   https://arxiv.org/abs/2303.10081. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.ParametricMinimaxSOS
public import Papers.arxiv_2303_10081.Reduction

import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Semidefinite Relaxation for Verification and Synthesis of Robust CBFs

Formalization of Section 3 of `arXiv:2303.10081`, applying Lasserre's
moment–SOS semidefinite relaxation hierarchy to robust control barrier function (CBF)
verification and synthesis under standard Lean axioms:

1. **Assumption 4 and uniform-bound Archimedeanness**:
   `HasFeasibleArchimedeanLiftedPOP` (fiberwise nonemptiness and Archimedean quadratic module of
   the lifted single-level POP), ball-constraint augmentation `augmentWithBallBound`, and
   `exists_archimedean_of_uniform_bounds` / `exists_archimedean_of_compact_and_dual_bound`
   showing that adding a redundant ball inequality $M_y - \|y\|^2 \ge 0$ from uniform bounds on
   $(x, z, u^\star, \zeta^\star)$ yields an Archimedean quadratic module without altering the
   feasible set or optimal value.
2. **Section 3.1: Verification via Lasserre's Hierarchy (`\label{sec:sdpverify}`, Theorem 1)**:
   `verifyMomentRelaxInf` ($\rho_\kappa^\star$), weak duality
   `verifyMomentRelaxInf_le_verificationValue`, finite-order robust CBF certification
   `isRobustCBF_of_verifyMomentRelaxInf_nonneg`, asymptotic convergence
   `tendsto_verifyMomentRelaxInf` (Theorem 1(i)), and Curto–Fialkow flatness exactness with
   global minimizer / refuter extraction `eq_verificationValue_and_extract_refuters_of_flat`
   (Theorem 1(ii)).
3. **Section 3.2: Synthesis via Polynomial Approximation (`\label{sec:sdpsynthesis}`, Theorem 2)**:
   `uniformMoments` ($\gamma_\beta = \int_\Theta \theta^\beta\,d\psi(\theta)$),
   `ParametricLiftedCBFData`, `toParametricSemialgebraicPOP`, `IsPolyLowerBoundCertificate`,
   `polyLowerBoundSup`, `maxPolyLowerBound` ($V_\nu^\star$), `bestPolyLowerBoundMax`
   ($\widehat{V}_\nu^\star$), global convergence `synthesis_global_convergence` (Theorem 2(i)–(v)),
   and valid CBF synthesis from $V_\nu(\theta) \ge 0$ (`isRobustCBF_of_polyLowerBound_nonneg`,
   `exists_isRobustCBF_min_metric_of_polyLowerBound`).

## Source correspondence

* `sections/relaxation.tex`:
  - Assumption 4: `HasFeasibleArchimedeanLiftedPOP`,
    `ballIneqPoly`, `augmentWithBallBound`, `exists_archimedean_of_uniform_bounds`,
    `exists_archimedean_of_compact_and_dual_bound`.
  - Section 3.1 (`\label{sec:sdpverify}`, Theorem 1 `\label{thm:lasserre}`):
    `verifyMomentRelaxInf`, `verifyMomentRelaxInf_mono`,
    `verifyMomentRelaxInf_le_verificationValue`, `isRobustCBF_of_verifyMomentRelaxInf_nonneg`,
    `tendsto_verifyMomentRelaxInf`, `eq_verificationValue_and_extract_refuters_of_flat`.
  - Section 3.2 (`\label{sec:sdpsynthesis}`,
    Theorem 2 `\label{thm:globalconvergence}`): `uniformMoments` through
    `exists_isRobustCBF_min_metric_of_polyLowerBound`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory MvPolynomial Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2303_10081

/-! ## Private Coordinate and Smoothness Helpers -/

private lemma sum_sq_toVec_eq {n m l_u : ℕ} (y : LiftedVerificationState n m l_u) :
    (∑ idx : LiftedVar n m l_u, (y.toVec idx) ^ 2) =
      ‖y.x‖ ^ 2 + y.z ^ 2 + ‖y.uStar‖ ^ 2 + ‖y.zetaStar‖ ^ 2 := by
  change (∑ idx : Fin n ⊕ Unit ⊕ Fin m ⊕ Fin l_u, (y.toVec idx) ^ 2) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hu : (∑ u : Unit, (y.toVec (Sum.inr (Sum.inl u))) ^ 2) = y.z ^ 2 := by
    rw [Fintype.sum_unique]; rfl
  rw [hu]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  change (∑ i : Fin n, (WithLp.ofLp y.x i) ^ 2) +
    (y.z ^ 2 + ((∑ j : Fin m, (WithLp.ofLp y.uStar j) ^ 2) +
      ∑ r : Fin l_u, (WithLp.ofLp y.zetaStar r) ^ 2)) = _
  ring

private lemma ofVec_x_apply {n m l_u : ℕ} (v : LiftedVar n m l_u → ℝ) (i : Fin n) :
    WithLp.ofLp (LiftedVerificationState.ofVec v).x i = v (Sum.inl i) := rfl

private lemma ofVec_uStar_apply {n m l_u : ℕ} (v : LiftedVar n m l_u → ℝ) (j : Fin m) :
    WithLp.ofLp (LiftedVerificationState.ofVec v).uStar j = v (Sum.inr (Sum.inr (Sum.inl j))) := rfl

private lemma ofVec_zetaStar_apply {n m l_u : ℕ} (v : LiftedVar n m l_u → ℝ) (r : Fin l_u) :
    WithLp.ofLp (LiftedVerificationState.ofVec v).zetaStar r =
      v (Sum.inr (Sum.inr (Sum.inr r))) := rfl

private lemma contDiff_eval_euclidean {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (WithLp.ofLp x) p) := by
  have htop : ContDiff ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (WithLp.ofLp x) p) := by
    induction p using MvPolynomial.induction_on with
    | C r => simpa using contDiff_const
    | add p q hp hq => simpa only [map_add] using hp.add hq
    | mul_X p i ih =>
      simpa only [map_mul] using ih.mul
        (by simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff : ContDiff ℝ ⊤ _)
  exact htop.of_le le_top

private lemma exists_lifted_feasible_of_zeroLevel {n m d l_u : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {C : ConvexPolyControlConstraint m l_u}
    {b : EuclideanSpace ℝ (Fin n) → ℝ} (hne : (zeroLevelSet b).Nonempty) :
    ∃ y : LiftedVerificationState n m l_u, isLiftedVerificationFeasible sys C b y := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨uStar, huStar, hmax⟩ := C.isCompact_controlSet.exists_isMaxOn C.nonempty_controlSet
    (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).continuousOn
  obtain ⟨zetaStar, hkkt⟩ :=
    exists_mem_controlKKTSet_of_isMaxOn (w := lieDerivControl sys b x₀) huStar hmax
  exact ⟨⟨x₀, ‖lieDerivDisturb sys b x₀‖, uStar, zetaStar⟩, ⟨rfl, hx₀, hkkt⟩⟩

private lemma poly_regularity_of_eq {n m d : ℕ}
    {sys : ControlAffineUncertainSystem n m d}
    {fPoly : Fin n → MvPolynomial (Fin n) ℝ}
    {gPoly : Fin n → Fin m → MvPolynomial (Fin n) ℝ}
    {jPoly : Fin n → Fin d → MvPolynomial (Fin n) ℝ}
    (hf : ∀ i x, WithLp.ofLp (sys.drift x) i = MvPolynomial.eval (WithLp.ofLp x) (fPoly i))
    (hg : ∀ i j x, sys.controlMat x i j = MvPolynomial.eval (WithLp.ofLp x) (gPoly i j))
    (hJ : ∀ i j x, sys.disturbMat x i j = MvPolynomial.eval (WithLp.ofLp x) (jPoly i j))
    {b : EuclideanSpace ℝ (Fin n) → ℝ} {bPoly : MvPolynomial (Fin n) ℝ}
    (hbPoly : ∀ x, b x = MvPolynomial.eval (WithLp.ofLp x) bPoly) :
    ContDiff ℝ 1 b ∧
      (Continuous sys.drift ∧ Continuous sys.controlMat ∧ Continuous sys.disturbMat) := by
  have hb_cd : ContDiff ℝ 1 b := by
    rw [show b = fun x ↦ MvPolynomial.eval (WithLp.ofLp x) bPoly from funext hbPoly]
    exact contDiff_eval_euclidean bPoly
  have hpoly : IsPolynomialDynamics sys :=
    ⟨fun i ↦ ⟨fPoly i, hf i⟩, fun i j ↦ ⟨gPoly i j, hg i j⟩, fun i j ↦ ⟨jPoly i j, hJ i j⟩⟩
  exact ⟨hb_cd, hpoly.continuous_drift, hpoly.continuous_controlMat, hpoly.continuous_disturbMat⟩

/-! ## 1. Assumption 4: Feasibility and Archimedeanness -/

section ArchimedeanAssumption

/-- **Assumption 4 (Feasibility and Archimedeanness)**: for every parameter $\theta \in \Theta$,
the lifted single-level verification POP has a nonempty feasible set and an Archimedean
associated quadratic module. -/
def HasFeasibleArchimedeanLiftedPOP {n m d k l_u : ℕ}
    (fPoly : Fin n → MvPolynomial (Fin n) ℝ) (gPoly : Fin n → Fin m → MvPolynomial (Fin n) ℝ)
    (jPoly : Fin n → Fin d → MvPolynomial (Fin n) ℝ)
    (C : ConvexPolyControlConstraint m l_u) (M_ε : ℝ)
    (bPolyParam : EuclideanSpace ℝ (Fin k) → MvPolynomial (Fin n) ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  ∀ θ ∈ Θ,
    (toSemialgebraicPOP fPoly gPoly jPoly C M_ε (bPolyParam θ)).popFeasibleSet.Nonempty ∧
      (toSemialgebraicPOP fPoly gPoly jPoly C M_ε
        (bPolyParam θ)).popQuadraticModule.IsArchimedeanQuadraticModule

theorem hasFeasibleArchimedeanLiftedPOP_def {n m d k l_u : ℕ}
    (fPoly : Fin n → MvPolynomial (Fin n) ℝ) (gPoly : Fin n → Fin m → MvPolynomial (Fin n) ℝ)
    (jPoly : Fin n → Fin d → MvPolynomial (Fin n) ℝ) (C : ConvexPolyControlConstraint m l_u)
    (M_ε : ℝ) (bPolyParam : EuclideanSpace ℝ (Fin k) → MvPolynomial (Fin n) ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin k))) :
    HasFeasibleArchimedeanLiftedPOP fPoly gPoly jPoly C M_ε bPolyParam Θ =
      (∀ θ ∈ Θ,
        (toSemialgebraicPOP fPoly gPoly jPoly C M_ε (bPolyParam θ)).popFeasibleSet.Nonempty ∧
        (toSemialgebraicPOP fPoly gPoly jPoly C M_ε
          (bPolyParam θ)).popQuadraticModule.IsArchimedeanQuadraticModule) := by rfl

@[simp, grind =]
theorem hasFeasibleArchimedeanLiftedPOP_iff {n m d k l_u : ℕ}
    {fPoly : Fin n → MvPolynomial (Fin n) ℝ} {gPoly : Fin n → Fin m → MvPolynomial (Fin n) ℝ}
    {jPoly : Fin n → Fin d → MvPolynomial (Fin n) ℝ} {C : ConvexPolyControlConstraint m l_u}
    {M_ε : ℝ} {bPolyParam : EuclideanSpace ℝ (Fin k) → MvPolynomial (Fin n) ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin k))} :
    HasFeasibleArchimedeanLiftedPOP fPoly gPoly jPoly C M_ε bPolyParam Θ ↔
      ∀ θ ∈ Θ,
        (toSemialgebraicPOP fPoly gPoly jPoly C M_ε (bPolyParam θ)).popFeasibleSet.Nonempty ∧
        (toSemialgebraicPOP fPoly gPoly jPoly C M_ε
          (bPolyParam θ)).popQuadraticModule.IsArchimedeanQuadraticModule := by rfl

/-- Ball-bound polynomial $M_y - \|y\|^2 = M_y - \sum_{\mathrm{idx}} y_{\mathrm{idx}}^2$ on
`LiftedVar n m l_u`. -/
noncomputable def ballIneqPoly (n m l_u : ℕ) (M_y : ℝ) :
    MvPolynomial (LiftedVar n m l_u) ℝ :=
  MvPolynomial.C M_y - ∑ idx : LiftedVar n m l_u, MvPolynomial.X idx ^ 2

theorem ballIneqPoly_def (n m l_u : ℕ) (M_y : ℝ) :
    ballIneqPoly n m l_u M_y =
      MvPolynomial.C M_y - ∑ idx : LiftedVar n m l_u, MvPolynomial.X idx ^ 2 := by rfl

@[simp, grind =]
theorem eval_ballIneqPoly {n m l_u : ℕ} (M_y : ℝ) (v : LiftedVar n m l_u → ℝ) :
    MvPolynomial.eval v (ballIneqPoly n m l_u M_y) =
      M_y - ∑ idx : LiftedVar n m l_u, (v idx) ^ 2 := by simp [ballIneqPoly_def]

/-- Characterization of Archimedeanness of `P.popQuadraticModule` in terms of membership of
`ballIneqPoly n m l_u M_y` for some $M_y > 0$. -/
theorem isArchimedeanQuadraticModule_iff_exists_ballIneqPoly {n m l_u : ℕ}
    {ιEq ιIneq : Type*}
    (P : Optimization.SumOfSquares.SemialgebraicPOP (LiftedVar n m l_u) ιEq ιIneq) :
    P.popQuadraticModule.IsArchimedeanQuadraticModule ↔
      ∃ M_y : ℝ, 0 < M_y ∧ ballIneqPoly n m l_u M_y ∈ P.popQuadraticModule := by
  rw [AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq]
  refine ⟨fun ⟨_, N, hN⟩ ↦ ⟨(N : ℝ) + 1, by positivity, ?_⟩, fun ⟨M_y, hMy, hball⟩ ↦ ?_⟩
  · have hrew : ballIneqPoly n m l_u ((N : ℝ) + 1) =
        ((N : MvPolynomial (LiftedVar n m l_u) ℝ) -
          ∑ idx : LiftedVar n m l_u, MvPolynomial.X idx ^ 2) + 1 := by
      rw [ballIneqPoly_def, map_add, map_natCast, map_one]; ring
    rw [hrew, Optimization.SumOfSquares.SemialgebraicPOP.popQuadraticModule_def] at *
    exact (AddSubmonoid.quadraticModuleClosure _).add_mem hN
      (AddSubmonoid.isQuadraticModule_quadraticModuleClosure _).one_mem
  · let N : ℕ := ⌈M_y⌉₊ + 1
    have hdiff_nn : 0 ≤ (N : ℝ) - M_y := by
      have hceil : M_y ≤ (⌈M_y⌉₊ : ℝ) := Nat.le_ceil M_y; dsimp [N]; push_cast; linarith
    have hrew : ((N : MvPolynomial (LiftedVar n m l_u) ℝ) -
          ∑ idx : LiftedVar n m l_u, MvPolynomial.X idx ^ 2) =
        MvPolynomial.C ((N : ℝ) - M_y) + ballIneqPoly n m l_u M_y := by
      rw [ballIneqPoly_def, map_sub, map_natCast]; ring
    rw [Optimization.SumOfSquares.SemialgebraicPOP.popQuadraticModule_def] at hball ⊢
    have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure
      (Set.range P.ineqCon ∪ Set.range P.eqCon ∪ Set.range (fun i ↦ -P.eqCon i))
    have hconst : MvPolynomial.C ((N : ℝ) - M_y) ∈ AddSubmonoid.quadraticModuleClosure
        (Set.range P.ineqCon ∪ Set.range P.eqCon ∪ Set.range (fun i ↦ -P.eqCon i)) := by
      rw [show MvPolynomial.C ((N : ℝ) - M_y) = (MvPolynomial.C (Real.sqrt ((N : ℝ) - M_y))) ^ 2
        by rw [← map_pow, Real.sq_sqrt hdiff_nn]]
      exact hqm.sq_mem _
    exact ⟨hqm, N, hrew ▸ (AddSubmonoid.quadraticModuleClosure _).add_mem hconst hball⟩

/-- Augment a lifted `SemialgebraicPOP` with the redundant ball inequality $M_y - \|y\|^2 \ge 0$. -/
noncomputable def augmentWithBallBound {n m l_u : ℕ} {ιEq ιIneq : Type*}
    (P : Optimization.SumOfSquares.SemialgebraicPOP (LiftedVar n m l_u) ιEq ιIneq) (M_y : ℝ) :
    Optimization.SumOfSquares.SemialgebraicPOP (LiftedVar n m l_u) ιEq (ιIneq ⊕ Unit) where
  obj := P.obj
  eqCon := P.eqCon
  ineqCon := Sum.elim P.ineqCon (fun _ ↦ ballIneqPoly n m l_u M_y)

theorem augmentWithBallBound_def {n m l_u : ℕ} {ιEq ιIneq : Type*}
    (P : Optimization.SumOfSquares.SemialgebraicPOP (LiftedVar n m l_u) ιEq ιIneq) (M_y : ℝ) :
    augmentWithBallBound P M_y =
      ⟨P.obj, P.eqCon, Sum.elim P.ineqCon (fun _ ↦ ballIneqPoly n m l_u M_y)⟩ := by rfl

@[simp, grind =]
theorem augmentWithBallBound_obj {n m l_u : ℕ} {ιEq ιIneq : Type*}
    (P : Optimization.SumOfSquares.SemialgebraicPOP (LiftedVar n m l_u) ιEq ιIneq) (M_y : ℝ) :
    (augmentWithBallBound P M_y).obj = P.obj := by rfl

@[simp, grind =]
theorem augmentWithBallBound_eqCon {n m l_u : ℕ} {ιEq ιIneq : Type*}
    (P : Optimization.SumOfSquares.SemialgebraicPOP (LiftedVar n m l_u) ιEq ιIneq)
    (M_y : ℝ) (i : ιEq) : (augmentWithBallBound P M_y).eqCon i = P.eqCon i := by rfl

@[simp, grind =]
theorem augmentWithBallBound_ineqCon {n m l_u : ℕ} {ιEq ιIneq : Type*}
    (P : Optimization.SumOfSquares.SemialgebraicPOP (LiftedVar n m l_u) ιEq ιIneq)
    (M_y : ℝ) (j : ιIneq ⊕ Unit) :
    (augmentWithBallBound P M_y).ineqCon j =
      Sum.elim P.ineqCon (fun _ ↦ ballIneqPoly n m l_u M_y) j := by rfl

/-- Adding $M_y - \|y\|^2 \ge 0$ (`M_y > 0`) makes the quadratic module Archimedean. -/
theorem isArchimedeanQuadraticModule_augmentWithBallBound {n m l_u : ℕ} {ιEq ιIneq : Type*}
    (P : Optimization.SumOfSquares.SemialgebraicPOP (LiftedVar n m l_u) ιEq ιIneq)
    {M_y : ℝ} (hMy : 0 < M_y) :
    (augmentWithBallBound P M_y).popQuadraticModule.IsArchimedeanQuadraticModule := by
  rw [isArchimedeanQuadraticModule_iff_exists_ballIneqPoly,
    Optimization.SumOfSquares.SemialgebraicPOP.popQuadraticModule_def]
  exact ⟨M_y, hMy, AddSubmonoid.subset_quadraticModuleClosure _ (Or.inl (Or.inl ⟨Sum.inr (), rfl⟩))⟩

/-- **Sufficiency of a priori bounds for Assumption 4**: when uniform bounds
$\|x\|^2 \le M_x$, $\|L_J b(x)\|^2 \le M_L$, $\|u^\star\|^2 \le M_u$, and
$\|\zeta^\star\|^2 \le M_\zeta$ hold on the feasible set of the lifted POP, adding the
redundant ball constraint $M_y - \|y\|^2 \ge 0$ yields an Archimedean quadratic module without
changing the feasible set or the optimal value $V(\theta)$. -/
theorem exists_archimedean_of_uniform_bounds {n m d k l_u : ℕ}
    {sys : ControlAffineUncertainSystem n m d}
    {fPoly : Fin n → MvPolynomial (Fin n) ℝ}
    {gPoly : Fin n → Fin m → MvPolynomial (Fin n) ℝ}
    {jPoly : Fin n → Fin d → MvPolynomial (Fin n) ℝ}
    (hf : ∀ i x, WithLp.ofLp (sys.drift x) i = MvPolynomial.eval (WithLp.ofLp x) (fPoly i))
    (hg : ∀ i j x, sys.controlMat x i j = MvPolynomial.eval (WithLp.ofLp x) (gPoly i j))
    (hJ : ∀ i j x, sys.disturbMat x i j = MvPolynomial.eval (WithLp.ofLp x) (jPoly i j))
    {C : ConvexPolyControlConstraint m l_u} {M_ε : ℝ}
    {bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin k)} {bPoly : MvPolynomial (Fin n) ℝ}
    (hbPoly : ∀ x, bParam θ x = MvPolynomial.eval (WithLp.ofLp x) bPoly) (hM : 0 ≤ M_ε)
    (hC : IsCompact (safeSet (bParam θ))) (hne : (zeroLevelSet (bParam θ)).Nonempty)
    {M_x M_L M_u M_ζ : ℝ} (hMx : 0 ≤ M_x) (hML : 0 ≤ M_L) (hMu : 0 ≤ M_u) (hMζ : 0 ≤ M_ζ)
    (hbounds : ∀ y : LiftedVerificationState n m l_u,
      isLiftedVerificationFeasible sys C (bParam θ) y →
        ‖y.x‖ ^ 2 ≤ M_x ∧ ‖lieDerivDisturb sys (bParam θ) y.x‖ ^ 2 ≤ M_L ∧
          ‖y.uStar‖ ^ 2 ≤ M_u ∧ ‖y.zetaStar‖ ^ 2 ≤ M_ζ) :
    ∃ M_y : ℝ, 0 < M_y ∧
      let P_aug := augmentWithBallBound (toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly) M_y
      P_aug.popQuadraticModule.IsArchimedeanQuadraticModule ∧
      P_aug.popFeasibleSet = (toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly).popFeasibleSet ∧
      P_aug.popInf = (verificationValue sys C.controlSet M_ε bParam θ : EReal) := by
  let P := toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly
  let M_y : ℝ := M_x + M_L + M_u + M_ζ + 1
  have hMy : 0 < M_y := by dsimp [M_y]; linarith
  have hfeas_eq : (augmentWithBallBound P M_y).popFeasibleSet = P.popFeasibleSet := by
    ext v
    simp only [Optimization.SumOfSquares.SemialgebraicPOP.mem_popFeasibleSet_iff,
      augmentWithBallBound_eqCon, augmentWithBallBound_ineqCon]
    refine ⟨fun ⟨heq, hineq⟩ ↦ ⟨heq, fun j ↦ hineq (Sum.inl j)⟩, fun ⟨heq, hineq⟩ ↦ ⟨heq, ?_⟩⟩
    rintro (j | _)
    · exact hineq j
    · rw [Sum.elim_inr, eval_ballIneqPoly]
      have hv_feas : isLiftedVerificationFeasible sys C (bParam θ)
          (LiftedVerificationState.ofVec v) := by
        rw [← show (fun x ↦ MvPolynomial.eval (WithLp.ofLp x) bPoly) = bParam θ from
          (funext hbPoly).symm]
        exact (mem_toSemialgebraicPOP_popFeasibleSet_iff hg hJ C M_ε bPoly v).mp
          (Optimization.SumOfSquares.SemialgebraicPOP.mem_popFeasibleSet_iff.mpr ⟨heq, hineq⟩)
      obtain ⟨hx_le, hL_le, hu_le, hζ_le⟩ := hbounds _ hv_feas
      have hz_eq : (LiftedVerificationState.ofVec v).z ^ 2 =
          ‖lieDerivDisturb sys (bParam θ) (LiftedVerificationState.ofVec v).x‖ ^ 2 :=
        (isLiftedVerificationFeasible_iff.mp hv_feas).1
      have hsum := sum_sq_toVec_eq (LiftedVerificationState.ofVec v)
      rw [LiftedVerificationState.toVec_ofVec] at hsum
      dsimp [M_y]; linarith
  have hinf_eq : (augmentWithBallBound P M_y).popInf =
      (verificationValue sys C.controlSet M_ε bParam θ : EReal) :=
    (by rw [Optimization.SumOfSquares.SemialgebraicPOP.popInf_def,
      Optimization.SumOfSquares.SemialgebraicPOP.popInf_def, hfeas_eq]; rfl :
      (augmentWithBallBound P M_y).popInf = P.popInf).trans
      (toSemialgebraicPOP_popInf_eq hf hg hJ hbPoly hM hC hne)
  exact ⟨M_y, hMy, isArchimedeanQuadraticModule_augmentWithBallBound P hMy, hfeas_eq, hinf_eq⟩

/-- **Compactness + Dual-Bound Corollary for Assumption 4**: when $\mathcal{C}(\theta)$ is
compact (making $\partial\mathcal{C}(\theta)$ and $\mathbb{U}$ compact and $\|L_J b(x)\|^2$
bounded on $\partial\mathcal{C}(\theta)$) and $\|\zeta^\star\| \le M_\zeta$ holds on the
lifted feasible set (as guaranteed by Proposition 1), adding a redundant ball constraint
$M_y - \|y\|^2 \ge 0$ satisfies Assumption 4. -/
theorem exists_archimedean_of_compact_and_dual_bound {n m d k l_u : ℕ}
    {sys : ControlAffineUncertainSystem n m d}
    {fPoly : Fin n → MvPolynomial (Fin n) ℝ}
    {gPoly : Fin n → Fin m → MvPolynomial (Fin n) ℝ}
    {jPoly : Fin n → Fin d → MvPolynomial (Fin n) ℝ}
    (hf : ∀ i x, WithLp.ofLp (sys.drift x) i = MvPolynomial.eval (WithLp.ofLp x) (fPoly i))
    (hg : ∀ i j x, sys.controlMat x i j = MvPolynomial.eval (WithLp.ofLp x) (gPoly i j))
    (hJ : ∀ i j x, sys.disturbMat x i j = MvPolynomial.eval (WithLp.ofLp x) (jPoly i j))
    {C : ConvexPolyControlConstraint m l_u} {M_ε : ℝ}
    {bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin k)} {bPoly : MvPolynomial (Fin n) ℝ}
    (hbPoly : ∀ x, bParam θ x = MvPolynomial.eval (WithLp.ofLp x) bPoly) (hM : 0 ≤ M_ε)
    (hC : IsCompact (safeSet (bParam θ))) (hne : (zeroLevelSet (bParam θ)).Nonempty)
    {M_ζ : ℝ} (hMζ : 0 ≤ M_ζ)
    (hdual : ∀ y : LiftedVerificationState n m l_u,
      isLiftedVerificationFeasible sys C (bParam θ) y → ‖y.zetaStar‖ ≤ M_ζ) :
    ∃ M_y : ℝ, 0 < M_y ∧
      let P_aug := augmentWithBallBound (toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly) M_y
      P_aug.popQuadraticModule.IsArchimedeanQuadraticModule ∧
      P_aug.popFeasibleSet = (toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly).popFeasibleSet ∧
      P_aug.popInf = (verificationValue sys C.controlSet M_ε bParam θ : EReal) := by
  have hb_fn : bParam θ = fun x ↦ MvPolynomial.eval (WithLp.ofLp x) bPoly := funext hbPoly
  have hb_cont : Continuous (bParam θ) := by
    rw [hb_fn]; exact (MvPolynomial.continuous_eval (p := bPoly)).comp
      (EuclideanSpace.equiv (Fin n) ℝ).continuous
  have hzero_comp : IsCompact (zeroLevelSet (bParam θ)) := isCompact_zeroLevelSet hC hb_cont
  obtain ⟨B_x, hBx⟩ := (hzero_comp.image (continuous_norm.pow 2)).bddAbove
  obtain ⟨B_u, hBu⟩ := (C.isCompact_controlSet.image (continuous_norm.pow 2)).bddAbove
  have hLJ_cont : Continuous (lieDerivDisturb sys (bParam θ)) := by
    refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun j ↦ ?_)
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (bParam θ) x (WithLp.toLp 2 fun i : Fin n ↦ sys.disturbMat x i j)) =
        fun x ↦ MvPolynomial.eval (WithLp.ofLp x) (polyLieDerivDisturb jPoly bPoly j) := by
      funext x; have h1 := eval_polyLieDerivDisturb (sys := sys) hJ bPoly x j
      rw [← hb_fn, lieDerivDisturb_apply] at h1; exact h1.symm
    rw [heq]
    exact (MvPolynomial.continuous_eval _).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous
  obtain ⟨B_L, hBL⟩ := (hzero_comp.image (hLJ_cont.norm.pow 2)).bddAbove
  refine exists_archimedean_of_uniform_bounds hf hg hJ hbPoly hM hC hne
    (le_max_left 0 B_x) (le_max_left 0 B_L) (le_max_left 0 B_u) (sq_nonneg M_ζ) fun y hy ↦ ?_
  rcases isLiftedVerificationFeasible_iff.mp hy with ⟨_, hbx, hkkt⟩
  have hζ_le := hdual y hy
  refine ⟨(hBx ⟨y.x, hbx, rfl⟩).trans (le_max_right 0 B_x),
    (hBL ⟨y.x, hbx, rfl⟩).trans (le_max_right 0 B_L),
    (hBu ⟨y.uStar, (controlInnerSup_eq_of_mem_controlKKTSet hkkt).1, rfl⟩).trans
      (le_max_right 0 B_u), by nlinarith [norm_nonneg y.zetaStar]⟩

end ArchimedeanAssumption

/-! ## 2. Verification via Lasserre's Hierarchy (Section 3.1, Theorem 1) -/

section VerificationLasserre

/-- Order-$\kappa$ Lasserre moment-SDP relaxation optimal value $\rho_\kappa^\star$ for the
lifted single-level verification POP. -/
noncomputable def verifyMomentRelaxInf {n m d l_u : ℕ}
    (fPoly : Fin n → MvPolynomial (Fin n) ℝ) (gPoly : Fin n → Fin m → MvPolynomial (Fin n) ℝ)
    (jPoly : Fin n → Fin d → MvPolynomial (Fin n) ℝ) (C : ConvexPolyControlConstraint m l_u)
    (M_ε : ℝ) (bPoly : MvPolynomial (Fin n) ℝ) (κ : ℕ) : EReal :=
  (toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly).lasserreInf κ

theorem verifyMomentRelaxInf_def {n m d l_u : ℕ}
    (fPoly : Fin n → MvPolynomial (Fin n) ℝ) (gPoly : Fin n → Fin m → MvPolynomial (Fin n) ℝ)
    (jPoly : Fin n → Fin d → MvPolynomial (Fin n) ℝ) (C : ConvexPolyControlConstraint m l_u)
    (M_ε : ℝ) (bPoly : MvPolynomial (Fin n) ℝ) (κ : ℕ) :
    verifyMomentRelaxInf fPoly gPoly jPoly C M_ε bPoly κ =
      (toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly).lasserreInf κ := by rfl

@[simp, grind =]
theorem verifyMomentRelaxInf_apply {n m d l_u : ℕ}
    (fPoly : Fin n → MvPolynomial (Fin n) ℝ) (gPoly : Fin n → Fin m → MvPolynomial (Fin n) ℝ)
    (jPoly : Fin n → Fin d → MvPolynomial (Fin n) ℝ) (C : ConvexPolyControlConstraint m l_u)
    (M_ε : ℝ) (bPoly : MvPolynomial (Fin n) ℝ) (κ : ℕ) :
    verifyMomentRelaxInf fPoly gPoly jPoly C M_ε bPoly κ =
      (toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly).lasserreInf κ := by rfl

/-- Monotonicity of the verification Lasserre hierarchy: $\rho_{\kappa_1}^\star \le
\rho_{\kappa_2}^\star$ for all $\kappa_1 \le \kappa_2$. -/
theorem verifyMomentRelaxInf_mono {n m d l_u : ℕ}
    (fPoly : Fin n → MvPolynomial (Fin n) ℝ) (gPoly : Fin n → Fin m → MvPolynomial (Fin n) ℝ)
    (jPoly : Fin n → Fin d → MvPolynomial (Fin n) ℝ) (C : ConvexPolyControlConstraint m l_u)
    (M_ε : ℝ) (bPoly : MvPolynomial (Fin n) ℝ) {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂) :
    verifyMomentRelaxInf fPoly gPoly jPoly C M_ε bPoly κ₁ ≤
      verifyMomentRelaxInf fPoly gPoly jPoly C M_ε bPoly κ₂ :=
  (toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly).lasserreInf_mono hκ

/-- **Weak duality for verification**: $\rho_\kappa^\star \le V(\theta)$ at every relaxation
order $\kappa$. -/
theorem verifyMomentRelaxInf_le_verificationValue {n m d k l_u : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {fPoly : Fin n → MvPolynomial (Fin n) ℝ}
    {gPoly : Fin n → Fin m → MvPolynomial (Fin n) ℝ}
    {jPoly : Fin n → Fin d → MvPolynomial (Fin n) ℝ}
    (hf : ∀ i x, WithLp.ofLp (sys.drift x) i = MvPolynomial.eval (WithLp.ofLp x) (fPoly i))
    (hg : ∀ i j x, sys.controlMat x i j = MvPolynomial.eval (WithLp.ofLp x) (gPoly i j))
    (hJ : ∀ i j x, sys.disturbMat x i j = MvPolynomial.eval (WithLp.ofLp x) (jPoly i j))
    {C : ConvexPolyControlConstraint m l_u} {M_ε : ℝ}
    {bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin k)} {bPoly : MvPolynomial (Fin n) ℝ}
    (hbPoly : ∀ x, bParam θ x = MvPolynomial.eval (WithLp.ofLp x) bPoly) (hM : 0 ≤ M_ε)
    (hC : IsCompact (safeSet (bParam θ))) (hne : (zeroLevelSet (bParam θ)).Nonempty) (κ : ℕ) :
    verifyMomentRelaxInf fPoly gPoly jPoly C M_ε bPoly κ ≤
      (verificationValue sys C.controlSet M_ε bParam θ : EReal) :=
  ((toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly).lasserreInf_le_popInf κ).trans_eq
    (toSemialgebraicPOP_popInf_eq hf hg hJ hbPoly hM hC hne)

/-- **Finite-order robust CBF certification**: if $\rho_\kappa^\star \ge 0$ at some finite
relaxation order $\kappa$, then $V(\theta) \ge 0$ and $b(\cdot, \theta)$ is a valid robust CBF. -/
theorem isRobustCBF_of_verifyMomentRelaxInf_nonneg {n m d k l_u : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {fPoly : Fin n → MvPolynomial (Fin n) ℝ}
    {gPoly : Fin n → Fin m → MvPolynomial (Fin n) ℝ}
    {jPoly : Fin n → Fin d → MvPolynomial (Fin n) ℝ}
    (hf : ∀ i x, WithLp.ofLp (sys.drift x) i = MvPolynomial.eval (WithLp.ofLp x) (fPoly i))
    (hg : ∀ i j x, sys.controlMat x i j = MvPolynomial.eval (WithLp.ofLp x) (gPoly i j))
    (hJ : ∀ i j x, sys.disturbMat x i j = MvPolynomial.eval (WithLp.ofLp x) (jPoly i j))
    {C : ConvexPolyControlConstraint m l_u} {M_ε : ℝ}
    {bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin k)} {bPoly : MvPolynomial (Fin n) ℝ}
    (hbPoly : ∀ x, bParam θ x = MvPolynomial.eval (WithLp.ofLp x) bPoly) (hM : 0 ≤ M_ε)
    (hC : IsCompact (safeSet (bParam θ))) (hne : (zeroLevelSet (bParam θ)).Nonempty) {κ : ℕ}
    (hnonneg : (0 : EReal) ≤ verifyMomentRelaxInf fPoly gPoly jPoly C M_ε bPoly κ) :
    0 ≤ verificationValue sys C.controlSet M_ε bParam θ ∧
      IsRobustCBF sys C.controlSet M_ε (bParam θ) := by
  have hV : 0 ≤ verificationValue sys C.controlSet M_ε bParam θ :=
    EReal.coe_le_coe_iff.mp
      (hnonneg.trans (verifyMomentRelaxInf_le_verificationValue hf hg hJ hbPoly hM hC hne κ))
  obtain ⟨hb_cd, hsys⟩ := poly_regularity_of_eq hf hg hJ hbPoly
  exact ⟨hV, isRobustCBF_of_verificationValue_nonneg hb_cd hC hsys
    C.isCompact_controlSet C.nonempty_controlSet hM hV⟩

/-- **Theorem 1(i) (Asymptotic convergence of Lasserre's hierarchy for verification)**:
under Assumption 4, $\rho_\kappa^\star \to V(\theta)$ as $\kappa \to \infty$. -/
theorem tendsto_verifyMomentRelaxInf {n m d k l_u : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {fPoly : Fin n → MvPolynomial (Fin n) ℝ}
    {gPoly : Fin n → Fin m → MvPolynomial (Fin n) ℝ}
    {jPoly : Fin n → Fin d → MvPolynomial (Fin n) ℝ}
    (hf : ∀ i x, WithLp.ofLp (sys.drift x) i = MvPolynomial.eval (WithLp.ofLp x) (fPoly i))
    (hg : ∀ i j x, sys.controlMat x i j = MvPolynomial.eval (WithLp.ofLp x) (gPoly i j))
    (hJ : ∀ i j x, sys.disturbMat x i j = MvPolynomial.eval (WithLp.ofLp x) (jPoly i j))
    {C : ConvexPolyControlConstraint m l_u} {M_ε : ℝ}
    {bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin k)} {bPoly : MvPolynomial (Fin n) ℝ}
    (hbPoly : ∀ x, bParam θ x = MvPolynomial.eval (WithLp.ofLp x) bPoly) (hM : 0 ≤ M_ε)
    (hC : IsCompact (safeSet (bParam θ))) (hne : (zeroLevelSet (bParam θ)).Nonempty)
    (harch : (toSemialgebraicPOP fPoly gPoly jPoly C M_ε
      bPoly).popQuadraticModule.IsArchimedeanQuadraticModule) :
    Tendsto (verifyMomentRelaxInf fPoly gPoly jPoly C M_ε bPoly) atTop
      (𝓝 (verificationValue sys C.controlSet M_ε bParam θ : EReal)) := by
  let P := toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly
  have hfeas : P.popFeasibleSet.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := exists_lifted_feasible_of_zeroLevel (sys := sys) (C := C) hne
    refine ⟨y₀.toVec, ?_⟩
    rw [mem_toSemialgebraicPOP_popFeasibleSet_iff hg hJ C M_ε bPoly y₀.toVec,
      LiftedVerificationState.ofVec_toVec,
      show (fun x ↦ MvPolynomial.eval (WithLp.ofLp x) bPoly) = bParam θ from (funext hbPoly).symm]
    exact hy₀
  rw [← toSemialgebraicPOP_popInf_eq hf hg hJ hbPoly hM hC hne]
  exact P.tendsto_lasserreInf_of_isArchimedean hfeas harch

/-- **Theorem 1(ii) (Flatness exactness and global minimizer / refuter extraction)**:
if an optimal moment functional $L$ at relaxation order $\kappa$ satisfies the Curto–Fialkow
flatness condition $\mathrm{rank}(M_{\kappa' - \kappa_0}(L)) = \mathrm{rank}(M_{\kappa'}(L)) = r$
for some $\kappa_0 \le \kappa' \le \kappa$, then $\rho_\kappa^\star = V(\theta) = L(\varphi)$
(the relaxation is tight) and $r$ pairwise distinct global optimizers
$y^{(i)} = (x^{(i)}, z^{(i)}, u^{(i)}, \zeta^{(i)})$ of the verification POP are extracted;
moreover, whenever $\rho_\kappa^\star < 0$, $b(\cdot, \theta)$ is refuted and a boundary
witness $x^\star \in \partial\mathcal{C}(\theta)$ with worst-case barrier rate $V(\theta) < 0$
exists. -/
theorem eq_verificationValue_and_extract_refuters_of_flat {n m d k l_u : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {fPoly : Fin n → MvPolynomial (Fin n) ℝ}
    {gPoly : Fin n → Fin m → MvPolynomial (Fin n) ℝ}
    {jPoly : Fin n → Fin d → MvPolynomial (Fin n) ℝ}
    (hf : ∀ i x, WithLp.ofLp (sys.drift x) i = MvPolynomial.eval (WithLp.ofLp x) (fPoly i))
    (hg : ∀ i j x, sys.controlMat x i j = MvPolynomial.eval (WithLp.ofLp x) (gPoly i j))
    (hJ : ∀ i j x, sys.disturbMat x i j = MvPolynomial.eval (WithLp.ofLp x) (jPoly i j))
    {C : ConvexPolyControlConstraint m l_u} {M_ε : ℝ}
    {bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin k)} {bPoly : MvPolynomial (Fin n) ℝ}
    (hbPoly : ∀ x, bParam θ x = MvPolynomial.eval (WithLp.ofLp x) bPoly) (hM : 0 ≤ M_ε)
    (hC : IsCompact (safeSet (bParam θ))) (hne : (zeroLevelSet (bParam θ)).Nonempty)
    {κ κ' κ₀ : ℕ} {L : MvPolynomial (LiftedVar n m l_u) ℝ →ₗ[ℝ] ℝ}
    (hκ₀' : κ₀ ≤ κ') (hκ' : κ' ≤ κ)
    (heq_deg : ∀ i, Optimization.SumOfSquares.polyHalfDegree
      ((toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly).eqCon i) ≤ κ₀)
    (hineq_deg : ∀ j, Optimization.SumOfSquares.polyHalfDegree
      ((toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly).ineqCon j) ≤ κ₀)
    (hobj_deg : (toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly).obj.totalDegree ≤ 2 * κ')
    (hfeas : (toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly).IsMomentSDPRelaxFeasible κ L)
    (hopt : (L (toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly).obj : EReal) ≤
      verifyMomentRelaxInf fPoly gPoly jPoly C M_ε bPoly κ)
    (hflat : Optimization.SumOfSquares.IsFlatMomentMatrix κ' κ₀ L) :
    let P := toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly
    verifyMomentRelaxInf fPoly gPoly jPoly C M_ε bPoly κ = (L P.obj : EReal) ∧
      verificationValue sys C.controlSet M_ε bParam θ = L P.obj ∧
      let r := (Optimization.SumOfSquares.momentMatrix κ' L).rank
      ∃ (ys : Fin r → LiftedVerificationState n m l_u) (w : Fin r → ℝ),
        Function.Injective ys ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
        (∀ p : MvPolynomial (LiftedVar n m l_u) ℝ,
          p.totalDegree ≤ 2 * κ' → L p = ∑ i, w i * MvPolynomial.eval (ys i).toVec p) ∧
        (∀ i, isLiftedVerificationFeasible sys C (bParam θ) (ys i)) ∧
        (∀ i, MvPolynomial.eval (ys i).toVec P.obj = L P.obj) ∧
        (∀ i, ∀ v ∈ P.popFeasibleSet,
          MvPolynomial.eval (ys i).toVec P.obj ≤ MvPolynomial.eval v P.obj) ∧
        (L P.obj < 0 →
          ¬ IsRobustCBF sys C.controlSet M_ε (bParam θ) ∧
            ∃ xStar ∈ zeroLevelSet (bParam θ),
              maxMinBarrierRate sys C.controlSet M_ε (bParam θ) xStar =
                verificationValue sys C.controlSet M_ε bParam θ ∧
              maxMinBarrierRate sys C.controlSet M_ε (bParam θ) xStar < 0) := by
  intro P
  obtain ⟨hlasserre_eq, hpop_eq, pts, w, hpts_inj, hw_pos, hw_sum, hrep, hpts_feas,
      hpts_obj, hpts_min⟩ :=
    P.eq_popInf_and_exists_globalMin_of_isFlatMomentMatrix hκ₀' hκ' heq_deg hineq_deg
      hobj_deg hfeas hopt hflat
  have hV_eq : verificationValue sys C.controlSet M_ε bParam θ = L P.obj :=
    EReal.coe_eq_coe_iff.mp
      ((toSemialgebraicPOP_popInf_eq hf hg hJ hbPoly hM hC hne).symm.trans hpop_eq)
  have hb_eq : (fun x ↦ MvPolynomial.eval (WithLp.ofLp x) bPoly) = bParam θ := (funext hbPoly).symm
  let ys : Fin (Optimization.SumOfSquares.momentMatrix κ' L).rank →
      LiftedVerificationState n m l_u := fun i ↦ LiftedVerificationState.ofVec (pts i)
  have hys_feas : ∀ i, isLiftedVerificationFeasible sys C (bParam θ) (ys i) := fun i ↦ by
    have h1 := (mem_toSemialgebraicPOP_popFeasibleSet_iff hg hJ C M_ε bPoly (pts i)).mp
      (hpts_feas i)
    rwa [hb_eq] at h1
  obtain ⟨hb_cd, hsys⟩ := poly_regularity_of_eq hf hg hJ hbPoly
  refine ⟨hlasserre_eq, hV_eq, ys, w,
    fun i j hij ↦ hpts_inj (by simpa [ys] using congrArg LiftedVerificationState.toVec hij),
    hw_pos, hw_sum, fun p hp ↦ by simpa [ys] using hrep p hp, hys_feas,
    fun i ↦ by simpa [ys] using hpts_obj i, fun i v hv ↦ by simpa [ys] using hpts_min i v hv,
    fun hneg ↦ ?_⟩
  have hV_lt : verificationValue sys C.controlSet M_ε bParam θ < 0 := hV_eq.symm ▸ hneg
  exact ⟨not_isRobustCBF_of_verificationValue_lt_zero hne hV_lt,
    exists_zeroLevel_minimizer_of_verificationValue_lt_zero hb_cd hC hne hsys
      C.isCompact_controlSet C.nonempty_controlSet hM hV_lt⟩

end VerificationLasserre

/-! ## 3. Synthesis via Polynomial Approximation (Section 3.2, Theorem 2) -/

section SynthesisPolynomialApproximation

/-- Monomial moments $\gamma_\beta = \int_\Theta \theta^\beta\,d\psi(\theta)$ (Eq. (20)). -/
noncomputable def uniformMoments {k : ℕ} (ψ : Measure (Fin k → ℝ))
    (β : Fin k →₀ ℕ) : ℝ :=
  ∫ θ, MvPolynomial.eval θ (MvPolynomial.monomial β (1 : ℝ)) ∂ψ

theorem uniformMoments_def {k : ℕ} (ψ : Measure (Fin k → ℝ)) (β : Fin k →₀ ℕ) :
    uniformMoments ψ β =
      ∫ θ, MvPolynomial.eval θ (MvPolynomial.monomial β (1 : ℝ)) ∂ψ := by rfl

@[simp, grind =]
theorem uniformMoments_apply {k : ℕ} (ψ : Measure (Fin k → ℝ)) (β : Fin k →₀ ℕ) :
    uniformMoments ψ β =
      ∫ θ, MvPolynomial.eval θ (MvPolynomial.monomial β (1 : ℝ)) ∂ψ := by rfl

private lemma integral_finset_sum_induction {α : Type*} [MeasurableSpace α] (ψ : Measure α)
    {ι : Type*} (S : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ S, Integrable (f i) ψ) :
    Integrable (fun x ↦ ∑ i ∈ S, f i x) ψ ∧
      (∫ x, ∑ i ∈ S, f i x ∂ψ) = ∑ i ∈ S, ∫ x, f i x ∂ψ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact ⟨(hf a (Finset.mem_insert_self a s)).add hs_int,
      by rw [integral_add (hf a (Finset.mem_insert_self a s)) hs_int, hs_eq, Finset.sum_insert ha]⟩

/-- Linear moment-pairing identity $\int q(\theta)\,d\psi(\theta) = \sum_{\beta} q_\beta
\gamma_\beta$ for any polynomial $q \in \mathbb{R}[\theta]$ against a finite measure $\psi$
supported on a compact set $\Theta$. -/
theorem integral_eval_eq_sum_uniformMoments {k : ℕ} {Θ : Set (Fin k → ℝ)}
    (hΘ_compact : IsCompact Θ) {ψ : Measure (Fin k → ℝ)} [IsFiniteMeasure ψ]
    (hψ_supp : ψ Θᶜ = 0) (q : MvPolynomial (Fin k) ℝ) :
    (∫ θ, MvPolynomial.eval θ q ∂ψ) =
      ∑ β ∈ q.support, q.coeff β * uniformMoments ψ β := by
  have hint (p : MvPolynomial (Fin k) ℝ) :
      Integrable (fun θ : Fin k → ℝ ↦ MvPolynomial.eval θ p) ψ := by
    rcases Θ.eq_empty_or_nonempty with rfl | _
    · have hψ0 : ψ = 0 := Measure.measure_univ_eq_zero.mp (by simpa using hψ_supp)
      rw [hψ0]; exact integrable_zero_measure
    · obtain ⟨B, hB⟩ := (hΘ_compact.image (MvPolynomial.continuous_eval p).abs).bddAbove
      refine Integrable.of_bound (MvPolynomial.continuous_eval p).aestronglyMeasurable
        (max B 0) ?_
      filter_upwards [ae_iff.mpr hψ_supp] with θ hθ
      rw [Real.norm_eq_abs]; exact (hB ⟨θ, hθ, rfl⟩).trans (le_max_left B 0)
  have hq_sum : (fun θ : Fin k → ℝ ↦ MvPolynomial.eval θ q) =
      fun θ ↦ ∑ β ∈ q.support,
        q.coeff β * MvPolynomial.eval θ (MvPolynomial.monomial β (1 : ℝ)) := by
    funext θ; conv_lhs => rw [q.as_sum]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    conv_lhs =>
      rw [← mul_one (q.coeff β), ← MvPolynomial.C_mul_monomial, map_mul, MvPolynomial.eval_C]
  rw [hq_sum, (integral_finset_sum_induction ψ q.support _ fun β _ ↦ (hint _).const_mul _).2]
  exact Finset.sum_congr rfl fun β _ ↦ integral_const_mul _ _

/-- Polynomial $V_\nu(\theta) = \sum_{\beta \in S} \lambda_\beta \theta^\beta$ formed from
monomial coefficients over a finite exponent set $S \subseteq \mathbb{N}^k$ (Eq. (22)). -/
noncomputable def polyFromCoeffs {k : ℕ} (S : Finset (Fin k →₀ ℕ))
    (lam : (Fin k →₀ ℕ) → ℝ) : MvPolynomial (Fin k) ℝ :=
  ∑ β ∈ S, MvPolynomial.monomial β (lam β)

theorem polyFromCoeffs_def {k : ℕ} (S : Finset (Fin k →₀ ℕ)) (lam : (Fin k →₀ ℕ) → ℝ) :
    polyFromCoeffs S lam = ∑ β ∈ S, MvPolynomial.monomial β (lam β) := by rfl

@[simp, grind =]
theorem eval_polyFromCoeffs {k : ℕ} (S : Finset (Fin k →₀ ℕ))
    (lam : (Fin k →₀ ℕ) → ℝ) (θ : Fin k → ℝ) :
    MvPolynomial.eval θ (polyFromCoeffs S lam) =
      ∑ β ∈ S, lam β * MvPolynomial.eval θ (MvPolynomial.monomial β (1 : ℝ)) := by
  simp only [polyFromCoeffs_def, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  conv_lhs =>
    rw [← mul_one (lam β), ← MvPolynomial.C_mul_monomial, map_mul, MvPolynomial.eval_C]

/-- Joint polynomial verification-and-synthesis data over a polynomial parameter set $\Theta$. -/
@[ext]
structure ParametricLiftedCBFData (n m d k l_u l_θ : ℕ) where
  /-- Control-affine uncertain dynamical system. -/
  sys : ControlAffineUncertainSystem n m d
  /-- Polynomial representation of the drift vector field $f(x)$. -/
  fPoly : Fin n → MvPolynomial (Fin n) ℝ
  /-- Polynomial representation of the control-input matrix $g(x)$. -/
  gPoly : Fin n → Fin m → MvPolynomial (Fin n) ℝ
  /-- Polynomial representation of the disturbance-input matrix $J(x)$. -/
  jPoly : Fin n → Fin d → MvPolynomial (Fin n) ℝ
  /-- Polyhedral control-input constraint $\mathbb{U}$. -/
  controlCon : ConvexPolyControlConstraint m l_u
  /-- Disturbance Euclidean norm bound $M_\varepsilon \ge 0$. -/
  disturbBound : ℝ
  /-- Joint state-parameter candidate barrier polynomial $b(x, \theta)$. -/
  bJointPoly : MvPolynomial (Fin n ⊕ Fin k) ℝ
  /-- Polynomial inequalities cutting out the parameter set $\Theta$. -/
  paramConPoly : Fin l_θ → MvPolynomial (Fin k) ℝ

/-- Candidate barrier function $b(\cdot, \theta)$ induced by `D.bJointPoly`. -/
noncomputable def ParametricLiftedCBFData.bParam {n m d k l_u l_θ : ℕ}
    (D : ParametricLiftedCBFData n m d k l_u l_θ)
    (θ : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  MvPolynomial.eval (Sum.elim (WithLp.ofLp x) (WithLp.ofLp θ)) D.bJointPoly

theorem ParametricLiftedCBFData.bParam_def {n m d k l_u l_θ : ℕ}
    (D : ParametricLiftedCBFData n m d k l_u l_θ) :
    D.bParam = fun θ x ↦
      MvPolynomial.eval (Sum.elim (WithLp.ofLp x) (WithLp.ofLp θ)) D.bJointPoly := by rfl

@[simp, grind =]
theorem ParametricLiftedCBFData.bParam_apply {n m d k l_u l_θ : ℕ}
    (D : ParametricLiftedCBFData n m d k l_u l_θ)
    (θ : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin n)) :
    D.bParam θ x = MvPolynomial.eval (Sum.elim (WithLp.ofLp x) (WithLp.ofLp θ)) D.bJointPoly := by
  rfl

/-- Coordinate parameter set $\Theta \subseteq \mathbb{R}^k$ cut out by `D.paramConPoly`. -/
def ParametricLiftedCBFData.paramSet {n m d k l_u l_θ : ℕ}
    (D : ParametricLiftedCBFData n m d k l_u l_θ) : Set (Fin k → ℝ) :=
  {θ | ∀ j : Fin l_θ, 0 ≤ MvPolynomial.eval θ (D.paramConPoly j)}

theorem ParametricLiftedCBFData.paramSet_def {n m d k l_u l_θ : ℕ}
    (D : ParametricLiftedCBFData n m d k l_u l_θ) :
    D.paramSet = {θ | ∀ j : Fin l_θ, 0 ≤ MvPolynomial.eval θ (D.paramConPoly j)} := by rfl

@[simp, grind =]
theorem ParametricLiftedCBFData.mem_paramSet_iff {n m d k l_u l_θ : ℕ}
    {D : ParametricLiftedCBFData n m d k l_u l_θ} {θ : Fin k → ℝ} :
    θ ∈ D.paramSet ↔ ∀ j : Fin l_θ, 0 ≤ MvPolynomial.eval θ (D.paramConPoly j) := by rfl

/-- Parameter set $\Theta \subseteq \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ k)$. -/
def ParametricLiftedCBFData.paramSpaceSet {n m d k l_u l_θ : ℕ}
    (D : ParametricLiftedCBFData n m d k l_u l_θ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {θ | WithLp.ofLp θ ∈ D.paramSet}

theorem ParametricLiftedCBFData.paramSpaceSet_def {n m d k l_u l_θ : ℕ}
    (D : ParametricLiftedCBFData n m d k l_u l_θ) :
    D.paramSpaceSet = {θ | WithLp.ofLp θ ∈ D.paramSet} := by rfl

@[simp, grind =]
theorem ParametricLiftedCBFData.mem_paramSpaceSet_iff {n m d k l_u l_θ : ℕ}
    {D : ParametricLiftedCBFData n m d k l_u l_θ} {θ : EuclideanSpace ℝ (Fin k)} :
    θ ∈ D.paramSpaceSet ↔ WithLp.ofLp θ ∈ D.paramSet := by rfl

/-- Lift a joint state-parameter polynomial in `Fin n ⊕ Fin k` to `LiftedVar n m l_u ⊕ Fin k`. -/
noncomputable def liftJointStatePoly {n m l_u k : ℕ} (p : MvPolynomial (Fin n ⊕ Fin k) ℝ) :
    MvPolynomial (LiftedVar n m l_u ⊕ Fin k) ℝ :=
  MvPolynomial.rename (Sum.elim (fun i ↦ Sum.inl (Sum.inl i)) Sum.inr) p

theorem liftJointStatePoly_def {n m l_u k : ℕ} (p : MvPolynomial (Fin n ⊕ Fin k) ℝ) :
    liftJointStatePoly (m := m) (l_u := l_u) p =
      MvPolynomial.rename (Sum.elim (fun i ↦ Sum.inl (Sum.inl i)) Sum.inr) p := by rfl

@[simp, grind =]
theorem eval_liftJointStatePoly {n m l_u k : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin k) ℝ) (v : LiftedVar n m l_u → ℝ) (θ : Fin k → ℝ) :
    MvPolynomial.eval (Sum.elim v θ) (liftJointStatePoly (m := m) (l_u := l_u) p) =
      MvPolynomial.eval (WithLp.ofLp (LiftedVerificationState.ofVec v).x)
        (Optimization.SumOfSquares.specializePoly p θ) := by
  rw [Optimization.SumOfSquares.eval_specializePoly, liftJointStatePoly_def,
    MvPolynomial.eval_rename]
  exact congrArg (fun f ↦ MvPolynomial.eval f p)
    (funext fun z ↦ match z with | Sum.inl i => (ofVec_x_apply v i).symm | Sum.inr _ => rfl)

/-- Lift a control polynomial in `Fin m` to `LiftedVar n m l_u ⊕ Fin k`. -/
noncomputable def liftJointControlPoly {n m l_u k : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    MvPolynomial (LiftedVar n m l_u ⊕ Fin k) ℝ :=
  MvPolynomial.rename (fun j ↦ Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))) p

theorem liftJointControlPoly_def {n m l_u k : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    liftJointControlPoly (n := n) (l_u := l_u) (k := k) p =
      MvPolynomial.rename (fun j ↦ Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))) p := by rfl

@[simp, grind =]
theorem eval_liftJointControlPoly {n m l_u k : ℕ}
    (p : MvPolynomial (Fin m) ℝ) (v : LiftedVar n m l_u → ℝ) (θ : Fin k → ℝ) :
    MvPolynomial.eval (Sum.elim v θ) (liftJointControlPoly (n := n) (l_u := l_u) p) =
      MvPolynomial.eval (WithLp.ofLp (LiftedVerificationState.ofVec v).uStar) p := by
  rw [liftJointControlPoly_def, MvPolynomial.eval_rename]
  exact congrArg (fun f ↦ MvPolynomial.eval f p) (funext fun j ↦ (ofVec_uStar_apply v j).symm)

/-- Joint polynomial Lie-derivative sum $\sum_{i=1}^n \frac{\partial b}{\partial x_i} p_i(x)$
in `MvPolynomial (Fin n ⊕ Fin k) ℝ`. -/
noncomputable def jointPolyLieDerivSum {n k : ℕ}
    (pVec : Fin n → MvPolynomial (Fin n) ℝ)
    (bJoint : MvPolynomial (Fin n ⊕ Fin k) ℝ) : MvPolynomial (Fin n ⊕ Fin k) ℝ :=
  ∑ i : Fin n, MvPolynomial.pderiv (Sum.inl i) bJoint * MvPolynomial.rename Sum.inl (pVec i)

theorem jointPolyLieDerivSum_def {n k : ℕ}
    (pVec : Fin n → MvPolynomial (Fin n) ℝ) (bJoint : MvPolynomial (Fin n ⊕ Fin k) ℝ) :
    jointPolyLieDerivSum pVec bJoint = ∑ i : Fin n,
      MvPolynomial.pderiv (Sum.inl i) bJoint * MvPolynomial.rename Sum.inl (pVec i) := by rfl

private lemma specializePoly_pderiv_inl {n k : ℕ} (p : MvPolynomial (Fin n ⊕ Fin k) ℝ)
    (i : Fin n) (θ : Fin k → ℝ) :
    Optimization.SumOfSquares.specializePoly (MvPolynomial.pderiv (Sum.inl i) p) θ =
      MvPolynomial.pderiv i (Optimization.SumOfSquares.specializePoly p θ) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp [Optimization.SumOfSquares.specializePoly_def]
  | add p q hp hq =>
    simp only [map_add, Optimization.SumOfSquares.specializePoly_def,
      MvPolynomial.eval₂_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p z ih =>
    rw [MvPolynomial.pderiv_mul, Optimization.SumOfSquares.specializePoly_def,
      MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_X, ← Optimization.SumOfSquares.specializePoly_def, ih]
    conv_rhs =>
      rw [Optimization.SumOfSquares.specializePoly_def, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_X, MvPolynomial.pderiv_mul,
        ← Optimization.SumOfSquares.specializePoly_def]
    cases z with
    | inl j =>
      simp only [Sum.elim_inl, MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp [Optimization.SumOfSquares.specializePoly_def]
      · simp [Ne.symm hij]
    | inr t => simp [Sum.elim_inr, MvPolynomial.pderiv_X, reduceCtorEq]

private lemma specializePoly_rename_inl {n k : ℕ} (q : MvPolynomial (Fin n) ℝ) (θ : Fin k → ℝ) :
    Optimization.SumOfSquares.specializePoly (MvPolynomial.rename Sum.inl q) θ = q := by
  rw [Optimization.SumOfSquares.specializePoly_def, MvPolynomial.eval₂_rename]
  exact MvPolynomial.eval₂_eta q

private lemma specializePoly_jointPolyLieDerivSum {n k : ℕ}
    (pVec : Fin n → MvPolynomial (Fin n) ℝ)
    (bJoint : MvPolynomial (Fin n ⊕ Fin k) ℝ) (θ : Fin k → ℝ) :
    Optimization.SumOfSquares.specializePoly (jointPolyLieDerivSum pVec bJoint) θ =
      ∑ i : Fin n,
        MvPolynomial.pderiv i (Optimization.SumOfSquares.specializePoly bJoint θ) * pVec i := by
  rw [jointPolyLieDerivSum_def, Optimization.SumOfSquares.specializePoly_def,
    MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MvPolynomial.eval₂_mul]
  have h1 := specializePoly_pderiv_inl bJoint i θ
  have h2 := specializePoly_rename_inl (pVec i) θ
  rw [Optimization.SumOfSquares.specializePoly_def] at h1 h2
  rw [h1, h2]

/-- Joint `ParametricSemialgebraicPOP` encoding the min-max robust CBF synthesis problem
$\max_{\theta \in \Theta} \min_{y \in \mathcal{F}(\theta)} \varphi(y, \theta)$ (Eq. (19)/(21)). -/
noncomputable def ParametricLiftedCBFData.toParametricSemialgebraicPOP {n m d k l_u l_θ : ℕ}
    (D : ParametricLiftedCBFData n m d k l_u l_θ) :
    Optimization.SumOfSquares.ParametricSemialgebraicPOP
      (LiftedVar n m l_u) (Fin k) (Unit ⊕ Unit ⊕ Fin m ⊕ Fin l_u)
      ((Fin l_u ⊕ Fin l_u) ⊕ Fin l_θ) where
  obj := liftJointStatePoly (jointPolyLieDerivSum D.fPoly D.bJointPoly) +
    (∑ j : Fin m, liftJointStatePoly (jointPolyLieDerivSum (fun i ↦ D.gPoly i j) D.bJointPoly) *
      MvPolynomial.X (Sum.inl (Sum.inr (Sum.inr (Sum.inl j))))) -
    MvPolynomial.C D.disturbBound * MvPolynomial.X (Sum.inl (Sum.inr (Sum.inl ())))
  eqCon := Sum.elim
    (fun _ ↦ MvPolynomial.X (Sum.inl (Sum.inr (Sum.inl ()))) ^ 2 -
      ∑ r : Fin d,
        liftJointStatePoly (jointPolyLieDerivSum (fun i ↦ D.jPoly i r) D.bJointPoly) ^ 2)
    (Sum.elim (fun _ ↦ liftJointStatePoly D.bJointPoly) (Sum.elim
      (fun j ↦ -liftJointStatePoly (jointPolyLieDerivSum (fun i ↦ D.gPoly i j) D.bJointPoly) +
        ∑ r : Fin l_u, MvPolynomial.X (Sum.inl (Sum.inr (Sum.inr (Sum.inr r)))) *
          liftJointControlPoly (MvPolynomial.pderiv j (D.controlCon.conPoly r)))
      (fun r ↦ MvPolynomial.X (Sum.inl (Sum.inr (Sum.inr (Sum.inr r)))) *
        liftJointControlPoly (D.controlCon.conPoly r))))
  ineqCon := Sum.elim
    (Sum.elim (fun r ↦ -liftJointControlPoly (D.controlCon.conPoly r))
      (fun r ↦ MvPolynomial.X (Sum.inl (Sum.inr (Sum.inr (Sum.inr r))))))
    (fun j ↦ Optimization.SumOfSquares.liftParamPoly (D.paramConPoly j))
  paramSet := D.paramSet

theorem ParametricLiftedCBFData.toParametricSemialgebraicPOP_def {n m d k l_u l_θ : ℕ}
    (D : ParametricLiftedCBFData n m d k l_u l_θ) :
    D.toParametricSemialgebraicPOP = ⟨
      liftJointStatePoly (jointPolyLieDerivSum D.fPoly D.bJointPoly) +
        (∑ j : Fin m, liftJointStatePoly (jointPolyLieDerivSum (fun i ↦ D.gPoly i j) D.bJointPoly) *
          MvPolynomial.X (Sum.inl (Sum.inr (Sum.inr (Sum.inl j))))) -
        MvPolynomial.C D.disturbBound * MvPolynomial.X (Sum.inl (Sum.inr (Sum.inl ()))),
      Sum.elim (fun _ ↦ MvPolynomial.X (Sum.inl (Sum.inr (Sum.inl ()))) ^ 2 -
          ∑ r : Fin d,
            liftJointStatePoly (jointPolyLieDerivSum (fun i ↦ D.jPoly i r) D.bJointPoly) ^ 2)
        (Sum.elim (fun _ ↦ liftJointStatePoly D.bJointPoly) (Sum.elim
          (fun j ↦ -liftJointStatePoly (jointPolyLieDerivSum (fun i ↦ D.gPoly i j) D.bJointPoly) +
            ∑ r : Fin l_u, MvPolynomial.X (Sum.inl (Sum.inr (Sum.inr (Sum.inr r)))) *
              liftJointControlPoly (MvPolynomial.pderiv j (D.controlCon.conPoly r)))
          (fun r ↦ MvPolynomial.X (Sum.inl (Sum.inr (Sum.inr (Sum.inr r)))) *
            liftJointControlPoly (D.controlCon.conPoly r)))),
      Sum.elim (Sum.elim (fun r ↦ -liftJointControlPoly (D.controlCon.conPoly r))
          (fun r ↦ MvPolynomial.X (Sum.inl (Sum.inr (Sum.inr (Sum.inr r))))))
        (fun j ↦ Optimization.SumOfSquares.liftParamPoly (D.paramConPoly j)),
      D.paramSet⟩ := by rfl

@[simp, grind =]
theorem ParametricLiftedCBFData.toParametricSemialgebraicPOP_paramSet {n m d k l_u l_θ : ℕ}
    (D : ParametricLiftedCBFData n m d k l_u l_θ) :
    D.toParametricSemialgebraicPOP.paramSet = D.paramSet := by rfl

/-- Projection property: every joint feasible point `(y, θ)` of `D.toParametricSemialgebraicPOP`
satisfies `θ ∈ D.paramSet`. -/
theorem ParametricLiftedCBFData.mem_paramSet_of_sum_elim_mem_jointQuadraticModule
    {n m d k l_u l_θ : ℕ} (D : ParametricLiftedCBFData n m d k l_u l_θ)
    (v : LiftedVar n m l_u → ℝ) (θ : Fin k → ℝ)
    (hz : Sum.elim v θ ∈ MvPolynomial.basicClosedSet
      (D.toParametricSemialgebraicPOP.jointQuadraticModule :
        Set (MvPolynomial (LiftedVar n m l_u ⊕ Fin k) ℝ))) :
    θ ∈ D.paramSet := by
  rw [Optimization.SumOfSquares.ParametricSemialgebraicPOP.basicClosedSet_jointQuadraticModule]
    at hz
  intro j
  have hj := hz.2 (Sum.inr j)
  rw [ParametricLiftedCBFData.toParametricSemialgebraicPOP_def] at hj
  simpa using hj

private lemma gradient_mvPolynomial_eval {m : ℕ} (p : MvPolynomial (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    gradient (fun w : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval (WithLp.ofLp w) p) u =
      WithLp.toLp 2 (fun j : Fin m ↦
        MvPolynomial.eval (WithLp.ofLp u) (MvPolynomial.pderiv j p)) := by
  ext j
  let sys₁ : ControlAffineUncertainSystem m 1 1 :=
    ⟨fun _ ↦ 0, fun _ i _ ↦ if i = j then 1 else 0, fun _ _ _ ↦ 0⟩
  let gPoly₁ : Fin m → Fin 1 → MvPolynomial (Fin m) ℝ := fun i _ ↦ if i = j then 1 else 0
  have hg₁ : ∀ i r x, sys₁.controlMat x i r = MvPolynomial.eval (WithLp.ofLp x) (gPoly₁ i r) :=
    fun i _ _ ↦ by dsimp [sys₁, gPoly₁]; split_ifs <;> simp
  have h1 := eval_polyLieDerivControl (sys := sys₁) hg₁ p u 0
  have hcol : (WithLp.toLp 2 fun i : Fin m ↦ sys₁.controlMat u i 0) =
      EuclideanSpace.single j (1 : ℝ) := by ext i; simp [sys₁, PiLp.single_apply]
  have hdiff : DifferentiableAt ℝ
      (fun w : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval (WithLp.ofLp w) p) u :=
    (contDiff_eval_euclidean p).differentiable (by simp) u
  have hgrad := hdiff.hasGradientAt.hasFDerivAt.unique hdiff.hasFDerivAt
  have hinner : inner ℝ (gradient (fun w : EuclideanSpace ℝ (Fin m) ↦
      MvPolynomial.eval (WithLp.ofLp w) p) u) (EuclideanSpace.single j (1 : ℝ)) =
      WithLp.ofLp (gradient (fun w : EuclideanSpace ℝ (Fin m) ↦
        MvPolynomial.eval (WithLp.ofLp w) p) u) j := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [WithLp.ofLp_toLp, ← hinner, ← InnerProductSpace.toDual_apply_apply,
    DFunLike.congr_fun hgrad (EuclideanSpace.single j (1 : ℝ)), ← hcol]
  simpa [polyLieDerivControl_apply, lieDerivControl_apply, gPoly₁] using h1.symm

private lemma mem_fiberPOP_popFeasibleSet_iff_isLifted {n m d k l_u l_θ : ℕ}
    {D : ParametricLiftedCBFData n m d k l_u l_θ}
    (hg : ∀ i j x, D.sys.controlMat x i j = MvPolynomial.eval (WithLp.ofLp x) (D.gPoly i j))
    (hJ : ∀ i j x, D.sys.disturbMat x i j = MvPolynomial.eval (WithLp.ofLp x) (D.jPoly i j))
    {θ : Fin k → ℝ} (hθ : θ ∈ D.paramSet) (v : LiftedVar n m l_u → ℝ) :
    v ∈ (D.toParametricSemialgebraicPOP.fiberPOP θ).popFeasibleSet ↔
      isLiftedVerificationFeasible D.sys D.controlCon (D.bParam (WithLp.toLp 2 θ))
        (LiftedVerificationState.ofVec v) := by
  let θE : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 θ
  let bPoly : MvPolynomial (Fin n) ℝ :=
    Optimization.SumOfSquares.specializePoly D.bJointPoly θ
  have hbPoly : ∀ x, D.bParam θE x = MvPolynomial.eval (WithLp.ofLp x) bPoly := fun x ↦ by
    simp [ParametricLiftedCBFData.bParam_apply, bPoly, θE]
  have hb_eq_fn : D.bParam θE = fun x ↦ MvPolynomial.eval (WithLp.ofLp x) bPoly := funext hbPoly
  rw [Optimization.SumOfSquares.ParametricSemialgebraicPOP.mem_fiberPOP_popFeasibleSet_iff,
    isLiftedVerificationFeasible_iff, mem_controlKKTSet_iff]
  let y := LiftedVerificationState.ofVec v
  have hz_eq : MvPolynomial.eval (Sum.elim v θ)
      (D.toParametricSemialgebraicPOP.eqCon (Sum.inl ())) =
      y.z ^ 2 - ‖lieDerivDisturb D.sys (D.bParam θE) y.x‖ ^ 2 := by
    rw [ParametricLiftedCBFData.toParametricSemialgebraicPOP_def, hb_eq_fn]
    simp only [Sum.elim_inl, map_sub, map_pow, map_sum, MvPolynomial.eval_X,
      eval_liftJointStatePoly]
    simp only [specializePoly_jointPolyLieDerivSum, ← polyLieDerivDisturb_apply,
      eval_polyLieDerivDisturb hJ, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rfl
  have hb_eq : MvPolynomial.eval (Sum.elim v θ)
      (D.toParametricSemialgebraicPOP.eqCon (Sum.inr (Sum.inl ()))) = D.bParam θE y.x := by
    rw [ParametricLiftedCBFData.toParametricSemialgebraicPOP_def]
    dsimp only [Sum.elim_inr, Sum.elim_inl]
    rw [eval_liftJointStatePoly]; exact (hbPoly y.x).symm
  have hstat_eq :
      (∀ j : Fin m, MvPolynomial.eval (Sum.elim v θ)
        (D.toParametricSemialgebraicPOP.eqCon (Sum.inr (Sum.inr (Sum.inl j)))) = 0) ↔
        -lieDerivControl D.sys (D.bParam θE) y.x +
          ∑ i : Fin l_u, (WithLp.ofLp y.zetaStar i) •
            gradient (fun u : EuclideanSpace ℝ (Fin m) ↦
              MvPolynomial.eval (WithLp.ofLp u) (D.controlCon.conPoly i)) y.uStar = 0 := by
    rw [ParametricLiftedCBFData.toParametricSemialgebraicPOP_def, hb_eq_fn]
    simp only [Sum.elim_inr, Sum.elim_inl, map_add, map_neg, map_sum, eval_liftJointStatePoly,
      specializePoly_jointPolyLieDerivSum, ← polyLieDerivControl_apply,
      eval_polyLieDerivControl hg, gradient_mvPolynomial_eval]
    rw [WithLp.ext_iff, funext_iff]; refine forall_congr' fun j ↦ ?_
    simp [PiLp.add_apply, PiLp.neg_apply, smul_eq_mul, y, ofVec_zetaStar_apply, bPoly]
  have hcomp_eq :
      (∀ r : Fin l_u, MvPolynomial.eval (Sum.elim v θ)
        (D.toParametricSemialgebraicPOP.eqCon (Sum.inr (Sum.inr (Sum.inr r)))) = 0) ↔
        ∀ i : Fin l_u, WithLp.ofLp y.zetaStar i *
          MvPolynomial.eval (WithLp.ofLp y.uStar) (D.controlCon.conPoly i) = 0 := by
    rw [ParametricLiftedCBFData.toParametricSemialgebraicPOP_def]
    exact forall_congr' fun r ↦ by simp [eval_liftJointControlPoly, y, ofVec_zetaStar_apply]
  have hineq_eq :
      (∀ idx : (Fin l_u ⊕ Fin l_u) ⊕ Fin l_θ, 0 ≤ MvPolynomial.eval (Sum.elim v θ)
        (D.toParametricSemialgebraicPOP.ineqCon idx)) ↔
        (∀ i : Fin l_u, MvPolynomial.eval (WithLp.ofLp y.uStar) (D.controlCon.conPoly i) ≤ 0) ∧
          (∀ i : Fin l_u, 0 ≤ WithLp.ofLp y.zetaStar i) := by
    rw [ParametricLiftedCBFData.toParametricSemialgebraicPOP_def]
    refine ⟨fun h ↦ ⟨fun r ↦ ?_, fun r ↦ ?_⟩, ?_⟩
    · have hr := h (Sum.inl (Sum.inl r))
      simp only [Sum.elim_inl, map_neg, eval_liftJointControlPoly, neg_nonneg] at hr; exact hr
    · have hr := h (Sum.inl (Sum.inr r))
      simp only [Sum.elim_inl, Sum.elim_inr, MvPolynomial.eval_X] at hr
      simpa [y, ofVec_zetaStar_apply] using hr
    · rintro ⟨hprim, hdual⟩ ((r | r) | j)
      · simp [eval_liftJointControlPoly, y, hprim r]
      · simpa [y, ofVec_zetaStar_apply] using hdual r
      · simp [hθ j]
  constructor
  · rintro ⟨heq, hineq⟩; obtain ⟨hprim, hdual⟩ := hineq_eq.mp hineq
    refine ⟨sub_eq_zero.mp (hz_eq ▸ heq (Sum.inl ())), hb_eq ▸ heq (Sum.inr (Sum.inl ())),
      hprim, hdual, hstat_eq.mp fun j ↦ heq (Sum.inr (Sum.inr (Sum.inl j))),
      hcomp_eq.mp fun r ↦ heq (Sum.inr (Sum.inr (Sum.inr r)))⟩
  · rintro ⟨hz, hb0, hprim, hdual, hstat, hcomp⟩; refine ⟨?_, hineq_eq.mpr ⟨hprim, hdual⟩⟩
    rintro (⟨⟩ | ⟨⟩ | j | r)
    · rw [hz_eq, hz, sub_self]
    · rw [hb_eq, hb0]
    · exact hstat_eq.mpr hstat j
    · exact hcomp_eq.mpr hcomp r

/-- Nonemptiness of every fiber `(D.toParametricSemialgebraicPOP.fiberPOP θ).popFeasibleSet`
for $\theta \in \Theta$ whenever $\partial\mathcal{C}(\theta) \neq \emptyset$. -/
theorem ParametricLiftedCBFData.fiber_nonempty_of_zeroLevel_nonempty {n m d k l_u l_θ : ℕ}
    {D : ParametricLiftedCBFData n m d k l_u l_θ}
    (hg : ∀ i j x, D.sys.controlMat x i j = MvPolynomial.eval (WithLp.ofLp x) (D.gPoly i j))
    (hJ : ∀ i j x, D.sys.disturbMat x i j = MvPolynomial.eval (WithLp.ofLp x) (D.jPoly i j))
    {θ : Fin k → ℝ} (hθ : θ ∈ D.paramSet)
    (hne : (zeroLevelSet (D.bParam (WithLp.toLp 2 θ))).Nonempty) :
    (D.toParametricSemialgebraicPOP.fiberPOP θ).popFeasibleSet.Nonempty := by
  obtain ⟨y₀, hy₀⟩ := exists_lifted_feasible_of_zeroLevel (sys := D.sys) (C := D.controlCon) hne
  refine ⟨y₀.toVec, ?_⟩
  rw [mem_fiberPOP_popFeasibleSet_iff_isLifted hg hJ hθ, LiftedVerificationState.ofVec_toVec]
  exact hy₀

/-- Exact identification of the fiber infimum `D.toParametricSemialgebraicPOP.fiberInf θ` with
`(verificationValue D.sys D.controlCon.controlSet D.disturbBound D.bParam
  (WithLp.toLp 2 θ) : EReal)` for every $\theta \in \Theta$. -/
theorem ParametricLiftedCBFData.fiberInf_eq_verificationValue {n m d k l_u l_θ : ℕ}
    {D : ParametricLiftedCBFData n m d k l_u l_θ}
    (hf : ∀ i x, WithLp.ofLp (D.sys.drift x) i = MvPolynomial.eval (WithLp.ofLp x) (D.fPoly i))
    (hg : ∀ i j x, D.sys.controlMat x i j = MvPolynomial.eval (WithLp.ofLp x) (D.gPoly i j))
    (hJ : ∀ i j x, D.sys.disturbMat x i j = MvPolynomial.eval (WithLp.ofLp x) (D.jPoly i j))
    (hM : 0 ≤ D.disturbBound) {θ : Fin k → ℝ} (hθ : θ ∈ D.paramSet)
    (hC : IsCompact (safeSet (D.bParam (WithLp.toLp 2 θ))))
    (hne : (zeroLevelSet (D.bParam (WithLp.toLp 2 θ))).Nonempty) :
    D.toParametricSemialgebraicPOP.fiberInf θ =
      (verificationValue D.sys D.controlCon.controlSet D.disturbBound
        D.bParam (WithLp.toLp 2 θ) : EReal) := by
  let θE : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 θ
  let bPoly : MvPolynomial (Fin n) ℝ :=
    Optimization.SumOfSquares.specializePoly D.bJointPoly θ
  have hbPoly : ∀ x, D.bParam θE x = MvPolynomial.eval (WithLp.ofLp x) bPoly := fun x ↦ by
    simp [ParametricLiftedCBFData.bParam_apply, bPoly, θE]
  have hb_eq_fn : D.bParam θE = fun x ↦ MvPolynomial.eval (WithLp.ofLp x) bPoly := funext hbPoly
  obtain ⟨hb_cd, hsys⟩ := poly_regularity_of_eq hf hg hJ hbPoly
  have heval_obj : ∀ v : LiftedVar n m l_u → ℝ,
      MvPolynomial.eval v (D.toParametricSemialgebraicPOP.fiberPOP θ).obj =
        liftedObj D.sys D.disturbBound (D.bParam θE) (LiftedVerificationState.ofVec v) := by
    intro v
    rw [Optimization.SumOfSquares.ParametricSemialgebraicPOP.fiberPOP_obj,
      Optimization.SumOfSquares.eval_specializePoly,
      ParametricLiftedCBFData.toParametricSemialgebraicPOP_def, hb_eq_fn]
    simp only [map_sub, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Sum.elim_inl, eval_liftJointStatePoly, specializePoly_jointPolyLieDerivSum,
      liftedObj_apply, lieDerivControl_apply, PiLp.inner_apply]
    have hdrift : (∑ i : Fin n,
        MvPolynomial.eval (WithLp.ofLp (LiftedVerificationState.ofVec v).x)
          (MvPolynomial.pderiv i bPoly) *
        MvPolynomial.eval (WithLp.ofLp (LiftedVerificationState.ofVec v).x) (D.fPoly i)) =
        lieDerivDrift D.sys (fun x ↦ MvPolynomial.eval (WithLp.ofLp x) bPoly)
          (LiftedVerificationState.ofVec v).x := by
      simpa [polyLieDerivDrift_apply, map_sum, map_mul] using
        eval_polyLieDerivDrift (sys := D.sys) hf bPoly (LiftedVerificationState.ofVec v).x
    rw [hdrift]; congr 1; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hgj : (∑ i : Fin n,
        MvPolynomial.eval (WithLp.ofLp (LiftedVerificationState.ofVec v).x)
          (MvPolynomial.pderiv i bPoly) *
        MvPolynomial.eval (WithLp.ofLp (LiftedVerificationState.ofVec v).x) (D.gPoly i j)) =
        fderiv ℝ (fun x ↦ MvPolynomial.eval (WithLp.ofLp x) bPoly)
          (LiftedVerificationState.ofVec v).x
          (WithLp.toLp 2 fun i : Fin n ↦
            D.sys.controlMat (LiftedVerificationState.ofVec v).x i j) := by
      simpa [polyLieDerivControl_apply, lieDerivControl_apply, map_sum, map_mul] using
        eval_polyLieDerivControl (sys := D.sys) hg bPoly (LiftedVerificationState.ofVec v).x j
    rw [hgj, ofVec_uStar_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring
  let S_lift := {y : LiftedVerificationState n m l_u |
    isLiftedVerificationFeasible D.sys D.controlCon (D.bParam θE) y}
  obtain ⟨y₀, hy₀⟩ := exists_lifted_feasible_of_zeroLevel (sys := D.sys) (C := D.controlCon) hne
  have hΦ := continuous_maxMinBarrierRate hb_cd hsys D.controlCon.isCompact_controlSet
    D.controlCon.nonempty_controlSet hM
  have hbdd_V : BddBelow ((maxMinBarrierRate D.sys D.controlCon.controlSet D.disturbBound
      (D.bParam θE)) '' zeroLevelSet (D.bParam θE)) :=
    ((isCompact_zeroLevelSet hC hb_cd.continuous).image hΦ).bddBelow
  have hbdd_lift : BddBelow ((liftedObj D.sys D.disturbBound (D.bParam θE)) '' S_lift) := by
    refine ⟨verificationValue D.sys D.controlCon.controlSet D.disturbBound D.bParam θE, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rcases isLiftedVerificationFeasible_iff.mp hy with ⟨hz_sq, hbx, hkkt⟩
    have hz_le : y.z ≤ ‖lieDerivDisturb D.sys (D.bParam θE) y.x‖ := by
      have hn : 0 ≤ ‖lieDerivDisturb D.sys (D.bParam θE) y.x‖ := norm_nonneg _; nlinarith
    have hobj_ge : maxMinBarrierRate D.sys D.controlCon.controlSet D.disturbBound
        (D.bParam θE) y.x ≤ liftedObj D.sys D.disturbBound (D.bParam θE) y := by
      rw [maxMinBarrierRate_eq_of_mem_controlKKTSet hM hkkt, liftedObj_apply]; nlinarith
    exact (csInf_le hbdd_V ⟨y.x, hbx, rfl⟩).trans hobj_ge
  have himg : ((fun v : LiftedVar n m l_u → ℝ ↦
        (MvPolynomial.eval v (D.toParametricSemialgebraicPOP.fiberPOP θ).obj : EReal)) ''
      (D.toParametricSemialgebraicPOP.fiberPOP θ).popFeasibleSet) =
      (fun r : ℝ ↦ (r : EReal)) '' ((liftedObj D.sys D.disturbBound (D.bParam θE)) '' S_lift) := by
    ext z; simp only [mem_image, mem_fiberPOP_popFeasibleSet_iff_isLifted hg hJ hθ]
    refine ⟨fun ⟨v, hv, h⟩ ↦ ⟨_, ⟨LiftedVerificationState.ofVec v, hv, rfl⟩,
        h ▸ by rw [heval_obj]⟩,
      fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨y.toVec, by simpa [S_lift] using hy,
        h ▸ by rw [heval_obj, LiftedVerificationState.ofVec_toVec]⟩⟩
  rw [Optimization.SumOfSquares.ParametricSemialgebraicPOP.fiberInf_def,
    Optimization.SumOfSquares.SemialgebraicPOP.popInf_def, himg,
    verificationValue_eq_liftedVerificationInf hb_cd hC hne hM hsys]
  let zInf := sInf ((fun r : ℝ ↦ (r : EReal)) ''
    ((liftedObj D.sys D.disturbBound (D.bParam θE)) '' S_lift))
  have hcoe_le : ((sInf ((liftedObj D.sys D.disturbBound (D.bParam θE)) '' S_lift) : ℝ) : EReal) ≤
      zInf :=
    le_sInf (by rintro _ ⟨r, hr, rfl⟩; exact EReal.coe_le_coe_iff.mpr (csInf_le hbdd_lift hr))
  have hr₀ : liftedObj D.sys D.disturbBound (D.bParam θE) y₀ ∈
      (liftedObj D.sys D.disturbBound (D.bParam θE)) '' S_lift := ⟨y₀, hy₀, rfl⟩
  have hz_eq_coe : (zInf.toReal : EReal) = zInf :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (sInf_le ⟨_, hr₀, rfl⟩))
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hcoe_le)
  refine le_antisymm ?_ hcoe_le
  change zInf ≤ _
  rw [← hz_eq_coe, EReal.coe_le_coe_iff]
  refine le_csInf ⟨_, hr₀⟩ fun r hr ↦ ?_
  rw [← EReal.coe_le_coe_iff, hz_eq_coe]; exact sInf_le ⟨r, hr, rfl⟩

/-- Exact identification of `D.toParametricSemialgebraicPOP.minimaxSup.toReal` with
`synthesisValue D.sys D.controlCon.controlSet D.disturbBound D.bParam D.paramSpaceSet`. -/
theorem ParametricLiftedCBFData.minimaxSup_toReal_eq_synthesisValue {n m d k l_u l_θ : ℕ}
    {D : ParametricLiftedCBFData n m d k l_u l_θ}
    (hf : ∀ i x, WithLp.ofLp (D.sys.drift x) i = MvPolynomial.eval (WithLp.ofLp x) (D.fPoly i))
    (hg : ∀ i j x, D.sys.controlMat x i j = MvPolynomial.eval (WithLp.ofLp x) (D.gPoly i j))
    (hJ : ∀ i j x, D.sys.disturbMat x i j = MvPolynomial.eval (WithLp.ofLp x) (D.jPoly i j))
    (hM : 0 ≤ D.disturbBound) (hΘ_ne : D.paramSet.Nonempty)
    (hC : ∀ θ ∈ D.paramSpaceSet, IsCompact (safeSet (D.bParam θ)))
    (hne : ∀ θ ∈ D.paramSpaceSet, (zeroLevelSet (D.bParam θ)).Nonempty)
    (harch : D.toParametricSemialgebraicPOP.jointQuadraticModule.IsArchimedeanQuadraticModule) :
    D.toParametricSemialgebraicPOP.minimaxSup.toReal =
      synthesisValue D.sys D.controlCon.controlSet D.disturbBound D.bParam D.paramSpaceSet := by
  let P := D.toParametricSemialgebraicPOP
  have hK_compact : IsCompact (MvPolynomial.basicClosedSet (P.jointQuadraticModule :
      Set (MvPolynomial (LiftedVar n m l_u ⊕ Fin k) ℝ))) := harch.isCompact_basicClosedSet
  obtain ⟨u_hi, hu_hi⟩ := (hK_compact.image (MvPolynomial.continuous_eval P.obj)).bddAbove
  obtain ⟨u_lo, hu_lo⟩ := (hK_compact.image (MvPolynomial.continuous_eval P.obj)).bddBelow
  have hV_eq : ∀ θ ∈ D.paramSet, P.fiberInf θ =
      (verificationValue D.sys D.controlCon.controlSet D.disturbBound
        D.bParam (WithLp.toLp 2 θ) : EReal) := fun θ hθ ↦
    D.fiberInf_eq_verificationValue hf hg hJ hM hθ (hC _ hθ) (hne _ hθ)
  have hV_bound : ∀ θ ∈ D.paramSet,
      u_lo ≤ verificationValue D.sys D.controlCon.controlSet D.disturbBound
        D.bParam (WithLp.toLp 2 θ) ∧
      verificationValue D.sys D.controlCon.controlSet D.disturbBound
        D.bParam (WithLp.toLp 2 θ) ≤ u_hi := by
    intro θ hθ
    obtain ⟨v₀, hv₀⟩ := D.fiber_nonempty_of_zeroLevel_nonempty hg hJ hθ (hne _ hθ)
    have hhi : (P.fiberPOP θ).popInf ≤ (MvPolynomial.eval v₀ (P.fiberPOP θ).obj : EReal) :=
      (P.fiberPOP θ).popInf_le_of_mem hv₀
    rw [← Optimization.SumOfSquares.ParametricSemialgebraicPOP.fiberInf_def, hV_eq θ hθ,
      Optimization.SumOfSquares.ParametricSemialgebraicPOP.fiberPOP_obj,
      Optimization.SumOfSquares.eval_specializePoly, EReal.coe_le_coe_iff] at hhi
    have hlo : (u_lo : EReal) ≤ P.fiberInf θ := by
      rw [Optimization.SumOfSquares.ParametricSemialgebraicPOP.fiberInf_def,
        Optimization.SumOfSquares.SemialgebraicPOP.le_popInf_iff]
      intro v hv
      rw [Optimization.SumOfSquares.ParametricSemialgebraicPOP.fiberPOP_obj,
        Optimization.SumOfSquares.eval_specializePoly, EReal.coe_le_coe_iff]
      exact hu_lo ⟨Sum.elim v θ, P.sum_elim_mem_basicClosedSet_iff.mpr hv, rfl⟩
    rw [hV_eq θ hθ, EReal.coe_le_coe_iff] at hlo
    exact ⟨hlo, hhi.trans (hu_hi ⟨Sum.elim v₀ θ, P.sum_elim_mem_basicClosedSet_iff.mpr hv₀, rfl⟩)⟩
  obtain ⟨θ₀, hθ₀⟩ := hΘ_ne
  have hne_bot : P.minimaxSup ≠ ⊥ := fun hbot ↦ by
    have hle : P.fiberInf θ₀ ≤ P.minimaxSup :=
      Optimization.SumOfSquares.ParametricSemialgebraicPOP.minimaxSup_def (P := P) ▸
        le_sSup ⟨θ₀, hθ₀, rfl⟩
    rw [hbot, le_bot_iff, hV_eq θ₀ hθ₀] at hle; exact EReal.coe_ne_bot _ hle
  have hne_top : P.minimaxSup ≠ ⊤ := fun htop ↦ by
    have hle : P.minimaxSup ≤ (u_hi : EReal) := by
      rw [Optimization.SumOfSquares.ParametricSemialgebraicPOP.minimaxSup_def, sSup_le_iff]
      rintro _ ⟨θ, hθ, rfl⟩; rw [hV_eq θ hθ, EReal.coe_le_coe_iff]; exact (hV_bound θ hθ).2
    rw [htop, top_le_iff] at hle; exact EReal.coe_ne_top _ hle
  have hcoe : (P.minimaxSup.toReal : EReal) = P.minimaxSup := EReal.coe_toReal hne_top hne_bot
  have hbdd_V :
      BddAbove ((verificationValue D.sys D.controlCon.controlSet D.disturbBound D.bParam) ''
        D.paramSpaceSet) :=
    ⟨u_hi, by rintro _ ⟨θE, hθE, rfl⟩; simpa using (hV_bound (WithLp.ofLp θE) hθE).2⟩
  rw [synthesisValue_apply]
  refine le_antisymm ?_ (csSup_le ⟨_, ⟨WithLp.toLp 2 θ₀, hθ₀, rfl⟩⟩ ?_)
  · rw [← EReal.coe_le_coe_iff, hcoe,
      Optimization.SumOfSquares.ParametricSemialgebraicPOP.minimaxSup_def, sSup_le_iff]
    rintro _ ⟨θ, hθ, rfl⟩; rw [hV_eq θ hθ, EReal.coe_le_coe_iff]
    exact le_csSup hbdd_V ⟨WithLp.toLp 2 θ, hθ, rfl⟩
  · rintro _ ⟨θE, hθE, rfl⟩
    rw [← EReal.coe_le_coe_iff, hcoe,
      Optimization.SumOfSquares.ParametricSemialgebraicPOP.minimaxSup_def,
      ← show P.fiberInf (WithLp.ofLp θE) =
        (verificationValue D.sys D.controlCon.controlSet D.disturbBound D.bParam θE : EReal) by
          simpa using hV_eq (WithLp.ofLp θE) hθE]
    exact le_sSup ⟨WithLp.ofLp θE, hθE, rfl⟩

/-- Degree-$\nu$ sum-of-squares polynomial lower-bound certificate $V_\nu(\theta)$ for the
min-max synthesis problem (Eq. (21)–(22)). -/
def IsPolyLowerBoundCertificate {n m d k l_u l_θ : ℕ}
    (D : ParametricLiftedCBFData n m d k l_u l_θ) (ν : ℕ) (q : MvPolynomial (Fin k) ℝ) : Prop :=
  D.toParametricSemialgebraicPOP.IsBoundedDegreeSOSLowerBound ν q

theorem isPolyLowerBoundCertificate_def {n m d k l_u l_θ : ℕ}
    (D : ParametricLiftedCBFData n m d k l_u l_θ) (ν : ℕ) (q : MvPolynomial (Fin k) ℝ) :
    IsPolyLowerBoundCertificate D ν q =
      D.toParametricSemialgebraicPOP.IsBoundedDegreeSOSLowerBound ν q := by rfl

@[simp, grind =]
theorem isPolyLowerBoundCertificate_iff {n m d k l_u l_θ : ℕ}
    {D : ParametricLiftedCBFData n m d k l_u l_θ} {ν : ℕ} {q : MvPolynomial (Fin k) ℝ} :
    IsPolyLowerBoundCertificate D ν q ↔
      D.toParametricSemialgebraicPOP.IsBoundedDegreeSOSLowerBound ν q := by rfl

/-- Degree monotonicity of `IsPolyLowerBoundCertificate`. -/
theorem IsPolyLowerBoundCertificate.mono {n m d k l_u l_θ : ℕ}
    {D : ParametricLiftedCBFData n m d k l_u l_θ} {ν₁ ν₂ : ℕ} (hν : ν₁ ≤ ν₂)
    {q : MvPolynomial (Fin k) ℝ} (hq : IsPolyLowerBoundCertificate D ν₁ q) :
    IsPolyLowerBoundCertificate D ν₂ q :=
  D.toParametricSemialgebraicPOP.isBoundedDegreeSOSLowerBound_mono hν hq

/-- Pointwise soundness: any SOS lower-bound polynomial $q$ satisfies
$q(\theta) \le V(\theta)$ for every $\theta \in \Theta$. -/
theorem IsPolyLowerBoundCertificate.eval_le_verificationValue {n m d k l_u l_θ : ℕ}
    {D : ParametricLiftedCBFData n m d k l_u l_θ}
    (hf : ∀ i x, WithLp.ofLp (D.sys.drift x) i = MvPolynomial.eval (WithLp.ofLp x) (D.fPoly i))
    (hg : ∀ i j x, D.sys.controlMat x i j = MvPolynomial.eval (WithLp.ofLp x) (D.gPoly i j))
    (hJ : ∀ i j x, D.sys.disturbMat x i j = MvPolynomial.eval (WithLp.ofLp x) (D.jPoly i j))
    (hM : 0 ≤ D.disturbBound) {ν : ℕ} {q : MvPolynomial (Fin k) ℝ}
    (hq : IsPolyLowerBoundCertificate D ν q) {θ : EuclideanSpace ℝ (Fin k)}
    (hθ : θ ∈ D.paramSpaceSet) (hC : IsCompact (safeSet (D.bParam θ)))
    (hne : (zeroLevelSet (D.bParam θ)).Nonempty) :
    MvPolynomial.eval (WithLp.ofLp θ) q ≤
      verificationValue D.sys D.controlCon.controlSet D.disturbBound D.bParam θ := by
  have h1 := (D.toParametricSemialgebraicPOP.eval_le_fiberInf_of_isBoundedDegreeSOSLowerBound
    hq (WithLp.ofLp θ)).2
  have h2 : D.toParametricSemialgebraicPOP.fiberInf (WithLp.ofLp θ) =
      (verificationValue D.sys D.controlCon.controlSet D.disturbBound D.bParam θ : EReal) := by
    simpa using D.fiberInf_eq_verificationValue hf hg hJ hM hθ (by simpa using hC)
      (by simpa using hne)
  rwa [h2, EReal.coe_le_coe_iff] at h1

/-- Order-$\nu$ moment-weighted SOS supremum value (Eq. (21)). -/
noncomputable def polyLowerBoundSup {n m d k l_u l_θ : ℕ}
    (D : ParametricLiftedCBFData n m d k l_u l_θ) (ψ : Measure (Fin k → ℝ)) (ν : ℕ) : EReal :=
  D.toParametricSemialgebraicPOP.sosLowerBoundSup ψ ν

theorem polyLowerBoundSup_def {n m d k l_u l_θ : ℕ}
    (D : ParametricLiftedCBFData n m d k l_u l_θ) (ψ : Measure (Fin k → ℝ)) (ν : ℕ) :
    polyLowerBoundSup D ψ ν = D.toParametricSemialgebraicPOP.sosLowerBoundSup ψ ν := by rfl

@[simp, grind =]
theorem polyLowerBoundSup_apply {n m d k l_u l_θ : ℕ}
    (D : ParametricLiftedCBFData n m d k l_u l_θ) (ψ : Measure (Fin k → ℝ)) (ν : ℕ) :
    polyLowerBoundSup D ψ ν = D.toParametricSemialgebraicPOP.sosLowerBoundSup ψ ν := by rfl

/-- Convergence of `polyLowerBoundSup D ψ ν` to $\int_\Theta V(\theta)\,d\psi(\theta)$ as
$\nu \to \infty$ under Assumption 4. -/
theorem tendsto_polyLowerBoundSup_integral {n m d k l_u l_θ : ℕ}
    {D : ParametricLiftedCBFData n m d k l_u l_θ}
    (hf : ∀ i x, WithLp.ofLp (D.sys.drift x) i = MvPolynomial.eval (WithLp.ofLp x) (D.fPoly i))
    (hg : ∀ i j x, D.sys.controlMat x i j = MvPolynomial.eval (WithLp.ofLp x) (D.gPoly i j))
    (hJ : ∀ i j x, D.sys.disturbMat x i j = MvPolynomial.eval (WithLp.ofLp x) (D.jPoly i j))
    (hM : 0 ≤ D.disturbBound) (hΘ_compact : IsCompact D.paramSet) (hΘ_ne : D.paramSet.Nonempty)
    (hC : ∀ θ ∈ D.paramSpaceSet, IsCompact (safeSet (D.bParam θ)))
    (hne : ∀ θ ∈ D.paramSpaceSet, (zeroLevelSet (D.bParam θ)).Nonempty)
    (harch : D.toParametricSemialgebraicPOP.jointQuadraticModule.IsArchimedeanQuadraticModule)
    (ψ : Measure (Fin k → ℝ)) [IsProbabilityMeasure ψ] (hψ_supp : ψ D.paramSetᶜ = 0) :
    Tendsto (fun ν : ℕ ↦ polyLowerBoundSup D ψ ν) atTop
      (𝓝 ((∫ θ, verificationValue D.sys D.controlCon.controlSet D.disturbBound
        D.bParam (WithLp.toLp 2 θ) ∂ψ : ℝ) : EReal)) := by
  have hint_eq : (∫ θ, (D.toParametricSemialgebraicPOP.fiberInf θ).toReal ∂ψ) =
      ∫ θ, verificationValue D.sys D.controlCon.controlSet D.disturbBound
        D.bParam (WithLp.toLp 2 θ) ∂ψ := by
    refine integral_congr_ae ?_; filter_upwards [ae_iff.mpr hψ_supp] with θ hθ
    rw [D.fiberInf_eq_verificationValue hf hg hJ hM hθ (hC _ hθ) (hne _ hθ), EReal.toReal_coe]
  rw [← hint_eq]
  exact D.toParametricSemialgebraicPOP.tendsto_sosLowerBoundSup_integral hΘ_compact hΘ_ne
    (fun θ hθ ↦ D.fiber_nonempty_of_zeroLevel_nonempty hg hJ hθ (hne _ hθ))
    harch (fun v θ hz ↦ D.mem_paramSet_of_sum_elim_mem_jointQuadraticModule v θ hz) ψ hψ_supp

/-- Maximum $V_\nu^\star := \max_{\theta \in \Theta} V_\nu(\theta)$ of a polynomial lower bound
on $\Theta$ (Eq. (23)). -/
noncomputable def maxPolyLowerBound {n m d k l_u l_θ : ℕ}
    (D : ParametricLiftedCBFData n m d k l_u l_θ) (q : MvPolynomial (Fin k) ℝ) : ℝ :=
  sSup ((fun θ : Fin k → ℝ ↦ MvPolynomial.eval θ q) '' D.paramSet)

theorem maxPolyLowerBound_def {n m d k l_u l_θ : ℕ}
    (D : ParametricLiftedCBFData n m d k l_u l_θ) (q : MvPolynomial (Fin k) ℝ) :
    maxPolyLowerBound D q = sSup ((fun θ : Fin k → ℝ ↦ MvPolynomial.eval θ q) '' D.paramSet) := by
  rfl

@[simp, grind =]
theorem maxPolyLowerBound_apply {n m d k l_u l_θ : ℕ}
    (D : ParametricLiftedCBFData n m d k l_u l_θ) (q : MvPolynomial (Fin k) ℝ) :
    maxPolyLowerBound D q = sSup ((fun θ : Fin k → ℝ ↦ MvPolynomial.eval θ q) '' D.paramSet) := by
  rfl

/-- Best lower-bound maximum $\widehat{V}_\nu^\star := \max_{\nu_0 \le l \le \nu} V_l^\star$
(Eq. (24)). -/
noncomputable def bestPolyLowerBoundMax {n m d k l_u l_θ : ℕ}
    (D : ParametricLiftedCBFData n m d k l_u l_θ) (ν₀ : ℕ)
    (V_seq : ℕ → MvPolynomial (Fin k) ℝ) (ν : ℕ) : ℝ :=
  Finset.sup' (Finset.Icc ν₀ (max ν₀ ν)) ⟨ν₀, Finset.left_mem_Icc.mpr (le_max_left ν₀ ν)⟩
    (fun l ↦ maxPolyLowerBound D (V_seq l))

theorem bestPolyLowerBoundMax_def {n m d k l_u l_θ : ℕ}
    (D : ParametricLiftedCBFData n m d k l_u l_θ) (ν₀ : ℕ)
    (V_seq : ℕ → MvPolynomial (Fin k) ℝ) (ν : ℕ) :
    bestPolyLowerBoundMax D ν₀ V_seq ν =
      Finset.sup' (Finset.Icc ν₀ (max ν₀ ν)) ⟨ν₀, Finset.left_mem_Icc.mpr (le_max_left ν₀ ν)⟩
        (fun l ↦ maxPolyLowerBound D (V_seq l)) := by rfl

@[simp, grind =]
theorem bestPolyLowerBoundMax_apply {n m d k l_u l_θ : ℕ}
    (D : ParametricLiftedCBFData n m d k l_u l_θ) (ν₀ : ℕ)
    (V_seq : ℕ → MvPolynomial (Fin k) ℝ) (ν : ℕ) :
    bestPolyLowerBoundMax D ν₀ V_seq ν =
      Finset.sup' (Finset.Icc ν₀ (max ν₀ ν)) ⟨ν₀, Finset.left_mem_Icc.mpr (le_max_left ν₀ ν)⟩
        (fun l ↦ maxPolyLowerBound D (V_seq l)) := by rfl

/-- Attainment of $\widehat{V}_\nu^\star = V_{\tau(\nu)}(\theta_{\tau(\nu)}^\star)$ at some
order $\tau(\nu) \in \{\nu_0, \dots, \nu\}$ and maximizer $\theta_{\tau(\nu)}^\star \in \Theta$
when $\Theta$ is compact and nonempty (Eq. (24)). -/
theorem exists_bestPolyLowerBoundMax_attained {n m d k l_u l_θ : ℕ}
    {D : ParametricLiftedCBFData n m d k l_u l_θ}
    (hΘ_compact : IsCompact D.paramSet) (hΘ_ne : D.paramSet.Nonempty)
    (ν₀ : ℕ) (V_seq : ℕ → MvPolynomial (Fin k) ℝ) {ν : ℕ} (hν : ν₀ ≤ ν) :
    ∃ τ ∈ Finset.Icc ν₀ ν, ∃ θStar ∈ D.paramSet,
      bestPolyLowerBoundMax D ν₀ V_seq ν = MvPolynomial.eval θStar (V_seq τ) := by
  obtain ⟨τ, hτS, hτ_max⟩ := Finset.exists_mem_eq_sup'
    ⟨ν₀, Finset.left_mem_Icc.mpr (le_max_left ν₀ ν)⟩ (fun l ↦ maxPolyLowerBound D (V_seq l))
  have hτ_icc : τ ∈ Finset.Icc ν₀ ν := by rwa [max_eq_right hν] at hτS
  obtain ⟨θStar, hθStar, hmax_θ⟩ :=
    hΘ_compact.exists_isMaxOn hΘ_ne (MvPolynomial.continuous_eval (V_seq τ)).continuousOn
  refine ⟨τ, hτ_icc, θStar, hθStar, hτ_max.trans (le_antisymm ?_ ?_)⟩
  · refine csSup_le (hΘ_ne.image _) ?_; rintro _ ⟨θ, hθ, rfl⟩; exact hmax_θ hθ
  · exact le_csSup (hΘ_compact.image (MvPolynomial.continuous_eval (V_seq τ))).bddAbove
      ⟨θStar, hθStar, rfl⟩

/-- **Theorem 2 (Global Convergence of Polynomial Approximation for Robust CBF Synthesis)**:
under Assumption 4, for an asymptotically optimal sequence of degree-$\nu$ SOS lower-bound
polynomials $(V_\nu)_{\nu \ge \nu_0}$ on compact $\Theta$:
1. $V_\nu(\theta) \le V(\theta)$ for all $\theta \in \Theta$ and $\nu \ge \nu_0$;
2. $\int_\Theta |V(\theta) - V_\nu(\theta)|\,d\psi(\theta) \to 0$ as $\nu \to \infty$;
3. $\widetilde{V}_\nu(\theta) := \max_{\nu_0 \le l \le \nu} V_l(\theta)$ satisfies
   $V_\nu(\theta) \le \widetilde{V}_\nu(\theta) \le V(\theta)$ on $\Theta$, converges
   $\psi$-a.e. to $V$, and converges $\psi$-almost uniformly to $V$ on $\Theta$;
4. $\widehat{V}_\nu^\star \to V^\star$ as $\nu \to \infty$;
5. if $V(\theta)$ is continuous on $\Theta$, then $V^\star = V(\theta^\star)$ for some
   $\theta^\star \in \Theta$, every cluster point of approximate maximizers
   $(\theta_{\tau(\nu)}^\star)$ is a global maximizer of Problem 2, and if $\theta^\star$ is
   unique then $\theta_{\tau(\nu)}^\star \to \theta^\star$. -/
theorem synthesis_global_convergence {n m d k l_u l_θ : ℕ}
    {D : ParametricLiftedCBFData n m d k l_u l_θ}
    (hf : ∀ i x, WithLp.ofLp (D.sys.drift x) i = MvPolynomial.eval (WithLp.ofLp x) (D.fPoly i))
    (hg : ∀ i j x, D.sys.controlMat x i j = MvPolynomial.eval (WithLp.ofLp x) (D.gPoly i j))
    (hJ : ∀ i j x, D.sys.disturbMat x i j = MvPolynomial.eval (WithLp.ofLp x) (D.jPoly i j))
    (hM : 0 ≤ D.disturbBound) (hΘ_compact : IsCompact D.paramSet) (hΘ_ne : D.paramSet.Nonempty)
    (hC : ∀ θ ∈ D.paramSpaceSet, IsCompact (safeSet (D.bParam θ)))
    (hne : ∀ θ ∈ D.paramSpaceSet, (zeroLevelSet (D.bParam θ)).Nonempty)
    (harch : D.toParametricSemialgebraicPOP.jointQuadraticModule.IsArchimedeanQuadraticModule)
    (ψ : Measure (Fin k → ℝ)) [IsProbabilityMeasure ψ] (hψ_supp : ψ D.paramSetᶜ = 0)
    (hψ_full : ∀ U : Set (Fin k → ℝ), IsOpen U → (U ∩ D.paramSet).Nonempty →
      0 < ψ (U ∩ D.paramSet))
    {ν₀ : ℕ} {V_seq : ℕ → MvPolynomial (Fin k) ℝ}
    (hV_feas : ∀ ν ≥ ν₀, IsPolyLowerBoundCertificate D ν (V_seq ν))
    (hV_tendsto : Tendsto (fun ν : ℕ ↦ ∫ θ, MvPolynomial.eval θ (V_seq ν) ∂ψ) atTop
      (𝓝 (∫ θ, verificationValue D.sys D.controlCon.controlSet D.disturbBound
        D.bParam (WithLp.toLp 2 θ) ∂ψ))) :
    let V := verificationValue D.sys D.controlCon.controlSet D.disturbBound D.bParam
    let VStar :=
      synthesisValue D.sys D.controlCon.controlSet D.disturbBound D.bParam D.paramSpaceSet
    let V_tilde : ℕ → (Fin k → ℝ) → ℝ := fun ν θ ↦
      Finset.sup' (Finset.Icc ν₀ (max ν₀ ν)) ⟨ν₀, Finset.left_mem_Icc.mpr (le_max_left ν₀ ν)⟩
        (fun l ↦ MvPolynomial.eval θ (V_seq l))
    (∀ ν ≥ ν₀, ∀ θ ∈ D.paramSpaceSet, MvPolynomial.eval (WithLp.ofLp θ) (V_seq ν) ≤ V θ) ∧
      Tendsto (fun ν : ℕ ↦
        ∫ θ, |V (WithLp.toLp 2 θ) - MvPolynomial.eval θ (V_seq ν)| ∂ψ) atTop (𝓝 0) ∧
      ((∀ ν ≥ ν₀, ∀ θ ∈ D.paramSpaceSet,
        MvPolynomial.eval (WithLp.ofLp θ) (V_seq ν) ≤ V_tilde ν (WithLp.ofLp θ) ∧
          V_tilde ν (WithLp.ofLp θ) ≤ V θ) ∧
        (∀ᵐ θ ∂ψ, Tendsto (fun ν : ℕ ↦ V_tilde ν θ) atTop (𝓝 (V (WithLp.toLp 2 θ)))) ∧
        (∀ ε > 0, ∃ E : Set (Fin k → ℝ), MeasurableSet E ∧ ψ E < ENNReal.ofReal ε ∧
          TendstoUniformlyOn V_tilde (fun θ ↦ V (WithLp.toLp 2 θ)) atTop (D.paramSet \ E))) ∧
      Tendsto (bestPolyLowerBoundMax D ν₀ V_seq) atTop (𝓝 VStar) ∧
      (ContinuousOn V D.paramSpaceSet →
        (∃ θStar, IsSynthesisMaximizer D.sys D.controlCon.controlSet
          D.disturbBound D.bParam D.paramSpaceSet θStar) ∧
        ∀ θ_seq : ℕ → EuclideanSpace ℝ (Fin k),
          (∀ ν ≥ ν₀, θ_seq ν ∈ D.paramSpaceSet ∧
            V_tilde ν (WithLp.ofLp (θ_seq ν)) = bestPolyLowerBoundMax D ν₀ V_seq ν) →
          (∀ θBar : EuclideanSpace ℝ (Fin k), MapClusterPt θBar atTop θ_seq →
            IsSynthesisMaximizer D.sys D.controlCon.controlSet
              D.disturbBound D.bParam D.paramSpaceSet θBar) ∧
          (∀ θStar, IsSynthesisMaximizer D.sys D.controlCon.controlSet
            D.disturbBound D.bParam D.paramSpaceSet θStar →
            (∀ θ, IsSynthesisMaximizer D.sys D.controlCon.controlSet
              D.disturbBound D.bParam D.paramSpaceSet θ → θ = θStar) →
            Tendsto θ_seq atTop (𝓝 θStar))) := by
  intro V VStar V_tilde
  let P := D.toParametricSemialgebraicPOP
  have hae_Θ : ∀ᵐ θ ∂ψ, θ ∈ D.paramSet := ae_iff.mpr hψ_supp
  have hfiber_toReal : ∀ θ ∈ D.paramSet, (P.fiberInf θ).toReal = V (WithLp.toLp 2 θ) :=
    fun θ hθ ↦ by
      rw [D.fiberInf_eq_verificationValue hf hg hJ hM hθ (hC _ hθ) (hne _ hθ), EReal.toReal_coe]
  have hint_eq : (∫ θ, (P.fiberInf θ).toReal ∂ψ) = ∫ θ, V (WithLp.toLp 2 θ) ∂ψ := by
    refine integral_congr_ae ?_; filter_upwards [hae_Θ] with θ hθ; exact hfiber_toReal θ hθ
  obtain ⟨hp1, hp2, ⟨hp3a, hp3b, hp3c⟩, hp4, hp5⟩ :=
    P.minimax_sos_convergence hΘ_compact hΘ_ne
      (fun θ hθ ↦ D.fiber_nonempty_of_zeroLevel_nonempty hg hJ hθ (hne _ hθ))
      harch (fun v θ hz ↦ D.mem_paramSet_of_sum_elim_mem_jointQuadraticModule v θ hz)
      ψ hψ_supp hψ_full hV_feas (hint_eq ▸ hV_tendsto)
  dsimp only at hp1 hp2 hp3a hp3b hp3c hp4 hp5
  have hminimax_eq : P.minimaxSup.toReal = VStar :=
    D.minimaxSup_toReal_eq_synthesisValue hf hg hJ hM hΘ_ne hC hne harch
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, fun hV_cont ↦ ?_⟩
  · intro ν hν θ hθ
    simpa [hfiber_toReal (WithLp.ofLp θ) hθ] using (hp1 ν hν (WithLp.ofLp θ) hθ).1
  · rwa [← show (fun ν : ℕ ↦ ∫ θ, |(P.fiberInf θ).toReal - MvPolynomial.eval θ (V_seq ν)| ∂ψ) =
        fun ν : ℕ ↦ ∫ θ, |V (WithLp.toLp 2 θ) - MvPolynomial.eval θ (V_seq ν)| ∂ψ from
      funext fun ν ↦ integral_congr_ae (by
        filter_upwards [hae_Θ] with θ hθ; rw [hfiber_toReal θ hθ])]
  · intro ν hν θ hθ
    simpa [hfiber_toReal (WithLp.ofLp θ) hθ] using hp3a ν hν (WithLp.ofLp θ) hθ
  · filter_upwards [hae_Θ, hp3b] with θ hθ hlim; rwa [hfiber_toReal θ hθ] at hlim
  · intro ε hε; obtain ⟨E, hE_meas, hE_lt, hunif⟩ := hp3c ε hε
    exact ⟨E, hE_meas, hE_lt, hunif.congr_right fun θ hθ ↦ hfiber_toReal θ hθ.1⟩
  · change Tendsto (fun ν ↦ Finset.sup' (Finset.Icc ν₀ (max ν₀ ν))
        ⟨ν₀, Finset.left_mem_Icc.mpr (le_max_left ν₀ ν)⟩
        (fun l ↦ sSup ((fun θ : Fin k → ℝ ↦ MvPolynomial.eval θ (V_seq l)) '' P.paramSet)))
      atTop (𝓝 VStar); rwa [← hminimax_eq]
  · have hV_cont_coord : ContinuousOn (fun θ : Fin k → ℝ ↦ (P.fiberInf θ).toReal) D.paramSet :=
      (hV_cont.comp (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.continuousOn
        fun θ hθ ↦ by simpa using hθ).congr fun θ hθ ↦ hfiber_toReal θ hθ
    obtain ⟨⟨θ₀, hθ₀, hθ₀_max⟩, hseq_res⟩ := hp5 hV_cont_coord
    rw [hfiber_toReal θ₀ hθ₀, hminimax_eq] at hθ₀_max
    have hVStar_le : ∀ θ ∈ D.paramSpaceSet, V θ ≤ VStar := by
      intro θ hθ
      obtain ⟨B, hB⟩ := (hΘ_compact.image_of_continuousOn hV_cont_coord).bddAbove
      refine le_csSup ⟨B, ?_⟩ ⟨θ, hθ, rfl⟩
      rintro _ ⟨η, hη, rfl⟩
      have h1 : (P.fiberInf (WithLp.ofLp η)).toReal ≤ B := hB ⟨WithLp.ofLp η, hη, rfl⟩
      rw [hfiber_toReal (WithLp.ofLp η) hη] at h1; exact h1
    refine ⟨⟨WithLp.toLp 2 θ₀, ParametricLiftedCBFData.mem_paramSpaceSet_iff.mpr hθ₀,
      fun θ hθ ↦ (hVStar_le θ hθ).trans hθ₀_max.symm.le⟩, fun θ_seq hθ_seq ↦ ?_⟩
    obtain ⟨hcl_coord, huniq_coord⟩ := hseq_res (fun ν ↦ WithLp.ofLp (θ_seq ν)) hθ_seq
    let e : EuclideanSpace ℝ (Fin k) ≃ₜ (Fin k → ℝ) := EuclideanSpace.equiv (Fin k) ℝ
    refine ⟨fun θBar hcl ↦ ?_, fun θStar hStar_max huniq ↦ ?_⟩
    · obtain ⟨hBar_mem, hBar_val⟩ :=
        hcl_coord (WithLp.ofLp θBar) (e.isInducing.mapClusterPt_iff.mpr hcl)
      rw [hfiber_toReal (WithLp.ofLp θBar) hBar_mem, WithLp.toLp_ofLp, hminimax_eq] at hBar_val
      exact ⟨hBar_mem, fun θ hθ ↦ (hVStar_le θ hθ).trans hBar_val.symm.le⟩
    · exact (e.symm.continuous.tendsto (WithLp.ofLp θStar)).comp
        (huniq_coord (WithLp.ofLp θStar) hStar_max.1 fun θ hθ hVθ ↦ by
          rw [hfiber_toReal θ hθ, hminimax_eq] at hVθ
          exact congrArg WithLp.ofLp (huniq (WithLp.toLp 2 θ)
            ⟨ParametricLiftedCBFData.mem_paramSpaceSet_iff.mpr hθ,
              fun η hη ↦ (hVStar_le η hη).trans hVθ.symm.le⟩))

/-- **Valid robust CBF extraction from a nonnegative polynomial lower bound**:
if $V_\nu$ is a degree-$\nu$ SOS lower-bound certificate and $V_\nu(\theta) \ge 0$ at
$\theta \in \Theta$, then $V(\theta) \ge 0$ and $b(\cdot, \theta)$ is a valid robust CBF. -/
theorem isRobustCBF_of_polyLowerBound_nonneg {n m d k l_u l_θ : ℕ}
    {D : ParametricLiftedCBFData n m d k l_u l_θ}
    (hf : ∀ i x, WithLp.ofLp (D.sys.drift x) i = MvPolynomial.eval (WithLp.ofLp x) (D.fPoly i))
    (hg : ∀ i j x, D.sys.controlMat x i j = MvPolynomial.eval (WithLp.ofLp x) (D.gPoly i j))
    (hJ : ∀ i j x, D.sys.disturbMat x i j = MvPolynomial.eval (WithLp.ofLp x) (D.jPoly i j))
    (hM : 0 ≤ D.disturbBound) {ν : ℕ} {q : MvPolynomial (Fin k) ℝ}
    (hq : IsPolyLowerBoundCertificate D ν q) {θ : EuclideanSpace ℝ (Fin k)}
    (hθ : θ ∈ D.paramSpaceSet) (hC : IsCompact (safeSet (D.bParam θ)))
    (hne : (zeroLevelSet (D.bParam θ)).Nonempty)
    (hnonneg : 0 ≤ MvPolynomial.eval (WithLp.ofLp θ) q) :
    0 ≤ verificationValue D.sys D.controlCon.controlSet D.disturbBound D.bParam θ ∧
      IsRobustCBF D.sys D.controlCon.controlSet D.disturbBound (D.bParam θ) := by
  have hV := hnonneg.trans (hq.eval_le_verificationValue hf hg hJ hM hθ hC hne)
  obtain ⟨hb_cd, hsys⟩ := poly_regularity_of_eq hf hg hJ (b := D.bParam θ)
    (bPoly := Optimization.SumOfSquares.specializePoly D.bJointPoly (WithLp.ofLp θ))
    (fun x ↦ by simp [ParametricLiftedCBFData.bParam_apply])
  exact ⟨hV, isRobustCBF_of_verificationValue_nonneg hb_cd hC hsys
    D.controlCon.isCompact_controlSet D.controlCon.nonempty_controlSet hM hV⟩

/-- **Performance-metric optimization over certified parameters**: when
$\{\theta \in \Theta \mid V_\nu(\theta) \ge 0\}$ is nonempty on compact $\Theta$, any
continuous performance metric $\Psi(\theta)$ attains its minimum over
$\{\theta \in \Theta \mid V_\nu(\theta) \ge 0\}$ at a parameter $\theta^\star$ whose
barrier $b(\cdot, \theta^\star)$ is a valid robust CBF (`relaxation.tex`, Section 3.2). -/
theorem exists_isRobustCBF_min_metric_of_polyLowerBound {n m d k l_u l_θ : ℕ}
    {D : ParametricLiftedCBFData n m d k l_u l_θ}
    (hf : ∀ i x, WithLp.ofLp (D.sys.drift x) i = MvPolynomial.eval (WithLp.ofLp x) (D.fPoly i))
    (hg : ∀ i j x, D.sys.controlMat x i j = MvPolynomial.eval (WithLp.ofLp x) (D.gPoly i j))
    (hJ : ∀ i j x, D.sys.disturbMat x i j = MvPolynomial.eval (WithLp.ofLp x) (D.jPoly i j))
    (hM : 0 ≤ D.disturbBound) (hΘ_compact : IsCompact D.paramSet)
    (hC : ∀ θ ∈ D.paramSpaceSet, IsCompact (safeSet (D.bParam θ)))
    (hne : ∀ θ ∈ D.paramSpaceSet, (zeroLevelSet (D.bParam θ)).Nonempty)
    {ν : ℕ} {q : MvPolynomial (Fin k) ℝ} (hq : IsPolyLowerBoundCertificate D ν q)
    {Ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hΨ : ContinuousOn Ψ D.paramSpaceSet)
    (hne_cert : {θ ∈ D.paramSpaceSet | 0 ≤ MvPolynomial.eval (WithLp.ofLp θ) q}.Nonempty) :
    ∃ θOpt ∈ {θ ∈ D.paramSpaceSet | 0 ≤ MvPolynomial.eval (WithLp.ofLp θ) q},
      IsMinOn Ψ {θ ∈ D.paramSpaceSet | 0 ≤ MvPolynomial.eval (WithLp.ofLp θ) q} θOpt ∧
      IsRobustCBF D.sys D.controlCon.controlSet D.disturbBound (D.bParam θOpt) := by
  obtain ⟨θOpt, hθOpt, hmin⟩ :=
    (((EuclideanSpace.equiv (Fin k) ℝ).toHomeomorph.isCompact_preimage.mpr hΘ_compact).inter_right
      (isClosed_le continuous_const ((MvPolynomial.continuous_eval (p := q)).comp
        (EuclideanSpace.equiv (Fin k) ℝ).continuous))).exists_isMinOn
      hne_cert (hΨ.mono fun _ h ↦ h.1)
  exact ⟨θOpt, hθOpt, hmin, (isRobustCBF_of_polyLowerBound_nonneg hf hg hJ hM hq hθOpt.1
    (hC θOpt hθOpt.1) (hne θOpt hθOpt.1) hθOpt.2).2⟩

end SynthesisPolynomialApproximation

end Papers.arxiv_2303_10081
