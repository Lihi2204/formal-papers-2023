module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatiana Tatarenko and Maryam Kamgarpour,
   "Convergence Rate of Learning a Strongly Variationally Stable Equilibrium", arXiv:2304.02355
   (v2), https://arxiv.org/abs/2304.02355. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2304_02355/README.md.
-/

public import PaperLib.Optimization.GameTheory.NormalMap
public import PaperLib.Optimization.GameTheory.GeneralizedMonotonicity

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv

/-!
# Strongly Variationally Stable Convex Games: Setup and Structural Assumptions

Formalization of the game setup, convexity and stability conditions, restricted strong monotonicity,
and growth/smoothness assumptions from Tatarenko and Kamgarpour (`arXiv:2304.02355v2`, Section II,
Section III Assumption 4, and Section IV Assumption 5).

## Main declarations

- `Papers.arxiv_2304_02355.JointAction`,
  `Papers.arxiv_2304_02355.jointActionEquivEuclideanSpace`,
  `Papers.arxiv_2304_02355.jointAction_norm_sq`,
  `Papers.arxiv_2304_02355.jointAction_norm_sq_eq_sum_sum`,
  `Papers.arxiv_2304_02355.jointAction_inner_apply`,
  `Papers.arxiv_2304_02355.jointAction_inner_eq_sum_sum`.
- `Papers.arxiv_2304_02355.IsConvexGame`, `Papers.arxiv_2304_02355.IsCompactConvexGame`,
  `Papers.arxiv_2304_02355.exists_isCostNashEquilibriumOn_of_compact_convex`.
- `Papers.arxiv_2304_02355.continuous_costPseudoGradient`,
  `Papers.arxiv_2304_02355.IsConvexGame.sub_le_costPseudoGradient`,
  `Papers.arxiv_2304_02355.IsConvexGame.costPseudoGradient_le_sub`,
  `Papers.arxiv_2304_02355.IsConvexGame.abs_costPseudoGradient_le`.
- `Papers.arxiv_2304_02355.IsStronglyVariationallyStableOn`,
  `Papers.arxiv_2304_02355.IsVariationallyStableOn`, `Papers.arxiv_2304_02355.IsLocallySVSOn`,
  `Papers.arxiv_2304_02355.eq_of_isCostNashEquilibriumOn_of_svs_on`,
  `Papers.arxiv_2304_02355.eq_of_isCostNashEquilibriumOn_of_svs`,
  `Papers.arxiv_2304_02355.existsUnique_isCostNashEquilibriumOn_of_svs_on`,
  `Papers.arxiv_2304_02355.existsUnique_isCostNashEquilibriumOn_of_svs`,
  `Papers.arxiv_2304_02355.IsRestrictedStronglyMonotoneOn`,
  `Papers.arxiv_2304_02355.IsRestrictedStronglyMonotoneOn.isStronglyVariationallyStableOn_on`,
  `Papers.arxiv_2304_02355.IsRestrictedStronglyMonotoneOn.isStronglyVariationallyStableOn`,
  `Papers.arxiv_2304_02355.IsRestrictedStronglyMonotoneOn.eq_of_isCostNashEquilibriumOn`,
  `Papers.arxiv_2304_02355.IsRestrictedStronglyMonotoneOn.existsUnique_isCostNashEquilibriumOn`,
  `Papers.arxiv_2304_02355.IsStronglyMonotoneOperatorOn.isRestrictedStronglyMonotoneOn`,
  `Papers.arxiv_2304_02355.IsStronglyMonotoneOperatorOn.isStronglyVariationallyStableOn`.
- `Papers.arxiv_2304_02355.HasSubGaussianExpGrowth`,
  `Papers.arxiv_2304_02355.HasSubGaussianExpGrowth.abs_le_const_mul_exp`.
- `Papers.arxiv_2304_02355.HasTwiceDiffPseudoGrad`,
  `Papers.arxiv_2304_02355.HasLocallyLipschitzGradPseudoGrad`,
  `Papers.arxiv_2304_02355.HasC2PseudoGrad`,
  `Papers.arxiv_2304_02355.HasC2PseudoGrad.hasLocallyLipschitzGradPseudoGrad`,
  `Papers.arxiv_2304_02355.HasC2PseudoGrad.hasTwiceDiffPseudoGrad`,
  `Papers.arxiv_2304_02355.HasLocallyLipschitzGradPseudoGrad.taylor_remainder_le`.

## Source correspondence

Anchored to `ECC2024_Arxiv.tex` (`arXiv:2304.02355v2`):

- Section II: Definition 1 (`\label{def:NE}`, lines 250–253, via
  `GameTheory.IsCostNashEquilibriumOn`), Assumptions 1–2 (`\label{assum:convex}`, lines
  256–263), Nash existence, Definition 2 (`\label{def:pg}`,
  lines 266–275, via `GameTheory.costPseudoGradient`), Definition 3 (`\label{def:VS}`,
  lines 280–283), Assumption 3 (`\label{assum:CG_grad}`, lines 286–288), and Remark 1
  (lines 302–304, restricted strongly monotone pseudo-gradients).
- Section III: Assumption 4 (`\label{assum:infty}`, lines 355–357).
- Section IV: Assumption 5 (`\label{assum:Lipschitz}`, lines 455–458).

## Formalization notes

- Assumption 5 (`\label{assum:Lipschitz}`, `ECC2024_Arxiv.tex:455-458`) assumes twice
  differentiability of the pseudo-gradient over $\mathbb{R}^{Nd}$ and remarks that this implies
  Lipschitz continuity of its Jacobian. Over $\mathbb{R}^{Nd}$, $C^2$ regularity
  (`HasC2PseudoGrad`) implies local Lipschitz continuity of the Fréchet derivative
  (`HasLocallyLipschitzGradPseudoGrad`) rather than global Lipschitz continuity, whereas twice
  differentiability without continuity of the second derivative does not imply local Lipschitz
  continuity. We formalize all three regularity levels and prove the quadratic Taylor remainder
  estimate on closed balls under `HasLocallyLipschitzGradPseudoGrad`.
-/

@[expose] public section

open Bornology Filter Metric Set GameTheory
open scoped Topology

namespace Papers.arxiv_2304_02355

/-! ### Joint Action Space -/

section JointActionSpace

/-- Canonical $\ell^2$ joint action space for an `N`-player game where each player chooses an
action in `EuclideanSpace ℝ (Fin d)`. -/
abbrev JointAction (N d : ℕ) :=
  PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))

/-- Linear isometry equivalence identifying `JointAction N d` with
`EuclideanSpace ℝ (Fin N × Fin d)`. -/
noncomputable def jointActionEquivEuclideanSpace (N d : ℕ) :
    JointAction N d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N × Fin d) :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin N) (_ : Fin d) ↦ ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.sigmaEquivProd (Fin N) (Fin d)))

/-- Definitional equality for `Papers.arxiv_2304_02355.jointActionEquivEuclideanSpace`. -/
theorem jointActionEquivEuclideanSpace_def (N d : ℕ) :
    jointActionEquivEuclideanSpace N d =
      (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin N) (_ : Fin d) ↦ ℝ)).symm.trans
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.sigmaEquivProd (Fin N) (Fin d))) :=
  rfl

@[simp, grind =]
theorem jointActionEquivEuclideanSpace_apply {N d : ℕ} (x : JointAction N d)
    (p : Fin N × Fin d) :
    jointActionEquivEuclideanSpace N d x p = x p.1 p.2 := by
  simp only [jointActionEquivEuclideanSpace, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  rfl

@[simp, grind =]
theorem jointActionEquivEuclideanSpace_symm_apply {N d : ℕ}
    (v : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) (k : Fin d) :
    (jointActionEquivEuclideanSpace N d).symm v i k = v (i, k) := by
  simp only [jointActionEquivEuclideanSpace, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl

/-- Squared norm of a joint action decomposes as the sum of squared player action norms. -/
theorem jointAction_norm_sq {N d : ℕ} (x : JointAction N d) :
    ‖x‖ ^ 2 = ∑ i : Fin N, ‖x i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ x

/-- Squared norm of a joint action decomposes as the double sum of squared scalar coordinates. -/
theorem jointAction_norm_sq_eq_sum_sum {N d : ℕ} (x : JointAction N d) :
    ‖x‖ ^ 2 = ∑ i : Fin N, ∑ k : Fin d, x i k ^ 2 := by
  rw [jointAction_norm_sq]
  exact Finset.sum_congr rfl fun i _ ↦ EuclideanSpace.real_norm_sq_eq (x i)

/-- Inner product of two joint actions decomposes as the sum of player-wise inner products. -/
theorem jointAction_inner_apply {N d : ℕ} (x y : JointAction N d) :
    inner ℝ x y = ∑ i : Fin N, inner ℝ (x i) (y i) := PiLp.inner_apply x y

/-- Inner product of two joint actions decomposes as the double sum of coordinatewise products. -/
theorem jointAction_inner_eq_sum_sum {N d : ℕ} (x y : JointAction N d) :
    inner ℝ x y = ∑ i : Fin N, ∑ k : Fin d, x i k * y i k := by
  rw [jointAction_inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [RCLike.inner_apply, conj_trivial, mul_comm]

end JointActionSpace

/-! ### Convex and Compact Convex Games -/

section ConvexGames

variable {N d : ℕ} {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
  {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}

/-- A convex `N`-player game: each `A i` is nonempty, convex, and closed; each cost
`x ↦ J i (WithLp.ofLp x)` is `C¹` on `JointAction N d`; and each unilateral cost section
`y ↦ J i (Function.update (WithLp.ofLp x) i y)` is convex on `Set.univ`. -/
def IsConvexGame (A : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) : Prop :=
  (∀ i, (A i).Nonempty ∧ Convex ℝ (A i) ∧ IsClosed (A i)) ∧
    (∀ i, ContDiff ℝ 1 (fun x : JointAction N d ↦ J i (WithLp.ofLp x))) ∧
    (∀ i (x : JointAction N d),
      ConvexOn ℝ Set.univ
        (fun y : EuclideanSpace ℝ (Fin d) ↦ J i (Function.update (WithLp.ofLp x) i y)))

/-- Definitional equality for `Papers.arxiv_2304_02355.IsConvexGame`. -/
theorem isConvexGame_def (A : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) :
    IsConvexGame A J = ((∀ i, (A i).Nonempty ∧ Convex ℝ (A i) ∧ IsClosed (A i)) ∧
      (∀ i, ContDiff ℝ 1 (fun x : JointAction N d ↦ J i (WithLp.ofLp x))) ∧
      (∀ i (x : JointAction N d), ConvexOn ℝ Set.univ
        (fun y : EuclideanSpace ℝ (Fin d) ↦ J i (Function.update (WithLp.ofLp x) i y)))) := rfl

@[simp, grind =]
theorem isConvexGame_iff :
    IsConvexGame A J ↔ (∀ i, (A i).Nonempty ∧ Convex ℝ (A i) ∧ IsClosed (A i)) ∧
      (∀ i, ContDiff ℝ 1 (fun x : JointAction N d ↦ J i (WithLp.ofLp x))) ∧
      (∀ i (x : JointAction N d), ConvexOn ℝ Set.univ
        (fun y : EuclideanSpace ℝ (Fin d) ↦ J i (Function.update (WithLp.ofLp x) i y))) := Iff.rfl

/-- Every action set `A i` in a convex game is nonempty. -/
theorem IsConvexGame.nonempty (h : IsConvexGame A J) (i : Fin N) : (A i).Nonempty := (h.1 i).1

/-- Every action set `A i` in a convex game is convex. -/
theorem IsConvexGame.convex (h : IsConvexGame A J) (i : Fin N) : Convex ℝ (A i) := (h.1 i).2.1

/-- Every action set `A i` in a convex game is closed. -/
theorem IsConvexGame.isClosed (h : IsConvexGame A J) (i : Fin N) : IsClosed (A i) := (h.1 i).2.2

/-- Every player's cost function in a convex game is `C¹` on `JointAction N d`. -/
theorem IsConvexGame.contDiff (h : IsConvexGame A J) (i : Fin N) :
    ContDiff ℝ 1 (fun x : JointAction N d ↦ J i (WithLp.ofLp x)) := h.2.1 i

/-- Every unilateral cost section in a convex game is convex on `Set.univ`. -/
theorem IsConvexGame.convexOn (h : IsConvexGame A J) (i : Fin N) (x : JointAction N d) :
    ConvexOn ℝ Set.univ
      (fun y : EuclideanSpace ℝ (Fin d) ↦ J i (Function.update (WithLp.ofLp x) i y)) := h.2.2 i x

/-- Every player's cost function in a convex game is Fréchet differentiable on `JointAction N d`. -/
theorem IsConvexGame.differentiable (h : IsConvexGame A J) (i : Fin N) :
    Differentiable ℝ (fun x : JointAction N d ↦ J i (WithLp.ofLp x)) :=
  (h.contDiff i).differentiable one_ne_zero

end ConvexGames

section PlayerSliceHelpers

private noncomputable def playerSliceCLM {N d : ℕ} (i : Fin N) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] JointAction N d :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2 (Pi.single i y)
      map_add' := fun y₁ y₂ ↦ by
        ext j k
        rcases eq_or_ne j i with rfl | hji
        · simp
        · simp [hji]
      map_smul' := fun c y ↦ by
        ext j k
        rcases eq_or_ne j i with rfl | hji
        · simp
        · simp [hji] }
    1
    (fun y ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), jointAction_norm_sq]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp)

private lemma playerSliceCLM_apply {N d : ℕ} (i : Fin N) (y : EuclideanSpace ℝ (Fin d)) :
    playerSliceCLM i y = WithLp.toLp 2 (Pi.single i y) := rfl

private lemma toLp_update_eq_add_playerSliceCLM {N d : ℕ} (x : JointAction N d) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2 (Function.update (WithLp.ofLp x) i y) =
      WithLp.toLp 2 (Function.update (WithLp.ofLp x) i 0) + playerSliceCLM i y := by
  ext j k
  rcases eq_or_ne j i with rfl | hji
  · simp [playerSliceCLM_apply]
  · simp [playerSliceCLM_apply, hji]

private lemma hasFDerivAt_update_slice {N d : ℕ} (i : Fin N)
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hJ : ContDiff ℝ 1 (fun z : JointAction N d ↦ J i (WithLp.ofLp z)))
    (x : JointAction N d) (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ J i (Function.update (WithLp.ofLp x) i w))
      ((fderiv ℝ (fun z : JointAction N d ↦ J i (WithLp.ofLp z))
        (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i y))).comp (playerSliceCLM i)) y := by
  have hf : HasFDerivAt (fun z : JointAction N d ↦ J i (WithLp.ofLp z))
      (fderiv ℝ (fun z : JointAction N d ↦ J i (WithLp.ofLp z))
        (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i y)))
      (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i y)) :=
    (hJ.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have hg : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (Function.update (WithLp.ofLp x) i w)) (playerSliceCLM i) y := by
    have hfun : (fun w : EuclideanSpace ℝ (Fin d) ↦
        WithLp.toLp 2 (Function.update (WithLp.ofLp x) i w)) =
        fun w ↦ WithLp.toLp 2 (Function.update (WithLp.ofLp x) i 0) + playerSliceCLM i w :=
      funext (toLp_update_eq_add_playerSliceCLM x i)
    rw [hfun]
    simpa using (playerSliceCLM i).hasFDerivAt.const_add
      (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i 0))
  exact hf.comp y hg

end PlayerSliceHelpers

section ConvexGamesMore

variable {N d : ℕ} {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
  {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}

/-- Every unilateral cost section in a convex game is Fréchet differentiable everywhere. -/
theorem IsConvexGame.differentiable_update (h : IsConvexGame A J) (x : JointAction N d)
    (i : Fin N) :
    Differentiable ℝ
      (fun y : EuclideanSpace ℝ (Fin d) ↦ J i (Function.update (WithLp.ofLp x) i y)) :=
  fun y ↦ (hasFDerivAt_update_slice i (h.contDiff i) x y).differentiableAt

/-- Every unilateral cost section in a convex game is Fréchet differentiable at `x i`. -/
theorem IsConvexGame.differentiableAt_update (h : IsConvexGame A J) (x : JointAction N d)
    (i : Fin N) :
    DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin d) ↦ J i (Function.update (WithLp.ofLp x) i y)) (x i) :=
  h.differentiable_update x i (x i)

/-- A compact convex `N`-player game: `IsConvexGame A J` together with compactness of each `A i`. -/
def IsCompactConvexGame (A : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) : Prop :=
  IsConvexGame A J ∧ ∀ i, IsCompact (A i)

/-- Definitional equality for `Papers.arxiv_2304_02355.IsCompactConvexGame`. -/
theorem isCompactConvexGame_def (A : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) :
    IsCompactConvexGame A J = (IsConvexGame A J ∧ ∀ i, IsCompact (A i)) :=
  rfl

@[simp, grind =]
theorem isCompactConvexGame_iff :
    IsCompactConvexGame A J ↔ IsConvexGame A J ∧ ∀ i, IsCompact (A i) :=
  Iff.rfl

/-- A compact convex game is a convex game. -/
theorem IsCompactConvexGame.isConvexGame (h : IsCompactConvexGame A J) : IsConvexGame A J := h.1

/-- Every action set `A i` in a compact convex game is compact. -/
theorem IsCompactConvexGame.isCompact (h : IsCompactConvexGame A J) (i : Fin N) :
    IsCompact (A i) := h.2 i

end ConvexGamesMore

/-! ### Cost Pseudo-Gradient, Nash Existence, and Convexity Derivative Bounds -/

section CostPseudoGradientAndExistence

variable {N d : ℕ} {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
  {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}

private lemma costPseudoGradient_coord_eq (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (x : JointAction N d) (i : Fin N) (k : Fin d) :
    costPseudoGradient J x i k =
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ J i (Function.update (WithLp.ofLp x) i y))
        (x i) (EuclideanSpace.single k 1) := by
  rw [costPseudoGradient_apply]
  rw [← one_mul (gradient (fun y ↦ J i (Function.update (WithLp.ofLp x) i y)) (x i) k)]
  rw [← conj_trivial (gradient (fun y ↦ J i (Function.update (WithLp.ofLp x) i y)) (x i) k)]
  rw [← EuclideanSpace.inner_single_right (𝕜 := ℝ) k (1 : ℝ)]
  exact inner_gradient_left

/-- Continuity of `Papers.arxiv_2304_02355.costPseudoGradient J` on `JointAction N d` under
`IsConvexGame`. -/
theorem continuous_costPseudoGradient (hgame : IsConvexGame A J) :
    Continuous (costPseudoGradient J) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))).comp
    (continuous_pi fun i ↦ ?_)
  have hfun_eq : (fun x : JointAction N d ↦
      gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ J i (Function.update (WithLp.ofLp x) i y))
        (x i)) =
      fun x : JointAction N d ↦ WithLp.toLp 2 (fun k : Fin d ↦
        fderiv ℝ (fun z : JointAction N d ↦ J i (WithLp.ofLp z)) x
          (playerSliceCLM i (EuclideanSpace.single k 1))) := by
    ext x k
    have h0 := costPseudoGradient_coord_eq J x i k
    rw [costPseudoGradient_apply] at h0
    rw [h0]
    have hfd := hasFDerivAt_update_slice i (hgame.contDiff i) x (x i)
    simp only [Function.update_eq_self, WithLp.toLp_ofLp] at hfd
    rw [hfd.fderiv]
    rfl
  rw [hfun_eq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
  have hcontJ : Continuous (fderiv ℝ (fun z : JointAction N d ↦ J i (WithLp.ofLp z))) :=
    (hgame.contDiff i).continuous_fderiv one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ
    (playerSliceCLM i (EuclideanSpace.single k (1 : ℝ)))).continuous.comp hcontJ

/-- Existence of a cost-minimization Nash equilibrium in any compact convex game. -/
theorem exists_isCostNashEquilibriumOn_of_compact_convex (hgame : IsCompactConvexGame A J) :
    ∃ aStar : JointAction N d,
      aStar ∈ piLpStrategySet A ∧ IsCostNashEquilibriumOn A J (WithLp.ofLp aStar) := by
  obtain ⟨aStar, haStar_vi⟩ := exists_isVariationalInequalitySol_of_compact_convex
    (nonempty_piLpStrategySet hgame.isConvexGame.nonempty)
    (isCompact_piLpStrategySet hgame.isCompact)
    (convex_piLpStrategySet hgame.isConvexGame.convex)
    (continuous_costPseudoGradient hgame.isConvexGame).continuousOn
  have haStar_nash : IsCostNashEquilibriumOn A J (WithLp.ofLp aStar) :=
    (isCostNashEquilibriumOn_iff_isQuasiNashEquilibriumOn_of_convexOn
      (fun i ↦ (hgame.isConvexGame.convexOn i aStar).subset (Set.subset_univ _)
        (hgame.isConvexGame.convex i))
      (hgame.isConvexGame.differentiableAt_update aStar)).mpr haStar_vi
  exact ⟨aStar, haStar_vi.mem, haStar_nash⟩

private lemma hasDerivAt_unitStep (hgame : IsConvexGame A J) (x : JointAction N d)
    (i : Fin N) (k : Fin d) :
    HasDerivAt
      (fun t : ℝ ↦ J i (WithLp.ofLp (x + t • WithLp.toLp 2
        (Function.update (0 : Fin N → EuclideanSpace ℝ (Fin d)) i (EuclideanSpace.single k 1)))))
      (costPseudoGradient J x i k) 0 := by
  set e : JointAction N d :=
    WithLp.toLp 2 (Function.update (0 : Fin N → EuclideanSpace ℝ (Fin d)) i
      (EuclideanSpace.single k 1))
  have hfun_eq : (fun t : ℝ ↦ J i (WithLp.ofLp (x + t • e))) =
      fun t : ℝ ↦ (fun y : EuclideanSpace ℝ (Fin d) ↦ J i (Function.update (WithLp.ofLp x) i y))
        (x i + t • EuclideanSpace.single k 1) := by
    ext t; congr 1; funext j
    rcases eq_or_ne j i with rfl | hji
    · simp [e]
    · simp [e, hji]
  rw [hfun_eq]
  have hseg : HasDerivAt (fun t : ℝ ↦ x i + t • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k 1) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add (x i)
  have hg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦
      J i (Function.update (WithLp.ofLp x) i y))
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ J i (Function.update (WithLp.ofLp x) i y))
        (x i))
      (x i + (0 : ℝ) • EuclideanSpace.single k 1) := by
    simpa only [zero_smul, add_zero] using (hgame.differentiableAt_update x i).hasFDerivAt
  simpa only [Function.comp_def, costPseudoGradient_coord_eq] using
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) hg hseg

private lemma convexOn_unitStep (hgame : IsConvexGame A J) (x : JointAction N d)
    (i : Fin N) (k : Fin d) :
    ConvexOn ℝ Set.univ
      (fun t : ℝ ↦ J i (WithLp.ofLp (x + t • WithLp.toLp 2 (Function.update
        (0 : Fin N → EuclideanSpace ℝ (Fin d)) i (EuclideanSpace.single k 1))))) := by
  set e : JointAction N d :=
    WithLp.toLp 2 (Function.update (0 : Fin N → EuclideanSpace ℝ (Fin d)) i
      (EuclideanSpace.single k 1))
  have hconv_u := hgame.convexOn i x
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  have heq : ∀ t : ℝ, WithLp.ofLp (x + t • e) =
      Function.update (WithLp.ofLp x) i (x i + t • EuclideanSpace.single k 1) := by
    intro t; funext j
    rcases eq_or_ne j i with rfl | hji
    · simp [e]
    · simp [e, hji]
  simp_rw [heq]
  have hlin : x i + (a • t₁ + b • t₂) • EuclideanSpace.single k (1 : ℝ) =
      a • (x i + t₁ • EuclideanSpace.single k 1) + b • (x i + t₂ • EuclideanSpace.single k 1) := by
    simp only [smul_eq_mul]
    rw [add_smul, smul_add, smul_add, smul_smul, smul_smul]
    calc x i + ((a * t₁) • EuclideanSpace.single k (1 : ℝ) +
          (b * t₂) • EuclideanSpace.single k (1 : ℝ))
        = (a + b) • x i + ((a * t₁) • EuclideanSpace.single k (1 : ℝ) +
            (b * t₂) • EuclideanSpace.single k (1 : ℝ)) := by rw [hab, one_smul]
      _ = a • x i + (a * t₁) • EuclideanSpace.single k (1 : ℝ) +
            (b • x i + (b * t₂) • EuclideanSpace.single k (1 : ℝ)) := by
          rw [add_smul]; abel
  rw [hlin]
  exact hconv_u.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Backward finite-difference lower bound on the partial derivative of player `i`'s convex cost
function along coordinate `k`. -/
theorem IsConvexGame.sub_le_costPseudoGradient (hgame : IsConvexGame A J) (x : JointAction N d)
    (i : Fin N) (k : Fin d) :
    J i (WithLp.ofLp x) - J i (WithLp.ofLp (x - WithLp.toLp 2
      (Function.update (0 : Fin N → EuclideanSpace ℝ (Fin d)) i (EuclideanSpace.single k 1)))) ≤
      costPseudoGradient J x i k := by
  have hslope := (convexOn_unitStep hgame x i k).slope_le_of_hasDerivAt (Set.mem_univ (-1))
    (Set.mem_univ 0) (by norm_num) (hasDerivAt_unitStep hgame x i k)
  simpa [slope_def_field, sub_neg_eq_add, neg_one_smul, ← sub_eq_add_neg] using hslope

/-- Forward finite-difference upper bound on the partial derivative of player `i`'s convex cost
function along coordinate `k`. -/
theorem IsConvexGame.costPseudoGradient_le_sub (hgame : IsConvexGame A J) (x : JointAction N d)
    (i : Fin N) (k : Fin d) :
    costPseudoGradient J x i k ≤
      J i (WithLp.ofLp (x + WithLp.toLp 2
        (Function.update (0 : Fin N → EuclideanSpace ℝ (Fin d)) i (EuclideanSpace.single k 1)))) -
        J i (WithLp.ofLp x) := by
  have hslope := (convexOn_unitStep hgame x i k).le_slope_of_hasDerivAt (Set.mem_univ 0)
    (Set.mem_univ 1) (by norm_num) (hasDerivAt_unitStep hgame x i k)
  simpa [slope_def_field] using hslope

/-- Pointwise domination of each pseudo-gradient coordinate by perturbed cost evaluations in a
convex game. -/
theorem IsConvexGame.abs_costPseudoGradient_le (hgame : IsConvexGame A J) (x : JointAction N d)
    (i : Fin N) (k : Fin d) :
    |costPseudoGradient J x i k| ≤
      |J i (WithLp.ofLp (x + WithLp.toLp 2
        (Function.update (0 : Fin N → EuclideanSpace ℝ (Fin d)) i (EuclideanSpace.single k 1))))| +
      |J i (WithLp.ofLp (x - WithLp.toLp 2
        (Function.update (0 : Fin N → EuclideanSpace ℝ (Fin d)) i (EuclideanSpace.single k 1))))| +
      2 * |J i (WithLp.ofLp x)| := by
  set e : JointAction N d :=
    WithLp.toLp 2 (Function.update (0 : Fin N → EuclideanSpace ℝ (Fin d)) i
      (EuclideanSpace.single k 1))
  have hlo := hgame.sub_le_costPseudoGradient x i k
  have hhi := hgame.costPseudoGradient_le_sub x i k
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith [neg_abs_le (J i (WithLp.ofLp x)), le_abs_self (J i (WithLp.ofLp (x - e))),
      abs_nonneg (J i (WithLp.ofLp (x + e))), abs_nonneg (J i (WithLp.ofLp x))]
  · linarith [le_abs_self (J i (WithLp.ofLp (x + e))), neg_abs_le (J i (WithLp.ofLp x)),
      abs_nonneg (J i (WithLp.ofLp (x - e))), abs_nonneg (J i (WithLp.ofLp x))]

end CostPseudoGradientAndExistence

/-! ### Variational Stability and Strong Monotonicity -/

section VariationalStability

variable {N d : ℕ} {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
  {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}

/-- Global `ν`-strong variational stability (SVS): `0 < ν`, `aStar` is a cost-minimization Nash
equilibrium on `A`, and `ν * ‖a - aStar‖ ^ 2 ≤ inner ℝ (costPseudoGradient J a) (a - aStar)` for
all `a ∈ piLpStrategySet A`. -/
def IsStronglyVariationallyStableOn (A : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) (ν : ℝ)
    (aStar : JointAction N d) : Prop :=
  0 < ν ∧ IsCostNashEquilibriumOn A J (WithLp.ofLp aStar) ∧
    ∀ a ∈ piLpStrategySet A, ν * ‖a - aStar‖ ^ 2 ≤ inner ℝ (costPseudoGradient J a) (a - aStar)

/-- Definitional equality for `Papers.arxiv_2304_02355.IsStronglyVariationallyStableOn`. -/
theorem isStronglyVariationallyStableOn_def (A : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) (ν : ℝ) (aStar : JointAction N d) :
    IsStronglyVariationallyStableOn A J ν aStar =
      (0 < ν ∧ IsCostNashEquilibriumOn A J (WithLp.ofLp aStar) ∧ ∀ a ∈ piLpStrategySet A,
        ν * ‖a - aStar‖ ^ 2 ≤ inner ℝ (costPseudoGradient J a) (a - aStar)) := rfl

@[simp, grind =]
theorem isStronglyVariationallyStableOn_iff {ν : ℝ} {aStar : JointAction N d} :
    IsStronglyVariationallyStableOn A J ν aStar ↔
      0 < ν ∧ IsCostNashEquilibriumOn A J (WithLp.ofLp aStar) ∧ ∀ a ∈ piLpStrategySet A,
        ν * ‖a - aStar‖ ^ 2 ≤ inner ℝ (costPseudoGradient J a) (a - aStar) := Iff.rfl

/-- The strong variational stability modulus `ν` is strictly positive. -/
theorem IsStronglyVariationallyStableOn.pos {ν : ℝ} {aStar : JointAction N d}
    (h : IsStronglyVariationallyStableOn A J ν aStar) : 0 < ν := h.1

/-- A strongly variationally stable point is a cost-minimization Nash equilibrium. -/
theorem IsStronglyVariationallyStableOn.isCostNashEquilibriumOn {ν : ℝ} {aStar : JointAction N d}
    (h : IsStronglyVariationallyStableOn A J ν aStar) :
    IsCostNashEquilibriumOn A J (WithLp.ofLp aStar) := h.2.1

/-- A strongly variationally stable point lies in `piLpStrategySet A`. -/
theorem IsStronglyVariationallyStableOn.mem {ν : ℝ} {aStar : JointAction N d}
    (h : IsStronglyVariationallyStableOn A J ν aStar) : aStar ∈ piLpStrategySet A :=
  h.isCostNashEquilibriumOn.1

/-- The defining quadratic inner-product lower bound for strong variational stability. -/
theorem IsStronglyVariationallyStableOn.mul_norm_sq_le_inner {ν : ℝ} {aStar : JointAction N d}
    (h : IsStronglyVariationallyStableOn A J ν aStar) {a : JointAction N d}
    (ha : a ∈ piLpStrategySet A) :
    ν * ‖a - aStar‖ ^ 2 ≤ inner ℝ (costPseudoGradient J a) (a - aStar) := h.2.2 a ha

/-- Global mere variational stability (VS): `aStar` is a cost-minimization Nash equilibrium on `A`
with `0 ≤ inner ℝ (costPseudoGradient J a) (a - aStar)` for all `a ∈ piLpStrategySet A`. -/
def IsVariationallyStableOn (A : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) (aStar : JointAction N d) : Prop :=
  IsCostNashEquilibriumOn A J (WithLp.ofLp aStar) ∧
    ∀ a ∈ piLpStrategySet A, 0 ≤ inner ℝ (costPseudoGradient J a) (a - aStar)

/-- Definitional equality for `Papers.arxiv_2304_02355.IsVariationallyStableOn`. -/
theorem isVariationallyStableOn_def (A : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) (aStar : JointAction N d) :
    IsVariationallyStableOn A J aStar = (IsCostNashEquilibriumOn A J (WithLp.ofLp aStar) ∧
      ∀ a ∈ piLpStrategySet A, 0 ≤ inner ℝ (costPseudoGradient J a) (a - aStar)) := rfl

@[simp, grind =]
theorem isVariationallyStableOn_iff {aStar : JointAction N d} :
    IsVariationallyStableOn A J aStar ↔ IsCostNashEquilibriumOn A J (WithLp.ofLp aStar) ∧
      ∀ a ∈ piLpStrategySet A, 0 ≤ inner ℝ (costPseudoGradient J a) (a - aStar) := Iff.rfl

/-- Every strongly variationally stable equilibrium is merely variationally stable. -/
theorem IsStronglyVariationallyStableOn.isVariationallyStableOn {ν : ℝ} {aStar : JointAction N d}
    (h : IsStronglyVariationallyStableOn A J ν aStar) : IsVariationallyStableOn A J aStar :=
  ⟨h.isCostNashEquilibriumOn, fun _ ha ↦
    le_trans (mul_nonneg h.pos.le (sq_nonneg _)) (h.mul_norm_sq_le_inner ha)⟩

/-- Local `ν`-strong variational stability: `0 < ν`, `aStar` is a cost-minimization Nash
equilibrium on `A`, and the SVS inequality holds on a neighborhood `D ⊆ piLpStrategySet A` of
`aStar` in `piLpStrategySet A`. -/
def IsLocallySVSOn (A : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) (ν : ℝ)
    (aStar : JointAction N d) : Prop :=
  0 < ν ∧ IsCostNashEquilibriumOn A J (WithLp.ofLp aStar) ∧
    ∃ D ⊆ piLpStrategySet A, D ∈ 𝓝[piLpStrategySet A] aStar ∧
      ∀ a ∈ D, ν * ‖a - aStar‖ ^ 2 ≤ inner ℝ (costPseudoGradient J a) (a - aStar)

/-- Definitional equality for `Papers.arxiv_2304_02355.IsLocallySVSOn`. -/
theorem isLocallySVSOn_def (A : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) (ν : ℝ) (aStar : JointAction N d) :
    IsLocallySVSOn A J ν aStar = (0 < ν ∧ IsCostNashEquilibriumOn A J (WithLp.ofLp aStar) ∧
      ∃ D ⊆ piLpStrategySet A, D ∈ 𝓝[piLpStrategySet A] aStar ∧
        ∀ a ∈ D, ν * ‖a - aStar‖ ^ 2 ≤ inner ℝ (costPseudoGradient J a) (a - aStar)) := rfl

@[simp, grind =]
theorem isLocallySVSOn_iff {ν : ℝ} {aStar : JointAction N d} :
    IsLocallySVSOn A J ν aStar ↔ 0 < ν ∧ IsCostNashEquilibriumOn A J (WithLp.ofLp aStar) ∧
      ∃ D ⊆ piLpStrategySet A, D ∈ 𝓝[piLpStrategySet A] aStar ∧
        ∀ a ∈ D, ν * ‖a - aStar‖ ^ 2 ≤ inner ℝ (costPseudoGradient J a) (a - aStar) := Iff.rfl

/-- Every globally strongly variationally stable equilibrium is locally strongly variationally
stable. -/
theorem IsStronglyVariationallyStableOn.isLocallySVSOn {ν : ℝ} {aStar : JointAction N d}
    (h : IsStronglyVariationallyStableOn A J ν aStar) : IsLocallySVSOn A J ν aStar :=
  ⟨h.pos, h.isCostNashEquilibriumOn, piLpStrategySet A, Subset.rfl, self_mem_nhdsWithin, h.2.2⟩

/-- Uniqueness of Nash equilibria when the strategy sets `A i` are convex, `aStar` is strongly
variationally stable, and `b` is a cost-minimization Nash equilibrium at which unilateral cost
sections are Fréchet differentiable: `b = aStar`. -/
theorem eq_of_isCostNashEquilibriumOn_of_svs_on {ν : ℝ} {aStar b : JointAction N d}
    (hconv : ∀ i, Convex ℝ (A i))
    (hdiff : ∀ i, DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin d) ↦ J i (Function.update (WithLp.ofLp b) i y)) (b i))
    (hsvs : IsStronglyVariationallyStableOn A J ν aStar)
    (hb : IsCostNashEquilibriumOn A J (WithLp.ofLp b)) : b = aStar := by
  have hqne : IsQuasiNashEquilibriumOn A J b := hb.isQuasiNashEquilibriumOn hconv hdiff
  have hvi : 0 ≤ inner ℝ (costPseudoGradient J b) (aStar - b) := hqne.inner_nonneg hsvs.mem
  have hsvs_ineq : ν * ‖b - aStar‖ ^ 2 ≤ inner ℝ (costPseudoGradient J b) (b - aStar) :=
    hsvs.mul_norm_sq_le_inner hqne.mem
  have hneg : aStar - b = -(b - aStar) := by abel
  rw [hneg, inner_neg_right, neg_nonneg] at hvi
  have hnorm_sq : ‖b - aStar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (hsvs_ineq.trans hvi) hsvs.pos
  have hnorm_zero : ‖b - aStar‖ = 0 := by nlinarith [norm_nonneg (b - aStar)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

/-- Uniqueness of Nash equilibria in a convex game admitting a strongly variationally stable
equilibrium: any cost-minimization Nash equilibrium `b` equals `aStar`. -/
theorem eq_of_isCostNashEquilibriumOn_of_svs {ν : ℝ} {aStar b : JointAction N d}
    (hgame : IsConvexGame A J) (hsvs : IsStronglyVariationallyStableOn A J ν aStar)
    (hb : IsCostNashEquilibriumOn A J (WithLp.ofLp b)) : b = aStar :=
  eq_of_isCostNashEquilibriumOn_of_svs_on hgame.convex (hgame.differentiableAt_update b) hsvs hb

/-- When the strategy sets `A i` are convex and unilateral cost sections are Fréchet differentiable
at every point of `piLpStrategySet A`, any strongly variationally stable equilibrium is the unique
cost-minimization Nash equilibrium. -/
theorem existsUnique_isCostNashEquilibriumOn_of_svs_on {ν : ℝ} {aStar : JointAction N d}
    (hconv : ∀ i, Convex ℝ (A i))
    (hdiff : ∀ b ∈ piLpStrategySet A, ∀ i, DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin d) ↦ J i (Function.update (WithLp.ofLp b) i y)) (b i))
    (hsvs : IsStronglyVariationallyStableOn A J ν aStar) :
    ∃! a : JointAction N d, IsCostNashEquilibriumOn A J (WithLp.ofLp a) :=
  ⟨aStar, hsvs.isCostNashEquilibriumOn, fun _ hb ↦
    eq_of_isCostNashEquilibriumOn_of_svs_on hconv
      (hdiff _ (mem_piLpStrategySet_iff.mpr hb.1)) hsvs hb⟩

/-- In a convex game, any strongly variationally stable equilibrium is the unique cost-minimization
Nash equilibrium. -/
theorem existsUnique_isCostNashEquilibriumOn_of_svs {ν : ℝ} {aStar : JointAction N d}
    (hgame : IsConvexGame A J) (hsvs : IsStronglyVariationallyStableOn A J ν aStar) :
    ∃! a : JointAction N d, IsCostNashEquilibriumOn A J (WithLp.ofLp a) :=
  existsUnique_isCostNashEquilibriumOn_of_svs_on hgame.convex
    (fun b _ ↦ hgame.differentiableAt_update b) hsvs

/-- Restricted `ν`-strong monotonicity of `costPseudoGradient J` with respect to a Nash
equilibrium `aStar`: `0 < ν`, `aStar` is a cost-minimization Nash equilibrium on `A`, and
`ν * ‖a - aStar‖ ^ 2 ≤ inner ℝ (costPseudoGradient J a - costPseudoGradient J aStar) (a - aStar)`
for all `a ∈ piLpStrategySet A`. -/
def IsRestrictedStronglyMonotoneOn (A : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) (ν : ℝ)
    (aStar : JointAction N d) : Prop :=
  0 < ν ∧ IsCostNashEquilibriumOn A J (WithLp.ofLp aStar) ∧
    ∀ a ∈ piLpStrategySet A,
      ν * ‖a - aStar‖ ^ 2 ≤
        inner ℝ (costPseudoGradient J a - costPseudoGradient J aStar) (a - aStar)

/-- Definitional equality for `Papers.arxiv_2304_02355.IsRestrictedStronglyMonotoneOn`. -/
theorem isRestrictedStronglyMonotoneOn_def (A : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) (ν : ℝ) (aStar : JointAction N d) :
    IsRestrictedStronglyMonotoneOn A J ν aStar =
      (0 < ν ∧ IsCostNashEquilibriumOn A J (WithLp.ofLp aStar) ∧ ∀ a ∈ piLpStrategySet A,
        ν * ‖a - aStar‖ ^ 2 ≤
          inner ℝ (costPseudoGradient J a - costPseudoGradient J aStar) (a - aStar)) := rfl

@[simp, grind =]
theorem isRestrictedStronglyMonotoneOn_iff {ν : ℝ} {aStar : JointAction N d} :
    IsRestrictedStronglyMonotoneOn A J ν aStar ↔
      0 < ν ∧ IsCostNashEquilibriumOn A J (WithLp.ofLp aStar) ∧ ∀ a ∈ piLpStrategySet A,
        ν * ‖a - aStar‖ ^ 2 ≤
          inner ℝ (costPseudoGradient J a - costPseudoGradient J aStar) (a - aStar) := Iff.rfl

/-- The restricted strong monotonicity modulus `ν` is strictly positive. -/
theorem IsRestrictedStronglyMonotoneOn.pos {ν : ℝ} {aStar : JointAction N d}
    (h : IsRestrictedStronglyMonotoneOn A J ν aStar) : 0 < ν := h.1

/-- A restricted strongly monotone point is a cost-minimization Nash equilibrium. -/
theorem IsRestrictedStronglyMonotoneOn.isCostNashEquilibriumOn {ν : ℝ} {aStar : JointAction N d}
    (h : IsRestrictedStronglyMonotoneOn A J ν aStar) :
    IsCostNashEquilibriumOn A J (WithLp.ofLp aStar) := h.2.1

/-- A restricted strongly monotone equilibrium lies in `piLpStrategySet A`. -/
theorem IsRestrictedStronglyMonotoneOn.mem {ν : ℝ} {aStar : JointAction N d}
    (h : IsRestrictedStronglyMonotoneOn A J ν aStar) : aStar ∈ piLpStrategySet A :=
  h.isCostNashEquilibriumOn.1

/-- The defining quadratic inner-product lower bound for restricted strong monotonicity. -/
theorem IsRestrictedStronglyMonotoneOn.mul_norm_sq_le_inner {ν : ℝ} {aStar : JointAction N d}
    (h : IsRestrictedStronglyMonotoneOn A J ν aStar) {a : JointAction N d}
    (ha : a ∈ piLpStrategySet A) :
    ν * ‖a - aStar‖ ^ 2 ≤
      inner ℝ (costPseudoGradient J a - costPseudoGradient J aStar) (a - aStar) := h.2.2 a ha

/-- Equivalence between restricted `ν`-strong monotonicity and `1`-star strong monotonicity of
`costPseudoGradient J` at `aStar` on `piLpStrategySet A`. -/
theorem isRestrictedStronglyMonotoneOn_iff_isStarStronglyMonotoneAt
    {ν : ℝ} {aStar : JointAction N d} :
    IsRestrictedStronglyMonotoneOn A J ν aStar ↔
      0 < ν ∧ IsCostNashEquilibriumOn A J (WithLp.ofLp aStar) ∧
        IsStarStronglyMonotoneAt (piLpStrategySet A) ν 1 aStar (costPseudoGradient J) := by
  simp only [isRestrictedStronglyMonotoneOn_iff, isStarStronglyMonotoneAt_one_iff]

/-- A restricted `ν`-strongly monotone pseudo-gradient is `1`-star strongly monotone at `aStar`
on `piLpStrategySet A`. -/
theorem IsRestrictedStronglyMonotoneOn.isStarStronglyMonotoneAt
    {ν : ℝ} {aStar : JointAction N d} (h : IsRestrictedStronglyMonotoneOn A J ν aStar) :
    IsStarStronglyMonotoneAt (piLpStrategySet A) ν 1 aStar (costPseudoGradient J) :=
  isStarStronglyMonotoneAt_one_iff.mpr h.2.2

/-- On convex strategy sets, if `costPseudoGradient J` is restricted `ν`-strongly monotone at a
Nash equilibrium `aStar` where unilateral cost sections are Fréchet differentiable, then `aStar`
is `ν`-strongly variationally stable. -/
theorem IsRestrictedStronglyMonotoneOn.isStronglyVariationallyStableOn_on
    {ν : ℝ} {aStar : JointAction N d}
    (hrsm : IsRestrictedStronglyMonotoneOn A J ν aStar)
    (hconv : ∀ i, Convex ℝ (A i))
    (hdiff : ∀ i, DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        J i (Function.update (WithLp.ofLp aStar) i y)) (aStar i)) :
    IsStronglyVariationallyStableOn A J ν aStar := by
  have hqne : IsQuasiNashEquilibriumOn A J aStar :=
    hrsm.isCostNashEquilibriumOn.isQuasiNashEquilibriumOn hconv hdiff
  refine ⟨hrsm.pos, hrsm.isCostNashEquilibriumOn, fun a ha ↦ ?_⟩
  have hstr := hrsm.mul_norm_sq_le_inner ha
  have hvi := hqne.inner_nonneg ha
  rw [inner_sub_left] at hstr
  linarith

/-- In a convex game, a restricted `ν`-strongly monotone Nash equilibrium is `ν`-strongly
variationally stable. -/
theorem IsRestrictedStronglyMonotoneOn.isStronglyVariationallyStableOn
    {ν : ℝ} {aStar : JointAction N d}
    (hrsm : IsRestrictedStronglyMonotoneOn A J ν aStar) (hgame : IsConvexGame A J) :
    IsStronglyVariationallyStableOn A J ν aStar :=
  hrsm.isStronglyVariationallyStableOn_on hgame.convex (hgame.differentiableAt_update aStar)

/-- Uniqueness of Nash equilibria under restricted strong monotonicity when the strategy sets `A i`
are convex and unilateral cost sections are Fréchet differentiable at both `aStar` and `b`. -/
theorem IsRestrictedStronglyMonotoneOn.eq_of_isCostNashEquilibriumOn_on
    {ν : ℝ} {aStar b : JointAction N d}
    (hrsm : IsRestrictedStronglyMonotoneOn A J ν aStar)
    (hconv : ∀ i, Convex ℝ (A i))
    (hdiff_aStar : ∀ i, DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        J i (Function.update (WithLp.ofLp aStar) i y)) (aStar i))
    (hdiff_b : ∀ i, DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin d) ↦ J i (Function.update (WithLp.ofLp b) i y)) (b i))
    (hb : IsCostNashEquilibriumOn A J (WithLp.ofLp b)) : b = aStar :=
  eq_of_isVariationalInequalitySol_of_isStarStronglyMonotoneAt
    (hrsm.isCostNashEquilibriumOn.isQuasiNashEquilibriumOn hconv hdiff_aStar)
    hrsm.isStarStronglyMonotoneAt hrsm.pos
    (hb.isQuasiNashEquilibriumOn hconv hdiff_b)

/-- Uniqueness of Nash equilibria in a convex game with a restricted strongly monotone
pseudo-gradient. -/
theorem IsRestrictedStronglyMonotoneOn.eq_of_isCostNashEquilibriumOn
    {ν : ℝ} {aStar b : JointAction N d}
    (hrsm : IsRestrictedStronglyMonotoneOn A J ν aStar) (hgame : IsConvexGame A J)
    (hb : IsCostNashEquilibriumOn A J (WithLp.ofLp b)) : b = aStar :=
  hrsm.eq_of_isCostNashEquilibriumOn_on hgame.convex
    (hgame.differentiableAt_update aStar) (hgame.differentiableAt_update b) hb

/-- Unique existence of the Nash equilibrium under restricted strong monotonicity when the strategy
sets `A i` are convex and unilateral cost sections are Fréchet differentiable on
`piLpStrategySet A`. -/
theorem IsRestrictedStronglyMonotoneOn.existsUnique_isCostNashEquilibriumOn_on
    {ν : ℝ} {aStar : JointAction N d}
    (hrsm : IsRestrictedStronglyMonotoneOn A J ν aStar)
    (hconv : ∀ i, Convex ℝ (A i))
    (hdiff : ∀ b ∈ piLpStrategySet A, ∀ i, DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin d) ↦ J i (Function.update (WithLp.ofLp b) i y)) (b i)) :
    ∃! a : JointAction N d, IsCostNashEquilibriumOn A J (WithLp.ofLp a) :=
  ⟨aStar, hrsm.isCostNashEquilibriumOn, fun _ hb ↦
    hrsm.eq_of_isCostNashEquilibriumOn_on hconv
      (hdiff aStar hrsm.mem) (hdiff _ (mem_piLpStrategySet_iff.mpr hb.1)) hb⟩

/-- In a convex game, a restricted strongly monotone Nash equilibrium is the unique
cost-minimization Nash equilibrium. -/
theorem IsRestrictedStronglyMonotoneOn.existsUnique_isCostNashEquilibriumOn
    {ν : ℝ} {aStar : JointAction N d}
    (hrsm : IsRestrictedStronglyMonotoneOn A J ν aStar) (hgame : IsConvexGame A J) :
    ∃! a : JointAction N d, IsCostNashEquilibriumOn A J (WithLp.ofLp a) :=
  hrsm.existsUnique_isCostNashEquilibriumOn_on hgame.convex
    (fun b _ ↦ hgame.differentiableAt_update b)

/-- If `costPseudoGradient J` is `ν`-strongly monotone (`ν > 0`) on `piLpStrategySet A` and
`aStar` is a cost-minimization Nash equilibrium, then `costPseudoGradient J` is restricted
`ν`-strongly monotone at `aStar`. -/
theorem IsStronglyMonotoneOperatorOn.isRestrictedStronglyMonotoneOn {ν : ℝ}
    {aStar : JointAction N d}
    (hmono : IsStronglyMonotoneOperatorOn (piLpStrategySet A) ν (costPseudoGradient J))
    (hν : 0 < ν) (hnash : IsCostNashEquilibriumOn A J (WithLp.ofLp aStar)) :
    IsRestrictedStronglyMonotoneOn A J ν aStar :=
  isRestrictedStronglyMonotoneOn_iff_isStarStronglyMonotoneAt.mpr
    ⟨hν, hnash, hmono.isStarStronglyMonotoneAt (mem_piLpStrategySet_iff.mpr hnash.1)⟩

/-- On convex strategy sets, if `costPseudoGradient J` is `ν`-strongly monotone (`ν > 0`) on
`piLpStrategySet A` and `aStar` is a cost-minimization Nash equilibrium at which unilateral cost
sections are Fréchet differentiable, then `aStar` is `ν`-strongly variationally stable. -/
theorem IsStronglyMonotoneOperatorOn.isStronglyVariationallyStableOn {ν : ℝ}
    {aStar : JointAction N d}
    (hmono : IsStronglyMonotoneOperatorOn (piLpStrategySet A) ν (costPseudoGradient J))
    (hν : 0 < ν) (hconv : ∀ i, Convex ℝ (A i))
    (hdiff : ∀ i, DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin d) ↦ J i (Function.update (WithLp.ofLp aStar) i y)) (aStar i))
    (hnash : IsCostNashEquilibriumOn A J (WithLp.ofLp aStar)) :
    IsStronglyVariationallyStableOn A J ν aStar :=
  (IsStronglyMonotoneOperatorOn.isRestrictedStronglyMonotoneOn
    hmono hν hnash).isStronglyVariationallyStableOn_on hconv hdiff

end VariationalStability

/-! ### Sub-Gaussian Growth at Infinity -/

section SubGaussianGrowth

/-- A real-valued function `f : E → ℝ` has sub-Gaussian exponential growth if there exists `α < 2`
such that `f x = O(Real.exp (‖x‖ ^ α))` along `Bornology.cobounded E`. -/
def HasSubGaussianExpGrowth {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) : Prop :=
  ∃ α : ℝ, α < 2 ∧ f =O[Bornology.cobounded E] (fun x ↦ Real.exp (‖x‖ ^ α))

/-- Definitional equality for `Papers.arxiv_2304_02355.HasSubGaussianExpGrowth`. -/
theorem hasSubGaussianExpGrowth_def {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) :
    HasSubGaussianExpGrowth f =
      (∃ α : ℝ, α < 2 ∧ f =O[Bornology.cobounded E] (fun x ↦ Real.exp (‖x‖ ^ α))) :=
  rfl

@[simp, grind =]
theorem hasSubGaussianExpGrowth_iff {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} :
    HasSubGaussianExpGrowth f ↔
      ∃ α : ℝ, α < 2 ∧ f =O[Bornology.cobounded E] (fun x ↦ Real.exp (‖x‖ ^ α)) :=
  Iff.rfl

/-- Extraction of a global exponential bound `|f x| ≤ C * Real.exp (‖x‖ ^ α')` with `0 ≤ α' < 2`
and `0 < C` for any continuous function `f` with sub-Gaussian exponential growth on a proper normed
group `E`. -/
theorem HasSubGaussianExpGrowth.abs_le_const_mul_exp {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {f : E → ℝ} (hf : HasSubGaussianExpGrowth f) (hcont : Continuous f) :
    ∃ α' : ℝ, 0 ≤ α' ∧ α' < 2 ∧ ∃ C > 0, ∀ x : E, |f x| ≤ C * Real.exp (‖x‖ ^ α') := by
  obtain ⟨α, hα, hO⟩ := hf
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hO
  let α' : ℝ := max α 0
  have hα'_nonneg : 0 ≤ α' := le_max_right α 0
  have hα'_lt : α' < 2 := max_lt hα zero_lt_two
  obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : E)).eventually_iff.mp hc
  let R₁ : ℝ := max R 1
  have hR₁_pos : 0 ≤ R₁ := le_trans zero_le_one (le_max_right R 1)
  obtain ⟨x₀, -, hx₀_max⟩ := (isCompact_closedBall (0 : E) R₁).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hR₁_pos⟩ hcont.abs.continuousOn
  let M : ℝ := |f x₀|
  let C : ℝ := max (max c M) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨α', hα'_nonneg, hα'_lt, C, hC_pos, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ R₁
  · have hx_ball : x ∈ Metric.closedBall (0 : E) R₁ := mem_closedBall_zero_iff.mpr hx
    have hfx_le_M : |f x| ≤ M := hx₀_max hx_ball
    have hexp_ge_one : 1 ≤ Real.exp (‖x‖ ^ α') :=
      Real.one_le_exp (Real.rpow_nonneg (norm_nonneg x) α')
    have hM_le_C : M ≤ C := (le_max_right c M).trans (le_max_left _ 1)
    calc |f x| ≤ M := hfx_le_M
      _ = M * 1 := (mul_one M).symm
      _ ≤ C * Real.exp (‖x‖ ^ α') :=
        mul_le_mul hM_le_C hexp_ge_one zero_le_one (le_trans (abs_nonneg _) hM_le_C)
  · push Not at hx
    have hx_gt_R : R < ‖x‖ := (le_max_left R 1).trans_lt hx
    have hx_not_mem : x ∈ (Metric.closedBall (0 : E) R)ᶜ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx_gt_R
    have hO_x := hR hx_not_mem
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hO_x
    have hx_ge_one : 1 ≤ ‖x‖ := (le_max_right R 1).trans hx.le
    have hexp_le : Real.exp (‖x‖ ^ α) ≤ Real.exp (‖x‖ ^ α') :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hx_ge_one (le_max_left α 0))
    have hc_le_C : c ≤ C := (le_max_left c M).trans (le_max_left _ 1)
    calc |f x| ≤ c * Real.exp (‖x‖ ^ α) := hO_x
      _ ≤ C * Real.exp (‖x‖ ^ α) := mul_le_mul_of_nonneg_right hc_le_C (Real.exp_pos _).le
      _ ≤ C * Real.exp (‖x‖ ^ α') := mul_le_mul_of_nonneg_left hexp_le hC_pos.le

end SubGaussianGrowth

/-! ### Second-Order Regularity of the Pseudo-Gradient -/

section SecondOrderRegularity

variable {N d : ℕ} {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}

/-- Literal twice-differentiability condition: both `costPseudoGradient J` and
`fderiv ℝ (costPseudoGradient J)` are everywhere Fréchet differentiable on `JointAction N d`. -/
def HasTwiceDiffPseudoGrad (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) : Prop :=
  Differentiable ℝ (costPseudoGradient J) ∧ Differentiable ℝ (fderiv ℝ (costPseudoGradient J))

/-- Definitional equality for `Papers.arxiv_2304_02355.HasTwiceDiffPseudoGrad`. -/
theorem hasTwiceDiffPseudoGrad_def (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) :
    HasTwiceDiffPseudoGrad J = (Differentiable ℝ (costPseudoGradient J) ∧
      Differentiable ℝ (fderiv ℝ (costPseudoGradient J))) := rfl

@[simp, grind =]
theorem hasTwiceDiffPseudoGrad_iff : HasTwiceDiffPseudoGrad J ↔
    Differentiable ℝ (costPseudoGradient J) ∧
      Differentiable ℝ (fderiv ℝ (costPseudoGradient J)) := Iff.rfl

/-- Repaired gradient-Lipschitz condition: `costPseudoGradient J` is everywhere Fréchet
differentiable and `fderiv ℝ (costPseudoGradient J)` is locally Lipschitz on `JointAction N d`. -/
def HasLocallyLipschitzGradPseudoGrad (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) :
    Prop :=
  Differentiable ℝ (costPseudoGradient J) ∧ LocallyLipschitz (fderiv ℝ (costPseudoGradient J))

/-- Definitional equality for `Papers.arxiv_2304_02355.HasLocallyLipschitzGradPseudoGrad`. -/
theorem hasLocallyLipschitzGradPseudoGrad_def
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) :
    HasLocallyLipschitzGradPseudoGrad J = (Differentiable ℝ (costPseudoGradient J) ∧
      LocallyLipschitz (fderiv ℝ (costPseudoGradient J))) := rfl

@[simp, grind =]
theorem hasLocallyLipschitzGradPseudoGrad_iff : HasLocallyLipschitzGradPseudoGrad J ↔
    Differentiable ℝ (costPseudoGradient J) ∧
      LocallyLipschitz (fderiv ℝ (costPseudoGradient J)) := Iff.rfl

/-- `C²` regularity of `costPseudoGradient J` on `JointAction N d`. -/
def HasC2PseudoGrad (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) : Prop :=
  ContDiff ℝ 2 (costPseudoGradient J)

/-- Definitional equality for `Papers.arxiv_2304_02355.HasC2PseudoGrad`. -/
theorem hasC2PseudoGrad_def (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) :
    HasC2PseudoGrad J = ContDiff ℝ 2 (costPseudoGradient J) := rfl

@[simp, grind =]
theorem hasC2PseudoGrad_iff : HasC2PseudoGrad J ↔ ContDiff ℝ 2 (costPseudoGradient J) := Iff.rfl

/-- Every `C²` pseudo-gradient has a locally Lipschitz Fréchet derivative. -/
theorem HasC2PseudoGrad.hasLocallyLipschitzGradPseudoGrad (h : HasC2PseudoGrad J) :
    HasLocallyLipschitzGradPseudoGrad J := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ (costPseudoGradient J)) :=
    ContDiff.fderiv_right h (m := 1) (by norm_num)
  exact ⟨ContDiff.differentiable h (by simp), h1.locallyLipschitz⟩

/-- Every `C²` pseudo-gradient is twice Fréchet differentiable everywhere. -/
theorem HasC2PseudoGrad.hasTwiceDiffPseudoGrad (h : HasC2PseudoGrad J) :
    HasTwiceDiffPseudoGrad J := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ (costPseudoGradient J)) :=
    ContDiff.fderiv_right h (m := 1) (by norm_num)
  exact ⟨ContDiff.differentiable h (by simp), h1.differentiable one_ne_zero⟩

/-- Quadratic first-order Taylor remainder bound on any closed ball `Metric.closedBall 0 R` when
`costPseudoGradient J` has a locally Lipschitz Fréchet derivative. -/
theorem HasLocallyLipschitzGradPseudoGrad.taylor_remainder_le
    (hJ : HasLocallyLipschitzGradPseudoGrad J) (R : ℝ) :
    ∃ L ≥ 0, ∀ x ∈ Metric.closedBall (0 : JointAction N d) R,
      ∀ y ∈ Metric.closedBall (0 : JointAction N d) R,
        ‖costPseudoGradient J y - costPseudoGradient J x -
          fderiv ℝ (costPseudoGradient J) x (y - x)‖ ≤ L * ‖y - x‖ ^ 2 := by
  have hloc : LocallyLipschitzOn (Metric.closedBall (0 : JointAction N d) R)
      (fderiv ℝ (costPseudoGradient J)) := hJ.2.locallyLipschitzOn
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : JointAction N d) R)
  refine ⟨(K : ℝ), K.coe_nonneg, fun x hx y hy ↦ ?_⟩
  let M : JointAction N d → JointAction N d := costPseudoGradient J
  let g : JointAction N d → JointAction N d := fun z ↦ M z - fderiv ℝ M x z
  have hg_fderiv : ∀ z ∈ segment ℝ x y,
      HasFDerivWithinAt g (fderiv ℝ M z - fderiv ℝ M x) (segment ℝ x y) z := fun z _ ↦
    ((hJ.1 z).hasFDerivAt.sub (fderiv ℝ M x).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ M z - fderiv ℝ M x‖ ≤ (K : ℝ) * ‖y - x‖ := by
    intro z hz
    have hz_ball : z ∈ Metric.closedBall (0 : JointAction N d) R :=
      (convex_closedBall (0 : JointAction N d) R).segment_subset hx hy hz
    have hdist : ‖fderiv ℝ M z - fderiv ℝ M x‖ ≤ (K : ℝ) * ‖z - x‖ := by
      simpa only [dist_eq_norm] using hK.norm_sub_le hz_ball hx
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have hz_sub : a • x + b • y - x = b • (y - x) := by
      rw [show a • x + b • y - x = (a + b - 1) • x + b • (y - x) by
        rw [smul_sub, sub_smul, add_smul, one_smul]; abel, hab, sub_self, zero_smul, zero_add]
    have hzx_le : ‖a • x + b • y - x‖ ≤ ‖y - x‖ := by
      rw [hz_sub, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    exact hdist.trans (mul_le_mul_of_nonneg_left hzx_le K.coe_nonneg)
  have hmvt := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le hg_fderiv hbound
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hgy : g y - g x = M y - M x - fderiv ℝ M x (y - x) := by
    dsimp only [g]; rw [map_sub]; abel
  rw [hgy] at hmvt
  simpa only [sq, mul_assoc] using hmvt

end SecondOrderRegularity

end Papers.arxiv_2304_02355
