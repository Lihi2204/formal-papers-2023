module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Shi, Shuhao Xia, Yong Zhou, Yijie
   Mao, Chunxiao Jiang, Meixia Tao, "Vertical Federated Learning over Cloud-RAN: Convergence
   Analysis and System Optimization", arXiv:2305.06279 (v1), https://arxiv.org/abs/2305.06279.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Vertical Federated Learning Model and Positive-Diagonal Covariance Algebra

Formalizes Section II.A (Vertical Federated Learning) and the shared RRH-stacking and
positive-diagonal matrix primitives of Yuanming Shi, Shuhao Xia, Yong Zhou, Yijie Mao,
Chunxiao Jiang, and Meixia Tao, *Vertical Federated Learning over Cloud-RAN: Convergence Analysis
and System Optimization*, `arXiv:2305.06279v1` (`cran4vfl.tex`),
under standard Lean axioms.

## Main declarations

- **Block parameter space and vertical FL model**: `BlockParam`, `blockParam_norm_sq`,
  `blockParam_inner_eq`, `blockParam_sub_norm_sq`, `finrank_blockParam`, `blockUpdate`,
  `blockSingleCLM`, `hasFDerivAt_blockUpdate`, `aggPrediction`, `finalPrediction`,
  `linearLocalPred`, `aggPrediction_linearLocalPred`, `finalPrediction_linearLocalPred`,
  `hasGradientAt_linearLocalPred`, `gradient_linearLocalPred`, `norm_gradient_linearLocalPred`,
  `sampleLoss`, `ermObjective`, `compositeErmObjective`, `auxGradScalar`, `partialGrad`,
  `ermBlockGrad`, `hasGradientAt_sampleLoss_blockUpdate`, `hasFDerivAt_sampleLoss_blockUpdate`,
  `fderiv_sampleLoss_blockUpdate_apply`, `partialGrad_sampleLoss_eq`, `hasGradientAt_sampleLoss`,
  `partialGrad_eq_gradient_apply`, `hasGradientAt_ermObjective`, `gradient_ermObjective_eq`,
  `gdStep`, `gdTrajectory`.
- **Positive-diagonal covariance matrices**: `IsPosDiag`, `IsPosDiag.isHermitian`,
  `IsPosDiag.posDef`, `IsPosDiag.posSemidef`, `IsPosDiag.det_eq`, `IsPosDiag.det_pos`,
  `IsPosDiag.trace_eq`, `IsPosDiag.blockDiagonal`, `isPosDiag_diagonal_iff`,
  `isPosDiag_blockDiagonal_iff`, `isPosDiag_complex_iff`, `isPosDiag_diagonal_ofReal_iff`,
  `IsPosDiag.complex_det_re`, `IsPosDiag.complex_trace_re`.

## Source correspondence

Formalizes Section II.A (`cran4vfl.tex:213–339`) and positive-diagonal quantization covariance
matrices (`cran4vfl.tex:425, 487, 663–664, 799, 843`):
- `\label{sec: vertical fl}`: `BlockParam` (`\mathbb{R}^d` with `d = \sum_{k=1}^K d_k`),
  `finalPrediction` (`\eqref{eq: final prediction}`), `ermObjective` and `compositeErmObjective`
  (`\eqref{pro:p1}`), `auxGradScalar`, `partialGrad`, `hasGradientAt_sampleLoss_blockUpdate`,
  `partialGrad_sampleLoss_eq`, and `hasGradientAt_sampleLoss` (`\eqref{eq: partial gradient}`),
  `ermBlockGrad`, `hasGradientAt_ermObjective`, and `gradient_ermObjective_eq`
  (`\eqref{eq: gradient}`), `gdStep` and `gdTrajectory` (`\eqref{eq: gradient descent}`).
- Positive-diagonal quantization covariances: `IsPosDiag`.

## Formalization Notes

None in Section II.A.
-/

public section

namespace Papers.arxiv_2305_06279

open Matrix
open scoped InnerProductSpace

/-! ### Vertical Federated Learning Parameter Space and Objective -/

section BlockParam

/-- Global concatenated parameter or feature space across `K` devices where device `k` holds
vectors in `ℝ^{d k}`, equipped with the `ℓ_2` inner product and norm via `PiLp 2`. -/
abbrev BlockParam (K : ℕ) (d : Fin K → ℕ) : Type :=
  PiLp 2 (fun k : Fin K ↦ EuclideanSpace ℝ (Fin (d k)))

variable {K : ℕ} {d : Fin K → ℕ}

/-- The squared Euclidean norm on `BlockParam K d` equals the sum of squared block norms. -/
@[simp]
theorem blockParam_norm_sq (w : BlockParam K d) :
    ‖w‖ ^ 2 = ∑ k : Fin K, ‖w k‖ ^ 2 := by
  simpa using PiLp.norm_sq_eq_of_L2 (fun k : Fin K ↦ EuclideanSpace ℝ (Fin (d k))) w

/-- The real inner product on `BlockParam K d` decomposes as the sum of block inner products. -/
@[simp]
theorem blockParam_inner_eq (w v : BlockParam K d) :
    ⟪w, v⟫_ℝ = ∑ k : Fin K, ⟪w k, v k⟫_ℝ :=
  PiLp.inner_apply w v

/-- The squared distance between two block vectors equals the sum of squared block differences. -/
theorem blockParam_sub_norm_sq (w v : BlockParam K d) :
    ‖w - v‖ ^ 2 = ∑ k : Fin K, ‖w k - v k‖ ^ 2 := by
  rw [blockParam_norm_sq]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- The real vector-space dimension of `BlockParam K d` is `∑ k, d k`. -/
theorem finrank_blockParam :
    Module.finrank ℝ (BlockParam K d) = ∑ k : Fin K, d k := by
  classical
  have hpi : Module.finrank ℝ (BlockParam K d) =
      Module.finrank ℝ (∀ k : Fin K, EuclideanSpace ℝ (Fin (d k))) :=
    (WithLp.linearEquiv 2 ℝ (∀ k : Fin K, EuclideanSpace ℝ (Fin (d k)))).finrank_eq
  rw [hpi, Module.finrank_pi_fintype]
  simp

/-- Replaces the `k`-th device block of `w` with `u`, leaving all other blocks unchanged. -/
def blockUpdate (w : BlockParam K d) (k : Fin K)
    (u : EuclideanSpace ℝ (Fin (d k))) : BlockParam K d :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp w) k u)

theorem blockUpdate_def (w : BlockParam K d) (k : Fin K)
    (u : EuclideanSpace ℝ (Fin (d k))) :
    blockUpdate w k u = WithLp.toLp 2 (Function.update (WithLp.ofLp w) k u) := by rfl

@[simp, grind =]
theorem blockUpdate_self (w : BlockParam K d) (k : Fin K)
    (u : EuclideanSpace ℝ (Fin (d k))) : blockUpdate w k u k = u := by
  simp [blockUpdate, PiLp.toLp_apply]

@[simp]
theorem blockUpdate_of_ne (w : BlockParam K d) {k m : Fin K} (hmk : m ≠ k)
    (u : EuclideanSpace ℝ (Fin (d k))) : blockUpdate w k u m = w m := by
  simp [blockUpdate, PiLp.toLp_apply, Function.update_of_ne hmk]

@[simp]
theorem blockUpdate_same (w : BlockParam K d) (k : Fin K) : blockUpdate w k (w k) = w := by
  apply PiLp.ext; intro m
  by_cases hm : m = k
  · subst hm; simp
  · simp [hm]

/-- Rewrites `blockUpdate w k u` as an additive rank-one block perturbation of `w`. -/
theorem blockUpdate_eq_add_single (w : BlockParam K d) (k : Fin K)
    (u : EuclideanSpace ℝ (Fin (d k))) :
    blockUpdate w k u = w + PiLp.single 2 k (u - w k) := by
  apply PiLp.ext; intro m
  by_cases hm : m = k
  · subst hm; simp
  · simp [hm]

/-- Continuous linear isometric embedding of the `k`-th local parameter block into
`BlockParam K d`. -/
noncomputable def blockSingleCLM (k : Fin K) :
    EuclideanSpace ℝ (Fin (d k)) →L[ℝ] BlockParam K d :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ PiLp.single 2 k u
      map_add' := fun _ _ ↦ PiLp.single_add 2 k
      map_smul' := fun c x ↦ by
        apply PiLp.ext; intro m
        by_cases hm : m = k
        · subst hm; simp
        · simp [hm] }
    1
    (fun u ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), blockParam_norm_sq]
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hm; simp [hm]
      · intro hk; exact (hk (Finset.mem_univ k)).elim)

@[simp]
theorem blockSingleCLM_apply (k : Fin K) (u : EuclideanSpace ℝ (Fin (d k))) :
    blockSingleCLM k u = PiLp.single 2 k u := by rfl

/-- The Fréchet derivative of `u ↦ blockUpdate w k u` at any local vector `u` is
`blockSingleCLM k`. -/
theorem hasFDerivAt_blockUpdate (w : BlockParam K d) (k : Fin K)
    (u : EuclideanSpace ℝ (Fin (d k))) :
    HasFDerivAt (blockUpdate w k) (blockSingleCLM k) u := by
  have heq : blockUpdate w k = fun x ↦ (w - PiLp.single 2 k (w k)) + blockSingleCLM k x := by
    funext x
    rw [blockUpdate_eq_add_single, PiLp.single_sub, blockSingleCLM_apply]
    abel_nf
  rw [heq]
  exact ((blockSingleCLM k).hasFDerivAt).const_add (w - PiLp.single 2 k (w k))

end BlockParam

section LearningModel

variable {K L : ℕ} {d : Fin K → ℕ}

/-- Sum of local intermediate prediction outputs across all `K` devices on a single sample. -/
def aggPrediction
    (g : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (w x_i : BlockParam K d) : ℝ :=
  ∑ k : Fin K, g k (w k) (x_i k)

theorem aggPrediction_def
    (g : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) → ℝ) :
    aggPrediction g = fun w x_i ↦ ∑ k : Fin K, g k (w k) (x_i k) := by rfl

@[simp, grind =]
theorem aggPrediction_apply
    (g : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (w x_i : BlockParam K d) :
    aggPrediction g w x_i = ∑ k : Fin K, g k (w k) (x_i k) := by rfl

/-- Final vertical federated prediction `σ (∑ k, g_k(w_k, x_{i,k}))` obtained by applying a
nonlinear activation `σ` to the sum of local predictions. -/
def finalPrediction (σ : ℝ → ℝ)
    (g : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (w x_i : BlockParam K d) : ℝ :=
  σ (∑ k : Fin K, g k (w k) (x_i k))

theorem finalPrediction_def (σ : ℝ → ℝ)
    (g : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) → ℝ) :
    finalPrediction σ g = fun w x_i ↦ σ (∑ k : Fin K, g k (w k) (x_i k)) := by rfl

@[simp, grind =]
theorem finalPrediction_apply (σ : ℝ → ℝ)
    (g : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (w x_i : BlockParam K d) :
    finalPrediction σ g w x_i = σ (∑ k : Fin K, g k (w k) (x_i k)) := by rfl

/-- Expresses `finalPrediction` as `σ` applied to `aggPrediction`. -/
theorem finalPrediction_eq_aggPrediction (σ : ℝ → ℝ)
    (g : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (w x_i : BlockParam K d) :
    finalPrediction σ g w x_i = σ (aggPrediction g w x_i) := by rfl

/-- Linear local predictor `g_k(w_k, x_{i,k}) = ⟨w_k, x_{i,k}⟩` on `ℝ^{d_k}`. -/
noncomputable def linearLocalPred {d_k : ℕ} (w_k x_ik : EuclideanSpace ℝ (Fin d_k)) : ℝ :=
  ⟪w_k, x_ik⟫_ℝ

theorem linearLocalPred_def {d_k : ℕ} :
    linearLocalPred (d_k := d_k) = fun w_k x_ik ↦ ⟪w_k, x_ik⟫_ℝ := by rfl

theorem linearLocalPred_apply {d_k : ℕ} (w_k x_ik : EuclideanSpace ℝ (Fin d_k)) :
    linearLocalPred w_k x_ik = ⟪w_k, x_ik⟫_ℝ := by rfl

/-- Aggregating `linearLocalPred` across all blocks recovers the global Euclidean inner product
`⟪w, x_i⟫_ℝ`. -/
theorem aggPrediction_linearLocalPred (w x_i : BlockParam K d) :
    aggPrediction (fun _ ↦ linearLocalPred) w x_i = ⟪w, x_i⟫_ℝ := by
  simp [linearLocalPred_apply]

/-- Applying `finalPrediction` to `linearLocalPred` yields `σ ⟪w, x_i⟫_ℝ`. -/
theorem finalPrediction_linearLocalPred (σ : ℝ → ℝ) (w x_i : BlockParam K d) :
    finalPrediction σ (fun _ ↦ linearLocalPred) w x_i = σ ⟪w, x_i⟫_ℝ := by
  rw [finalPrediction_eq_aggPrediction, aggPrediction_linearLocalPred]

/-- The gradient of `u ↦ linearLocalPred u x_ik` with respect to `u` at `w_k` is `x_ik`. -/
theorem hasGradientAt_linearLocalPred {d_k : ℕ} (w_k x_ik : EuclideanSpace ℝ (Fin d_k)) :
    HasGradientAt (fun u ↦ linearLocalPred u x_ik) x_ik w_k := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L_map : EuclideanSpace ℝ (Fin d_k) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ x_ik
  have hL : (fun u ↦ linearLocalPred u x_ik) = L_map := by
    funext u; simp [L_map, linearLocalPred_apply, real_inner_comm]
  rw [hL]
  exact L_map.hasFDerivAt

/-- Evaluating `gradient` on `u ↦ linearLocalPred u x_ik` returns `x_ik`. -/
@[simp]
theorem gradient_linearLocalPred {d_k : ℕ} (w_k x_ik : EuclideanSpace ℝ (Fin d_k)) :
    gradient (fun u ↦ linearLocalPred u x_ik) w_k = x_ik :=
  (hasGradientAt_linearLocalPred w_k x_ik).gradient

/-- The norm of the local gradient of `linearLocalPred` equals the local feature norm `‖x_ik‖`. -/
theorem norm_gradient_linearLocalPred {d_k : ℕ} (w_k x_ik : EuclideanSpace ℝ (Fin d_k)) :
    ‖gradient (fun u ↦ linearLocalPred u x_ik) w_k‖ = ‖x_ik‖ := by
  rw [gradient_linearLocalPred]

/-- Sample-wise composite loss `ℓ (σ (∑ k, g_k(w_k, x_{i,k})))`. -/
def sampleLoss (ℓ : ℝ → ℝ) (σ : ℝ → ℝ)
    (g : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (x_i w : BlockParam K d) : ℝ :=
  ℓ (finalPrediction σ g w x_i)

theorem sampleLoss_def (ℓ : ℝ → ℝ) (σ : ℝ → ℝ)
    (g : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (x_i : BlockParam K d) :
    sampleLoss ℓ σ g x_i = fun w ↦ ℓ (finalPrediction σ g w x_i) := by rfl

@[simp, grind =]
theorem sampleLoss_apply (ℓ : ℝ → ℝ) (σ : ℝ → ℝ)
    (g : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (x_i w : BlockParam K d) :
    sampleLoss ℓ σ g x_i w = ℓ (σ (∑ k : Fin K, g k (w k) (x_i k))) := by rfl

/-- Regularized empirical risk minimization objective
`F(w) = (1 / L) * ∑ i, f_i(w) + λ * ∑ k, r_k(w_k)`. -/
noncomputable def ermObjective (f : Fin L → BlockParam K d → ℝ)
    (r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (lam : ℝ) (w : BlockParam K d) : ℝ :=
  (1 / (L : ℝ)) * ∑ i : Fin L, f i w + lam * ∑ k : Fin K, r k (w k)

theorem ermObjective_def (f : Fin L → BlockParam K d → ℝ)
    (r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → ℝ) (lam : ℝ) :
    ermObjective f r lam =
      fun w ↦ (1 / (L : ℝ)) * ∑ i : Fin L, f i w + lam * ∑ k : Fin K, r k (w k) := by rfl

@[simp, grind =]
theorem ermObjective_apply (f : Fin L → BlockParam K d → ℝ)
    (r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (lam : ℝ) (w : BlockParam K d) :
    ermObjective f r lam w =
      (1 / (L : ℝ)) * ∑ i : Fin L, f i w + lam * ∑ k : Fin K, r k (w k) := by rfl

/-- Composite vertical FL empirical risk minimization objective where sample `i` incurs loss
`ℓ_i (σ (∑ k, g_k(w_k, x_{i,k})))`. -/
noncomputable def compositeErmObjective (ℓ : Fin L → ℝ → ℝ) (σ : ℝ → ℝ)
    (g : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (x : Fin L → BlockParam K d)
    (r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (lam : ℝ) (w : BlockParam K d) : ℝ :=
  ermObjective (fun i ↦ sampleLoss (ℓ i) σ g (x i)) r lam w

theorem compositeErmObjective_def (ℓ : Fin L → ℝ → ℝ) (σ : ℝ → ℝ)
    (g : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (x : Fin L → BlockParam K d)
    (r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → ℝ) (lam : ℝ) :
    compositeErmObjective ℓ σ g x r lam =
      ermObjective (fun i ↦ sampleLoss (ℓ i) σ g (x i)) r lam := by rfl

@[simp]
theorem compositeErmObjective_apply (ℓ : Fin L → ℝ → ℝ) (σ : ℝ → ℝ)
    (g : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (x : Fin L → BlockParam K d)
    (r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (lam : ℝ) (w : BlockParam K d) :
    compositeErmObjective ℓ σ g x r lam w =
      (1 / (L : ℝ)) * ∑ i : Fin L, ℓ i (σ (∑ k : Fin K, g k (w k) (x i k))) +
        lam * ∑ k : Fin K, r k (w k) := by rfl

/-- Auxiliary scalar chain-rule factor `G_i(s) = ℓ'(σ(s)) * σ'(s)` broadcast by the server. -/
def auxGradScalar (ℓ' : ℝ → ℝ) (σ σ' : ℝ → ℝ) (s : ℝ) : ℝ := ℓ' (σ s) * σ' s

theorem auxGradScalar_def (ℓ' : ℝ → ℝ) (σ σ' : ℝ → ℝ) :
    auxGradScalar ℓ' σ σ' = fun s ↦ ℓ' (σ s) * σ' s := by rfl

@[simp, grind =]
theorem auxGradScalar_apply (ℓ' : ℝ → ℝ) (σ σ' : ℝ → ℝ) (s : ℝ) :
    auxGradScalar ℓ' σ σ' s = ℓ' (σ s) * σ' s := by rfl

/-- Partial gradient `∇_k f(w)` of `f : BlockParam K d → ℝ` with respect to the `k`-th device
block. -/
noncomputable def partialGrad (f : BlockParam K d → ℝ) (w : BlockParam K d) (k : Fin K) :
    EuclideanSpace ℝ (Fin (d k)) :=
  gradient (fun u ↦ f (blockUpdate w k u)) (w k)

theorem partialGrad_def (f : BlockParam K d → ℝ) :
    partialGrad f = fun w k ↦ gradient (fun u ↦ f (blockUpdate w k u)) (w k) := by rfl

theorem partialGrad_apply (f : BlockParam K d → ℝ) (w : BlockParam K d) (k : Fin K) :
    partialGrad f w k = gradient (fun u ↦ f (blockUpdate w k u)) (w k) := by rfl

private theorem toDual_comp_blockSingleCLM (g : BlockParam K d) (k : Fin K) :
    (InnerProductSpace.toDual ℝ (BlockParam K d) g).comp (blockSingleCLM k) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d k))) (g k) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    blockSingleCLM_apply, blockParam_inner_eq]
  rw [Finset.sum_eq_single k]
  · simp
  · intro m _ hm; simp [hm]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- For any function `f` differentiable at `w`, the `k`-th partial gradient equals the `k`-th
block of the full gradient `gradient f w`. -/
theorem partialGrad_eq_gradient_apply {f : BlockParam K d → ℝ} {w : BlockParam K d}
    (hf : DifferentiableAt ℝ f w) (k : Fin K) :
    partialGrad f w k = (gradient f w) k := by
  have hcomp : HasFDerivAt (fun u ↦ f (blockUpdate w k u))
      ((InnerProductSpace.toDual ℝ (BlockParam K d) (gradient f w)).comp (blockSingleCLM k))
      (w k) := by
    have hf' : HasFDerivAt f (InnerProductSpace.toDual ℝ (BlockParam K d) (gradient f w))
        (blockUpdate w k (w k)) := by
      simpa using hf.hasGradientAt.hasFDerivAt
    exact hf'.comp (w k) (hasFDerivAt_blockUpdate w k (w k))
  rw [toDual_comp_blockSingleCLM, ← hasGradientAt_iff_hasFDerivAt] at hcomp
  exact hcomp.gradient

private theorem aggPrediction_blockUpdate_eq
    (g : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (w x_i : BlockParam K d) (k : Fin K) (u : EuclideanSpace ℝ (Fin (d k))) :
    aggPrediction g (blockUpdate w k u) x_i =
      (∑ m ∈ Finset.univ.erase k, g m (w m) (x_i m)) + g k u (x_i k) := by
  classical
  rw [aggPrediction_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), blockUpdate_self,
    add_comm]
  congr 1
  exact Finset.sum_congr rfl fun m hm ↦ by rw [blockUpdate_of_ne w (Finset.ne_of_mem_erase hm)]

/-- Chain rule for partial gradients of `sampleLoss`: if `ℓ` has derivative `ℓ'`, `σ` has
derivative `σ'`, and `u ↦ g_k(u, x_{i,k})` has gradient `grad_gk` at `w_k`, then
`u ↦ sampleLoss ℓ σ g x_i (blockUpdate w k u)` has gradient
`auxGradScalar ℓ' σ σ' (aggPrediction g w x_i) • grad_gk` at `w_k`. -/
theorem hasGradientAt_sampleLoss_blockUpdate
    {ℓ ℓ' σ σ' : ℝ → ℝ}
    {g : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) → ℝ}
    {x_i w : BlockParam K d} {k : Fin K} {grad_gk : EuclideanSpace ℝ (Fin (d k))}
    (hℓ : HasDerivAt ℓ (ℓ' (σ (aggPrediction g w x_i))) (σ (aggPrediction g w x_i)))
    (hσ : HasDerivAt σ (σ' (aggPrediction g w x_i)) (aggPrediction g w x_i))
    (hg : HasGradientAt (fun u ↦ g k u (x_i k)) grad_gk (w k)) :
    HasGradientAt (fun u ↦ sampleLoss ℓ σ g x_i (blockUpdate w k u))
      (auxGradScalar ℓ' σ σ' (aggPrediction g w x_i) • grad_gk) (w k) := by
  have hsum : HasFDerivAt (fun u ↦ aggPrediction g (blockUpdate w k u) x_i)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d k))) grad_gk) (w k) := by
    have hfun : (fun u ↦ aggPrediction g (blockUpdate w k u) x_i) =
        (fun u ↦ (∑ m ∈ Finset.univ.erase k, g m (w m) (x_i m)) + g k u (x_i k)) :=
      funext fun u ↦ aggPrediction_blockUpdate_eq g w x_i k u
    rw [hfun]
    exact (hg.hasFDerivAt).const_add _
  have hval : aggPrediction g (blockUpdate w k (w k)) x_i = aggPrediction g w x_i := by
    rw [blockUpdate_same]
  have hσ_sub : HasDerivAt σ (σ' (aggPrediction g w x_i))
      (aggPrediction g (blockUpdate w k (w k)) x_i) := by rwa [hval]
  have hσg := hσ_sub.comp_hasFDerivAt (w k) hsum
  have hℓ_sub : HasDerivAt ℓ (ℓ' (σ (aggPrediction g w x_i)))
      (σ (aggPrediction g (blockUpdate w k (w k)) x_i)) := by rwa [hval]
  have hcomp := hℓ_sub.comp_hasFDerivAt (w k) hσg
  rw [smul_smul] at hcomp
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : (fun u ↦ sampleLoss ℓ σ g x_i (blockUpdate w k u)) =
      (ℓ ∘ σ ∘ fun u ↦ aggPrediction g (blockUpdate w k u) x_i) := rfl
  rw [hfun, auxGradScalar_apply, map_smul]
  exact hcomp

/-- Fréchet-derivative form of the block partial-gradient chain rule for `sampleLoss`. -/
theorem hasFDerivAt_sampleLoss_blockUpdate
    {ℓ ℓ' σ σ' : ℝ → ℝ}
    {g : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) → ℝ}
    {x_i w : BlockParam K d} {k : Fin K} {grad_gk : EuclideanSpace ℝ (Fin (d k))}
    (hℓ : HasDerivAt ℓ (ℓ' (σ (aggPrediction g w x_i))) (σ (aggPrediction g w x_i)))
    (hσ : HasDerivAt σ (σ' (aggPrediction g w x_i)) (aggPrediction g w x_i))
    (hg : HasGradientAt (fun u ↦ g k u (x_i k)) grad_gk (w k)) :
    HasFDerivAt (fun u ↦ sampleLoss ℓ σ g x_i (blockUpdate w k u))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d k)))
        (auxGradScalar ℓ' σ σ' (aggPrediction g w x_i) • grad_gk)) (w k) :=
  (hasGradientAt_sampleLoss_blockUpdate hℓ hσ hg).hasFDerivAt

/-- Directional evaluation of `fderiv` for `u ↦ sampleLoss ℓ σ g x_i (blockUpdate w k u)`. -/
theorem fderiv_sampleLoss_blockUpdate_apply
    {ℓ ℓ' σ σ' : ℝ → ℝ}
    {g : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) → ℝ}
    {x_i w : BlockParam K d} {k : Fin K} {grad_gk : EuclideanSpace ℝ (Fin (d k))}
    (hℓ : HasDerivAt ℓ (ℓ' (σ (aggPrediction g w x_i))) (σ (aggPrediction g w x_i)))
    (hσ : HasDerivAt σ (σ' (aggPrediction g w x_i)) (aggPrediction g w x_i))
    (hg : HasGradientAt (fun u ↦ g k u (x_i k)) grad_gk (w k))
    (v : EuclideanSpace ℝ (Fin (d k))) :
    fderiv ℝ (fun u ↦ sampleLoss ℓ σ g x_i (blockUpdate w k u)) (w k) v =
      ⟪auxGradScalar ℓ' σ σ' (aggPrediction g w x_i) • grad_gk, v⟫_ℝ := by
  rw [(hasFDerivAt_sampleLoss_blockUpdate hℓ hσ hg).fderiv, InnerProductSpace.toDual_apply_apply]

/-- Closed-form expression for `partialGrad (sampleLoss ℓ σ g x_i) w k` via `auxGradScalar`. -/
theorem partialGrad_sampleLoss_eq
    {ℓ ℓ' σ σ' : ℝ → ℝ}
    {g : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) → ℝ}
    {x_i w : BlockParam K d} {k : Fin K} {grad_gk : EuclideanSpace ℝ (Fin (d k))}
    (hℓ : HasDerivAt ℓ (ℓ' (σ (aggPrediction g w x_i))) (σ (aggPrediction g w x_i)))
    (hσ : HasDerivAt σ (σ' (aggPrediction g w x_i)) (aggPrediction g w x_i))
    (hg : HasGradientAt (fun u ↦ g k u (x_i k)) grad_gk (w k)) :
    partialGrad (sampleLoss ℓ σ g x_i) w k =
      auxGradScalar ℓ' σ σ' (aggPrediction g w x_i) • grad_gk :=
  (hasGradientAt_sampleLoss_blockUpdate hℓ hσ hg).gradient

/-- Full block-space gradient of `sampleLoss ℓ σ g x_i` on `BlockParam K d`. -/
theorem hasGradientAt_sampleLoss
    {ℓ ℓ' σ σ' : ℝ → ℝ}
    {g : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → EuclideanSpace ℝ (Fin (d k)) → ℝ}
    {x_i w : BlockParam K d} {grad_g : ∀ k : Fin K, EuclideanSpace ℝ (Fin (d k))}
    (hℓ : HasDerivAt ℓ (ℓ' (σ (aggPrediction g w x_i))) (σ (aggPrediction g w x_i)))
    (hσ : HasDerivAt σ (σ' (aggPrediction g w x_i)) (aggPrediction g w x_i))
    (hg : ∀ k : Fin K, HasGradientAt (fun u ↦ g k u (x_i k)) (grad_g k) (w k)) :
    HasGradientAt (sampleLoss ℓ σ g x_i)
      (WithLp.toLp 2 fun k ↦
        auxGradScalar ℓ' σ σ' (aggPrediction g w x_i) • grad_g k) w := by
  have hterm : ∀ k : Fin K,
      HasFDerivAt (fun w' : BlockParam K d ↦ g k (w' k) (x_i k))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d k))) (grad_g k)).comp
          (PiLp.proj 2 (fun m : Fin K ↦ EuclideanSpace ℝ (Fin (d m))) k)) w :=
    fun k ↦ HasFDerivAt.comp (g := fun u ↦ g k u (x_i k)) (f := fun f : BlockParam K d ↦ f k)
      w (hg k).hasFDerivAt (PiLp.hasFDerivAt_apply 2 w k)
  have hsum : HasFDerivAt (fun w' : BlockParam K d ↦ aggPrediction g w' x_i)
      (∑ k : Fin K,
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d k))) (grad_g k)).comp
          (PiLp.proj 2 (fun m : Fin K ↦ EuclideanSpace ℝ (Fin (d m))) k)) w :=
    HasFDerivAt.fun_sum fun k _ ↦ hterm k
  have hdual : (∑ k : Fin K,
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d k))) (grad_g k)).comp
        (PiLp.proj 2 (fun m : Fin K ↦ EuclideanSpace ℝ (Fin (d m))) k)) =
      InnerProductSpace.toDual ℝ (BlockParam K d) (WithLp.toLp 2 grad_g) := by
    ext v; simp [blockParam_inner_eq]
  rw [hdual] at hsum
  have hσg := hσ.comp_hasFDerivAt w hsum
  have hcomp := hℓ.comp_hasFDerivAt w hσg
  rw [smul_smul] at hcomp
  have hgoal : (auxGradScalar ℓ' σ σ' (aggPrediction g w x_i)) •
      InnerProductSpace.toDual ℝ (BlockParam K d) (WithLp.toLp 2 grad_g) =
      InnerProductSpace.toDual ℝ (BlockParam K d) (WithLp.toLp 2 fun k ↦
        auxGradScalar ℓ' σ σ' (aggPrediction g w x_i) • grad_g k) := by
    rw [← map_smul]; rfl
  rw [auxGradScalar_apply] at hgoal
  rw [hgoal, ← hasGradientAt_iff_hasFDerivAt] at hcomp
  have hfun : sampleLoss ℓ σ g x_i = fun w' ↦ (ℓ ∘ σ ∘ fun x ↦ aggPrediction g x x_i) w' := rfl
  rw [hfun]
  exact hcomp

/-- Blockwise empirical risk minimization gradient whose `k`-th component is
`(1 / L) • ∑ i, partialGrad (f i) w k + λ • gradient (r k) (w k)`. -/
noncomputable def ermBlockGrad (f : Fin L → BlockParam K d → ℝ)
    (r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (lam : ℝ) (w : BlockParam K d) : BlockParam K d :=
  WithLp.toLp 2 fun k : Fin K ↦
    (1 / (L : ℝ)) • (∑ i : Fin L, partialGrad (f i) w k) + lam • gradient (r k) (w k)

theorem ermBlockGrad_def (f : Fin L → BlockParam K d → ℝ)
    (r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → ℝ) (lam : ℝ) :
    ermBlockGrad f r lam = fun w ↦ WithLp.toLp 2 fun k : Fin K ↦
      (1 / (L : ℝ)) • (∑ i : Fin L, partialGrad (f i) w k) + lam • gradient (r k) (w k) := by rfl

@[simp]
theorem ermBlockGrad_apply (f : Fin L → BlockParam K d → ℝ)
    (r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (lam : ℝ) (w : BlockParam K d) (k : Fin K) :
    ermBlockGrad f r lam w k =
      (1 / (L : ℝ)) • (∑ i : Fin L, partialGrad (f i) w k) + lam • gradient (r k) (w k) := by rfl

/-- When every sample loss `f i` is differentiable at `w` and every local regularizer `r k` is
differentiable at `w k`, `ermObjective f r lam` has gradient `ermBlockGrad f r lam w` at `w`. -/
theorem hasGradientAt_ermObjective {f : Fin L → BlockParam K d → ℝ}
    {r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → ℝ} {lam : ℝ} {w : BlockParam K d}
    (hf : ∀ i : Fin L, DifferentiableAt ℝ (f i) w)
    (hr : ∀ k : Fin K, DifferentiableAt ℝ (r k) (w k)) :
    HasGradientAt (ermObjective f r lam) (ermBlockGrad f r lam w) w := by
  have hf_sum : HasFDerivAt (fun w' : BlockParam K d ↦ (1 / (L : ℝ)) * ∑ i : Fin L, f i w')
      ((1 / (L : ℝ)) • ∑ i : Fin L, InnerProductSpace.toDual ℝ (BlockParam K d)
        (gradient (f i) w)) w :=
    (HasFDerivAt.fun_sum fun i _ ↦ (hf i).hasGradientAt.hasFDerivAt).const_mul (1 / (L : ℝ))
  have hr_sum : HasFDerivAt (fun w' : BlockParam K d ↦ lam * ∑ k : Fin K, r k (w' k))
      (lam • ∑ k : Fin K, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d k)))
        (gradient (r k) (w k))).comp
          (PiLp.proj 2 (fun m : Fin K ↦ EuclideanSpace ℝ (Fin (d m))) k)) w := by
    have hcomp : ∀ k : Fin K, HasFDerivAt (fun w' : BlockParam K d ↦ r k (w' k))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d k)))
          (gradient (r k) (w k))).comp
            (PiLp.proj 2 (fun m : Fin K ↦ EuclideanSpace ℝ (Fin (d m))) k)) w :=
      fun k ↦ (hr k).hasGradientAt.hasFDerivAt.comp w (PiLp.hasFDerivAt_apply 2 w k)
    exact (HasFDerivAt.fun_sum fun k _ ↦ hcomp k).const_mul lam
  have hobj : HasFDerivAt (ermObjective f r lam)
      (((1 / (L : ℝ)) • ∑ i : Fin L,
        InnerProductSpace.toDual ℝ (BlockParam K d) (gradient (f i) w)) +
        lam • ∑ k : Fin K, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d k)))
          (gradient (r k) (w k))).comp
            (PiLp.proj 2 (fun m : Fin K ↦ EuclideanSpace ℝ (Fin (d m))) k)) w :=
    hf_sum.fun_add hr_sum
  have hdual :
      (((1 / (L : ℝ)) • ∑ i : Fin L,
        InnerProductSpace.toDual ℝ (BlockParam K d) (gradient (f i) w)) +
        lam • ∑ k : Fin K, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d k)))
          (gradient (r k) (w k))).comp
            (PiLp.proj 2 (fun m : Fin K ↦ EuclideanSpace ℝ (Fin (d m))) k)) =
      InnerProductSpace.toDual ℝ (BlockParam K d) (ermBlockGrad f r lam w) := by
    ext v
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, blockParam_inner_eq,
      ermBlockGrad_apply]
    simp_rw [partialGrad_eq_gradient_apply (hf _) _]
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
      Finset.sum_add_distrib, Finset.mul_sum, sum_inner]
    rw [Finset.sum_comm]
  rw [hdual, ← hasGradientAt_iff_hasFDerivAt] at hobj
  exact hobj

/-- Identifies `gradient (ermObjective f r lam) w` with `ermBlockGrad f r lam w`. -/
theorem gradient_ermObjective_eq {f : Fin L → BlockParam K d → ℝ}
    {r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → ℝ} {lam : ℝ} {w : BlockParam K d}
    (hf : ∀ i : Fin L, DifferentiableAt ℝ (f i) w)
    (hr : ∀ k : Fin K, DifferentiableAt ℝ (r k) (w k)) :
    gradient (ermObjective f r lam) w = ermBlockGrad f r lam w :=
  (hasGradientAt_ermObjective hf hr).gradient

/-- One step of error-free full-batch gradient descent with learning rate `μ`. -/
noncomputable def gdStep (f : Fin L → BlockParam K d → ℝ)
    (r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (lam μ : ℝ) (w : BlockParam K d) : BlockParam K d :=
  w - μ • ermBlockGrad f r lam w

theorem gdStep_def (f : Fin L → BlockParam K d → ℝ)
    (r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → ℝ) (lam μ : ℝ) :
    gdStep f r lam μ = fun w ↦ w - μ • ermBlockGrad f r lam w := by rfl

@[simp]
theorem gdStep_apply (f : Fin L → BlockParam K d → ℝ)
    (r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (lam μ : ℝ) (w : BlockParam K d) (k : Fin K) :
    gdStep f r lam μ w k =
      w k - μ • ((1 / (L : ℝ)) • (∑ i : Fin L, partialGrad (f i) w k) +
        lam • gradient (r k) (w k)) := by rfl

/-- Under differentiability of sample losses and local regularizers, `gdStep` coincides with a
global gradient descent step `w - μ • gradient (ermObjective f r lam) w`. -/
theorem gdStep_eq_sub_gradient {f : Fin L → BlockParam K d → ℝ}
    {r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → ℝ} {lam μ : ℝ} {w : BlockParam K d}
    (hf : ∀ i : Fin L, DifferentiableAt ℝ (f i) w)
    (hr : ∀ k : Fin K, DifferentiableAt ℝ (r k) (w k)) :
    gdStep f r lam μ w = w - μ • gradient (ermObjective f r lam) w := by
  rw [gdStep_def, gradient_ermObjective_eq hf hr]

/-- Multi-round trajectory of error-free full-batch vertical FL gradient descent starting at
`w₀`. -/
noncomputable def gdTrajectory (f : Fin L → BlockParam K d → ℝ)
    (r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (lam μ : ℝ) (w₀ : BlockParam K d) : ℕ → BlockParam K d
  | 0 => w₀
  | t + 1 => gdStep f r lam μ (gdTrajectory f r lam μ w₀ t)

@[simp]
theorem gdTrajectory_zero (f : Fin L → BlockParam K d → ℝ)
    (r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (lam μ : ℝ) (w₀ : BlockParam K d) : gdTrajectory f r lam μ w₀ 0 = w₀ := by rfl

@[simp]
theorem gdTrajectory_succ (f : Fin L → BlockParam K d → ℝ)
    (r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (lam μ : ℝ) (w₀ : BlockParam K d) (t : ℕ) :
    gdTrajectory f r lam μ w₀ (t + 1) =
      gdStep f r lam μ (gdTrajectory f r lam μ w₀ t) := by rfl

/-- Blockwise recurrence for `gdTrajectory` at device `k`. -/
theorem gdTrajectory_succ_apply (f : Fin L → BlockParam K d → ℝ)
    (r : (k : Fin K) → EuclideanSpace ℝ (Fin (d k)) → ℝ)
    (lam μ : ℝ) (w₀ : BlockParam K d) (t : ℕ) (k : Fin K) :
    gdTrajectory f r lam μ w₀ (t + 1) k =
      gdTrajectory f r lam μ w₀ t k -
        μ • ((1 / (L : ℝ)) •
          (∑ i : Fin L, partialGrad (f i) (gdTrajectory f r lam μ w₀ t) k) +
          lam • gradient (r k) (gdTrajectory f r lam μ w₀ t k)) := by rfl

end LearningModel

/-! ### Positive-Diagonal Covariance Matrices -/

section PosDiag

/-- Predicate that a square matrix `Q` has strictly positive diagonal entries and zero
off-diagonal entries (`Q i i > 0` and `Q i j = 0` for `i ≠ j`). -/
def IsPosDiag {ι R : Type*} [Zero R] [LT R] (Q : Matrix ι ι R) : Prop :=
  (∀ i, 0 < Q i i) ∧ ∀ i j, i ≠ j → Q i j = 0

theorem isPosDiag_def {ι R : Type*} [Zero R] [LT R] :
    IsPosDiag (ι := ι) (R := R) = fun Q ↦ (∀ i, 0 < Q i i) ∧ ∀ i j, i ≠ j → Q i j = 0 := by rfl

theorem isPosDiag_iff {ι R : Type*} [Zero R] [LT R] (Q : Matrix ι ι R) :
    IsPosDiag Q ↔ (∀ i, 0 < Q i i) ∧ ∀ i j, i ≠ j → Q i j = 0 := by rfl

namespace IsPosDiag

/-- Diagonal entries of a positive-diagonal matrix are strictly positive. -/
theorem diag_pos {ι R : Type*} [Zero R] [LT R]
    {Q : Matrix ι ι R} (hQ : IsPosDiag Q) (i : ι) : 0 < Q i i := by exact hQ.1 i

/-- Off-diagonal entries of a positive-diagonal matrix vanish. -/
theorem offDiag_eq_zero {ι R : Type*} [Zero R] [LT R]
    {Q : Matrix ι ι R} (hQ : IsPosDiag Q) {i j : ι} (hij : i ≠ j) : Q i j = 0 := by
  exact hQ.2 i j hij

/-- Every positive-diagonal matrix equals `Matrix.diagonal` of its diagonal entries. -/
theorem eq_diagonal {ι R : Type*} [DecidableEq ι] [Zero R] [LT R]
    {Q : Matrix ι ι R} (hQ : IsPosDiag Q) : Q = Matrix.diagonal (fun i ↦ Q i i) := by
  ext i j; by_cases hij : i = j <;> simp [hij, hQ.offDiag_eq_zero]

/-- A positive-diagonal matrix over a star-ordered ring is Hermitian. -/
theorem isHermitian {ι R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] {Q : Matrix ι ι R} (hQ : IsPosDiag Q) : Q.IsHermitian := by
  classical
  rw [hQ.eq_diagonal]
  exact Matrix.isHermitian_diagonal_of_self_adjoint _
    (funext fun i ↦ IsSelfAdjoint.of_nonneg (hQ.diag_pos i).le)

/-- A positive-diagonal matrix over a domain star-ordered ring is positive definite. -/
theorem posDef {ι R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [NoZeroDivisors R] {Q : Matrix ι ι R} (hQ : IsPosDiag Q) : Q.PosDef := by
  classical
  rw [hQ.eq_diagonal]; exact Matrix.PosDef.diagonal hQ.1

/-- A positive-diagonal matrix over a domain star-ordered ring is positive semidefinite. -/
theorem posSemidef {ι R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [NoZeroDivisors R] {Q : Matrix ι ι R} (hQ : IsPosDiag Q) :
    Q.PosSemidef := hQ.posDef.posSemidef

/-- The determinant of a positive-diagonal matrix equals the product of its diagonal entries. -/
theorem det_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [LT R]
    {Q : Matrix ι ι R} (hQ : IsPosDiag Q) : Q.det = ∏ i : ι, Q i i := by
  rw [hQ.eq_diagonal, Matrix.det_diagonal]; simp

/-- The determinant of a positive-diagonal matrix is strictly positive. -/
theorem det_pos {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [IsOrderedRing R] [PosMulReflectLT R]
    [NoZeroDivisors R] [Nontrivial R] {Q : Matrix ι ι R} (hQ : IsPosDiag Q) : 0 < Q.det :=
  hQ.posDef.det_pos

/-- The trace of a positive-diagonal matrix equals the sum of its diagonal entries. -/
theorem trace_eq {ι R : Type*} [Fintype ι] [AddCommMonoid R] [LT R]
    {Q : Matrix ι ι R} (hQ : IsPosDiag Q) : Q.trace = ∑ i : ι, Q i i := by
  classical
  rw [hQ.eq_diagonal, Matrix.trace_diagonal]; simp

/-- A block-diagonal family of positive-diagonal matrices is positive-diagonal. -/
theorem blockDiagonal {M N : ℕ} {R : Type*} [Zero R] [LT R]
    {Q : Fin N → Matrix (Fin M) (Fin M) R} (hQ : ∀ n, IsPosDiag (Q n)) :
    IsPosDiag (Matrix.blockDiagonal Q) := by
  refine ⟨fun ⟨m, n⟩ ↦ ?_, fun ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ hne ↦ ?_⟩
  · simpa [Matrix.blockDiagonal_apply] using (hQ n).diag_pos m
  · rw [Matrix.blockDiagonal_apply]
    split_ifs with hn
    · subst hn; exact (hQ n₁).offDiag_eq_zero (fun hm ↦ hne (Prod.ext hm rfl))
    · rfl

end IsPosDiag

/-- `Matrix.diagonal d` is positive-diagonal if and only if every entry `d i` is positive. -/
@[simp, grind =]
theorem isPosDiag_diagonal_iff {ι R : Type*} [DecidableEq ι] [Zero R] [LT R] (d : ι → R) :
    IsPosDiag (Matrix.diagonal d) ↔ ∀ i, 0 < d i := by
  refine ⟨fun h i ↦ by simpa using h.diag_pos i, fun hd ↦ ⟨fun i ↦ by simpa using hd i, ?_⟩⟩
  intro i j hij; simp [hij]

/-- Characterizes `IsPosDiag Q` as `Q = Matrix.diagonal (fun i ↦ Q i i)` with positive diagonal. -/
theorem isPosDiag_iff_eq_diagonal {ι R : Type*} [DecidableEq ι] [Zero R] [LT R]
    (Q : Matrix ι ι R) :
    IsPosDiag Q ↔ Q = Matrix.diagonal (fun i ↦ Q i i) ∧ ∀ i, 0 < Q i i := by
  exact ⟨fun h ↦ ⟨h.eq_diagonal, h.1⟩, fun ⟨hq, hd⟩ ↦ by
    rw [hq]; simpa using (isPosDiag_diagonal_iff (fun i ↦ Q i i)).mpr hd⟩

/-- `Matrix.blockDiagonal Q` is positive-diagonal if and only if every block `Q n` is
positive-diagonal. -/
theorem isPosDiag_blockDiagonal_iff {M N : ℕ} {R : Type*} [Zero R] [LT R]
    (Q : Fin N → Matrix (Fin M) (Fin M) R) :
    IsPosDiag (Matrix.blockDiagonal Q) ↔ ∀ n, IsPosDiag (Q n) := by
  refine ⟨fun h n ↦ ⟨fun m ↦ ?_, fun m₁ m₂ hm ↦ ?_⟩, IsPosDiag.blockDiagonal⟩
  · simpa [Matrix.blockDiagonal_apply] using h.diag_pos (m, n)
  · have hne : (m₁, n) ≠ (m₂, n) := fun hmn ↦ hm (congrArg Prod.fst hmn)
    simpa [Matrix.blockDiagonal_apply] using h.offDiag_eq_zero hne

/-- Complex-order characterization of `IsPosDiag` via positive real parts and zero imaginary parts
on the diagonal. -/
theorem isPosDiag_complex_iff {ι : Type*} (Q : Matrix ι ι ℂ) :
    (open ComplexOrder in IsPosDiag Q) ↔
      (∀ i, 0 < (Q i i).re ∧ (Q i i).im = 0) ∧ ∀ i j, i ≠ j → Q i j = 0 := by
  open ComplexOrder in simp [isPosDiag_iff, Complex.pos_iff, eq_comm]

/-- A real diagonal matrix coerced to `ℂ` is positive-diagonal if and only if its entries are
positive. -/
theorem isPosDiag_diagonal_ofReal_iff {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    (open ComplexOrder in IsPosDiag (Matrix.diagonal fun i ↦ (d i : ℂ))) ↔ ∀ i, 0 < d i := by
  open ComplexOrder in simp

/-- A real diagonal matrix with positive entries coerced to `ℂ` is positive definite. -/
theorem diagonal_ofReal_posDef {ι : Type*} [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    open ComplexOrder in (Matrix.diagonal fun i ↦ (d i : ℂ)).PosDef := by
  open ComplexOrder in exact ((isPosDiag_diagonal_ofReal_iff d).mpr hd).posDef

/-- A real diagonal matrix with nonnegative entries coerced to `ℂ` is positive semidefinite. -/
theorem diagonal_ofReal_posSemidef {ι : Type*} [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) :
    open ComplexOrder in (Matrix.diagonal fun i ↦ (d i : ℂ)).PosSemidef := by
  open ComplexOrder in exact Matrix.PosSemidef.diagonal fun i ↦ Complex.zero_le_real.mpr (hd i)

/-- For a complex positive-diagonal matrix `Q`, `Q.det.re` equals `∏ i, (Q i i).re`. -/
theorem IsPosDiag.complex_det_re {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℂ}
    (hQ : open ComplexOrder in IsPosDiag Q) : Q.det.re = ∏ i : ι, (Q i i).re := by
  open ComplexOrder in
  rw [hQ.det_eq]
  have him : ∀ i : ι, Q i i = ((Q i i).re : ℂ) := fun i ↦
    Complex.ext rfl (Complex.pos_iff.mp (hQ.diag_pos i)).2.symm
  conv_lhs =>
    arg 1
    rw [Finset.prod_congr rfl fun i _ ↦ him i]
  norm_cast

/-- For a complex positive-diagonal matrix `Q`, `Q.trace.re` equals `∑ i, (Q i i).re`. -/
theorem IsPosDiag.complex_trace_re {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℂ}
    (hQ : open ComplexOrder in IsPosDiag Q) : Q.trace.re = ∑ i : ι, (Q i i).re := by
  open ComplexOrder in
  rw [hQ.trace_eq, Complex.re_sum]

end PosDiag

end Papers.arxiv_2305_06279
