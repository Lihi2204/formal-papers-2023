module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil-Vasileios Vlatakis-Gkaragkounis,
   Angeliki Giannou, Yudong Chen, Qiaomin Xie, "Stochastic Methods in Variational Inequalities:
   Ergodicity, Bias and Refinements", arXiv:2306.16502 (v1), https://arxiv.org/abs/2306.16502v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2306_16502.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Ray Taylor Expansions, Canonical 2- and 3-Tensors, and Covariance Tensor API

Reusable Taylor remainder bounds along rays in real normed spaces, canonical second- and
third-order tensor spaces `Tensor2 d` and `Tensor3 d` on `EuclideanSpace ℝ (Fin d)` with mode-wise
operator actions and multilinear evaluations, finite-dimensional coercive linear operator inverses,
and smoothness and Bochner-integral identities for the noise covariance tensor `covTensor`,
formalized under standard Lean axioms.

## Source correspondence

Supports the fourth-order Taylor expansion, discrete Lyapunov equation, and covariance-tensor
regularity estimates used in the SGDA bias expansion of `arXiv:2306.16502v1` (`Body/Extra.tex`
`\label{asm:fourth_noise}`; `Appendix/App-extrapolation.tex`).

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2306_16502

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

/-! ### 1. 1D Taylor Expansions Along Rays -/
section RayTaylor
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Along any affine ray `s ↦ x₀ + s • y`, the `k`-th scalar derivative of `f (x₀ + s • y)`
equals the `k`-th iterated Fréchet derivative of `f` evaluated on `(y, …, y)`. -/
theorem iteratedDeriv_lineMap {f : E → F} {m k : ℕ} (hf : ContDiff ℝ m f) (hk : k ≤ m)
    (x₀ y : E) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ f (x₀ + s • y)) t =
      iteratedFDeriv ℝ k f (x₀ + t • y) (fun _ ↦ y) := by
  induction k generalizing t with
  | zero => simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ k ih =>
    have hfun : iteratedDeriv k (fun s : ℝ ↦ f (x₀ + s • y)) =
        fun s : ℝ ↦ iteratedFDeriv ℝ k f (x₀ + s • y) (fun _ ↦ y) :=
      funext (ih (Nat.le_of_succ_le hk))
    rw [iteratedDeriv_succ, hfun]
    have hlt : (k : WithTop ℕ∞) < m := by exact_mod_cast hk
    have hdiff_iter : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) (x₀ + t • y) :=
      (hf.differentiable_iteratedFDeriv hlt).differentiableAt
    have hray : HasDerivAt (fun s : ℝ ↦ x₀ + s • y) y t := by
      simpa using ((hasDerivAt_id t).smul_const y).const_add x₀
    let evalY : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F →L[ℝ] F :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) F (fun _ ↦ y)
    have hcomp : HasDerivAt
        (fun s : ℝ ↦ evalY (iteratedFDeriv ℝ k f (x₀ + s • y)))
        (evalY (fderiv ℝ (iteratedFDeriv ℝ k f) (x₀ + t • y) y)) t :=
      evalY.hasFDerivAt.comp_hasDerivAt t (hdiff_iter.hasFDerivAt.comp_hasDerivAt t hray)
    have htail : Fin.tail (fun _ : Fin (k + 1) ↦ y) = (fun _ : Fin k ↦ y) := rfl
    simpa [evalY, iteratedFDeriv_succ_apply_left, htail] using hcomp.deriv

/-- General `n`-th order Taylor remainder bound along `[0, 1]` from `x₀` to `x₀ + y` for a
`C^{n + 1}` map with globally bounded `(n + 1)`-th Fréchet derivative. -/
theorem taylor_order_norm_le {f : E → F} {n : ℕ} {B : ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f)
    (hB : ∀ z, ‖iteratedFDeriv ℝ (n + 1) f z‖ ≤ B) (x₀ y : E) :
    ‖f (x₀ + y) - ∑ k ∈ Finset.range (n + 1),
      ((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f x₀ (fun _ ↦ y))‖ ≤
      (B / (n.factorial : ℝ)) * ‖y‖ ^ (n + 1) := by
  let g : ℝ → F := fun s ↦ f (x₀ + s • y)
  have hg : ContDiff ℝ (n + 1 : ℕ) g :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (n + 1) g (Icc 0 1) s‖ ≤ B * ‖y‖ ^ (n + 1) := by
    intro s hs
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hg.contDiffAt hs,
      iteratedDeriv_lineMap hf le_rfl x₀ y s]
    calc
      ‖iteratedFDeriv ℝ (n + 1) f (x₀ + s • y) (fun _ ↦ y)‖
          ≤ ‖iteratedFDeriv ℝ (n + 1) f (x₀ + s • y)‖ * ∏ _i : Fin (n + 1), ‖y‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ (n + 1) f (x₀ + s • y)‖ * ‖y‖ ^ (n + 1) := by simp
      _ ≤ B * ‖y‖ ^ (n + 1) := mul_le_mul_of_nonneg_right (hB _) (by positivity)
  have htaylor := taylor_mean_remainder_bound (a := (0 : ℝ)) (b := 1) (x := 1)
    (n := n) (C := B * ‖y‖ ^ (n + 1)) hg.contDiffOn ⟨zero_le_one, le_rfl⟩ hbound
  have hpoly : taylorWithinEval g n (Icc 0 1) 0 1 =
      ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f x₀ (fun _ ↦ y)) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n + 1 := Nat.le_of_lt_succ (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hg.contDiffAt.of_le (by exact_mod_cast hkn)) ⟨le_rfl, zero_le_one⟩,
      iteratedDeriv_lineMap hf hkn x₀ y 0]
    simp
  have hg1 : g 1 = f (x₀ + y) := by simp [g]
  rw [hg1, hpoly] at htaylor
  simpa [div_mul_eq_mul_div] using htaylor

/-- First-order Taylor remainder bound for a `C²` map with globally bounded second derivative. -/
theorem taylor_order1_norm_le {f : E → F} {B2 : ℝ} (hf : ContDiff ℝ 2 f)
    (hB2 : ∀ z, ‖iteratedFDeriv ℝ 2 f z‖ ≤ B2) (x₀ y : E) :
    ‖f (x₀ + y) - (f x₀ + fderiv ℝ f x₀ y)‖ ≤ B2 * ‖y‖ ^ 2 := by
  have h := taylor_order_norm_le (n := 1) (B := B2) (by exact_mod_cast hf) hB2 x₀ y
  simpa [Finset.sum_range_succ, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply] using h

/-- Second-order Taylor remainder bound for a `C³` map with globally bounded third derivative. -/
theorem taylor_order2_norm_le {f : E → F} {B3 : ℝ} (hf : ContDiff ℝ 3 f)
    (hB3 : ∀ z, ‖iteratedFDeriv ℝ 3 f z‖ ≤ B3) (x₀ y : E) :
    ‖f (x₀ + y) - (f x₀ + fderiv ℝ f x₀ y +
      (1 / 2 : ℝ) • iteratedFDeriv ℝ 2 f x₀ (fun _ ↦ y))‖ ≤ (B3 / 2) * ‖y‖ ^ 3 := by
  have h := taylor_order_norm_le (n := 2) (B := B3) (by exact_mod_cast hf) hB3 x₀ y
  simpa [Finset.sum_range_succ, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply,
    Nat.factorial, one_div] using h

/-- Third-order Taylor remainder bound for a `C⁴` map with globally bounded fourth derivative. -/
theorem taylor_order3_norm_le {f : E → F} {B4 : ℝ} (hf : ContDiff ℝ 4 f)
    (hB4 : ∀ z, ‖iteratedFDeriv ℝ 4 f z‖ ≤ B4) (x₀ y : E) :
    ‖f (x₀ + y) - (f x₀ + fderiv ℝ f x₀ y +
      (1 / 2 : ℝ) • iteratedFDeriv ℝ 2 f x₀ (fun _ ↦ y) +
      (1 / 6 : ℝ) • iteratedFDeriv ℝ 3 f x₀ (fun _ ↦ y))‖ ≤ (B4 / 6) * ‖y‖ ^ 4 := by
  have h := taylor_order_norm_le (n := 3) (B := B4) (by exact_mod_cast hf) hB4 x₀ y
  have hfact : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  simpa [Finset.sum_range_succ, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply,
    Nat.factorial, one_div, hfact] using h

end RayTaylor

/-! ### 2. Canonical 2- and 3-Tensors on `EuclideanSpace ℝ (Fin d)` -/
section Tensors
variable {d : ℕ}

/-- Canonical Euclidean space of second-order tensors on `ℝ^d` indexed by `Fin d × Fin d`. -/
abbrev Tensor2 (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d)

/-- Canonical Euclidean space of third-order tensors on `ℝ^d` indexed by
`Fin d × Fin d × Fin d`. -/
abbrev Tensor3 (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d × Fin d)

/-- Outer product `u ⊗ v` in `Tensor2 d`. -/
def tensor2 (u v : EuclideanSpace ℝ (Fin d)) : Tensor2 d :=
  WithLp.toLp 2 fun p ↦ u p.1 * v p.2

theorem tensor2_def (u v : EuclideanSpace ℝ (Fin d)) :
    tensor2 u v = WithLp.toLp 2 fun p ↦ u p.1 * v p.2 := by rfl
@[simp]
theorem tensor2_apply (u v : EuclideanSpace ℝ (Fin d)) (p : Fin d × Fin d) :
    tensor2 u v p = u p.1 * v p.2 := by rfl
theorem tensor2_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin d)) :
    tensor2 (u₁ + u₂) v = tensor2 u₁ v + tensor2 u₂ v := by ext p; simp [add_mul]
theorem tensor2_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    tensor2 u (v₁ + v₂) = tensor2 u v₁ + tensor2 u v₂ := by ext p; simp [mul_add]
theorem tensor2_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin d)) :
    tensor2 (u₁ - u₂) v = tensor2 u₁ v - tensor2 u₂ v := by ext p; simp [sub_mul]
theorem tensor2_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    tensor2 u (v₁ - v₂) = tensor2 u v₁ - tensor2 u v₂ := by ext p; simp [mul_sub]
theorem tensor2_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    tensor2 (c • u) v = c • tensor2 u v := by ext p; simp [mul_assoc]
theorem tensor2_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    tensor2 u (c • v) = c • tensor2 u v := by ext p; simp [mul_left_comm]

/-- Frobenius (Hilbert–Schmidt) norm of a rank-one 2-tensor: `‖u ⊗ v‖ = ‖u‖ * ‖v‖`. -/
theorem norm_tensor2 (u v : EuclideanSpace ℝ (Fin d)) : ‖tensor2 u v‖ = ‖u‖ * ‖v‖ := by
  have hsq : ‖tensor2 u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_pow]
  nlinarith [norm_nonneg (tensor2 u v), mul_nonneg (norm_nonneg u) (norm_nonneg v), hsq]

/-- Joint continuity of the outer product `(u, v) ↦ tensor2 u v`. -/
theorem continuous_tensor2 :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      tensor2 p.1 p.2) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ tensor2 p.1 p.2) =
      (WithLp.equiv 2 (Fin d × Fin d → ℝ)).symm ∘ fun p q ↦ p.1 q.1 * p.2 q.2 from rfl]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun q ↦ ?_)
  exact ((PiLp.continuous_apply 2 _ q.1).comp continuous_fst).mul
    ((PiLp.continuous_apply 2 _ q.2).comp continuous_snd)

/-- Outer product `u ⊗ v ⊗ w` in `Tensor3 d`. -/
def tensor3 (u v w : EuclideanSpace ℝ (Fin d)) : Tensor3 d :=
  WithLp.toLp 2 fun p ↦ u p.1 * v p.2.1 * w p.2.2

theorem tensor3_def (u v w : EuclideanSpace ℝ (Fin d)) :
    tensor3 u v w = WithLp.toLp 2 fun p ↦ u p.1 * v p.2.1 * w p.2.2 := by rfl
@[simp]
theorem tensor3_apply (u v w : EuclideanSpace ℝ (Fin d)) (p : Fin d × Fin d × Fin d) :
    tensor3 u v w p = u p.1 * v p.2.1 * w p.2.2 := by rfl
theorem tensor3_add_left (u₁ u₂ v w : EuclideanSpace ℝ (Fin d)) :
    tensor3 (u₁ + u₂) v w = tensor3 u₁ v w + tensor3 u₂ v w := by ext p; simp; ring
theorem tensor3_add_mid (u v₁ v₂ w : EuclideanSpace ℝ (Fin d)) :
    tensor3 u (v₁ + v₂) w = tensor3 u v₁ w + tensor3 u v₂ w := by ext p; simp; ring
theorem tensor3_add_right (u v w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    tensor3 u v (w₁ + w₂) = tensor3 u v w₁ + tensor3 u v w₂ := by ext p; simp; ring
theorem tensor3_sub_left (u₁ u₂ v w : EuclideanSpace ℝ (Fin d)) :
    tensor3 (u₁ - u₂) v w = tensor3 u₁ v w - tensor3 u₂ v w := by ext p; simp; ring
theorem tensor3_sub_mid (u v₁ v₂ w : EuclideanSpace ℝ (Fin d)) :
    tensor3 u (v₁ - v₂) w = tensor3 u v₁ w - tensor3 u v₂ w := by ext p; simp; ring
theorem tensor3_sub_right (u v w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    tensor3 u v (w₁ - w₂) = tensor3 u v w₁ - tensor3 u v w₂ := by ext p; simp; ring
theorem tensor3_smul_left (c : ℝ) (u v w : EuclideanSpace ℝ (Fin d)) :
    tensor3 (c • u) v w = c • tensor3 u v w := by ext p; simp; ring
theorem tensor3_smul_mid (c : ℝ) (u v w : EuclideanSpace ℝ (Fin d)) :
    tensor3 u (c • v) w = c • tensor3 u v w := by ext p; simp; ring
theorem tensor3_smul_right (c : ℝ) (u v w : EuclideanSpace ℝ (Fin d)) :
    tensor3 u v (c • w) = c • tensor3 u v w := by ext p; simp; ring

/-- Euclidean norm of a rank-one 3-tensor: `‖u ⊗ v ⊗ w‖ = ‖u‖ * ‖v‖ * ‖w‖`. -/
theorem norm_tensor3 (u v w : EuclideanSpace ℝ (Fin d)) :
    ‖tensor3 u v w‖ = ‖u‖ * ‖v‖ * ‖w‖ := by
  have hsq : ‖tensor3 u v w‖ ^ 2 = (‖u‖ * ‖v‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc
      ∑ p : Fin d × Fin d × Fin d, ‖tensor3 u v w p‖ ^ 2
          = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ‖u i‖ ^ 2 * ‖v j‖ ^ 2 * ‖w k‖ ^ 2 := by
            rw [Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type, tensor3_apply, norm_mul, mul_pow]
      _ = ∑ i : Fin d, (∑ j : Fin d, ‖u i‖ ^ 2 * ‖v j‖ ^ 2) * ∑ k : Fin d, ‖w k‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul_sum _ _ _ _).symm
      _ = (∑ i : Fin d, ∑ j : Fin d, ‖u i‖ ^ 2 * ‖v j‖ ^ 2) * ∑ k : Fin d, ‖w k‖ ^ 2 :=
            (Finset.sum_mul _ _ _).symm
      _ = (∑ i : Fin d, ‖u i‖ ^ 2) * (∑ j : Fin d, ‖v j‖ ^ 2) * ∑ k : Fin d, ‖w k‖ ^ 2 := by
            congr 1
            exact (Finset.sum_mul_sum _ _ _ _).symm
  have hnn : 0 ≤ ‖u‖ * ‖v‖ * ‖w‖ := by positivity
  nlinarith [norm_nonneg (tensor3 u v w), hnn, hsq]

/-- Joint continuity of the outer product `(u, v, w) ↦ tensor3 u v w`. -/
theorem continuous_tensor3 :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) ↦ tensor3 p.1 p.2.1 p.2.2) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) ↦ tensor3 p.1 p.2.1 p.2.2) =
      (WithLp.equiv 2 (Fin d × Fin d × Fin d → ℝ)).symm ∘
        fun p q ↦ p.1 q.1 * p.2.1 q.2.1 * p.2.2 q.2.2 from rfl]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun q ↦ ?_)
  exact (((PiLp.continuous_apply 2 _ q.1).comp continuous_fst).mul
    ((PiLp.continuous_apply 2 _ q.2.1).comp (continuous_fst.comp continuous_snd))).mul
    ((PiLp.continuous_apply 2 _ q.2.2).comp (continuous_snd.comp continuous_snd))

private def sliceOp {ι κ : Type*} [Fintype ι] (e : ι ≃ Fin d × κ)
    (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ WithLp.toLp 2 fun p ↦
        M (WithLp.toLp 2 fun a ↦ A (e.symm (a, (e p).2))) (e p).1
      map_add' := fun A B ↦ by
        ext p
        have hs : (WithLp.toLp 2 fun a ↦ (A + B) (e.symm (a, (e p).2))) =
            (WithLp.toLp 2 fun a ↦ A (e.symm (a, (e p).2))) +
              (WithLp.toLp 2 fun a ↦ B (e.symm (a, (e p).2))) := by ext a; rfl
        change M (WithLp.toLp 2 fun a ↦ (A + B) (e.symm (a, (e p).2))) (e p).1 = _
        rw [hs, map_add]; rfl
      map_smul' := fun c A ↦ by
        ext p
        have hs : (WithLp.toLp 2 fun a ↦ (c • A) (e.symm (a, (e p).2))) =
            c • (WithLp.toLp 2 fun a ↦ A (e.symm (a, (e p).2))) := by ext a; rfl
        change M (WithLp.toLp 2 fun a ↦ (c • A) (e.symm (a, (e p).2))) (e p).1 = _
        rw [hs, map_smul]; rfl }

private lemma sliceOp_apply {ι κ : Type*} [Fintype ι] (e : ι ≃ Fin d × κ)
    (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ ι) (p : ι) :
    sliceOp e M A p = M (WithLp.toLp 2 fun a ↦ A (e.symm (a, (e p).2))) (e p).1 := rfl

private lemma norm_sliceOp_le {ι κ : Type*} [Fintype ι] [Finite κ] (e : ι ≃ Fin d × κ)
    (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ ι) : ‖sliceOp e M A‖ ≤ ‖M‖ * ‖A‖ := by
  have : Fintype κ := Fintype.ofFinite κ
  have hsq : ‖sliceOp e M A‖ ^ 2 ≤ (‖M‖ * ‖A‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc
      ∑ p : ι, ‖sliceOp e M A p‖ ^ 2
          = ∑ q : Fin d × κ, ‖sliceOp e M A (e.symm q)‖ ^ 2 :=
            (e.symm.sum_comp (fun p ↦ ‖sliceOp e M A p‖ ^ 2)).symm
      _ = ∑ k : κ, ∑ a : Fin d, ‖sliceOp e M A (e.symm (a, k))‖ ^ 2 :=
            Fintype.sum_prod_type_right _
      _ ≤ ∑ k : κ, ‖M‖ ^ 2 * ∑ a : Fin d, ‖A (e.symm (a, k))‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            let s : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun a ↦ A (e.symm (a, k))
            have h1 : ∑ a : Fin d, ‖sliceOp e M A (e.symm (a, k))‖ ^ 2 = ‖M s‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [sliceOp_apply, Equiv.apply_symm_apply]
            have h2 : ∑ a : Fin d, ‖A (e.symm (a, k))‖ ^ 2 = ‖s‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
            rw [h1, h2, ← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm s) 2
      _ = ‖M‖ ^ 2 * ∑ q : Fin d × κ, ‖A (e.symm q)‖ ^ 2 := by
            rw [← Finset.mul_sum, Fintype.sum_prod_type_right]
      _ = ‖M‖ ^ 2 * ∑ p : ι, ‖A p‖ ^ 2 := by rw [e.symm.sum_comp (fun p ↦ ‖A p‖ ^ 2)]
  nlinarith [norm_nonneg (sliceOp e M A), mul_nonneg (norm_nonneg M) (norm_nonneg A), hsq]

private lemma coercive_sliceOp {ι κ : Type*} [Fintype ι] [Finite κ] (e : ι ≃ Fin d × κ)
    {M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hM : ∀ v, c * ‖v‖ ^ 2 ≤ inner ℝ (M v) v) (A : EuclideanSpace ℝ ι) :
    c * ‖A‖ ^ 2 ≤ inner ℝ (sliceOp e M A) A := by
  have : Fintype κ := Fintype.ofFinite κ
  rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
  calc
    c * ∑ p : ι, ‖A p‖ ^ 2
        = c * ∑ q : Fin d × κ, ‖A (e.symm q)‖ ^ 2 := by
          rw [e.symm.sum_comp (fun p ↦ ‖A p‖ ^ 2)]
    _ = ∑ k : κ, c * ∑ a : Fin d, ‖A (e.symm (a, k))‖ ^ 2 := by
          rw [Fintype.sum_prod_type_right, Finset.mul_sum]
    _ ≤ ∑ k : κ, ∑ a : Fin d, inner ℝ (sliceOp e M A (e.symm (a, k))) (A (e.symm (a, k))) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          let s : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun a ↦ A (e.symm (a, k))
          have h1 : ∑ a : Fin d, ‖A (e.symm (a, k))‖ ^ 2 = ‖s‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
          have h2 : ∑ a : Fin d, inner ℝ (sliceOp e M A (e.symm (a, k))) (A (e.symm (a, k))) =
              inner ℝ (M s) s := by
            rw [PiLp.inner_apply]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [sliceOp_apply, Equiv.apply_symm_apply]
          rw [h1, h2]
          exact hM s
    _ = ∑ q : Fin d × κ, inner ℝ (sliceOp e M A (e.symm q)) (A (e.symm q)) := by
          rw [Fintype.sum_prod_type_right]
    _ = ∑ p : ι, inner ℝ (sliceOp e M A p) (A p) :=
          e.symm.sum_comp (fun p ↦ inner ℝ (sliceOp e M A p) (A p))

private def mode2Equiv (d : ℕ) : (Fin d × Fin d × Fin d) ≃ Fin d × (Fin d × Fin d) where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun q := (q.2.1, q.1, q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def mode3Equiv (d : ℕ) : (Fin d × Fin d × Fin d) ≃ Fin d × (Fin d × Fin d) where
  toFun p := (p.2.2, p.1, p.2.1)
  invFun q := (q.2.1, q.2.2, q.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Action of a linear operator `M` on the first index slice of a 2-tensor `A`. -/
def leftMap2 (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Tensor2 d →L[ℝ] Tensor2 d := sliceOp (Equiv.refl (Fin d × Fin d)) M

@[simp]
theorem leftMap2_apply (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (A : Tensor2 d) (p : Fin d × Fin d) :
    leftMap2 M A p = M (WithLp.toLp 2 fun a ↦ A (a, p.2)) p.1 := by rfl

/-- Action of a linear operator `M` on the second index slice of a 2-tensor `A`. -/
def rightMap2 (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Tensor2 d →L[ℝ] Tensor2 d := sliceOp (Equiv.prodComm (Fin d) (Fin d)) M

@[simp]
theorem rightMap2_apply (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (A : Tensor2 d) (p : Fin d × Fin d) :
    rightMap2 M A p = M (WithLp.toLp 2 fun b ↦ A (p.1, b)) p.2 := by rfl

/-- Simultaneous action `M ⊗ M` on `Tensor2 d`, defined as `leftMap2 M ∘L rightMap2 M`. -/
def mapTensor2 (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Tensor2 d →L[ℝ] Tensor2 d := leftMap2 M ∘L rightMap2 M

theorem mapTensor2_def (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    mapTensor2 M = leftMap2 M ∘L rightMap2 M := by rfl
@[simp]
theorem mapTensor2_apply (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (A : Tensor2 d) : mapTensor2 M A = leftMap2 M (rightMap2 M A) := by rfl

/-- `leftMap2 M` acts on rank-one tensors by `M` in the first factor. -/
theorem leftMap2_tensor2 (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) : leftMap2 M (tensor2 u v) = tensor2 (M u) v := by
  ext p
  have hs : (WithLp.toLp 2 fun a ↦ tensor2 u v (a, p.2)) = v p.2 • u := by ext a; simp [mul_comm]
  rw [leftMap2_apply, hs]; simp [mul_comm]

/-- `rightMap2 M` acts on rank-one tensors by `M` in the second factor. -/
theorem rightMap2_tensor2 (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) : rightMap2 M (tensor2 u v) = tensor2 u (M v) := by
  ext p
  have hs : (WithLp.toLp 2 fun b ↦ tensor2 u v (p.1, b)) = u p.1 • v := by ext b; simp
  rw [rightMap2_apply, hs]; simp

/-- `mapTensor2 M` sends `u ⊗ v` to `(M u) ⊗ (M v)`. -/
theorem mapTensor2_tensor2 (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) : mapTensor2 M (tensor2 u v) = tensor2 (M u) (M v) := by
  rw [mapTensor2_apply, rightMap2_tensor2, leftMap2_tensor2]

/-- Operator-norm bound `‖leftMap2 M A‖ ≤ ‖M‖ * ‖A‖`. -/
theorem norm_leftMap2_le (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (A : Tensor2 d) : ‖leftMap2 M A‖ ≤ ‖M‖ * ‖A‖ :=
  norm_sliceOp_le (Equiv.refl (Fin d × Fin d)) M A

/-- Operator-norm bound `‖rightMap2 M A‖ ≤ ‖M‖ * ‖A‖`. -/
theorem norm_rightMap2_le (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (A : Tensor2 d) : ‖rightMap2 M A‖ ≤ ‖M‖ * ‖A‖ :=
  norm_sliceOp_le (Equiv.prodComm (Fin d) (Fin d)) M A

/-- Operator-norm bound `‖mapTensor2 M A‖ ≤ ‖M‖ ^ 2 * ‖A‖`. -/
theorem norm_mapTensor2_le (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (A : Tensor2 d) : ‖mapTensor2 M A‖ ≤ ‖M‖ ^ 2 * ‖A‖ := by
  calc
    ‖mapTensor2 M A‖ = ‖leftMap2 M (rightMap2 M A)‖ := rfl
    _ ≤ ‖M‖ * ‖rightMap2 M A‖ := norm_leftMap2_le M _
    _ ≤ ‖M‖ * (‖M‖ * ‖A‖) := mul_le_mul_of_nonneg_left (norm_rightMap2_le M A) (norm_nonneg M)
    _ = ‖M‖ ^ 2 * ‖A‖ := by ring

/-- Coercivity of `M` on `ℝ^d` lifts to `leftMap2 M` on `Tensor2 d`. -/
theorem coercive_leftMap2 {M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hM : ∀ v, c * ‖v‖ ^ 2 ≤ inner ℝ (M v) v) (A : Tensor2 d) :
    c * ‖A‖ ^ 2 ≤ inner ℝ (leftMap2 M A) A :=
  coercive_sliceOp (Equiv.refl (Fin d × Fin d)) hM A

/-- Coercivity of `M` on `ℝ^d` lifts to `rightMap2 M` on `Tensor2 d`. -/
theorem coercive_rightMap2 {M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hM : ∀ v, c * ‖v‖ ^ 2 ≤ inner ℝ (M v) v) (A : Tensor2 d) :
    c * ‖A‖ ^ 2 ≤ inner ℝ (rightMap2 M A) A :=
  coercive_sliceOp (Equiv.prodComm (Fin d) (Fin d)) hM A

/-- Discrete-to-continuous Lyapunov expansion on `Tensor2 d`:
`A - (I - γ J) ⊗ (I - γ J) A = γ (J ⊗ I + I ⊗ J) A - γ² (J ⊗ J) A`. -/
theorem lyap_sub_mapTensor2 (J : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (gamma : ℝ) (A : Tensor2 d) :
    A - mapTensor2 (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - gamma • J) A =
      gamma • (leftMap2 J A + rightMap2 J A) - gamma ^ 2 • mapTensor2 J A := by
  have hR : rightMap2 (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - gamma • J) A =
      A - gamma • rightMap2 J A := by ext p; simp
  have hL : ∀ B : Tensor2 d,
      leftMap2 (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - gamma • J) B =
        B - gamma • leftMap2 J B := fun B ↦ by ext p; simp
  rw [mapTensor2_apply, hR, hL, map_sub, map_smul, mapTensor2_apply, sq, smul_add, smul_sub,
    smul_smul]
  abel

/-- Action of a linear operator `M` on the first mode of a 3-tensor `B`. -/
def mode1Map3 (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Tensor3 d →L[ℝ] Tensor3 d := sliceOp (Equiv.refl (Fin d × Fin d × Fin d)) M
@[simp]
theorem mode1Map3_apply (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (B : Tensor3 d) (p : Fin d × Fin d × Fin d) :
    mode1Map3 M B p = M (WithLp.toLp 2 fun a ↦ B (a, p.2.1, p.2.2)) p.1 := by rfl

/-- Action of a linear operator `M` on the second mode of a 3-tensor `B`. -/
def mode2Map3 (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Tensor3 d →L[ℝ] Tensor3 d := sliceOp (mode2Equiv d) M
@[simp]
theorem mode2Map3_apply (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (B : Tensor3 d) (p : Fin d × Fin d × Fin d) :
    mode2Map3 M B p = M (WithLp.toLp 2 fun b ↦ B (p.1, b, p.2.2)) p.2.1 := by rfl

/-- Action of a linear operator `M` on the third mode of a 3-tensor `B`. -/
def mode3Map3 (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Tensor3 d →L[ℝ] Tensor3 d := sliceOp (mode3Equiv d) M
@[simp]
theorem mode3Map3_apply (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (B : Tensor3 d) (p : Fin d × Fin d × Fin d) :
    mode3Map3 M B p = M (WithLp.toLp 2 fun c ↦ B (p.1, p.2.1, c)) p.2.2 := by rfl

/-- Simultaneous action `M ⊗ M ⊗ M` on `Tensor3 d`. -/
def mapTensor3 (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Tensor3 d →L[ℝ] Tensor3 d := mode1Map3 M ∘L mode2Map3 M ∘L mode3Map3 M

theorem mapTensor3_def (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    mapTensor3 M = mode1Map3 M ∘L mode2Map3 M ∘L mode3Map3 M := by rfl
@[simp]
theorem mapTensor3_apply (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (B : Tensor3 d) : mapTensor3 M B = mode1Map3 M (mode2Map3 M (mode3Map3 M B)) := by rfl

/-- `mapTensor3 M` sends `u ⊗ v ⊗ w` to `(M u) ⊗ (M v) ⊗ (M w)`. -/
theorem mapTensor3_tensor3 (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (u v w : EuclideanSpace ℝ (Fin d)) :
    mapTensor3 M (tensor3 u v w) = tensor3 (M u) (M v) (M w) := by
  have h3 : mode3Map3 M (tensor3 u v w) = tensor3 u v (M w) := by
    ext p
    have hs : (WithLp.toLp 2 fun c ↦ tensor3 u v w (p.1, p.2.1, c)) = (u p.1 * v p.2.1) • w := by
      ext c; simp
    rw [mode3Map3_apply, hs]; simp
  have h2 : mode2Map3 M (tensor3 u v (M w)) = tensor3 u (M v) (M w) := by
    ext p
    have hs : (WithLp.toLp 2 fun b ↦ tensor3 u v (M w) (p.1, b, p.2.2)) =
        (u p.1 * M w p.2.2) • v := by ext b; simp; ring
    rw [mode2Map3_apply, hs]; simp; ring
  have h1 : mode1Map3 M (tensor3 u (M v) (M w)) = tensor3 (M u) (M v) (M w) := by
    ext p
    have hs : (WithLp.toLp 2 fun a ↦ tensor3 u (M v) (M w) (a, p.2.1, p.2.2)) =
        (M v p.2.1 * M w p.2.2) • u := by ext a; simp; ring
    rw [mode1Map3_apply, hs]; simp; ring
  rw [mapTensor3_apply, h3, h2, h1]

/-- Operator-norm bound `‖mapTensor3 M B‖ ≤ ‖M‖ ^ 3 * ‖B‖`. -/
theorem norm_mapTensor3_le (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (B : Tensor3 d) : ‖mapTensor3 M B‖ ≤ ‖M‖ ^ 3 * ‖B‖ := by
  have h1 := norm_sliceOp_le (Equiv.refl (Fin d × Fin d × Fin d)) M (mode2Map3 M (mode3Map3 M B))
  have h2 := norm_sliceOp_le (mode2Equiv d) M (mode3Map3 M B)
  have h3 := norm_sliceOp_le (mode3Equiv d) M B
  calc
    ‖mapTensor3 M B‖ = ‖mode1Map3 M (mode2Map3 M (mode3Map3 M B))‖ := rfl
    _ ≤ ‖M‖ * ‖mode2Map3 M (mode3Map3 M B)‖ := h1
    _ ≤ ‖M‖ * (‖M‖ * ‖mode3Map3 M B‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg M)
    _ ≤ ‖M‖ * (‖M‖ * (‖M‖ * ‖B‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (norm_nonneg M)) (norm_nonneg M)
    _ = ‖M‖ ^ 3 * ‖B‖ := by ring

private lemma euclideanSpace_sum_single (y : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, y i • EuclideanSpace.single i (1 : ℝ) = y := by
  ext j; simp [Pi.single_apply]

/-- Linear extension of a bilinear continuous map on `ℝ^d × ℝ^d` to `Tensor2 d`. -/
def evalIterated2OnT2
    (M2 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))) : Tensor2 d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ ∑ p : Fin d × Fin d,
        A p • M2 ![EuclideanSpace.single p.1 (1 : ℝ), EuclideanSpace.single p.2 (1 : ℝ)]
      map_add' := fun A B ↦ by simp_rw [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c A ↦ by
        simp_rw [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }

theorem evalIterated2OnT2_def
    (M2 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))) (A : Tensor2 d) :
    evalIterated2OnT2 M2 A = ∑ p : Fin d × Fin d,
      A p • M2 ![EuclideanSpace.single p.1 (1 : ℝ), EuclideanSpace.single p.2 (1 : ℝ)] := by rfl

/-- Evaluating `evalIterated2OnT2 M2` on a symmetric rank-one 2-tensor `y ⊗ y` recovers
`M2 (fun _ ↦ y)`. -/
theorem evalIterated2OnT2_tensor2
    (M2 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    evalIterated2OnT2 M2 (tensor2 y y) = M2 (fun _ ↦ y) := by
  have hy : (fun _ : Fin 2 ↦ y) =
      fun _ : Fin 2 ↦ ∑ i : Fin d, y i • EuclideanSpace.single i (1 : ℝ) := by
    ext k j; rw [euclideanSpace_sum_single]
  rw [hy, M2.map_sum_finset]
  let e : (Fin d × Fin d) ≃ (Fin 2 → Fin d) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by ext k; fin_cases k <;> rfl }
  rw [evalIterated2OnT2_def]
  refine Fintype.sum_equiv e _ _ fun p ↦ ?_
  have hsmul : (fun k : Fin 2 ↦ y (e p k) • EuclideanSpace.single (e p k) (1 : ℝ)) =
      fun k : Fin 2 ↦ (y (e p k)) • (![EuclideanSpace.single p.1 (1 : ℝ),
        EuclideanSpace.single p.2 (1 : ℝ)] k) := by
    ext k j; fin_cases k <;> rfl
  have hp : ∏ k : Fin 2, y (e p k) = y p.1 * y p.2 := by rw [Fin.prod_univ_two]; rfl
  rw [hsmul, M2.map_smul_univ, hp]; rfl

/-- Linear extension of a trilinear continuous map on `(ℝ^d)^3` to `Tensor3 d`. -/
def evalIterated3OnT3
    (M3 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))) : Tensor3 d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B ↦ ∑ p : Fin d × Fin d × Fin d,
        B p • M3 ![EuclideanSpace.single p.1 (1 : ℝ), EuclideanSpace.single p.2.1 (1 : ℝ),
          EuclideanSpace.single p.2.2 (1 : ℝ)]
      map_add' := fun B₁ B₂ ↦ by simp_rw [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c B ↦ by
        simp_rw [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }

theorem evalIterated3OnT3_def
    (M3 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))) (B : Tensor3 d) :
    evalIterated3OnT3 M3 B = ∑ p : Fin d × Fin d × Fin d,
      B p • M3 ![EuclideanSpace.single p.1 (1 : ℝ), EuclideanSpace.single p.2.1 (1 : ℝ),
        EuclideanSpace.single p.2.2 (1 : ℝ)] := by rfl

/-- Evaluating `evalIterated3OnT3 M3` on `y ⊗ y ⊗ y` recovers `M3 (fun _ ↦ y)`. -/
theorem evalIterated3OnT3_tensor3
    (M3 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    evalIterated3OnT3 M3 (tensor3 y y y) = M3 (fun _ ↦ y) := by
  have hy : (fun _ : Fin 3 ↦ y) =
      fun _ : Fin 3 ↦ ∑ i : Fin d, y i • EuclideanSpace.single i (1 : ℝ) := by
    ext k j; rw [euclideanSpace_sum_single]
  rw [hy, M3.map_sum_finset]
  let e : (Fin d × Fin d × Fin d) ≃ (Fin 3 → Fin d) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      invFun := fun f ↦ (f 0, f 1, f 2)
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by ext k; fin_cases k <;> rfl }
  rw [evalIterated3OnT3_def]
  refine Fintype.sum_equiv e _ _ fun p ↦ ?_
  have hsmul : (fun k : Fin 3 ↦ y (e p k) • EuclideanSpace.single (e p k) (1 : ℝ)) =
      fun k : Fin 3 ↦ (y (e p k)) • (![EuclideanSpace.single p.1 (1 : ℝ),
        EuclideanSpace.single p.2.1 (1 : ℝ), EuclideanSpace.single p.2.2 (1 : ℝ)] k) := by
    ext k j; fin_cases k <;> rfl
  have hp : ∏ k : Fin 3, y (e p k) = y p.1 * y p.2.1 * y p.2.2 := by
    rw [Fin.prod_univ_three]; rfl
  rw [hsmul, M3.map_smul_univ, hp]; rfl

end Tensors

/-! ### 3. Coercive Linear Operator Inverse and Covariance Tensor -/
section CoerciveAndCovariance

private lemma coercive_injective {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : W →L[ℝ] W) {c : ℝ} (hc : 0 < c) (hcoerc : ∀ w, c * ‖w‖ ^ 2 ≤ inner ℝ (L w) w) :
    Function.Injective L.toLinearMap := by
  intro w₁ w₂ h
  have h0 : L (w₁ - w₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h
  have hle : c * ‖w₁ - w₂‖ ^ 2 ≤ 0 := by simpa [h0, inner_zero_left] using hcoerc (w₁ - w₂)
  have hnorm : ‖w₁ - w₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hc
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (w₁ - w₂)]))

/-- Continuous linear inverse of a coercive endomorphism on a finite-dimensional real inner
product space. -/
def coerciveInv {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (L : W →L[ℝ] W) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ w, c * ‖w‖ ^ 2 ≤ inner ℝ (L w) w) : W →L[ℝ] W :=
  (LinearEquiv.ofInjectiveEndo L.toLinearMap
    (coercive_injective L hc hcoerc)).symm.toLinearMap.toContinuousLinearMap

/-- Right-inverse identity `L (coerciveInv L hc hcoerc z) = z`. -/
theorem coerciveInv_apply {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (L : W →L[ℝ] W) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ w, c * ‖w‖ ^ 2 ≤ inner ℝ (L w) w) (z : W) :
    L (coerciveInv L hc hcoerc z) = z := by
  exact (LinearEquiv.ofInjectiveEndo L.toLinearMap
    (coercive_injective L hc hcoerc)).apply_symm_apply z

/-- Left-inverse identity `coerciveInv L hc hcoerc (L w) = w`. -/
theorem apply_coerciveInv {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (L : W →L[ℝ] W) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ w, c * ‖w‖ ^ 2 ≤ inner ℝ (L w) w) (w : W) :
    coerciveInv L hc hcoerc (L w) = w := by
  exact (LinearEquiv.ofInjectiveEndo L.toLinearMap
    (coercive_injective L hc hcoerc)).symm_apply_apply w

/-- Operator-norm bound `‖coerciveInv L hc hcoerc z‖ ≤ c⁻¹ * ‖z‖`. -/
theorem norm_coerciveInv_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (L : W →L[ℝ] W) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ w, c * ‖w‖ ^ 2 ≤ inner ℝ (L w) w) (z : W) :
    ‖coerciveInv L hc hcoerc z‖ ≤ c⁻¹ * ‖z‖ := by
  set w := coerciveInv L hc hcoerc z
  have h1 : c * ‖w‖ ^ 2 ≤ ‖z‖ * ‖w‖ := by
    calc
      c * ‖w‖ ^ 2 ≤ inner ℝ (L w) w := hcoerc w
      _ = inner ℝ z w := by rw [coerciveInv_apply L hc hcoerc z]
      _ ≤ ‖z‖ * ‖w‖ := real_inner_le_norm z w
  by_cases hw : ‖w‖ = 0
  · rw [hw]; positivity
  · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    have h2 : c * ‖w‖ ≤ ‖z‖ := by nlinarith
    calc
      ‖w‖ = c⁻¹ * (c * ‖w‖) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * ‖z‖ := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc.le)

variable {d : ℕ}

/-- Canonical continuous linear map sending a linear operator `T` on `ℝ^d` to its matrix-entry
representation in `Tensor2 d`. -/
def covToT2 : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ] Tensor2 d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T ↦ WithLp.toLp 2 fun p ↦
        inner ℝ (T (EuclideanSpace.single p.2 (1 : ℝ))) (EuclideanSpace.single p.1 (1 : ℝ))
      map_add' := fun T₁ T₂ ↦ by ext p; simp [inner_add_left]
      map_smul' := fun c T ↦ by ext p; simp [inner_smul_left] }

theorem covToT2_def (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    covToT2 T = WithLp.toLp 2 fun p ↦
      inner ℝ (T (EuclideanSpace.single p.2 (1 : ℝ))) (EuclideanSpace.single p.1 (1 : ℝ)) := by rfl
@[simp]
theorem covToT2_apply (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (p : Fin d × Fin d) :
    covToT2 T p =
      inner ℝ (T (EuclideanSpace.single p.2 (1 : ℝ))) (EuclideanSpace.single p.1 (1 : ℝ)) := by rfl

/-- Noise covariance tensor `covToT2 (noiseCovOp νU x)` in `Tensor2 d`. -/
def covTensor (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Tensor2 d := covToT2 (noiseCovOp νU x)

theorem covTensor_def (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    covTensor νU = fun x ↦ covToT2 (noiseCovOp νU x) := by rfl
@[simp]
theorem covTensor_apply (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : covTensor νU x = covToT2 (noiseCovOp νU x) := by rfl

/-- Square-integrability of `u` implies Bochner integrability of `u ↦ tensor2 u u`. -/
theorem integrable_tensor2_self {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hint : Integrable (fun u ↦ ‖u‖ ^ 2) μ) : Integrable (fun u ↦ tensor2 u u) μ := by
  refine hint.mono'
    (continuous_tensor2.comp (continuous_id.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [norm_tensor2, sq]

/-- For a square-integrable noise law `νU x`, `u ↦ tensor2 u u` is Bochner integrable and its
integral equals `covTensor νU x`. -/
theorem integral_tensor2_eq_covTensor
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hint : Integrable (fun u ↦ ‖u‖ ^ 2) (νU x)) :
    Integrable (fun u ↦ tensor2 u u) (νU x) ∧
      ∫ u, tensor2 u u ∂(νU x) = covTensor νU x := by
  refine ⟨integrable_tensor2_self hint, ?_⟩
  let rankOne : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun u ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u).smulRight u
  have hcont_r1 : Continuous rankOne :=
    ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).continuous.comp
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous).clm_apply
      continuous_id
  have hnorm_r1 : ∀ u, ‖rankOne u‖ ≤ ‖u‖ ^ 2 := fun u ↦ by
    rw [sq]
    exact (ContinuousLinearMap.norm_smulRight_apply _ u).le.trans_eq
      (by rw [(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).norm_map])
  have hint_r1 : Integrable rankOne (νU x) :=
    hint.mono' hcont_r1.aestronglyMeasurable (Filter.Eventually.of_forall hnorm_r1)
  have hcomm := (covToT2 (d := d)).integral_comp_comm hint_r1
  rw [covTensor_apply, noiseCovOp_def, ← hcomm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  ext p
  simp [rankOne, EuclideanSpace.inner_single_right, mul_comm]

/-- Under `HasFourthOrderSmoothNoise`, the covariance tensor map `x ↦ covTensor νU x` is `C³`. -/
theorem contDiff_covTensor {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} {ell deltaKyrt G : ℝ}
    (hSmooth : HasFourthOrderSmoothNoise V νU ell deltaKyrt G) : ContDiff ℝ 3 (covTensor νU) := by
  have h := hasFourthOrderSmoothNoise_iff.mp hSmooth
  rw [covTensor_def]
  exact (covToT2 (d := d)).contDiff.comp h.2.2.2.2.2.2.1

/-- Under `HasFourthOrderSmoothNoise`, the `i`-th iterated Fréchet derivative of `covTensor νU`
for `i ∈ {1, 2, 3}` is uniformly bounded by `‖covToT2‖ * G`. -/
theorem norm_iteratedFDeriv_covTensor_le
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} {ell deltaKyrt G : ℝ}
    (hSmooth : HasFourthOrderSmoothNoise V νU ell deltaKyrt G)
    {i : ℕ} (hi : i ∈ ({1, 2, 3} : Set ℕ)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ i (covTensor νU) x‖ ≤ ‖covToT2 (d := d)‖ * G := by
  have h := hasFourthOrderSmoothNoise_iff.mp hSmooth
  have hi_le : (i : WithTop ℕ∞) ≤ 3 := by rcases hi with rfl | rfl | rfl <;> norm_num
  have hcd : ContDiffAt ℝ i (noiseCovOp νU) x := (h.2.2.2.2.2.2.1.contDiffAt).of_le hi_le
  have hcomp : iteratedFDeriv ℝ i (covTensor νU) x =
      (covToT2 (d := d)).compContinuousMultilinearMap (iteratedFDeriv ℝ i (noiseCovOp νU) x) := by
    rw [covTensor_def]
    exact (covToT2 (d := d)).iteratedFDeriv_comp_left hcd le_rfl
  rw [hcomp]
  calc
    ‖(covToT2 (d := d)).compContinuousMultilinearMap (iteratedFDeriv ℝ i (noiseCovOp νU) x)‖
        ≤ ‖covToT2 (d := d)‖ * ‖iteratedFDeriv ℝ i (noiseCovOp νU) x‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ ‖covToT2 (d := d)‖ * G :=
          mul_le_mul_of_nonneg_left (h.2.2.2.2.2.2.2 i hi x).le (norm_nonneg _)

end CoerciveAndCovariance

end Papers.arxiv_2306_16502
