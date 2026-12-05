module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Welzel, Raphael A. Hauser,
   "Approximating Higher-Order Derivative Tensors Using Secant Updates", arXiv:2301.11678 (v2),
   https://arxiv.org/abs/2301.11678, DOI: https://doi.org/10.1137/23M1549687 (SIAM J. Optim.
   2024). Original paper copyright (c) 2023-2024 Karl Welzel and Raphael A. Hauser, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.HighOrder.Taylor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2301_11678.TensorOperations

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Higher-Order Derivative Symmetry, Taylor Polynomials, and Averaged Secant Tensors

Higher-order derivative symmetry, Taylor expansions `T_{f, p}(x, s)`, line-averaged true
derivative tensors `\widetilde{C}_k = ∫_0^1 D^p f(x + t s) dt`, the secant fundamental theorem of
calculus, convergence and Lipschitz/Hölder bounds (Lemma 5.2), and linear
coordinate-change identities for `arXiv:2301.11678v2`:

- **Derivative symmetry and Taylor expansion**: `isSymmetric_iteratedFDeriv`, `taylorPoly`,
  `taylorPoly_eq_sum`, and `abs_sub_taylorPoly_le`.
- **Averaged derivative tensors and secant FTC**: `averagedDerivTensor`,
  `averagedDerivTensor_apply`, `isSymmetric_averagedDerivTensor`,
  `applyVec_averagedDerivTensor_succ`, and `applyVec_averagedDerivTensor`.
- **Convergence and error bounds**: `norm_averagedDerivTensor_sub_le_integral`,
  `tendsto_averagedDerivTensor`, `norm_averagedDerivTensor_sub_le_of_lipschitz`,
  `norm_averagedDerivTensor_sub_le_of_holder`, `norm_applyVec_averagedDerivTensor_sub_le`, and
  `norm_applyVec_averagedDerivTensor_sub_unit_le`.
- **Linear coordinate change**: `contDiff_comp_toEuclideanLin`,
  `iteratedFDeriv_comp_toEuclideanLin`, `averagedDerivTensor_comp_toEuclideanLin`, and
  `hasLipschitzIteratedFDeriv_comp_toEuclideanLin`.

## Main declarations

- `Papers.«arxiv-2301.11678».isSymmetric_iteratedFDeriv`,
  `Papers.«arxiv-2301.11678».taylorPoly`, `Papers.«arxiv-2301.11678».taylorPoly_eq_sum`.
- `Papers.«arxiv-2301.11678».averagedDerivTensor`,
  `Papers.«arxiv-2301.11678».isSymmetric_averagedDerivTensor`,
  `Papers.«arxiv-2301.11678».applyVec_averagedDerivTensor_succ`,
  `Papers.«arxiv-2301.11678».applyVec_averagedDerivTensor`.
- `Papers.«arxiv-2301.11678».tendsto_averagedDerivTensor`,
  `Papers.«arxiv-2301.11678».norm_averagedDerivTensor_sub_le_of_lipschitz`,
  `Papers.«arxiv-2301.11678».norm_averagedDerivTensor_sub_le_of_holder`,
  `Papers.«arxiv-2301.11678».norm_applyVec_averagedDerivTensor_sub_le`,
  `Papers.«arxiv-2301.11678».norm_applyVec_averagedDerivTensor_sub_unit_le`.
- `Papers.«arxiv-2301.11678».iteratedFDeriv_comp_toEuclideanLin`,
  `Papers.«arxiv-2301.11678».averagedDerivTensor_comp_toEuclideanLin`,
  `Papers.«arxiv-2301.11678».hasLipschitzIteratedFDeriv_comp_toEuclideanLin`.

## Source correspondence

- `arXiv:2301.11678v2`, Section 2 (lines 102–106):
  `isSymmetric_iteratedFDeriv`, `taylorPoly`, `taylorPoly_eq_sum`.
- `arXiv:2301.11678v2`, Section 3 (Eqs. (3.3)–(3.4), lines 138, 151–154):
  `averagedDerivTensor`, `isSymmetric_averagedDerivTensor`,
  `applyVec_averagedDerivTensor`, `iteratedFDeriv_comp_toEuclideanLin`.
- `arXiv:2301.11678v2`, Section 5 (Lemma 5.2, Eqs. (5.3b)–(5.4), lines 512, 539–570,
  616, 876) and Section 6 (Eq. (6.3), line 943):
  `averagedDerivTensor_of_iteratedFDeriv_const`, `tendsto_averagedDerivTensor`,
  `norm_averagedDerivTensor_sub_le_of_lipschitz`, `norm_averagedDerivTensor_sub_le_of_holder`,
  `norm_applyVec_averagedDerivTensor_sub_le`, `norm_applyVec_averagedDerivTensor_sub_unit_le`,
  `averagedDerivTensor_comp_toEuclideanLin`.
-/

public section

namespace Papers.arxiv_2301_11678

open scoped Matrix InnerProductSpace Topology

/-! ### Derivative symmetry and Taylor polynomial `T_{f, p}(x, s)` -/

section SymmetryAndTaylor

/-- Symmetry of higher-order total derivatives (`work.tex:102`): if `f` is `C^p` at `x`, then
`iteratedFDeriv ℝ p f x` is a symmetric `p`-tensor. -/
theorem isSymmetric_iteratedFDeriv {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ p f x) :
    IsSymmetric (iteratedFDeriv ℝ p f x) := by
  rw [isSymmetric_iff]
  exact Optimization.iteratedFDeriv_perm_eq hf

/-- The `p`-th order Taylor expansion `T_{f, p}(x, s)` of `f` at `x` along offset `s`
(`work.tex:105`). -/
noncomputable def taylorPoly {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ)
    (x s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.highOrderTaylorPoly f p x (x + s)

theorem taylorPoly_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ)
    (x s : EuclideanSpace ℝ (Fin n)) :
    taylorPoly f p x s = Optimization.highOrderTaylorPoly f p x (x + s) := by
  rfl

@[simp, grind =] theorem taylorPoly_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x s : EuclideanSpace ℝ (Fin n)) :
    taylorPoly f 0 x s = f x := by
  rw [taylorPoly_def, Optimization.highOrderTaylorPoly_zero]

@[simp, grind =] theorem taylorPoly_zero_right {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    taylorPoly f p x 0 = f x := by
  rw [taylorPoly_def, add_zero, Optimization.highOrderTaylorPoly_self]

/-- Explicit Taylor polynomial formula (`work.tex:105`):
`T_{f, p}(x, s) = ∑ k ∈ Finset.range (p + 1), (k!)⁻¹ * D^k f(x)[s]^k`. -/
theorem taylorPoly_eq_sum {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ)
    (x s : EuclideanSpace ℝ (Fin n)) :
    taylorPoly f p x s =
      ∑ k ∈ Finset.range (p + 1), (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f x (fun _ ↦ s) := by
  rw [taylorPoly_def, Optimization.highOrderTaylorPoly_eq_sum_range, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_div, Optimization.iteratedDirectionalDeriv_def]

theorem taylorPoly_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ)
    (x s : EuclideanSpace ℝ (Fin n)) :
    taylorPoly f (p + 1) x s =
      taylorPoly f p x s +
        ((p + 1).factorial : ℝ)⁻¹ * iteratedFDeriv ℝ (p + 1) f x (fun _ ↦ s) := by
  rw [taylorPoly_eq_sum, taylorPoly_eq_sum, Finset.sum_range_succ]

/-- Remainder bound for `taylorPoly` under `L`-Lipschitz `p`-th derivative (`1 ≤ p`). -/
theorem abs_sub_taylorPoly_le {n p : ℕ} (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : ℝ} (hf : ContDiff ℝ p f) (hlip : Optimization.HasLipschitzIteratedFDeriv f p L)
    (x s : EuclideanSpace ℝ (Fin n)) :
    |f (x + s) - taylorPoly f p x s| ≤ (L / ((p + 1).factorial : ℝ)) * ‖s‖ ^ (p + 1) := by
  simpa [taylorPoly_def, add_sub_cancel_left] using
    hlip.hasLipschitzIteratedDeriv.abs_sub_highOrderTaylorPoly_le hp hf x (x + s)

end SymmetryAndTaylor

/-! ### Averaged derivative tensor `\widetilde{C}_k`, symmetry, and secant FTC -/

section AveragedDerivative

private lemma continuous_iteratedFDeriv_line {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ p f) (x s : EuclideanSpace ℝ (Fin n)) :
    Continuous fun t : ℝ ↦ iteratedFDeriv ℝ p f (x + t • s) :=
  (hf.continuous_iteratedFDeriv le_rfl).comp (by fun_prop)

private lemma intervalIntegrable_iteratedFDeriv_line {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ p f)
    (x s : EuclideanSpace ℝ (Fin n)) :
    IntervalIntegrable (fun t : ℝ ↦ iteratedFDeriv ℝ p f (x + t • s)) MeasureTheory.volume 0 1 :=
  (continuous_iteratedFDeriv_line hf x s).intervalIntegrable 0 1

/-- The `p`-th derivative tensor of `f` averaged over the line segment from `x` to `x + s`,
formalizing `\widetilde{C}_k = ∫_0^1 D^p f(x + t s) dt` (Eq. (3.3), `work.tex:151–152`). -/
noncomputable def averagedDerivTensor {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ)
    (x s : EuclideanSpace ℝ (Fin n)) : Tensor n p :=
  ∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ p f (x + t • s)

theorem averagedDerivTensor_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ)
    (x s : EuclideanSpace ℝ (Fin n)) :
    averagedDerivTensor f p x s = ∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ p f (x + t • s) := by
  rfl

@[simp] theorem averagedDerivTensor_zero_right {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    averagedDerivTensor f p x 0 = iteratedFDeriv ℝ p f x := by
  simp [averagedDerivTensor_def]

/-- Pointwise evaluation of `averagedDerivTensor f p x s` commutes with integration when `f` is
`C^p`. -/
theorem averagedDerivTensor_apply {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ p f) (x s : EuclideanSpace ℝ (Fin n))
    (v : Fin p → EuclideanSpace ℝ (Fin n)) :
    averagedDerivTensor f p x s v = ∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ p f (x + t • s) v := by
  let evalCLM : Tensor n p →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ v
  have hcomm :=
    evalCLM.intervalIntegral_comp_comm (intervalIntegrable_iteratedFDeriv_line hf x s)
  simpa [averagedDerivTensor_def, evalCLM] using hcomm.symm

/-- Symmetry of `\widetilde{C}_k` (Eq. (3.3), `work.tex:152`): for `C^p`
`f`, `averagedDerivTensor f p x s` is symmetric. -/
theorem isSymmetric_averagedDerivTensor {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ p f) (x s : EuclideanSpace ℝ (Fin n)) :
    IsSymmetric (averagedDerivTensor f p x s) := by
  rw [isSymmetric_iff]
  intro σ v
  rw [averagedDerivTensor_apply hf, averagedDerivTensor_apply hf]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact Optimization.iteratedFDeriv_perm_eq hf.contDiffAt σ v

/-- For a polynomial whose `p`-th derivative is everywhere equal to `C_star`, the averaged
derivative tensor equals `C_star` (`work.tex:512`). -/
theorem averagedDerivTensor_of_iteratedFDeriv_const {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C_star : Tensor n p}
    (hconst : ∀ z, iteratedFDeriv ℝ p f z = C_star) (x s : EuclideanSpace ℝ (Fin n)) :
    averagedDerivTensor f p x s = C_star := by
  simp [averagedDerivTensor_def, hconst]

theorem averagedDerivTensor_add {n p : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ p f) (hg : ContDiff ℝ p g) (x s : EuclideanSpace ℝ (Fin n)) :
    averagedDerivTensor (fun y ↦ f y + g y) p x s =
      averagedDerivTensor f p x s + averagedDerivTensor g p x s := by
  rw [averagedDerivTensor_def, averagedDerivTensor_def, averagedDerivTensor_def]
  have heq : (fun t : ℝ ↦ iteratedFDeriv ℝ p (fun y ↦ f y + g y) (x + t • s)) =
      fun t : ℝ ↦ iteratedFDeriv ℝ p f (x + t • s) + iteratedFDeriv ℝ p g (x + t • s) := by
    funext t
    exact iteratedFDeriv_add_apply hf.contDiffAt hg.contDiffAt
  rw [heq, intervalIntegral.integral_add (intervalIntegrable_iteratedFDeriv_line hf x s)
    (intervalIntegrable_iteratedFDeriv_line hg x s)]

theorem averagedDerivTensor_smul {n p : ℕ} (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ p f) (x s : EuclideanSpace ℝ (Fin n)) :
    averagedDerivTensor (fun y ↦ c * f y) p x s = c • averagedDerivTensor f p x s := by
  rw [averagedDerivTensor_def, averagedDerivTensor_def]
  have heq : (fun t : ℝ ↦ iteratedFDeriv ℝ p (fun y ↦ c * f y) (x + t • s)) =
      fun t : ℝ ↦ c • iteratedFDeriv ℝ p f (x + t • s) := by
    funext t
    exact iteratedFDeriv_const_smul_apply' (a := c) hf.contDiffAt
  rw [heq, intervalIntegral.integral_smul]

/-- Secant fundamental theorem of calculus (`work.tex:154`) in successor order: for `C^{p+1}`
`f`, `averagedDerivTensor f (p + 1) x s [s] = D^p f(x + s) - D^p f(x)`. -/
theorem applyVec_averagedDerivTensor_succ {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (p + 1) f) (x s : EuclideanSpace ℝ (Fin n)) :
    applyVec (averagedDerivTensor f (p + 1) x s) s =
      iteratedFDeriv ℝ p f (x + s) - iteratedFDeriv ℝ p f x := by
  have hf_succ : ContDiff ℝ ((p + 1 : ℕ) : WithTop ℕ∞) f := hf
  have hcomm := (applyVecCLM s).intervalIntegral_comp_comm
    (intervalIntegrable_iteratedFDeriv_line hf_succ x s)
  rw [applyVecCLM_apply] at hcomm
  rw [averagedDerivTensor_def, ← hcomm]
  have hdiff : Differentiable ℝ (iteratedFDeriv ℝ p f) :=
    hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self p)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ iteratedFDeriv ℝ p f (x + τ • s))
        (applyVec (iteratedFDeriv ℝ (p + 1) f (x + t • s)) s) t := fun t _ ↦ by
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • s) s t := by
      simpa using ((hasDerivAt_id t).smul_const s).const_add x
    have hcomp := (hdiff (x + t • s)).hasFDerivAt.comp_hasDerivAt t hline
    have heval : fderiv ℝ (iteratedFDeriv ℝ p f) (x + t • s) s =
        applyVec (iteratedFDeriv ℝ (p + 1) f (x + t • s)) s := by
      ext u
      rw [applyVec_apply, iteratedFDeriv_succ_apply_left]
      rfl
    exact heval ▸ hcomp
  have hint_deriv : IntervalIntegrable
      (fun t : ℝ ↦ applyVec (iteratedFDeriv ℝ (p + 1) f (x + t • s)) s)
      MeasureTheory.volume 0 1 := by
    have hcont : Continuous fun t : ℝ ↦ applyVec (iteratedFDeriv ℝ (p + 1) f (x + t • s)) s :=
      ((applyVecCLM s).continuous.comp (continuous_iteratedFDeriv_line hf_succ x s)).congr
        fun t ↦ by simp
    exact hcont.intervalIntegrable 0 1
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_deriv

/-- Secant fundamental theorem of calculus (`work.tex:154`): for `1 ≤ p` and `C^p` `f`,
contracting `averagedDerivTensor f p x s` along `s` yields `D^{p-1} f(x + s) - D^{p-1} f(x)`. -/
theorem applyVec_averagedDerivTensor {n p : ℕ} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ p f)
    (x s : EuclideanSpace ℝ (Fin n)) :
    applyVec (castOrder (by omega : p = (p - 1) + 1) (averagedDerivTensor f p x s)) s =
      iteratedFDeriv ℝ (p - 1) f (x + s) - iteratedFDeriv ℝ (p - 1) f x := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  have hf_succ : ContDiff ℝ (q + 1) f := by exact_mod_cast hf
  simpa using applyVec_averagedDerivTensor_succ hf_succ x s

end AveragedDerivative

/-! ### Convergence and Lipschitz/Hölder bounds for `\widetilde{C}_k` -/

section ConvergenceAndBounds

/-- Integral triangle bound (Eq. (5.3b), `work.tex:555`): for `C^p` `f`
and any tensor `T`, `‖averagedDerivTensor f p x s - T‖ ≤ ∫ t in (0 : ℝ)..1, ‖D^p f(x + t s) - T‖`.
-/
theorem norm_averagedDerivTensor_sub_le_integral {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ p f)
    (x s : EuclideanSpace ℝ (Fin n)) (T : Tensor n p) :
    ‖averagedDerivTensor f p x s - T‖ ≤
      ∫ t in (0 : ℝ)..1, ‖iteratedFDeriv ℝ p f (x + t • s) - T‖ := by
  have hT : T = ∫ _ in (0 : ℝ)..1, T := by simp
  rw [averagedDerivTensor_def]
  conv_lhs => rw [hT]
  rw [← intervalIntegral.integral_sub (intervalIntegrable_iteratedFDeriv_line hf x s)
    intervalIntegrable_const]
  exact intervalIntegral.norm_integral_le_integral_norm zero_le_one

private lemma affine_seg_sub_eq {n : ℕ} (x y x_star : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    x + t • (y - x) - x_star = (1 - t) • (x - x_star) + t • (y - x_star) := by
  rw [sub_smul, one_smul, smul_sub, smul_sub, smul_sub]
  abel

private lemma norm_affine_seg_sub_le {n : ℕ} (x y x_star : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖x + t • (y - x) - x_star‖ ≤ (1 - t) * ‖x - x_star‖ + t * ‖y - x_star‖ := by
  rw [affine_seg_sub_eq]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1), Real.norm_of_nonneg ht0]

/-- Lemma 5.2(a) (`work.tex:542`): if `f` is `C^p` and
`x k → x_star`, then `averagedDerivTensor f p (x k) (x (k + 1) - x k) → D^p f(x_star)`. -/
theorem tendsto_averagedDerivTensor {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ p f) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {x_star : EuclideanSpace ℝ (Fin n)} (hx : Filter.Tendsto x Filter.atTop (𝓝 x_star)) :
    Filter.Tendsto (fun k ↦ averagedDerivTensor f p (x k) (x (k + 1) - x k))
      Filter.atTop (𝓝 (iteratedFDeriv ℝ p f x_star)) := by
  rw [Metric.tendsto_atTop] at hx ⊢
  intro ε hε
  have hcontAt : ContinuousAt (iteratedFDeriv ℝ p f) x_star :=
    (hf.continuous_iteratedFDeriv le_rfl).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcontAt (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := hx δ hδ
  refine ⟨K, fun k hk ↦ ?_⟩
  have hxk : ‖x k - x_star‖ < δ := by simpa [dist_eq_norm] using hK k hk
  have hxk1 : ‖x (k + 1) - x_star‖ < δ := by
    simpa [dist_eq_norm] using hK (k + 1) (Nat.le_succ_of_le hk)
  have hT : iteratedFDeriv ℝ p f x_star = ∫ _ in (0 : ℝ)..1, iteratedFDeriv ℝ p f x_star := by
    simp
  rw [dist_eq_norm, averagedDerivTensor_def]
  conv_lhs => rw [hT]
  rw [← intervalIntegral.integral_sub
    (intervalIntegrable_iteratedFDeriv_line hf (x k) (x (k + 1) - x k)) intervalIntegrable_const]
  have hint_le : ‖∫ t in (0 : ℝ)..1,
      (iteratedFDeriv ℝ p f (x k + t • (x (k + 1) - x k)) - iteratedFDeriv ℝ p f x_star)‖ ≤
      (ε / 2) * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hseg : ‖x k + t • (x (k + 1) - x k) - x_star‖ < δ := by
      have hle := norm_affine_seg_sub_le (x k) (x (k + 1)) x_star ht.1.le ht.2
      have hpos : 0 < t * (δ - ‖x (k + 1) - x_star‖) := mul_pos ht.1 (sub_pos.mpr hxk1)
      have hnonneg : 0 ≤ (1 - t) * (δ - ‖x k - x_star‖) :=
        mul_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr hxk).le
      linarith
    rw [← dist_eq_norm]
    exact (hball (by simpa [dist_eq_norm] using hseg)).le
  refine hint_le.trans_lt ?_
  simpa using half_lt_self hε

/-- Lemma 5.2(b) (`work.tex:543–547`): if `f` is `C^p` and `D^p f`
is `L`-Lipschitz, then
`‖averagedDerivTensor f p x (y - x) - D^p f(x_star)‖ ≤ (L / 2) * (‖x - x_star‖ + ‖y - x_star‖)`. -/
theorem norm_averagedDerivTensor_sub_le_of_lipschitz {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : ContDiff ℝ p f)
    (hlip : Optimization.HasLipschitzIteratedFDeriv f p L)
    (x y x_star : EuclideanSpace ℝ (Fin n)) :
    ‖averagedDerivTensor f p x (y - x) - iteratedFDeriv ℝ p f x_star‖ ≤
      (L / 2) * (‖x - x_star‖ + ‖y - x_star‖) := by
  have h1 := norm_averagedDerivTensor_sub_le_integral hf x (y - x) (iteratedFDeriv ℝ p f x_star)
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ ‖iteratedFDeriv ℝ p f (x + t • (y - x)) - iteratedFDeriv ℝ p f x_star‖)
      MeasureTheory.volume 0 1 :=
    (((continuous_iteratedFDeriv_line hf x (y - x)).sub continuous_const).norm).intervalIntegrable
      0 1
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ L * ((1 - t) * ‖x - x_star‖ + t * ‖y - x_star‖))
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have hmono :
      (∫ t in (0 : ℝ)..1,
          ‖iteratedFDeriv ℝ p f (x + t • (y - x)) - iteratedFDeriv ℝ p f x_star‖) ≤
        ∫ t in (0 : ℝ)..1, L * ((1 - t) * ‖x - x_star‖ + t * ‖y - x_star‖) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun t ht ↦ ?_
    exact (hlip.norm_sub_le (x + t • (y - x)) x_star).trans
      (mul_le_mul_of_nonneg_left (norm_affine_seg_sub_le x y x_star ht.1 ht.2) hlip.nonneg)
  have hrhs : ∫ t in (0 : ℝ)..1, L * ((1 - t) * ‖x - x_star‖ + t * ‖y - x_star‖) =
      (L / 2) * (‖x - x_star‖ + ‖y - x_star‖) := by
    have hi : IntervalIntegrable (fun t : ℝ ↦ t) MeasureTheory.volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const hi,
      intervalIntegral.integral_const, integral_id]
    norm_num; ring
  exact h1.trans (hmono.trans_eq hrhs)

/-- Hölder generalization of Lemma 5.2(b) (`work.tex:876–877`): if `f` is
`C^p`, `0 ≤ L`, `0 < α`, and `‖D^p f(z) - D^p f(x_star)‖ ≤ L * ‖z - x_star‖ ^ α` for all `z`,
then `‖averagedDerivTensor f p x (y - x) - D^p f(x_star)‖ ≤ L * (‖x - x_star‖ ^ α +
‖y - x_star‖ ^ α)`. -/
theorem norm_averagedDerivTensor_sub_le_of_holder {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L α : ℝ} (hf : ContDiff ℝ p f) (hL : 0 ≤ L)
    (hα : 0 < α) {x_star : EuclideanSpace ℝ (Fin n)}
    (hholder : ∀ z, ‖iteratedFDeriv ℝ p f z - iteratedFDeriv ℝ p f x_star‖ ≤ L * ‖z - x_star‖ ^ α)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖averagedDerivTensor f p x (y - x) - iteratedFDeriv ℝ p f x_star‖ ≤
      L * (‖x - x_star‖ ^ α + ‖y - x_star‖ ^ α) := by
  let M : ℝ := max ‖x - x_star‖ ‖y - x_star‖
  have h1 := norm_averagedDerivTensor_sub_le_integral hf x (y - x) (iteratedFDeriv ℝ p f x_star)
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ ‖iteratedFDeriv ℝ p f (x + t • (y - x)) - iteratedFDeriv ℝ p f x_star‖)
      MeasureTheory.volume 0 1 :=
    (((continuous_iteratedFDeriv_line hf x (y - x)).sub continuous_const).norm).intervalIntegrable
      0 1
  have hmono :
      (∫ t in (0 : ℝ)..1,
          ‖iteratedFDeriv ℝ p f (x + t • (y - x)) - iteratedFDeriv ℝ p f x_star‖) ≤
        ∫ _ in (0 : ℝ)..1, L * M ^ α := by
    refine intervalIntegral.integral_mono_on zero_le_one hint1 intervalIntegrable_const
      fun t ht ↦ ?_
    have hseg : ‖x + t • (y - x) - x_star‖ ≤ M := by
      have hle := norm_affine_seg_sub_le x y x_star ht.1 ht.2
      have hlt1 : ‖x - x_star‖ ≤ M := le_max_left _ _
      have hlt2 : ‖y - x_star‖ ≤ M := le_max_right _ _
      have h2 : (1 - t) * ‖x - x_star‖ + t * ‖y - x_star‖ ≤ (1 - t) * M + t * M := by
        nlinarith [ht.1, ht.2]
      exact hle.trans (h2.trans_eq (by ring))
    exact (hholder (x + t • (y - x))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hseg hα.le) hL)
  have hMpow : M ^ α ≤ ‖x - x_star‖ ^ α + ‖y - x_star‖ ^ α := by
    rcases le_total ‖x - x_star‖ ‖y - x_star‖ with hxy | hyx
    · rw [show M = ‖y - x_star‖ from max_eq_right hxy]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) α)
    · rw [show M = ‖x - x_star‖ from max_eq_left hyx]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) α)
  refine h1.trans (hmono.trans ?_)
  simpa using mul_le_mul_of_nonneg_left hMpow hL

/-- Self-point Lipschitz deviation of the averaged derivative tensor (`work.tex:943`):
`‖averagedDerivTensor f p x s - D^p f(x)‖ ≤ (L / 2) * ‖s‖`. -/
theorem norm_averagedDerivTensor_sub_self_le {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : ℝ} (hf : ContDiff ℝ p f) (hlip : Optimization.HasLipschitzIteratedFDeriv f p L)
    (x s : EuclideanSpace ℝ (Fin n)) :
    ‖averagedDerivTensor f p x s - iteratedFDeriv ℝ p f x‖ ≤ (L / 2) * ‖s‖ := by
  simpa using norm_averagedDerivTensor_sub_le_of_lipschitz hf hlip x (x + s) x

/-- Step-direction secant truncation error (`work.tex:943` unnormalized form): if `f` is
`C^{p+1}` with `L`-Lipschitz `(p+1)`-st derivative, then
`‖applyVec (averagedDerivTensor f (p + 1) x s - D^{p+1} f(x)) s‖ ≤ (L / 2) * ‖s‖ ^ 2`. -/
theorem norm_applyVec_averagedDerivTensor_sub_le {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : ContDiff ℝ (p + 1) f)
    (hlip : Optimization.HasLipschitzIteratedFDeriv f (p + 1) L)
    (x s : EuclideanSpace ℝ (Fin n)) :
    ‖applyVec (averagedDerivTensor f (p + 1) x s - iteratedFDeriv ℝ (p + 1) f x) s‖ ≤
      (L / 2) * ‖s‖ ^ 2 := by
  have hf_succ : ContDiff ℝ ((p + 1 : ℕ) : WithTop ℕ∞) f := hf
  have h1 := norm_applyVec_le (averagedDerivTensor f (p + 1) x s - iteratedFDeriv ℝ (p + 1) f x) s
  have h2 := norm_averagedDerivTensor_sub_self_le hf_succ hlip x s
  have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg s)
  exact h1.trans (h3.trans_eq (by ring))

/-- Unit-direction secant truncation error (`work.tex:943`): for `s ≠ 0` and
`s_dir := (‖s‖⁻¹) • s`,
`‖applyVec (averagedDerivTensor f (p + 1) x s - D^{p+1} f(x)) s_dir‖ ≤ (L / 2) * ‖s‖`. -/
theorem norm_applyVec_averagedDerivTensor_sub_unit_le {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : ContDiff ℝ (p + 1) f)
    (hlip : Optimization.HasLipschitzIteratedFDeriv f (p + 1) L)
    (x : EuclideanSpace ℝ (Fin n)) {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) :
    ‖applyVec (averagedDerivTensor f (p + 1) x s - iteratedFDeriv ℝ (p + 1) f x)
        ((‖s‖⁻¹) • s)‖ ≤ (L / 2) * ‖s‖ := by
  have hf_succ : ContDiff ℝ ((p + 1 : ℕ) : WithTop ℕ∞) f := hf
  have hnorm : ‖(‖s‖⁻¹) • s‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg s)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs)]
  have h1 := norm_applyVec_le (averagedDerivTensor f (p + 1) x s - iteratedFDeriv ℝ (p + 1) f x)
    ((‖s‖⁻¹) • s)
  rw [hnorm, mul_one] at h1
  exact h1.trans (norm_averagedDerivTensor_sub_self_le hf_succ hlip x s)

end ConvergenceAndBounds

/-! ### Linear coordinate-change chain rule -/

section CoordinateChange

/-- Composition with a matrix linear map `W.toEuclideanLin` preserves `C^p` regularity. -/
theorem contDiff_comp_toEuclideanLin {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ p f) (W : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ p (fun y ↦ f (W.toEuclideanLin y)) := by
  change ContDiff ℝ p (f ∘ Matrix.toEuclideanCLM (𝕜 := ℝ) W)
  exact hf.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) W).contDiff

/-- Linear coordinate-change chain rule (`work.tex:138, 616`): if `f` is `C^p`, then
`D^p(f ∘ W)(x) = (D^p f(W x))[W]^p`. -/
theorem iteratedFDeriv_comp_toEuclideanLin {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ p f) (W : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ p (fun y ↦ f (W.toEuclideanLin y)) x =
      tensorMatMul (iteratedFDeriv ℝ p f (W.toEuclideanLin x)) W := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) W
  have hfun : (fun y ↦ f (W.toEuclideanLin y)) = f ∘ L := by
    funext y
    simp [L]
  rw [hfun, L.iteratedFDeriv_comp_right hf x le_rfl, tensorMatMul_def, tensorAllMatMul_def]
  simp [L]

private lemma toEuclideanLin_inv_toEuclideanLin {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUnit W) (z : EuclideanSpace ℝ (Fin n)) :
    W.toEuclideanLin (W⁻¹.toEuclideanLin z) = z := by
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Matrix.mul_nonsing_inv W (W.isUnit_iff_isUnit_det.mp hW)]
  simp

/-- Averaged derivative tensor under an invertible linear coordinate change (`work.tex:616`):
if `f` is `C^p` and `IsUnit W`, then
`averagedDerivTensor (f ∘ W) p (W⁻¹ x) (W⁻¹ s) = (averagedDerivTensor f p x s)[W]^p`. -/
theorem averagedDerivTensor_comp_toEuclideanLin {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ p f) {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUnit W)
    (x s : EuclideanSpace ℝ (Fin n)) :
    averagedDerivTensor (fun y ↦ f (W.toEuclideanLin y)) p
        (W⁻¹.toEuclideanLin x) (W⁻¹.toEuclideanLin s) =
      tensorMatMul (averagedDerivTensor f p x s) W := by
  rw [averagedDerivTensor_def, averagedDerivTensor_def]
  have harg : ∀ t : ℝ,
      iteratedFDeriv ℝ p (fun y ↦ f (W.toEuclideanLin y))
          (W⁻¹.toEuclideanLin x + t • W⁻¹.toEuclideanLin s) =
        tensorMatMulCLM W (iteratedFDeriv ℝ p f (x + t • s)) := fun t ↦ by
    rw [iteratedFDeriv_comp_toEuclideanLin hf W, tensorMatMulCLM_apply]
    congr 2
    rw [map_add, map_smul, toEuclideanLin_inv_toEuclideanLin hW,
      toEuclideanLin_inv_toEuclideanLin hW]
  simp_rw [harg]
  rw [(tensorMatMulCLM W).intervalIntegral_comp_comm
    (intervalIntegrable_iteratedFDeriv_line hf x s), tensorMatMulCLM_apply]

open scoped Matrix.Norms.L2Operator in
/-- Linear coordinate change preserves operator-norm Lipschitz continuity of `D^p f` with
Lipschitz constant `L * ‖W‖ ^ (p + 1)`. -/
theorem hasLipschitzIteratedFDeriv_comp_toEuclideanLin {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : ContDiff ℝ p f)
    (hlip : Optimization.HasLipschitzIteratedFDeriv f p L) (W : Matrix (Fin n) (Fin n) ℝ) :
    Optimization.HasLipschitzIteratedFDeriv (fun y ↦ f (W.toEuclideanLin y)) p
      (L * ‖W‖ ^ (p + 1)) := by
  refine ⟨mul_nonneg hlip.nonneg (pow_nonneg (norm_nonneg W) _), fun x y ↦ ?_⟩
  rw [iteratedFDeriv_comp_toEuclideanLin hf W x, iteratedFDeriv_comp_toEuclideanLin hf W y,
    ← tensorMatMul_sub]
  have h1 := opNorm_tensorMatMul_le
    (iteratedFDeriv ℝ p f (W.toEuclideanLin x) - iteratedFDeriv ℝ p f (W.toEuclideanLin y)) W
  have h2 := hlip.norm_sub_le (W.toEuclideanLin x) (W.toEuclideanLin y)
  have hW : ‖W.toEuclideanLin (x - y)‖ ≤ ‖W‖ * ‖x - y‖ := by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.cstar_norm_def]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) W).le_opNorm (x - y)
  rw [← map_sub] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left hW hlip.nonneg)
  refine h1.trans ((mul_le_mul_of_nonneg_right h3 (pow_nonneg (norm_nonneg W) p)).trans_eq ?_)
  rw [pow_succ]; ring

end CoordinateChange

end Papers.arxiv_2301_11678
