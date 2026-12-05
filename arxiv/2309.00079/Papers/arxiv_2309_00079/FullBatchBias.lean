module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias D. Cattaneo, Jason M. Klusowski,
   Boris Shigida, "On the Implicit Bias of Adam", arXiv:2309.00079 (v4),
   https://arxiv.org/abs/2309.00079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00079.Algorithms
public import PaperLib.Optimization.FirstOrder.HeavyBall
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Full-Batch Implicit Bias of Adam and RMSProp

Formalization of the full-batch implicit-bias analysis, asymptotic limits, extreme regimes,
1D effective penalization potential, heavy-ball momentum reduction, hyperparameter discussion,
2D bilinear benchmark model, and full-batch RMSProp simplifications of *On the Implicit Bias
of Adam* (`arXiv:2309.00079v4`) by Matias D. Cattaneo, Jason M. Klusowski, and Boris Shigida.

## Main declarations

* `Papers.«arxiv-2309.00079».perturbedOneNormGradDeriv`, `normSqGradDeriv`: Coordinate derivatives
  of $\|\nabla E(\theta)\|_{1,\varepsilon}$ and $\|\nabla E(\theta)\|^2$.
* `Papers.«arxiv-2309.00079».fullBatchAdamBias`, `fullBatchAdamAsymptoticODEVec`: Asymptotic
  full-batch Adam bias term and modified ODE vector field.
* `Papers.«arxiv-2309.00079».fullBatchRMSPropInsideBias`,
  `fullBatchRMSPropOutsideAsymptoticODEVec`: Full-batch RMSProp bias and asymptotic ODE forms.
* `Papers.«arxiv-2309.00079».smallEpsAdamBias`, `smallEpsModifiedLoss`, `adamL1PenaltyCoeff`:
  Small-$\varepsilon$ bias, modified loss, and sign/monotonicity of the $\ell_1$ penalty
  coefficient.
* `Papers.«arxiv-2309.00079».largeEpsAdamBias`, `largeEpsModifiedLoss`, `heavyBallODEVec`,
  `gdModifiedLoss`, `heavyBallIter_fullBatch_succ_succ`: Large-$\varepsilon$ modified loss and
  heavy-ball / GD iteration and ODE reductions.
* `Papers.«arxiv-2309.00079».penalizationPotential1D`: Closed-form 1D penalization potential and
  regime classification.
* `Papers.«arxiv-2309.00079».bilinearLoss`: 2D bilinear loss and minimal gradient one-norm
  characterization on level hyperbolas.

## Source correspondence

* `main.tex`, Section 1, Eq. (1) (`eq:heavy-ball-regularization`) and Section 2, Example 2.1
  (`ex:heavy-ball`)
* `main.tex`, Section 2 (`sec:summary`, full-batch Adam and extreme regimes)
* `main.tex`, Section 2 (`table:Implicit Bias of Adam: Special Cases`, Table 1)
* `main.tex`, Section 2 (`fig:illustration-what-is-penalized`, Figure 1)
* `main.tex`, Section 4 (Simple Bilinear Model)
* `main.tex`, Appendices B.1 & C.1 (full-batch RMSProp)
-/

public section

namespace Papers.arxiv_2309_00079

open Set Filter
open scoped BigOperators Topology

private lemma tendsto_paramSpace {α : Type*} {l : Filter α} {p : ℕ}
    {u : α → ParamSpace p} {a : ParamSpace p}
    (h : ∀ j : Fin p, Tendsto (fun x ↦ (u x).ofLp j) l (𝓝 (a.ofLp j))) :
    Tendsto u l (𝓝 a) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr h)

/-! ### 1. Coordinate Derivatives of Gradient Norms -/

/-- Symmetry of mixed second partial derivatives $\nabla_{i j} f(\theta) = \nabla_{j i} f(\theta)$
for any $C^2$ scalar function $f : \mathbb{R}^p \to \mathbb{R}$. -/
lemma partial2_comm {p : ℕ} {f : ParamSpace p → ℝ}
    (hf : ContDiff ℝ (2 : ℕ) f) (i j : Fin p) (θ : ParamSpace p) :
    partial2 f i j θ = partial2 f j i θ := by
  have hderiv : DifferentiableAt ℝ (fderiv ℝ f) θ :=
    ((hf.fderiv_right (m := 1) (by decide)).differentiable (by decide)) θ
  have hfderiv : ∀ v : ParamSpace p, fderiv ℝ (fun x ↦ fderiv ℝ f x v) θ =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) θ) := fun v ↦
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp θ hderiv.hasFDerivAt).fderiv
  have hp1 : ∀ k : Fin p, partial1 f k = fun x ↦ fderiv ℝ f x (basisVec k) := fun k ↦ by
    ext x; rw [partial1_def, coordDeriv_def]
  rw [partial2_def, coordDeriv_def, hp1, hfderiv (basisVec j),
    partial2_def, coordDeriv_def, hp1, hfderiv (basisVec i)]
  exact ((hf.contDiffAt).isSymmSndFDerivAt (by simp)) (basisVec i) (basisVec j)

private lemma coordDeriv_sum_smul {p : ℕ} {f g : ParamSpace p → ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) {c : Fin p → ℝ} {θ : ParamSpace p}
    (hg : HasFDerivAt g (∑ i : Fin p, c i • fderiv ℝ (partial1 f i) θ) θ) (j : Fin p) :
    ∑ i : Fin p, partial2 f i j θ * c i = coordDeriv g j θ := by
  have hf2 : ContDiff ℝ (2 : ℕ) f := hf.of_le (by decide)
  rw [coordDeriv_def, hg.fderiv, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partial2_comm hf2 i j θ, partial2_def, coordDeriv_def]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Coordinate partial derivative formula for $\|\nabla f(\theta)\|_{1, \varepsilon}$. -/
noncomputable def perturbedOneNormGradDeriv {p : ℕ} (f : ParamSpace p → ℝ)
    (ε : ℝ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  ∑ i : Fin p, partial2 f i j θ * (partial1 f i θ / Real.sqrt ((partial1 f i θ) ^ 2 + ε))

/-- Definitional unfolding of `perturbedOneNormGradDeriv`. -/
lemma perturbedOneNormGradDeriv_def {p : ℕ} (f : ParamSpace p → ℝ)
    (ε : ℝ) (j : Fin p) (θ : ParamSpace p) :
    perturbedOneNormGradDeriv f ε j θ =
      ∑ i : Fin p, partial2 f i j θ * (partial1 f i θ / Real.sqrt ((partial1 f i θ) ^ 2 + ε)) := by
  rfl

/-- For any $C^4$ loss $f$ and $\varepsilon > 0$, `perturbedOneNormGradDeriv` equals
$\nabla_j \|\nabla f(\theta)\|_{1, \varepsilon}$. -/
theorem perturbedOneNormGradDeriv_eq_coordDeriv {p : ℕ} {f : ParamSpace p → ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) {ε : ℝ} (hε : 0 < ε) (j : Fin p) (θ : ParamSpace p) :
    perturbedOneNormGradDeriv f ε j θ =
      coordDeriv (fun x ↦ perturbedOneNorm ε (gradVec f x)) j θ := by
  have hterm : ∀ i : Fin p, HasFDerivAt (fun x ↦ Real.sqrt ((partial1 f i x) ^ 2 + ε))
      ((partial1 f i θ / Real.sqrt ((partial1 f i θ) ^ 2 + ε)) •
        fderiv ℝ (partial1 f i) θ) θ := fun i ↦ by
    have hsq : HasFDerivAt (fun x ↦ (partial1 f i x) ^ 2 + ε)
        ((2 * partial1 f i θ) • fderiv ℝ (partial1 f i) θ) θ := by
      convert (((differentiable_partial1 hf i θ).hasFDerivAt).pow 2).add_const ε using 1
      ext v; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]; ring
    refine ((Real.hasDerivAt_sqrt (by positivity)).comp_hasFDerivAt θ hsq).congr_fderiv ?_
    rw [smul_smul]; congr 1; ring
  refine coordDeriv_sum_smul hf ?_ j
  rw [show (fun x ↦ perturbedOneNorm ε (gradVec f x)) =
    fun x ↦ ∑ i : Fin p, Real.sqrt ((partial1 f i x) ^ 2 + ε) from
      funext fun x ↦ by simp_rw [perturbedOneNorm_def, gradVec_ofLp_apply]]
  exact HasFDerivAt.fun_sum fun i _ ↦ hterm i

/-- Coordinate partial derivative formula for $\|\nabla f(\theta)\|^2$. -/
noncomputable def normSqGradDeriv {p : ℕ} (f : ParamSpace p → ℝ)
    (j : Fin p) (θ : ParamSpace p) : ℝ :=
  2 * ∑ i : Fin p, partial2 f i j θ * partial1 f i θ

/-- Definitional unfolding of `normSqGradDeriv`. -/
lemma normSqGradDeriv_def {p : ℕ} (f : ParamSpace p → ℝ) (j : Fin p) (θ : ParamSpace p) :
    normSqGradDeriv f j θ = 2 * ∑ i : Fin p, partial2 f i j θ * partial1 f i θ := by rfl

private lemma differentiableAt_normSqGrad {p : ℕ} {f : ParamSpace p → ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) (θ : ParamSpace p) :
    DifferentiableAt ℝ (fun x ↦ ‖gradVec f x‖ ^ 2) θ := by
  rw [show (fun x ↦ ‖gradVec f x‖ ^ 2) = fun x ↦ ∑ i : Fin p, (partial1 f i x) ^ 2 from
    funext (norm_sq_gradVec_eq f)]
  exact DifferentiableAt.fun_sum fun i _ ↦ (differentiable_partial1 hf i θ).pow 2

/-- For any $C^4$ loss $f$, `normSqGradDeriv` equals $\nabla_j \|\nabla f(\theta)\|^2$. -/
theorem normSqGradDeriv_eq_coordDeriv {p : ℕ} {f : ParamSpace p → ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) (j : Fin p) (θ : ParamSpace p) :
    normSqGradDeriv f j θ = coordDeriv (fun x ↦ ‖gradVec f x‖ ^ 2) j θ := by
  have hsum : HasFDerivAt (fun x ↦ ‖gradVec f x‖ ^ 2)
      (∑ i : Fin p, (2 * partial1 f i θ) • fderiv ℝ (partial1 f i) θ) θ := by
    rw [show (fun x ↦ ‖gradVec f x‖ ^ 2) = fun x ↦ ∑ i : Fin p, (partial1 f i x) ^ 2 from
      funext (norm_sq_gradVec_eq f)]
    convert HasFDerivAt.fun_sum fun i _ ↦ ((differentiable_partial1 hf i θ).hasFDerivAt).pow 2
    simp
  rw [normSqGradDeriv, Finset.mul_sum]
  convert coordDeriv_sum_smul hf hsum j using 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- When all components of $\nabla f(\theta)$ are nonzero and $f$ is $C^4$, $\nabla_j
\|\nabla f(\theta)\|_1 = \sum_{i=1}^p \nabla_{i j} f(\theta) \mathrm{sign}(\nabla_i
f(\theta))$. -/
theorem oneNormGradDeriv_eq_coordDeriv {p : ℕ} {f : ParamSpace p → ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) {θ : ParamSpace p}
    (hgrad : ∀ i : Fin p, partial1 f i θ ≠ 0) (j : Fin p) :
    coordDeriv (fun x ↦ oneNorm (gradVec f x)) j θ =
      ∑ i : Fin p, partial2 f i j θ * Real.sign (partial1 f i θ) := by
  have hterm : ∀ i : Fin p, HasFDerivAt (fun x ↦ |partial1 f i x|)
      (Real.sign (partial1 f i θ) • fderiv ℝ (partial1 f i) θ) θ := fun i ↦ by
    have hg := (differentiable_partial1 hf i θ).hasFDerivAt
    rcases (hgrad i).lt_or_gt with hlt | hgt
    · rw [Real.sign_of_neg hlt, neg_one_smul]; exact hg.abs_of_neg hlt
    · rw [Real.sign_of_pos hgt, one_smul]; exact hg.abs_of_pos hgt
  refine (coordDeriv_sum_smul hf ?_ j).symm
  rw [show (fun x ↦ oneNorm (gradVec f x)) = fun x ↦ ∑ i : Fin p, |partial1 f i x| from
    funext fun x ↦ by simp_rw [oneNorm_def, gradVec_ofLp_apply]]
  exact HasFDerivAt.fun_sum fun i _ ↦ hterm i

/-! ### 2. Geometric Lag Identities and Convergence Lemmas -/

/-- Exact identity for $(1 - \gamma) \sum_{k=0}^n k \gamma^k$ when $\gamma \neq 1$. -/
theorem one_sub_mul_sum_nat_mul_pow_eq {γ : ℝ} (hγ : γ ≠ 1) (n : ℕ) :
    (1 - γ) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * γ ^ k =
      (γ / (1 - γ)) * (1 - γ ^ n) - (n : ℝ) * γ ^ (n + 1) := by
  have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]; push_cast; rw [pow_succ _ (n + 1)]
    field_simp [hne]; ring

/-- Closed-form identity for $2 \mathrm{AV}_\gamma^n[n - \cdot] + 1$ when $\gamma \in (0, 1)$. -/
theorem two_mul_expAvg_sub_add_one {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    2 * expAvg γ n (fun k ↦ ((n - k : ℕ) : ℝ)) + 1 =
      (1 + γ) / (1 - γ) - (2 * ((n : ℝ) + 1) * γ ^ (n + 1)) / (1 - γ ^ (n + 1)) := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.2.ne'
  have hpow : 1 - γ ^ (n + 1) ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_one₀ hγ.1.le hγ.2 (Nat.succ_ne_zero n)).ne'
  have href : rawExpAvg γ n (fun k ↦ ((n - k : ℕ) : ℝ)) =
      (1 - γ) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * γ ^ k := by
    have hr := Finset.sum_range_reflect (fun k ↦ γ ^ k * (1 - γ) * (k : ℝ)) (n + 1)
    simp only [Nat.add_sub_cancel] at hr
    rw [rawExpAvg_def, hr, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [expAvg_def, href, one_sub_mul_sum_nat_mul_pow_eq hγ.2.ne n]
  field_simp [h1γ, hpow]; rw [pow_succ _ n]; ring

private lemma tendsto_one_sub_pow_succ {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ 1 - γ ^ (n + 1)) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub
    ((tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2))

private lemma tendsto_nat_sq_mul_pow_atTop_nhds_zero {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * γ ^ n) atTop (𝓝 0) := by
  let s : ℝ := Real.sqrt γ
  have hs : s ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hγ.1, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hγ.2)⟩
  have hlim : Tendsto (fun n : ℕ ↦ (s * (1 + s) / (1 - s) ^ 3) * s ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs.1.le hs.2).const_mul
      (s * (1 + s) / (1 - s) ^ 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hγ.1.le n))
    (Eventually.of_forall fun n ↦ ?_)
  have hterm : (n : ℝ) ^ 2 * s ^ n ≤ ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * s ^ k :=
    Finset.single_le_sum (fun (k : ℕ) _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hs.1.le k))
      (Finset.mem_range.mpr (Nat.lt_succ_self n))
  rw [show (n : ℝ) ^ 2 * γ ^ n = ((n : ℝ) ^ 2 * s ^ n) * s ^ n by
    rw [← Real.sq_sqrt hγ.1.le, pow_right_comm, sq]; ring]
  exact mul_le_mul_of_nonneg_right (hterm.trans (sum_sq_mul_geom_le hs n)) (pow_nonneg hs.1.le n)

private lemma tendsto_nat_mul_pow_atTop_nhds_zero {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * γ ^ n) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nat_sq_mul_pow_atTop_nhds_zero hγ)
    (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hγ.1.le n))
    (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_right
      (by rw [sq]; exact_mod_cast Nat.le_mul_self n) (pow_nonneg hγ.1.le n))

/-- Asymptotic limit $2 \mathrm{AV}_\gamma^n[n - \cdot] + 1 \to \frac{1 + \gamma}{1 - \gamma}$
as $n \to \infty$ for $\gamma \in (0, 1)$. -/
theorem tendsto_two_mul_expAvg_sub_add_one {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ 2 * expAvg γ n (fun k ↦ ((n - k : ℕ) : ℝ)) + 1)
      atTop (𝓝 ((1 + γ) / (1 - γ))) := by
  rw [show (fun n : ℕ ↦ 2 * expAvg γ n (fun k ↦ ((n - k : ℕ) : ℝ)) + 1) =
      fun n : ℕ ↦ (1 + γ) / (1 - γ) - (2 * ((n : ℝ) + 1) * γ ^ (n + 1)) / (1 - γ ^ (n + 1)) by
    ext n; exact two_mul_expAvg_sub_add_one hγ n]
  have hpow : Tendsto (fun n : ℕ ↦ γ ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2)
  have hnum : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1) * γ ^ (n + 1)) atTop (𝓝 0) := by
    simpa [mul_add, add_mul, pow_succ', mul_comm, mul_assoc] using
      (((tendsto_nat_mul_pow_atTop_nhds_zero hγ).const_mul γ).add hpow).const_mul 2
  simpa using (tendsto_const_nhds (x := (1 + γ) / (1 - γ))).sub
    (hnum.div (tendsto_one_sub_pow_succ hγ) one_ne_zero)

/-- Asymptotic limit $\mathrm{AV}_\gamma^n[n - \cdot] \to \frac{\gamma}{1 - \gamma}$
as $n \to \infty$ for $\gamma \in (0, 1)$. -/
theorem tendsto_expAvg_sub {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ expAvg γ n (fun k ↦ ((n - k : ℕ) : ℝ))) atTop (𝓝 (γ / (1 - γ))) := by
  have hlim := ((tendsto_two_mul_expAvg_sub_add_one hγ).sub
    (tendsto_const_nhds (x := (1 : ℝ)))).div_const 2
  convert hlim using 1; · ext n; ring
  · congr 1; field_simp [sub_ne_zero.mpr hγ.2.ne']; ring

private lemma tendsto_rawExpAvg_Ico_sum {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {a : ℕ → ℝ} {c K : ℝ} (hK : 0 ≤ K) (ha : ∀ l : ℕ, |a l - c| ≤ K * ρ ^ (l + 1)) :
    Tendsto (fun n : ℕ ↦ rawExpAvg ρ n (fun k ↦ ∑ l ∈ Finset.Ico k n, a l))
      atTop (𝓝 ((ρ / (1 - ρ)) * c)) := by
  have hdecomp : (fun n : ℕ ↦ rawExpAvg ρ n (fun k ↦ ∑ l ∈ Finset.Ico k n, a l)) =
      fun n ↦ c * rawExpAvg ρ n (fun k ↦ ((n - k : ℕ) : ℝ)) +
        rawExpAvg ρ n (fun k ↦ ∑ l ∈ Finset.Ico k n, (a l - c)) := by
    ext n; simp_rw [rawExpAvg_def]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ∑ l ∈ Finset.Ico k n, a l =
      c * ((n - k : ℕ) : ℝ) + ∑ l ∈ Finset.Ico k n, (a l - c) by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring]
    ring
  have hmain : Tendsto (fun n : ℕ ↦ c * rawExpAvg ρ n (fun k ↦ ((n - k : ℕ) : ℝ)))
      atTop (𝓝 ((ρ / (1 - ρ)) * c)) := by
    rw [show (fun n : ℕ ↦ c * rawExpAvg ρ n (fun k ↦ ((n - k : ℕ) : ℝ))) =
        fun n ↦ c * ((1 - ρ ^ (n + 1)) * expAvg ρ n (fun k ↦ ((n - k : ℕ) : ℝ))) from
      funext fun n ↦ by rw [expAvg_def]; field_simp
        [sub_ne_zero.mpr (pow_lt_one₀ hρ.1.le hρ.2 (Nat.succ_ne_zero n)).ne']]
    simpa [mul_comm, mul_assoc, mul_left_comm] using
      ((tendsto_one_sub_pow_succ hρ).mul (tendsto_expAvg_sub hρ)).const_mul c
  have herr_bd : ∀ n : ℕ, |rawExpAvg ρ n (fun k ↦ ∑ l ∈ Finset.Ico k n, (a l - c))| ≤
      (1 - ρ) * K * (((n : ℝ) ^ 2 + (n : ℝ)) * ρ ^ (n + 1)) := fun n ↦ by
    rw [rawExpAvg_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun _ ↦ (1 - ρ) * K * ((n : ℝ) * ρ ^ (n + 1)))
        fun k hk ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring)
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hw : 0 ≤ ρ ^ (n - k) * (1 - ρ) :=
      mul_nonneg (pow_nonneg hρ.1.le _) (sub_nonneg.mpr hρ.2.le)
    have hinner : |∑ l ∈ Finset.Ico k n, (a l - c)| ≤ (n : ℝ) * (K * ρ ^ (k + 1)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun l hl ↦
        (ha l).trans <| mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.1.le hρ.2.le
          (Nat.succ_le_succ (Finset.mem_Ico.mp hl).1)) hK).trans <| by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n k))
          (mul_nonneg hK (pow_nonneg hρ.1.le _))
    rw [abs_mul, abs_of_nonneg hw]
    exact (mul_le_mul_of_nonneg_left hinner hw).trans_eq (by
      rw [show ρ ^ (n - k) * (1 - ρ) * ((n : ℝ) * (K * ρ ^ (k + 1))) =
          (1 - ρ) * K * ((n : ℝ) * (ρ ^ (n - k) * ρ ^ (k + 1))) by ring,
        ← pow_add, show n - k + (k + 1) = n + 1 by omega])
  have hzero : Tendsto (fun n : ℕ ↦ (1 - ρ) * K * (((n : ℝ) ^ 2 + (n : ℝ)) * ρ ^ (n + 1)))
      atTop (𝓝 0) := by
    simpa [pow_succ', mul_comm, mul_assoc, add_mul, mul_add] using
      (((tendsto_nat_sq_mul_pow_atTop_nhds_zero hρ).const_mul ρ).add
        ((tendsto_nat_mul_pow_atTop_nhds_zero hρ).const_mul ρ)).const_mul ((1 - ρ) * K)
  rw [hdecomp]
  simpa using hmain.add ((tendsto_zero_iff_abs_tendsto_zero _).mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall herr_bd))

/-! ### 3. Full-Batch Simplifications for Adam and RMSProp -/

/-- Constant full-batch loss sequence $E_k \equiv E$. -/
def fullBatchLoss {p : ℕ} (f : ParamSpace p → ℝ) : ℕ → ParamSpace p → ℝ := fun _ ↦ f

/-- Definitional unfolding of `fullBatchLoss`. -/
lemma fullBatchLoss_def {p : ℕ} (f : ParamSpace p → ℝ) : fullBatchLoss f = fun _ ↦ f := by rfl

@[simp]
lemma fullBatchLoss_apply {p : ℕ} (f : ParamSpace p → ℝ) (k : ℕ) : fullBatchLoss f k = f := by rfl

/-- Step-$n$ full-batch formula for $M_j^{(n)}(\theta)$ in Adam. -/
theorem adamM_fullBatch {p : ℕ} (f : ParamSpace p → ℝ) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    adamM (fullBatchLoss f) β n j θ = partial1 f j θ := by
  rw [adamM_def]; exact expAvg_const hβ n (partial1 f j θ)

/-- Step-$n$ full-batch formula for $R_j^{(n)}(\theta)$ in Adam with $\varepsilon$ inside. -/
theorem adamInsideR_fullBatch {p : ℕ} (f : ParamSpace p → ℝ) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    adamInsideR (fullBatchLoss f) ρ ε n j θ = Real.sqrt ((partial1 f j θ) ^ 2 + ε) := by
  rw [adamInsideR_def]
  exact expAvg_const hρ n ((partial1 f j θ) ^ 2) ▸ rfl

/-- Step-$n$ full-batch formula for $\bar{L}_j^{(n)}(\theta)$ in Adam with $\varepsilon$ inside. -/
theorem adamInsideLBar_fullBatch {p : ℕ} (f : ParamSpace p → ℝ)
    {β ρ : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    adamInsideLBar (fullBatchLoss f) β ρ ε n j θ = perturbedOneNormGradDeriv f ε j θ := by
  rw [adamInsideLBar_def, show (fun k : ℕ ↦ ∑ i : Fin p, partial2 (fullBatchLoss f k) i j θ *
      (adamM (fullBatchLoss f) β n i θ / adamInsideR (fullBatchLoss f) ρ ε n i θ)) =
      fun _ ↦ perturbedOneNormGradDeriv f ε j θ from funext fun _ ↦
    Finset.sum_congr rfl fun i _ ↦ by
      rw [fullBatchLoss_apply, adamM_fullBatch f hβ, adamInsideR_fullBatch f hρ], expAvg_const hβ n]

/-- Step-$n$ full-batch formula for $\bar{P}_j^{(n)}(\theta)$ in Adam with $\varepsilon$ inside. -/
theorem adamInsidePBar_fullBatch {p : ℕ} (f : ParamSpace p → ℝ)
    {β ρ : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    adamInsidePBar (fullBatchLoss f) β ρ ε n j θ =
      partial1 f j θ * perturbedOneNormGradDeriv f ε j θ := by
  rw [adamInsidePBar_def, show (fun k : ℕ ↦ partial1 (fullBatchLoss f k) j θ *
      ∑ i : Fin p, partial2 (fullBatchLoss f k) i j θ *
        (adamM (fullBatchLoss f) β n i θ / adamInsideR (fullBatchLoss f) ρ ε n i θ)) =
      fun _ ↦ partial1 f j θ * perturbedOneNormGradDeriv f ε j θ from funext fun _ ↦ by
    rw [fullBatchLoss_apply]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [adamM_fullBatch f hβ, adamInsideR_fullBatch f hρ], expAvg_const hρ n]

private lemma sum_Ico_adamInside_fullBatch {p : ℕ} (f : ParamSpace p → ℝ)
    {β ρ : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (ε : ℝ) (k n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    (∑ i : Fin p, partial2 (fullBatchLoss f k) i j θ *
      ∑ l ∈ Finset.Ico k n,
        adamM (fullBatchLoss f) β l i θ / adamInsideR (fullBatchLoss f) ρ ε l i θ) =
      ((n - k : ℕ) : ℝ) * perturbedOneNormGradDeriv f ε j θ := by
  rw [perturbedOneNormGradDeriv, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [fullBatchLoss_apply, adamM_fullBatch f hβ, adamInsideR_fullBatch f hρ,
    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring

/-- Step-$n$ full-batch formula for $L_j^{(n)}(\theta)$ in Adam with $\varepsilon$ inside. -/
theorem adamInsideL_fullBatch {p : ℕ} (f : ParamSpace p → ℝ)
    {β ρ : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    adamInsideL (fullBatchLoss f) β ρ ε n j θ =
      expAvg β n (fun k ↦ ((n - k : ℕ) : ℝ)) * perturbedOneNormGradDeriv f ε j θ := by
  rw [adamInsideL_def, expAvg_def, expAvg_def, rawExpAvg_def, rawExpAvg_def, mul_assoc,
    Finset.sum_mul]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [sum_Ico_adamInside_fullBatch f hβ hρ]; ring

/-- Step-$n$ full-batch formula for $P_j^{(n)}(\theta)$ in Adam with $\varepsilon$ inside. -/
theorem adamInsideP_fullBatch {p : ℕ} (f : ParamSpace p → ℝ)
    {β ρ : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    adamInsideP (fullBatchLoss f) β ρ ε n j θ =
      expAvg ρ n (fun k ↦ ((n - k : ℕ) : ℝ)) *
        (partial1 f j θ * perturbedOneNormGradDeriv f ε j θ) := by
  rw [adamInsideP_def, expAvg_def, expAvg_def, rawExpAvg_def, rawExpAvg_def, mul_assoc,
    Finset.sum_mul]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [sum_Ico_adamInside_fullBatch f hβ hρ, fullBatchLoss_apply]; ring

/-- Closed-form asymptotic full-batch Adam bias term. -/
noncomputable def fullBatchAdamBias {p : ℕ} (f : ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  (h / 2) * ((1 + β) / (1 - β) - (1 + ρ) / (1 - ρ) +
      ((1 + ρ) / (1 - ρ)) * (ε / ((partial1 f j θ) ^ 2 + ε))) *
    perturbedOneNormGradDeriv f ε j θ

/-- Definitional unfolding of `fullBatchAdamBias`. -/
lemma fullBatchAdamBias_def {p : ℕ} (f : ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (j : Fin p) (θ : ParamSpace p) :
    fullBatchAdamBias f β ρ ε h j θ =
      (h / 2) * ((1 + β) / (1 - β) - (1 + ρ) / (1 - ρ) +
          ((1 + ρ) / (1 - ρ)) * (ε / ((partial1 f j θ) ^ 2 + ε))) *
        perturbedOneNormGradDeriv f ε j θ := by rfl

/-- Asymptotic full-batch Adam modified ODE vector field. -/
noncomputable def fullBatchAdamAsymptoticODEVec {p : ℕ} (f : ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ : ParamSpace p) : ParamSpace p :=
  WithLp.toLp 2 fun j : Fin p ↦
    -(1 / Real.sqrt ((partial1 f j θ) ^ 2 + ε)) *
      (partial1 f j θ + fullBatchAdamBias f β ρ ε h j θ)

/-- Definitional unfolding of `fullBatchAdamAsymptoticODEVec`. -/
lemma fullBatchAdamAsymptoticODEVec_def {p : ℕ} (f : ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ : ParamSpace p) :
    fullBatchAdamAsymptoticODEVec f β ρ ε h θ = WithLp.toLp 2 fun j : Fin p ↦
      -(1 / Real.sqrt ((partial1 f j θ) ^ 2 + ε)) *
        (partial1 f j θ + fullBatchAdamBias f β ρ ε h j θ) := by rfl

/-- Coordinate evaluation of `fullBatchAdamAsymptoticODEVec`. -/
@[simp]
lemma fullBatchAdamAsymptoticODEVec_ofLp_apply {p : ℕ} (f : ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ : ParamSpace p) (j : Fin p) :
    (fullBatchAdamAsymptoticODEVec f β ρ ε h θ).ofLp j =
      -(1 / Real.sqrt ((partial1 f j θ) ^ 2 + ε)) *
        (partial1 f j θ + fullBatchAdamBias f β ρ ε h j θ) := by rfl

/-- Exact step-$n$ coordinate representation of `adamInsideODEVec` on full-batch losses. -/
theorem adamInsideODEVec_fullBatch_apply {p : ℕ} (f : ParamSpace p → ℝ)
    {β ρ ε : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (h : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    (adamInsideODEVec (fullBatchLoss f) β ρ ε h n θ).ofLp j =
      -(1 / Real.sqrt ((partial1 f j θ) ^ 2 + ε)) *
        (partial1 f j θ + (h / 2) *
          ((2 * expAvg β n (fun k ↦ ((n - k : ℕ) : ℝ)) + 1) -
           (2 * expAvg ρ n (fun k ↦ ((n - k : ℕ) : ℝ)) + 1) +
           (2 * expAvg ρ n (fun k ↦ ((n - k : ℕ) : ℝ)) + 1) *
             (ε / ((partial1 f j θ) ^ 2 + ε))) *
          perturbedOneNormGradDeriv f ε j θ) := by
  have hden : 0 < (partial1 f j θ) ^ 2 + ε := by positivity
  rw [adamInsideODEVec_ofLp_apply, adamM_fullBatch f hβ, adamInsideR_fullBatch f hρ,
    adamInsideP_fullBatch f hβ hρ, adamInsidePBar_fullBatch f hβ hρ,
    adamInsideL_fullBatch f hβ hρ, adamInsideLBar_fullBatch f hβ hρ,
    show Real.sqrt ((partial1 f j θ) ^ 2 + ε) ^ 3 = ((partial1 f j θ) ^ 2 + ε) *
      Real.sqrt ((partial1 f j θ) ^ 2 + ε) by rw [pow_succ, Real.sq_sqrt hden.le]]
  field_simp [(Real.sqrt_pos.mpr hden).ne', hden.ne']; ring

/-- Convergence of the $n$-th step full-batch Adam modified ODE vector field to
`fullBatchAdamAsymptoticODEVec` as $n \to \infty$. -/
theorem tendsto_adamInsideODEVec_fullBatch {p : ℕ} (f : ParamSpace p → ℝ)
    {β ρ ε : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (h : ℝ) (θ : ParamSpace p) :
    Tendsto (fun n ↦ adamInsideODEVec (fullBatchLoss f) β ρ ε h n θ)
      atTop (𝓝 (fullBatchAdamAsymptoticODEVec f β ρ ε h θ)) := by
  refine tendsto_paramSpace fun j ↦ ?_
  simp_rw [adamInsideODEVec_fullBatch_apply f hβ hρ hε h _ j θ]
  have hB := tendsto_two_mul_expAvg_sub_add_one hρ
  exact ((((((tendsto_two_mul_expAvg_sub_add_one hβ).sub hB).add
    (hB.mul_const (ε / ((partial1 f j θ) ^ 2 + ε)))).const_mul (h / 2)).mul_const
    (perturbedOneNormGradDeriv f ε j θ)).const_add (partial1 f j θ)).const_mul
    (-(1 / Real.sqrt ((partial1 f j θ) ^ 2 + ε)))

/-- Step-$n$ full-batch formula for $R_j^{(n)}(\theta)$ in RMSProp with $\varepsilon$ inside. -/
theorem rmspropInsideR_fullBatch {p : ℕ} (f : ParamSpace p → ℝ)
    (ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    rmspropInsideR (fullBatchLoss f) ρ ε n j θ =
      Real.sqrt ((partial1 f j θ) ^ 2 * (1 - ρ ^ (n + 1)) + ε) := by
  rw [rmspropInsideR_def]
  simp only [fullBatchLoss_apply, rawExpAvg_const, mul_comm]

/-- Step-$n$ full-batch formula for $P_j^{(n)}(\theta)$ in RMSProp with $\varepsilon$ inside. -/
theorem rmspropInsideP_fullBatch {p : ℕ} (f : ParamSpace p → ℝ)
    (ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    rmspropInsideP (fullBatchLoss f) ρ ε n j θ =
      ∑ k ∈ Finset.range (n + 1), ρ ^ (n - k) * (1 - ρ) * partial1 f j θ *
        ∑ i : Fin p, partial2 f i j θ *
          ∑ l ∈ Finset.Ico k n,
            partial1 f i θ / Real.sqrt ((partial1 f i θ) ^ 2 * (1 - ρ ^ (l + 1)) + ε) := by
  rw [rmspropInsideP_def, rawExpAvg_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [fullBatchLoss_apply, rmspropInsideR_fullBatch]; ring

/-- Step-$n$ full-batch formula for $\bar{P}_j^{(n)}(\theta)$ in RMSProp with $\varepsilon$
inside. -/
theorem rmspropInsidePBar_fullBatch {p : ℕ} (f : ParamSpace p → ℝ)
    (ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    rmspropInsidePBar (fullBatchLoss f) ρ ε n j θ =
      (1 - ρ ^ (n + 1)) * partial1 f j θ * ∑ i : Fin p, partial2 f i j θ *
        (partial1 f i θ / Real.sqrt ((partial1 f i θ) ^ 2 * (1 - ρ ^ (n + 1)) + ε)) := by
  rw [rmspropInsidePBar_def]
  simp only [fullBatchLoss_apply, rmspropInsideR_fullBatch, rawExpAvg_const, mul_assoc]

/-- Asymptotic full-batch bias term for RMSProp with $\varepsilon$ inside. -/
noncomputable def fullBatchRMSPropInsideBias {p : ℕ} (f : ParamSpace p → ℝ)
    (ρ ε h : ℝ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  (h / 2) * (-(2 * ρ) / (1 - ρ) +
      ((1 + ρ) / (1 - ρ)) * (ε / ((partial1 f j θ) ^ 2 + ε))) *
    perturbedOneNormGradDeriv f ε j θ

/-- Definitional unfolding of `fullBatchRMSPropInsideBias`. -/
lemma fullBatchRMSPropInsideBias_def {p : ℕ} (f : ParamSpace p → ℝ)
    (ρ ε h : ℝ) (j : Fin p) (θ : ParamSpace p) :
    fullBatchRMSPropInsideBias f ρ ε h j θ =
      (h / 2) * (-(2 * ρ) / (1 - ρ) +
          ((1 + ρ) / (1 - ρ)) * (ε / ((partial1 f j θ) ^ 2 + ε))) *
        perturbedOneNormGradDeriv f ε j θ := by rfl

/-- For $\rho \neq 1$, the asymptotic full-batch bias of RMSProp with $\varepsilon$ inside
coincides with the $\beta = 0$ specialization of `fullBatchAdamBias`. -/
theorem fullBatchRMSPropInsideBias_eq_fullBatchAdamBias_zero {p : ℕ} (f : ParamSpace p → ℝ)
    {ρ : ℝ} (hρ : ρ ≠ 1) (ε h : ℝ) (j : Fin p) (θ : ParamSpace p) :
    fullBatchRMSPropInsideBias f ρ ε h j θ = fullBatchAdamBias f 0 ρ ε h j θ := by
  unfold fullBatchRMSPropInsideBias fullBatchAdamBias
  rw [show (1 + (0 : ℝ)) / (1 - 0) - (1 + ρ) / (1 - ρ) = -(2 * ρ) / (1 - ρ) by
    field_simp [sub_ne_zero.mpr hρ.symm]; ring]

private lemma rmspropInside_quot_diff_le {g ρ ε : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (l : ℕ) :
    |g / Real.sqrt (g ^ 2 * (1 - ρ ^ (l + 1)) + ε) - g / Real.sqrt (g ^ 2 + ε)| ≤
      (|g| ^ 3 / (2 * ε * Real.sqrt ε)) * ρ ^ (l + 1) := by
  let A := g ^ 2 * (1 - ρ ^ (l + 1)) + ε; let B := g ^ 2 + ε
  have hA : ε ≤ A := le_add_of_nonneg_left
    (mul_nonneg (sq_nonneg g) (sub_nonneg.mpr (pow_le_one₀ hρ.1.le hρ.2.le)))
  have hB : ε ≤ B := le_add_of_nonneg_left (sq_nonneg g)
  have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsA := Real.sqrt_le_sqrt hA; have hsB := Real.sqrt_le_sqrt hB
  have hs_pos : 0 < Real.sqrt B + Real.sqrt A := by positivity
  have hdiff : g / Real.sqrt A - g / Real.sqrt B = g * ((g ^ 2 * ρ ^ (l + 1)) /
      (Real.sqrt A * Real.sqrt B * (Real.sqrt B + Real.sqrt A))) := by
    have hsq : Real.sqrt B ^ 2 - Real.sqrt A ^ 2 = g ^ 2 * ρ ^ (l + 1) := by
      rw [Real.sq_sqrt (hε.le.trans hB), Real.sq_sqrt (hε.le.trans hA)]; dsimp [A, B]; ring
    rw [← hsq]; field_simp [(hsε.trans_le hsA).ne', (hsε.trans_le hsB).ne', hs_pos.ne']; ring
  have hden_ge : 2 * ε * Real.sqrt ε ≤
      Real.sqrt A * Real.sqrt B * (Real.sqrt B + Real.sqrt A) :=
    (show 2 * ε * Real.sqrt ε = Real.sqrt ε * Real.sqrt ε * (Real.sqrt ε + Real.sqrt ε) by
      rw [← sq, Real.sq_sqrt hε.le]; ring).trans_le (by gcongr)
  have hnn : 0 ≤ g ^ 2 * ρ ^ (l + 1) := mul_nonneg (sq_nonneg g) (pow_nonneg hρ.1.le _)
  change |g / Real.sqrt A - g / Real.sqrt B| ≤ _
  rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg hnn (by positivity))]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hnn (by positivity) hden_ge)
    (abs_nonneg _)).trans_eq (by rw [← sq_abs g]; ring)

/-- Asymptotic convergence of `rmspropInsideODEVec` on full-batch losses to
`fullBatchAdamAsymptoticODEVec` at $\beta = 0$. -/
theorem tendsto_rmspropInsideODEVec_fullBatch {p : ℕ} (f : ParamSpace p → ℝ)
    {ρ ε : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) (h : ℝ) (θ : ParamSpace p) :
    Tendsto (fun n ↦ rmspropInsideODEVec (fullBatchLoss f) ρ ε h n θ)
      atTop (𝓝 (fullBatchAdamAsymptoticODEVec f 0 ρ ε h θ)) := by
  refine tendsto_paramSpace fun j ↦ ?_
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.2.ne'
  have hden_j : 0 < (partial1 f j θ) ^ 2 + ε := by positivity
  have hR_pos : ∀ i : Fin p, 0 < Real.sqrt ((partial1 f i θ) ^ 2 + ε) := fun i ↦
    Real.sqrt_pos.mpr (by positivity)
  have hR : ∀ i : Fin p, Tendsto (fun n ↦ rmspropInsideR (fullBatchLoss f) ρ ε n i θ)
      atTop (𝓝 (Real.sqrt ((partial1 f i θ) ^ 2 + ε))) := fun i ↦ by
    simp_rw [rmspropInsideR_fullBatch]
    simpa using (((tendsto_one_sub_pow_succ hρ).const_mul ((partial1 f i θ) ^ 2)).add_const ε).sqrt
  have hP : Tendsto (fun n ↦ rmspropInsideP (fullBatchLoss f) ρ ε n j θ)
      atTop (𝓝 ((ρ / (1 - ρ)) * (partial1 f j θ * perturbedOneNormGradDeriv f ε j θ))) := by
    convert (tendsto_finsetSum Finset.univ fun i _ ↦ (tendsto_rawExpAvg_Ico_sum hρ (by positivity)
      (rmspropInside_quot_diff_le hρ hε) (a := fun l ↦ partial1 f i θ /
        Real.sqrt ((partial1 f i θ) ^ 2 * (1 - ρ ^ (l + 1)) + ε))).const_mul
      (partial2 f i j θ)).const_mul (partial1 f j θ) using 1
    · ext n; rw [rmspropInsideP_fullBatch]; simp_rw [rawExpAvg_def, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun l _ ↦ by ring
    · congr 1; simp_rw [perturbedOneNormGradDeriv_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_grad : Tendsto (fun n ↦ ∑ i : Fin p, partial2 (fullBatchLoss f n) i j θ *
      (partial1 (fullBatchLoss f n) i θ / rmspropInsideR (fullBatchLoss f) ρ ε n i θ))
      atTop (𝓝 (perturbedOneNormGradDeriv f ε j θ)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦
      ((tendsto_const_nhds (x := partial1 f i θ)).div (hR i) (hR_pos i).ne').const_mul
        (partial2 f i j θ)
  have hPBar : Tendsto (fun n ↦ rmspropInsidePBar (fullBatchLoss f) ρ ε n j θ)
      atTop (𝓝 (partial1 f j θ * perturbedOneNormGradDeriv f ε j θ)) := by
    simpa [rmspropInsidePBar_fullBatch, rmspropInsideR_fullBatch, fullBatchLoss_apply, mul_assoc]
      using ((tendsto_one_sub_pow_succ hρ).mul_const (partial1 f j θ)).mul hsum_grad
  convert (((tendsto_const_nhds (x := -partial1 f j θ)).div (hR j) (hR_pos j).ne').add
    ((((((hP.const_mul 2).add hPBar).const_mul (partial1 f j θ)).div
      (((hR j).pow 3).const_mul 2) (by positivity)).sub
      (hsum_grad.div ((hR j).const_mul 2) (by positivity))).const_mul h)) using 1
  · ext n; simp only [rmspropInsideODEVec_ofLp_apply, Pi.div_apply, fullBatchLoss_apply]
  · congr 1; simp only [fullBatchAdamAsymptoticODEVec_ofLp_apply]
    rw [← fullBatchRMSPropInsideBias_eq_fullBatchAdamBias_zero f hρ.2.ne,
      fullBatchRMSPropInsideBias_def, show Real.sqrt ((partial1 f j θ) ^ 2 + ε) ^ 3 =
        ((partial1 f j θ) ^ 2 + ε) * Real.sqrt ((partial1 f j θ) ^ 2 + ε) by
      rw [pow_succ, Real.sq_sqrt hden_j.le]]
    field_simp [(hR_pos j).ne', hden_j.ne', h1ρ]; ring

/-- Step-$n$ full-batch formula for $R_j^{(n)}(\theta)$ in RMSProp with $\varepsilon$ outside. -/
theorem rmspropOutsideR_fullBatch {p : ℕ} (f : ParamSpace p → ℝ)
    (ρ : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    rmspropOutsideR (fullBatchLoss f) ρ n j θ =
      |partial1 f j θ| * Real.sqrt (1 - ρ ^ (n + 1)) := by
  rw [rmspropOutsideR_def]; simp only [fullBatchLoss_apply, rawExpAvg_const]
  rw [mul_comm _ ((partial1 f j θ) ^ 2), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    mul_comm]

/-- Step-$n$ full-batch formula for $P_j^{(n)}(\theta)$ in RMSProp with $\varepsilon$ outside. -/
theorem rmspropOutsideP_fullBatch {p : ℕ} (f : ParamSpace p → ℝ)
    (ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    rmspropOutsideP (fullBatchLoss f) ρ ε n j θ =
      ∑ k ∈ Finset.range (n + 1), ρ ^ (n - k) * (1 - ρ) * partial1 f j θ *
        ∑ i : Fin p, partial2 f i j θ *
          ∑ l ∈ Finset.Ico k n,
            partial1 f i θ / (|partial1 f i θ| * Real.sqrt (1 - ρ ^ (l + 1)) + ε) := by
  rw [rmspropOutsideP_def, rawExpAvg_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [fullBatchLoss_apply, rmspropOutsideR_fullBatch]; ring

/-- Step-$n$ full-batch formula for $\bar{P}_j^{(n)}(\theta)$ in RMSProp with $\varepsilon$
outside. -/
theorem rmspropOutsidePBar_fullBatch {p : ℕ} (f : ParamSpace p → ℝ)
    (ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    rmspropOutsidePBar (fullBatchLoss f) ρ ε n j θ =
      (1 - ρ ^ (n + 1)) * partial1 f j θ * ∑ i : Fin p, partial2 f i j θ *
        (partial1 f i θ / (|partial1 f i θ| * Real.sqrt (1 - ρ ^ (n + 1)) + ε)) := by
  rw [rmspropOutsidePBar_def]
  simp only [fullBatchLoss_apply, rmspropOutsideR_fullBatch, rawExpAvg_const, mul_assoc]

private lemma div_abs_eq_sign {x : ℝ} (hx : x ≠ 0) : x / |x| = Real.sign x := by
  rcases hx.lt_or_gt with hlt | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt, div_neg, div_self hlt.ne]
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt, div_self hgt.ne']

/-- Asymptotic ($\varepsilon \to 0$, $n \to \infty$) full-batch modified ODE vector field for
RMSProp with $\varepsilon$ outside the square root. -/
noncomputable def fullBatchRMSPropOutsideAsymptoticODEVec {p : ℕ} (f : ParamSpace p → ℝ)
    (ρ h : ℝ) (θ : ParamSpace p) : ParamSpace p :=
  WithLp.toLp 2 fun j : Fin p ↦
    -Real.sign (partial1 f j θ) + h * (ρ / (1 - ρ)) *
      ((∑ i : Fin p, partial2 f i j θ * Real.sign (partial1 f i θ)) / |partial1 f j θ|)

/-- Definitional unfolding of `fullBatchRMSPropOutsideAsymptoticODEVec`. -/
lemma fullBatchRMSPropOutsideAsymptoticODEVec_def {p : ℕ} (f : ParamSpace p → ℝ)
    (ρ h : ℝ) (θ : ParamSpace p) :
    fullBatchRMSPropOutsideAsymptoticODEVec f ρ h θ = WithLp.toLp 2 fun j : Fin p ↦
      -Real.sign (partial1 f j θ) + h * (ρ / (1 - ρ)) *
        ((∑ i : Fin p, partial2 f i j θ * Real.sign (partial1 f i θ)) / |partial1 f j θ|) := by
  rfl

/-- Coordinate evaluation of `fullBatchRMSPropOutsideAsymptoticODEVec`. -/
@[simp]
lemma fullBatchRMSPropOutsideAsymptoticODEVec_ofLp_apply {p : ℕ} (f : ParamSpace p → ℝ)
    (ρ h : ℝ) (θ : ParamSpace p) (j : Fin p) :
    (fullBatchRMSPropOutsideAsymptoticODEVec f ρ h θ).ofLp j =
      -Real.sign (partial1 f j θ) + h * (ρ / (1 - ρ)) *
        ((∑ i : Fin p, partial2 f i j θ * Real.sign (partial1 f i θ)) / |partial1 f j θ|) := by
  rfl

/-- Equivalence of the sign form and the $\nabla_j \|\nabla E(\theta)\|_1$ form of
`fullBatchRMSPropOutsideAsymptoticODEVec` whenever all gradient components are nonzero. -/
theorem fullBatchRMSPropOutsideAsymptoticODEVec_apply_eq {p : ℕ} {f : ParamSpace p → ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) {θ : ParamSpace p}
    (hgrad : ∀ i : Fin p, partial1 f i θ ≠ 0) (ρ h : ℝ) (j : Fin p) :
    (fullBatchRMSPropOutsideAsymptoticODEVec f ρ h θ).ofLp j =
      |partial1 f j θ|⁻¹ *
        (-partial1 f j θ + h * (ρ / (1 - ρ)) * coordDeriv (fun x ↦ oneNorm (gradVec f x)) j θ) := by
  rw [oneNormGradDeriv_eq_coordDeriv hf hgrad j, fullBatchRMSPropOutsideAsymptoticODEVec_ofLp_apply,
    ← div_abs_eq_sign (hgrad j)]; ring

private lemma sign_div_sqrt_diff_le {g ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hg : g ≠ 0) (l : ℕ) :
    |Real.sign g / Real.sqrt (1 - ρ ^ (l + 1)) - Real.sign g| ≤
      (1 / Real.sqrt (1 - ρ)) * ρ ^ (l + 1) := by
  have h1s : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hrad_ge : 1 - ρ ≤ 1 - ρ ^ (l + 1) := by
    linarith [show ρ ^ (l + 1) ≤ ρ by
      simpa using pow_le_pow_of_le_one hρ.1.le hρ.2.le (Nat.le_add_left 1 l)]
  have hs_pos : 0 < Real.sqrt (1 - ρ ^ (l + 1)) := Real.sqrt_pos.mpr (h1s.trans_le hrad_ge)
  have hsum_ne : 0 < 1 + Real.sqrt (1 - ρ ^ (l + 1)) := by positivity
  have hdiff : Real.sign g / Real.sqrt (1 - ρ ^ (l + 1)) - Real.sign g = Real.sign g *
      (ρ ^ (l + 1) / (Real.sqrt (1 - ρ ^ (l + 1)) * (1 + Real.sqrt (1 - ρ ^ (l + 1))))) := by
    field_simp [hs_pos.ne', hsum_ne.ne']
    rw [show Real.sign g * (1 - Real.sqrt (1 - ρ ^ (l + 1))) * (1 + Real.sqrt (1 - ρ ^ (l + 1))) =
        Real.sign g * (1 - Real.sqrt (1 - ρ ^ (l + 1)) ^ 2) by ring,
      Real.sq_sqrt (h1s.le.trans hrad_ge)]; ring
  have hsign_abs : |Real.sign g| = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero _ hg with hs | hs <;> simp [hs]
  have hden_ge : Real.sqrt (1 - ρ) ≤
      Real.sqrt (1 - ρ ^ (l + 1)) * (1 + Real.sqrt (1 - ρ ^ (l + 1))) := by
    simpa using mul_le_mul (Real.sqrt_le_sqrt hrad_ge)
      (by linarith [Real.sqrt_nonneg (1 - ρ ^ (l + 1))]) zero_le_one hs_pos.le
  rw [hdiff, abs_mul, hsign_abs, one_mul,
    abs_of_nonneg (div_nonneg (pow_nonneg hρ.1.le _) (by positivity))]
  exact (div_le_div_of_nonneg_left (pow_nonneg hρ.1.le _) (Real.sqrt_pos.mpr h1s)
    hden_ge).trans_eq (by ring)

/-- Convergence of the $\varepsilon = 0$ full-batch modified ODE vector field for RMSProp with
$\varepsilon$ outside as $n \to \infty$ when all gradient components at $\theta$ are nonzero. -/
theorem tendsto_rmspropOutsideODEVec_fullBatch_zero {p : ℕ} (f : ParamSpace p → ℝ)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) {θ : ParamSpace p}
    (hgrad : ∀ i : Fin p, partial1 f i θ ≠ 0) (h : ℝ) :
    Tendsto (fun n ↦ rmspropOutsideODEVec (fullBatchLoss f) ρ 0 h n θ)
      atTop (𝓝 (fullBatchRMSPropOutsideAsymptoticODEVec f ρ h θ)) := by
  refine tendsto_paramSpace fun j ↦ ?_
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.2.ne'
  have habs_j : 0 < |partial1 f j θ| := abs_pos.mpr (hgrad j)
  have hR : ∀ i : Fin p, Tendsto
      (fun n ↦ rmspropOutsideR (fullBatchLoss f) ρ n i θ) atTop (𝓝 |partial1 f i θ|) := fun i ↦ by
    simp_rw [rmspropOutsideR_fullBatch]
    simpa using (tendsto_one_sub_pow_succ hρ).sqrt.const_mul |partial1 f i θ|
  have hP : Tendsto (fun n ↦ rmspropOutsideP (fullBatchLoss f) ρ 0 n j θ) atTop
      (𝓝 ((ρ / (1 - ρ)) * (partial1 f j θ *
        ∑ i : Fin p, partial2 f i j θ * Real.sign (partial1 f i θ)))) := by
    convert (tendsto_finsetSum Finset.univ fun i _ ↦ (tendsto_rawExpAvg_Ico_sum hρ (by positivity)
      (sign_div_sqrt_diff_le hρ (hgrad i)) (a := fun l ↦ Real.sign (partial1 f i θ) /
        Real.sqrt (1 - ρ ^ (l + 1)))).const_mul (partial2 f i j θ)).const_mul
      (partial1 f j θ) using 1
    · ext n; rw [rmspropOutsideP_fullBatch]; simp_rw [rawExpAvg_def, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun l _ ↦ by rw [add_zero, ← div_abs_eq_sign (hgrad i)]; ring
    · congr 1; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_grad : Tendsto (fun n ↦ ∑ i : Fin p, partial2 (fullBatchLoss f n) i j θ *
      (partial1 (fullBatchLoss f n) i θ / (rmspropOutsideR (fullBatchLoss f) ρ n i θ + 0)))
      atTop (𝓝 (∑ i : Fin p, partial2 f i j θ * Real.sign (partial1 f i θ))) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ by
      simpa [div_abs_eq_sign (hgrad i)] using ((tendsto_const_nhds (x := partial1 f i θ)).div
        ((hR i).add_const 0) (by simpa using (abs_pos.mpr (hgrad i)).ne')).const_mul
        (partial2 f i j θ)
  have hPBar : Tendsto (fun n ↦ rmspropOutsidePBar (fullBatchLoss f) ρ 0 n j θ) atTop
      (𝓝 (partial1 f j θ * ∑ i : Fin p, partial2 f i j θ * Real.sign (partial1 f i θ))) := by
    simpa [rmspropOutsidePBar_fullBatch, rmspropOutsideR_fullBatch, fullBatchLoss_apply,
      mul_assoc] using ((tendsto_one_sub_pow_succ hρ).mul_const (partial1 f j θ)).mul hsum_grad
  convert (((tendsto_const_nhds (x := -partial1 f j θ)).div ((hR j).add_const 0)
      (by simpa using habs_j.ne')).add
    ((((((hP.const_mul 2).add hPBar).const_mul (partial1 f j θ)).div
      (((((hR j).add_const 0).pow 2).mul (hR j)).const_mul 2) (by positivity)).sub
      (hsum_grad.div (((hR j).add_const 0).const_mul 2) (by positivity))).const_mul h)) using 1
  · ext n; simp only [rmspropOutsideODEVec_ofLp_apply, Pi.div_apply, fullBatchLoss_apply, add_zero]
    ring
  · congr 1; simp only [fullBatchRMSPropOutsideAsymptoticODEVec_ofLp_apply, add_zero]
    rw [← div_abs_eq_sign (hgrad j), sq_abs]; field_simp [habs_j.ne', hgrad j, h1ρ]; ring

/-! ### 4. Small-$\varepsilon$ Regime, Special Cases, and Hyperparameter Discussion -/

/-- Small-$\varepsilon$ approximation of the asymptotic full-batch Adam bias term. -/
noncomputable def smallEpsAdamBias {p : ℕ} (f : ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  (h / 2) * ((1 + β) / (1 - β) - (1 + ρ) / (1 - ρ)) * perturbedOneNormGradDeriv f ε j θ

/-- Definitional unfolding of `smallEpsAdamBias`. -/
lemma smallEpsAdamBias_def {p : ℕ} (f : ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (j : Fin p) (θ : ParamSpace p) :
    smallEpsAdamBias f β ρ ε h j θ =
      (h / 2) * ((1 + β) / (1 - β) - (1 + ρ) / (1 - ρ)) *
        perturbedOneNormGradDeriv f ε j θ := by rfl

/-- Exact identity for the discrepancy between `fullBatchAdamBias` and `smallEpsAdamBias`. -/
theorem fullBatchAdamBias_sub_smallEpsAdamBias {p : ℕ} (f : ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (j : Fin p) (θ : ParamSpace p) :
    fullBatchAdamBias f β ρ ε h j θ - smallEpsAdamBias f β ρ ε h j θ =
      (h / 2) * ((1 + ρ) / (1 - ρ)) * (ε / ((partial1 f j θ) ^ 2 + ε)) *
        perturbedOneNormGradDeriv f ε j θ := by
  unfold fullBatchAdamBias smallEpsAdamBias; ring

/-- Quantitative bound showing that `fullBatchAdamBias - smallEpsAdamBias` is
$O(\varepsilon / (\nabla_j E(\theta))^2)$. -/
theorem abs_fullBatchAdamBias_sub_smallEpsAdamBias_le {p : ℕ} (f : ParamSpace p → ℝ)
    {β ρ ε h : ℝ} (hh : 0 ≤ h) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hε : 0 ≤ ε)
    {j : Fin p} {θ : ParamSpace p} (hj : partial1 f j θ ≠ 0) :
    |fullBatchAdamBias f β ρ ε h j θ - smallEpsAdamBias f β ρ ε h j θ| ≤
      (h / 2) * ((1 + ρ) / (1 - ρ)) * (ε / (partial1 f j θ) ^ 2) *
        |perturbedOneNormGradDeriv f ε j θ| := by
  have h1 : 0 ≤ (1 + ρ) / (1 - ρ) := div_nonneg (by linarith [hρ.1]) (sub_nonneg.mpr hρ.2.le)
  rw [fullBatchAdamBias_sub_smallEpsAdamBias, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (div_nonneg hh (by norm_num)), abs_of_nonneg h1,
    abs_of_nonneg (div_nonneg hε (by positivity))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hε
    (sq_pos_of_ne_zero hj) (by linarith)) (mul_nonneg (div_nonneg hh (by norm_num)) h1))
    (abs_nonneg _)

private lemma tendsto_div_sq_add_nhdsWithin_zero {g : ℝ} (hg : g ≠ 0) :
    Tendsto (fun ε : ℝ ↦ ε / (g ^ 2 + ε)) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  convert ht.div (ht.const_add (g ^ 2)) (by simpa using pow_ne_zero 2 hg) using 1; simp

/-- As $\varepsilon \to 0^+$, `fullBatchAdamBias - smallEpsAdamBias` vanishes whenever
$\nabla_j f(\theta) \neq 0$. -/
theorem tendsto_fullBatchAdamBias_sub_smallEpsAdamBias {p : ℕ} (f : ParamSpace p → ℝ)
    (β ρ h : ℝ) {j : Fin p} {θ : ParamSpace p} (hj : partial1 f j θ ≠ 0) :
    Tendsto (fun ε ↦ fullBatchAdamBias f β ρ ε h j θ - smallEpsAdamBias f β ρ ε h j θ)
      (𝓝[>] 0) (𝓝 0) := by
  let B := ∑ i : Fin p, |partial2 f i j θ|
  have hbd : ∀ ε : ℝ, 0 < ε → |perturbedOneNormGradDeriv f ε j θ| ≤ B := fun ε hε ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
      have hs : 0 < Real.sqrt ((partial1 f i θ) ^ 2 + ε) := Real.sqrt_pos.mpr (by positivity)
      rw [abs_mul, abs_div, abs_of_pos hs]
      exact mul_le_of_le_one_right (abs_nonneg _)
        ((div_le_one hs).mpr (Real.sqrt_sq_eq_abs _ ▸ Real.sqrt_le_sqrt (by linarith)))
  have hup : Tendsto (fun ε : ℝ ↦ |(h / 2) * ((1 + ρ) / (1 - ρ))| * B *
      (ε / ((partial1 f j θ) ^ 2 + ε))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_div_sq_add_nhdsWithin_zero hj).const_mul _
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε0 : 0 < ε)
  rw [Function.comp_apply, fullBatchAdamBias_sub_smallEpsAdamBias, abs_mul, abs_mul,
    abs_of_nonneg (div_nonneg hε0.le (by positivity))]
  exact (mul_le_mul_of_nonneg_left (hbd ε hε0)
    (mul_nonneg (abs_nonneg _) (div_nonneg hε0.le (by positivity)))).trans_eq (by ring)

/-- Small-$\varepsilon$ modified loss function:
$\widetilde{E}(\theta) = E(\theta) + \frac{h}{2}\left(\frac{1+\beta}{1-\beta} -
\frac{1+\rho}{1-\rho}\right)\|\nabla E(\theta)\|_1$. -/
noncomputable def smallEpsModifiedLoss {p : ℕ} (f : ParamSpace p → ℝ)
    (β ρ h : ℝ) (θ : ParamSpace p) : ℝ :=
  f θ + (h / 2) * ((1 + β) / (1 - β) - (1 + ρ) / (1 - ρ)) * oneNorm (gradVec f θ)

/-- Definitional unfolding of `smallEpsModifiedLoss`. -/
lemma smallEpsModifiedLoss_def {p : ℕ} (f : ParamSpace p → ℝ)
    (β ρ h : ℝ) (θ : ParamSpace p) :
    smallEpsModifiedLoss f β ρ h θ =
      f θ + (h / 2) * ((1 + β) / (1 - β) - (1 + ρ) / (1 - ρ)) * oneNorm (gradVec f θ) := by rfl

/-- Coordinate gradient of the small-$\varepsilon$ modified loss when $f$ is $C^4$ and all
gradient components at $\theta$ are nonzero. -/
theorem smallEpsModifiedLoss_coordDeriv {p : ℕ} {f : ParamSpace p → ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) {θ : ParamSpace p}
    (hgrad : ∀ i : Fin p, partial1 f i θ ≠ 0) (β ρ h : ℝ) (j : Fin p) :
    -coordDeriv (smallEpsModifiedLoss f β ρ h) j θ / |partial1 f j θ| =
      -(1 / |partial1 f j θ|) * (partial1 f j θ +
        (h / 2) * ((1 + β) / (1 - β) - (1 + ρ) / (1 - ρ)) *
          ∑ i : Fin p, partial2 f i j θ * Real.sign (partial1 f i θ)) := by
  let c := (h / 2) * ((1 + β) / (1 - β) - (1 + ρ) / (1 - ρ))
  have hdiff2 : DifferentiableAt ℝ (fun x ↦ oneNorm (gradVec f x)) θ := by
    rw [show (fun x ↦ oneNorm (gradVec f x)) = fun x ↦ ∑ i : Fin p, |partial1 f i x| by
      ext x; simp_rw [oneNorm_def, gradVec_ofLp_apply]]
    exact DifferentiableAt.fun_sum fun i _ ↦
      ((differentiable_partial1 hf i θ).hasFDerivAt.abs (hgrad i)).differentiableAt
  have hsum := (differentiable_of_contDiff_four hf θ).hasFDerivAt.fun_add
    (hdiff2.hasFDerivAt.const_mul c)
  rw [coordDeriv_def, show smallEpsModifiedLoss f β ρ h =
    fun x ↦ f x + c * oneNorm (gradVec f x) from funext (smallEpsModifiedLoss_def f β ρ h),
    hsum.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← coordDeriv_def]
  rw [← partial1_def f, oneNormGradDeriv_eq_coordDeriv hf hgrad j]; dsimp [c]; ring

/-- Convergence of the asymptotic full-batch Adam ODE vector field to the small-$\varepsilon$
modified gradient flow as $\varepsilon \to 0^+$ when all gradient components are nonzero. -/
theorem tendsto_fullBatchAdamAsymptoticODEVec_nhdsWithin_zero {p : ℕ} {f : ParamSpace p → ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) {θ : ParamSpace p}
    (hgrad : ∀ i : Fin p, partial1 f i θ ≠ 0) (β ρ h : ℝ) :
    Tendsto (fun ε ↦ fullBatchAdamAsymptoticODEVec f β ρ ε h θ)
      (𝓝[>] 0) (𝓝 (WithLp.toLp 2 fun j : Fin p ↦
        -coordDeriv (smallEpsModifiedLoss f β ρ h) j θ / |partial1 f j θ|)) := by
  refine tendsto_paramSpace fun j ↦ ?_
  dsimp only; rw [smallEpsModifiedLoss_coordDeriv hf hgrad β ρ h j]
  have hsqrt : ∀ i : Fin p, Tendsto (fun ε : ℝ ↦ Real.sqrt ((partial1 f i θ) ^ 2 + ε))
      (𝓝[>] 0) (𝓝 |partial1 f i θ|) := fun i ↦ by
    rw [← Real.sqrt_sq_eq_abs (partial1 f i θ)]
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).const_add ((partial1 f i θ) ^ 2)).sqrt
  have hderiv : Tendsto (fun ε : ℝ ↦ perturbedOneNormGradDeriv f ε j θ)
      (𝓝[>] 0) (𝓝 (∑ i : Fin p, partial2 f i j θ * Real.sign (partial1 f i θ))) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ by
      rw [← div_abs_eq_sign (hgrad i)]
      exact ((tendsto_const_nhds (x := partial1 f i θ)).div
        (hsqrt i) (abs_pos.mpr (hgrad i)).ne').const_mul (partial2 f i j θ)
  have hbias : Tendsto (fun ε ↦ fullBatchAdamBias f β ρ ε h j θ)
      (𝓝[>] 0) (𝓝 ((h / 2) * ((1 + β) / (1 - β) - (1 + ρ) / (1 - ρ)) *
        ∑ i : Fin p, partial2 f i j θ * Real.sign (partial1 f i θ))) := by
    simp only [fullBatchAdamBias_def]
    convert ((((tendsto_div_sq_add_nhdsWithin_zero (hgrad j)).const_mul
      ((1 + ρ) / (1 - ρ))).const_add ((1 + β) / (1 - β) - (1 + ρ) / (1 - ρ))).const_mul
      (h / 2)).mul hderiv using 2
    simp
  simp only [fullBatchAdamAsymptoticODEVec_ofLp_apply]
  exact (((tendsto_const_nhds (x := (1 : ℝ))).div (hsqrt j)
    (abs_pos.mpr (hgrad j)).ne').neg).mul (hbias.const_add (partial1 f j θ))

/-- The $\ell_1$-gradient penalty coefficient $\frac{1+\beta}{1-\beta} - \frac{1+\rho}{1-\rho}$
in the small-$\varepsilon$ Adam modified loss. -/
noncomputable def adamL1PenaltyCoeff (β ρ : ℝ) : ℝ :=
  (1 + β) / (1 - β) - (1 + ρ) / (1 - ρ)

/-- Definitional unfolding of `adamL1PenaltyCoeff`. -/
lemma adamL1PenaltyCoeff_def (β ρ : ℝ) :
    adamL1PenaltyCoeff β ρ = (1 + β) / (1 - β) - (1 + ρ) / (1 - ρ) := by rfl

/-- Closed-form factorization of `adamL1PenaltyCoeff` for $\beta, \rho \neq 1$. -/
theorem adamL1PenaltyCoeff_eq {β ρ : ℝ} (hβ : β ≠ 1) (hρ : ρ ≠ 1) :
    adamL1PenaltyCoeff β ρ = 2 * (β - ρ) / ((1 - β) * (1 - ρ)) := by
  rw [adamL1PenaltyCoeff_def]; field_simp [sub_ne_zero.mpr hβ.symm, sub_ne_zero.mpr hρ.symm]; ring

/-- The $\ell_1$ penalty coefficient is strictly positive if and only if $\rho < \beta$. -/
theorem adamL1PenaltyCoeff_pos_iff {β ρ : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) : 0 < adamL1PenaltyCoeff β ρ ↔ ρ < β := by
  rw [adamL1PenaltyCoeff_eq hβ.2.ne hρ.2.ne,
    div_pos_iff_of_pos_right (mul_pos (sub_pos.mpr hβ.2) (sub_pos.mpr hρ.2))]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The $\ell_1$ penalty coefficient vanishes if and only if $\beta = \rho$. -/
theorem adamL1PenaltyCoeff_eq_zero_iff {β ρ : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) : adamL1PenaltyCoeff β ρ = 0 ↔ β = ρ := by
  rw [adamL1PenaltyCoeff_eq hβ.2.ne hρ.2.ne, div_eq_zero_iff,
    or_iff_left (mul_ne_zero (sub_pos.mpr hβ.2).ne' (sub_pos.mpr hρ.2).ne')]
  simp [sub_eq_zero]

/-- The $\ell_1$ penalty coefficient is strictly negative if and only if $\beta < \rho$. -/
theorem adamL1PenaltyCoeff_neg_iff {β ρ : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) : adamL1PenaltyCoeff β ρ < 0 ↔ β < ρ := by
  have hden : 0 < (1 - β) * (1 - ρ) := mul_pos (sub_pos.mpr hβ.2) (sub_pos.mpr hρ.2)
  rw [adamL1PenaltyCoeff_eq hβ.2.ne hρ.2.ne, div_neg_iff]
  exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith, fun hlt ↦ Or.inr ⟨by linarith, hden⟩⟩

/-- At $\beta = 0$ (RMSProp), `adamL1PenaltyCoeff 0 ρ = -(2 * ρ) / (1 - ρ) < 0` for
$\rho \in (0, 1)$. -/
theorem adamL1PenaltyCoeff_zero_left {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    adamL1PenaltyCoeff 0 ρ = -(2 * ρ) / (1 - ρ) ∧ adamL1PenaltyCoeff 0 ρ < 0 :=
  have heq : adamL1PenaltyCoeff 0 ρ = -(2 * ρ) / (1 - ρ) := by
    rw [adamL1PenaltyCoeff_eq zero_ne_one hρ.2.ne]; ring
  ⟨heq, heq ▸ div_neg_of_neg_of_pos (by linarith [hρ.1]) (sub_pos.mpr hρ.2)⟩

/-- For fixed $\rho \in \mathbb{R}$, `adamL1PenaltyCoeff` is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_adamL1PenaltyCoeff_left (ρ : ℝ) :
    StrictMonoOn (fun β ↦ adamL1PenaltyCoeff β ρ) (Ioo 0 1) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have h1 : 0 < 1 - β₁ := sub_pos.mpr hβ₁.2; have h2 : 0 < 1 - β₂ := sub_pos.mpr hβ₂.2
  rw [← sub_pos, show adamL1PenaltyCoeff β₂ ρ - adamL1PenaltyCoeff β₁ ρ =
      2 * (β₂ - β₁) / ((1 - β₁) * (1 - β₂)) by
    unfold adamL1PenaltyCoeff; field_simp [h1.ne', h2.ne']; ring]
  exact div_pos (by linarith) (mul_pos h1 h2)

/-- For fixed $\beta \in \mathbb{R}$, `adamL1PenaltyCoeff` is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_adamL1PenaltyCoeff_right (β : ℝ) :
    StrictAntiOn (fun ρ ↦ adamL1PenaltyCoeff β ρ) (Ioo 0 1) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  have h1 : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁.2; have h2 : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂.2
  rw [← sub_pos, show adamL1PenaltyCoeff β ρ₁ - adamL1PenaltyCoeff β ρ₂ =
      2 * (ρ₂ - ρ₁) / ((1 - ρ₁) * (1 - ρ₂)) by
    unfold adamL1PenaltyCoeff; field_simp [h1.ne', h2.ne']; ring]
  exact div_pos (by linarith) (mul_pos h1 h2)

/-! ### 5. Large-$\varepsilon$ Regime and Heavy-Ball Momentum Reduction -/

/-- Exact linearization identity for the quadratic expansion of the perturbed one-norm. -/
theorem perturbedOneNorm_linearization_eq {p : ℕ} (f : ParamSpace p → ℝ)
    {ε : ℝ} (hε : 0 < ε) (θ : ParamSpace p) :
    ∑ i : Fin p, Real.sqrt ε * (1 + (partial1 f i θ) ^ 2 / (2 * ε)) =
      (p : ℝ) * Real.sqrt ε + (1 / (2 * Real.sqrt ε)) * ‖gradVec f θ‖ ^ 2 := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  rw [norm_sq_gradVec_eq f θ, Finset.mul_sum, show ∑ i : Fin p, Real.sqrt ε *
      (1 + (partial1 f i θ) ^ 2 / (2 * ε)) = ∑ i : Fin p,
      (Real.sqrt ε + (1 / (2 * Real.sqrt ε)) * (partial1 f i θ) ^ 2) from
    Finset.sum_congr rfl fun i _ ↦ by
      field_simp [hs.ne', hε.ne']; nlinarith [Real.sq_sqrt hε.le],
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Quantitative remainder bound for the quadratic linearization of `perturbedOneNorm`. -/
theorem perturbedOneNorm_linearization_bound {p : ℕ} (v : ParamSpace p)
    {ε : ℝ} (hε : 0 < ε) :
    0 ≤ (p : ℝ) * Real.sqrt ε + (1 / (2 * Real.sqrt ε)) * ‖v‖ ^ 2 - perturbedOneNorm ε v ∧
      (p : ℝ) * Real.sqrt ε + (1 / (2 * Real.sqrt ε)) * ‖v‖ ^ 2 - perturbedOneNorm ε v ≤
        (1 / (8 * ε * Real.sqrt ε)) * ∑ i : Fin p, (v.ofLp i) ^ 4 := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hdecomp : (p : ℝ) * Real.sqrt ε + (1 / (2 * Real.sqrt ε)) * ‖v‖ ^ 2 -
      perturbedOneNorm ε v = ∑ i : Fin p, (Real.sqrt ε + (v.ofLp i) ^ 2 / (2 * Real.sqrt ε) -
        Real.sqrt ((v.ofLp i) ^ 2 + ε)) := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, perturbedOneNorm_def,
      show (p : ℝ) * Real.sqrt ε = ∑ _i : Fin p, Real.sqrt ε by simp,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]; ring
  have hterm : ∀ i : Fin p,
      0 ≤ Real.sqrt ε + (v.ofLp i) ^ 2 / (2 * Real.sqrt ε) - Real.sqrt ((v.ofLp i) ^ 2 + ε) ∧
      Real.sqrt ε + (v.ofLp i) ^ 2 / (2 * Real.sqrt ε) - Real.sqrt ((v.ofLp i) ^ 2 + ε) ≤
        (1 / (8 * ε * Real.sqrt ε)) * (v.ofLp i) ^ 4 := fun i ↦ by
    let x := (v.ofLp i) ^ 2; let a := Real.sqrt ε + x / (2 * Real.sqrt ε)
    let b := Real.sqrt (x + ε)
    have hsq : a ^ 2 - b ^ 2 = x ^ 2 / (4 * ε) := by
      dsimp [a, b]; rw [Real.sq_sqrt (by positivity)]; field_simp [hs.ne']
      rw [Real.sq_sqrt hε.le]; ring
    have hge : 2 * Real.sqrt ε ≤ a + b := by
      have : Real.sqrt ε ≤ b := Real.sqrt_le_sqrt (by linarith [sq_nonneg (v.ofLp i)])
      dsimp [a]; linarith [show 0 ≤ x / (2 * Real.sqrt ε) by positivity]
    have h0 : 0 ≤ a - b := by
      nlinarith [show 0 < a + b by positivity, show 0 ≤ x ^ 2 / (4 * ε) by positivity]
    change 0 ≤ a - b ∧ a - b ≤ (1 / (8 * ε * Real.sqrt ε)) * (v.ofLp i) ^ 4
    exact ⟨h0, (le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt ε)).mpr (by nlinarith) |>.trans_eq
      (by dsimp [x]; ring)⟩
  rw [hdecomp, Finset.mul_sum]
  exact ⟨Finset.sum_nonneg fun i _ ↦ (hterm i).1, Finset.sum_le_sum fun i _ ↦ (hterm i).2⟩

/-- Large-$\varepsilon$ approximation of the asymptotic full-batch Adam bias term. -/
noncomputable def largeEpsAdamBias {p : ℕ} (f : ParamSpace p → ℝ)
    (β ε h : ℝ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  (h / (4 * Real.sqrt ε)) * ((1 + β) / (1 - β)) * normSqGradDeriv f j θ

/-- Definitional unfolding of `largeEpsAdamBias`. -/
lemma largeEpsAdamBias_def {p : ℕ} (f : ParamSpace p → ℝ)
    (β ε h : ℝ) (j : Fin p) (θ : ParamSpace p) :
    largeEpsAdamBias f β ε h j θ =
      (h / (4 * Real.sqrt ε)) * ((1 + β) / (1 - β)) * normSqGradDeriv f j θ := by rfl

/-- Large-$\varepsilon$ modified loss function:
$\widetilde{E}(\theta) = \frac{1}{\sqrt{\varepsilon}} \left( E(\theta) +
\frac{h}{4\sqrt{\varepsilon}} \frac{1+\beta}{1-\beta} \|\nabla E(\theta)\|^2 \right)$. -/
noncomputable def largeEpsModifiedLoss {p : ℕ} (f : ParamSpace p → ℝ)
    (β ε h : ℝ) (θ : ParamSpace p) : ℝ :=
  (1 / Real.sqrt ε) *
    (f θ + (h / (4 * Real.sqrt ε)) * ((1 + β) / (1 - β)) * ‖gradVec f θ‖ ^ 2)

/-- Definitional unfolding of `largeEpsModifiedLoss`. -/
lemma largeEpsModifiedLoss_def {p : ℕ} (f : ParamSpace p → ℝ)
    (β ε h : ℝ) (θ : ParamSpace p) :
    largeEpsModifiedLoss f β ε h θ = (1 / Real.sqrt ε) *
      (f θ + (h / (4 * Real.sqrt ε)) * ((1 + β) / (1 - β)) * ‖gradVec f θ‖ ^ 2) := by rfl

/-- Negative coordinate gradient of the large-$\varepsilon$ modified loss for any $C^4$ loss $f$. -/
theorem largeEpsModifiedLoss_coordDeriv {p : ℕ} {f : ParamSpace p → ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) (β ε h : ℝ) (j : Fin p) (θ : ParamSpace p) :
    -coordDeriv (largeEpsModifiedLoss f β ε h) j θ =
      -(1 / Real.sqrt ε) * (partial1 f j θ + largeEpsAdamBias f β ε h j θ) := by
  let c := (h / (4 * Real.sqrt ε)) * ((1 + β) / (1 - β))
  have hfull := ((differentiable_of_contDiff_four hf θ).hasFDerivAt.fun_add
    ((differentiableAt_normSqGrad hf θ).hasFDerivAt.const_mul c)).const_mul (1 / Real.sqrt ε)
  rw [coordDeriv_def, show largeEpsModifiedLoss f β ε h =
    fun y ↦ (1 / Real.sqrt ε) * (f y + c * ‖gradVec f y‖ ^ 2) from
      funext (largeEpsModifiedLoss_def f β ε h), hfull.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul, ← coordDeriv_def]
  rw [← partial1_def f, ← normSqGradDeriv_eq_coordDeriv hf j θ, largeEpsAdamBias_def]
  dsimp [c]; ring

private lemma tendsto_div_sq_add_atTop (g : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε / (g ^ 2 + ε)) atTop (𝓝 1) := by
  refine (by simpa [one_div] using (((tendsto_const_nhds (x := g ^ 2)).div_atTop
    tendsto_id).add_const 1).inv₀ (by norm_num) :
    Tendsto (fun ε : ℝ ↦ 1 / (g ^ 2 / ε + 1)) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
  field_simp [hε.ne', (by positivity : g ^ 2 + ε ≠ 0)]

/-- As $\varepsilon \to \infty$, $\sqrt{\varepsilon} \cdot \mathrm{bias}(\varepsilon)$ converges to
$\frac{h}{4} \frac{1+\beta}{1-\beta} \nabla_j \|\nabla f(\theta)\|^2$. -/
theorem tendsto_sqrt_mul_fullBatchAdamBias_atTop {p : ℕ} (f : ParamSpace p → ℝ)
    (β ρ h : ℝ) (j : Fin p) (θ : ParamSpace p) :
    Tendsto (fun ε : ℝ ↦ Real.sqrt ε * fullBatchAdamBias f β ρ ε h j θ)
      atTop (𝓝 ((h / 4) * ((1 + β) / (1 - β)) * normSqGradDeriv f j θ)) := by
  have hlim_deriv : Tendsto (fun ε : ℝ ↦ Real.sqrt ε * perturbedOneNormGradDeriv f ε j θ)
      atTop (𝓝 ((1 / 2) * normSqGradDeriv f j θ)) := by
    rw [show (fun ε : ℝ ↦ Real.sqrt ε * perturbedOneNormGradDeriv f ε j θ) =
        fun ε ↦ ∑ i : Fin p, partial2 f i j θ * partial1 f i θ *
          (Real.sqrt ε / Real.sqrt ((partial1 f i θ) ^ 2 + ε)) by
      ext ε; rw [perturbedOneNormGradDeriv_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring, normSqGradDeriv_def]
    simpa [Finset.mul_sum, mul_assoc] using tendsto_finsetSum Finset.univ fun i _ ↦ by
      have hr : Tendsto (fun ε : ℝ ↦ Real.sqrt ε / Real.sqrt ((partial1 f i θ) ^ 2 + ε))
          atTop (𝓝 1) :=
        ((by simpa using (tendsto_div_sq_add_atTop (partial1 f i θ)).sqrt :
          Tendsto (fun ε ↦ Real.sqrt (ε / ((partial1 f i θ) ^ 2 + ε))) atTop (𝓝 1))).congr'
          (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε; rw [Real.sqrt_div hε.le])
      simpa [mul_assoc] using hr.const_mul (partial2 f i j θ * partial1 f i θ)
  rw [show (fun ε : ℝ ↦ Real.sqrt ε * fullBatchAdamBias f β ρ ε h j θ) =
      fun ε ↦ (h / 2) * ((1 + β) / (1 - β) - (1 + ρ) / (1 - ρ) +
          ((1 + ρ) / (1 - ρ)) * (ε / ((partial1 f j θ) ^ 2 + ε))) *
        (Real.sqrt ε * perturbedOneNormGradDeriv f ε j θ) by
    ext ε; rw [fullBatchAdamBias_def]; ring]
  have hcoeff : Tendsto (fun ε : ℝ ↦ (h / 2) * ((1 + β) / (1 - β) - (1 + ρ) / (1 - ρ) +
      ((1 + ρ) / (1 - ρ)) * (ε / ((partial1 f j θ) ^ 2 + ε))))
      atTop (𝓝 ((h / 2) * ((1 + β) / (1 - β)))) := by
    simpa [sub_add_cancel] using (((tendsto_div_sq_add_atTop (partial1 f j θ)).const_mul
      ((1 + ρ) / (1 - ρ))).const_add ((1 + β) / (1 - β) - (1 + ρ) / (1 - ρ))).const_mul (h / 2)
  convert hcoeff.mul hlim_deriv using 2; ring

/-- Large-$\varepsilon$ modified gradient flow vector field $-\nabla \widetilde{E}(\theta)$. -/
noncomputable def largeEpsModifiedODEVec {p : ℕ} (f : ParamSpace p → ℝ)
    (β ε h : ℝ) (θ : ParamSpace p) : ParamSpace p :=
  WithLp.toLp 2 fun j : Fin p ↦ -coordDeriv (largeEpsModifiedLoss f β ε h) j θ

/-- Definitional unfolding of `largeEpsModifiedODEVec`. -/
lemma largeEpsModifiedODEVec_def {p : ℕ} (f : ParamSpace p → ℝ)
    (β ε h : ℝ) (θ : ParamSpace p) :
    largeEpsModifiedODEVec f β ε h θ =
      WithLp.toLp 2 fun j : Fin p ↦ -coordDeriv (largeEpsModifiedLoss f β ε h) j θ := by rfl

/-- Coordinate evaluation of `largeEpsModifiedODEVec`. -/
@[simp]
lemma largeEpsModifiedODEVec_ofLp_apply {p : ℕ} (f : ParamSpace p → ℝ)
    (β ε h : ℝ) (θ : ParamSpace p) (j : Fin p) :
    (largeEpsModifiedODEVec f β ε h θ).ofLp j =
      -coordDeriv (largeEpsModifiedLoss f β ε h) j θ := by rfl

/-- Heavy-ball momentum backward error analysis vector field. -/
noncomputable def heavyBallODEVec {p : ℕ} (f : ParamSpace p → ℝ)
    (β hHB : ℝ) (θ : ParamSpace p) : ParamSpace p :=
  WithLp.toLp 2 fun j : Fin p ↦
    -(1 / (1 - β)) * partial1 f j θ - hHB * ((1 + β) / (4 * (1 - β) ^ 3)) * normSqGradDeriv f j θ

/-- Definitional unfolding of `heavyBallODEVec`. -/
lemma heavyBallODEVec_def {p : ℕ} (f : ParamSpace p → ℝ)
    (β hHB : ℝ) (θ : ParamSpace p) :
    heavyBallODEVec f β hHB θ = WithLp.toLp 2 fun j : Fin p ↦
      -(1 / (1 - β)) * partial1 f j θ -
        hHB * ((1 + β) / (4 * (1 - β) ^ 3)) * normSqGradDeriv f j θ := by rfl

/-- Coordinate evaluation of `heavyBallODEVec`. -/
@[simp]
lemma heavyBallODEVec_ofLp_apply {p : ℕ} (f : ParamSpace p → ℝ)
    (β hHB : ℝ) (θ : ParamSpace p) (j : Fin p) :
    (heavyBallODEVec f β hHB θ).ofLp j =
      -(1 / (1 - β)) * partial1 f j θ -
        hHB * ((1 + β) / (4 * (1 - β) ^ 3)) * normSqGradDeriv f j θ := by rfl

/-- Standard gradient descent backward error analysis modified loss. -/
noncomputable def gdModifiedLoss {p : ℕ} (f : ParamSpace p → ℝ)
    (hGD : ℝ) (θ : ParamSpace p) : ℝ :=
  f θ + (hGD / 4) * ‖gradVec f θ‖ ^ 2

/-- Definitional unfolding of `gdModifiedLoss`. -/
lemma gdModifiedLoss_def {p : ℕ} (f : ParamSpace p → ℝ) (hGD : ℝ) (θ : ParamSpace p) :
    gdModifiedLoss f hGD θ = f θ + (hGD / 4) * ‖gradVec f θ‖ ^ 2 := by rfl

/-- Under $h = h_{\mathrm{HB}} \frac{\sqrt{\varepsilon}}{1 - \beta}$, rescaling
`largeEpsModifiedODEVec` by $\frac{\sqrt{\varepsilon}}{1-\beta}$ yields `heavyBallODEVec`. -/
theorem heavyBallODEVec_eq_rescaled_largeEpsModifiedODEVec {p : ℕ} {f : ParamSpace p → ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) {β ε : ℝ} (hε : 0 < ε) (hβ : β ≠ 1) (hHB : ℝ)
    (θ : ParamSpace p) :
    (Real.sqrt ε / (1 - β)) •
        largeEpsModifiedODEVec f β ε (hHB * Real.sqrt ε / (1 - β)) θ =
      heavyBallODEVec f β hHB θ := by
  ext j
  simp only [PiLp.smul_apply, smul_eq_mul, largeEpsModifiedODEVec_ofLp_apply,
    heavyBallODEVec_ofLp_apply, largeEpsModifiedLoss_coordDeriv hf β ε _ j θ]
  unfold largeEpsAdamBias; field_simp [(Real.sqrt_pos.mpr hε).ne', sub_ne_zero.mpr hβ.symm]; ring

/-- Trajectory-level time rescaling relating solutions of the large-$\varepsilon$ modified ODE
and the heavy-ball momentum backward error ODE. -/
theorem hasDerivAt_heavyBall_of_largeEps {p : ℕ} {f : ParamSpace p → ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) {β ε : ℝ} (hε : 0 < ε) (hβ : β ≠ 1) (hHB : ℝ)
    {θ_tilde : ℝ → ParamSpace p} {τ : ℝ}
    (hsol : HasDerivAt θ_tilde
      (largeEpsModifiedODEVec f β ε (hHB * Real.sqrt ε / (1 - β))
        (θ_tilde ((Real.sqrt ε / (1 - β)) * τ)))
      ((Real.sqrt ε / (1 - β)) * τ)) :
    HasDerivAt (fun τ' ↦ θ_tilde ((Real.sqrt ε / (1 - β)) * τ'))
      (heavyBallODEVec f β hHB (θ_tilde ((Real.sqrt ε / (1 - β)) * τ))) τ := by
  rw [← heavyBallODEVec_eq_rescaled_largeEpsModifiedODEVec hf hε hβ hHB]
  simpa [Function.comp_def] using
    hsol.scomp τ (by simpa using (hasDerivAt_id τ).const_mul (Real.sqrt ε / (1 - β)))

/-- At $\beta = 0$, `heavyBallODEVec` reduces to $-\nabla \widetilde{E}_{\mathrm{GD}}(\theta)$. -/
theorem heavyBallODEVec_zero_eq_gdModifiedLoss_negGrad {p : ℕ} {f : ParamSpace p → ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) (hGD : ℝ) (j : Fin p) (θ : ParamSpace p) :
    (heavyBallODEVec f 0 hGD θ).ofLp j = -coordDeriv (gdModifiedLoss f hGD) j θ := by
  have hsum := (differentiable_of_contDiff_four hf θ).hasFDerivAt.fun_add
    ((differentiableAt_normSqGrad hf θ).hasFDerivAt.const_mul (hGD / 4))
  rw [coordDeriv_def, show gdModifiedLoss f hGD =
    fun x ↦ f x + (hGD / 4) * ‖gradVec f x‖ ^ 2 from funext (gdModifiedLoss_def f hGD), hsum.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← coordDeriv_def]
  rw [← partial1_def f, ← normSqGradDeriv_eq_coordDeriv hf j θ, heavyBallODEVec_ofLp_apply]; ring

/-- At $\beta = 0$, rescaling `largeEpsModifiedLoss` by $\sqrt{\varepsilon}$ with
$h = h_{\mathrm{GD}} \sqrt{\varepsilon}$ recovers `gdModifiedLoss`. -/
theorem sqrt_mul_largeEpsModifiedLoss_zero_eq_gdModifiedLoss {p : ℕ} (f : ParamSpace p → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hGD : ℝ) (θ : ParamSpace p) :
    Real.sqrt ε * largeEpsModifiedLoss f 0 ε (hGD * Real.sqrt ε) θ = gdModifiedLoss f hGD θ := by
  unfold largeEpsModifiedLoss gdModifiedLoss; field_simp [(Real.sqrt_pos.mpr hε).ne']; ring

/-- First heavy-ball step from symmetric initialization $(\theta^{(0)}, \theta^{(0)})$ equals
the first gradient descent step $\theta^{(0)} - h \nabla E(\theta^{(0)})$. -/
theorem heavyBallIter_fullBatch_one {p : ℕ} (f : ParamSpace p → ℝ)
    (hHB β : ℝ) (θ₀ : ParamSpace p) :
    Optimization.heavyBallIter (gradVec f) hHB β θ₀ θ₀ 1 = θ₀ - hHB • gradVec f θ₀ := by
  rw [Optimization.heavyBallIter_one, sub_self, smul_zero, add_zero]

/-- Full-batch heavy-ball momentum iterates via `Optimization.heavyBallIter` satisfy the
two-step recurrence $\theta^{(n+1)} = \theta^{(n)} - h \nabla E(\theta^{(n)}) +
\beta(\theta^{(n)} - \theta^{(n-1)})$ and reduce to gradient descent at $\beta = 0$. -/
theorem heavyBallIter_fullBatch_succ_succ {p : ℕ} (f : ParamSpace p → ℝ)
    (hHB β : ℝ) (θ₀ : ParamSpace p) (n : ℕ) :
    Optimization.heavyBallIter (gradVec f) hHB β θ₀ θ₀ (n + 2) =
      Optimization.heavyBallIter (gradVec f) hHB β θ₀ θ₀ (n + 1) -
        hHB • gradVec f (Optimization.heavyBallIter (gradVec f) hHB β θ₀ θ₀ (n + 1)) +
        β • (Optimization.heavyBallIter (gradVec f) hHB β θ₀ θ₀ (n + 1) -
          Optimization.heavyBallIter (gradVec f) hHB β θ₀ θ₀ n) :=
  Optimization.heavyBallIter_succ_succ (gradVec f) hHB β θ₀ θ₀ n

/-- At $\beta = 0$, the heavy-ball iterate `Optimization.heavyBallIter (gradVec f)` reduces to
standard full-batch gradient descent. -/
theorem heavyBallIter_fullBatch_beta_zero {p : ℕ} (f : ParamSpace p → ℝ)
    (hGD : ℝ) (θ₀ : ParamSpace p) (n : ℕ) :
    Optimization.heavyBallIter (gradVec f) hGD 0 θ₀ θ₀ (n + 1) =
      Optimization.heavyBallIter (gradVec f) hGD 0 θ₀ θ₀ n -
        hGD • gradVec f (Optimization.heavyBallIter (gradVec f) hGD 0 θ₀ θ₀ n) :=
  Optimization.heavyBallIter_eq_sub_grad_of_beta_zero (gradVec f) hGD θ₀ θ₀ n

/-- Full-batch heavy-ball reduction connecting the discrete `Optimization.heavyBallIter`
iteration (`heavyBallIter_succ_succ`, `heavyBallIter_eq_sub_grad_of_beta_zero`) with the
rescaled large-$\varepsilon$ Adam modified ODE and the $\beta = 0$ gradient descent reduction. -/
theorem heavyBall_example_reduction {p : ℕ} {f : ParamSpace p → ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) {β ε : ℝ} (hε : 0 < ε) (hβ : β ≠ 1)
    (hHB : ℝ) (θ₀ θ : ParamSpace p) :
    (∀ n : ℕ, Optimization.heavyBallIter (gradVec f) hHB β θ₀ θ₀ (n + 2) =
      Optimization.heavyBallIter (gradVec f) hHB β θ₀ θ₀ (n + 1) -
        hHB • gradVec f (Optimization.heavyBallIter (gradVec f) hHB β θ₀ θ₀ (n + 1)) +
        β • (Optimization.heavyBallIter (gradVec f) hHB β θ₀ θ₀ (n + 1) -
          Optimization.heavyBallIter (gradVec f) hHB β θ₀ θ₀ n)) ∧
    (∀ n : ℕ, Optimization.heavyBallIter (gradVec f) hHB 0 θ₀ θ₀ (n + 1) =
      Optimization.heavyBallIter (gradVec f) hHB 0 θ₀ θ₀ n -
        hHB • gradVec f (Optimization.heavyBallIter (gradVec f) hHB 0 θ₀ θ₀ n)) ∧
    (Real.sqrt ε / (1 - β)) •
        largeEpsModifiedODEVec f β ε (hHB * Real.sqrt ε / (1 - β)) θ =
      heavyBallODEVec f β hHB θ ∧
    (∀ j : Fin p, (heavyBallODEVec f 0 hHB θ).ofLp j = -coordDeriv (gdModifiedLoss f hHB) j θ) :=
  ⟨heavyBallIter_fullBatch_succ_succ f hHB β θ₀,
   heavyBallIter_fullBatch_beta_zero f hHB θ₀,
   heavyBallODEVec_eq_rescaled_largeEpsModifiedODEVec hf hε hβ hHB θ,
   fun j ↦ heavyBallODEVec_zero_eq_gdModifiedLoss_negGrad hf hHB j θ⟩

/-! ### 6. 1D Effective Penalization Potential (`fig:penalization-illustration`) -/

/-- Closed-form 1D effective penalization potential. -/
noncomputable def penalizationPotential1D (β ρ ε x : ℝ) : ℝ :=
  ((1 + β) / (1 - β) - (1 + ρ) / (1 - ρ)) * (Real.sqrt (x ^ 2 + ε) - Real.sqrt ε) +
    ((1 + ρ) / (1 - ρ)) * ε * (1 / Real.sqrt ε - 1 / Real.sqrt (x ^ 2 + ε))

/-- Definitional unfolding of `penalizationPotential1D`. -/
lemma penalizationPotential1D_def (β ρ ε x : ℝ) :
    penalizationPotential1D β ρ ε x =
      ((1 + β) / (1 - β) - (1 + ρ) / (1 - ρ)) * (Real.sqrt (x ^ 2 + ε) - Real.sqrt ε) +
        ((1 + ρ) / (1 - ρ)) * ε * (1 / Real.sqrt ε - 1 / Real.sqrt (x ^ 2 + ε)) := by rfl

/-- The 1D penalization potential vanishes at the origin. -/
@[simp]
theorem penalizationPotential1D_zero (β ρ ε : ℝ) : penalizationPotential1D β ρ ε 0 = 0 := by
  simp [penalizationPotential1D]

/-- The 1D penalization potential is even. -/
theorem penalizationPotential1D_neg (β ρ ε x : ℝ) :
    penalizationPotential1D β ρ ε (-x) = penalizationPotential1D β ρ ε x := by
  simp [penalizationPotential1D]

/-- Derivative of the 1D penalization potential for $\varepsilon > 0$. -/
theorem hasDerivAt_penalizationPotential1D (β ρ : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (penalizationPotential1D β ρ ε)
      (((1 + β) / (1 - β) - (1 + ρ) / (1 - ρ) + ((1 + ρ) / (1 - ρ)) * (ε / (x ^ 2 + ε))) *
        (x / Real.sqrt (x ^ 2 + ε))) x := by
  have hden : 0 < x ^ 2 + ε := by positivity
  have hs_pos : 0 < Real.sqrt (x ^ 2 + ε) := Real.sqrt_pos.mpr hden
  have hd_sqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y ^ 2 + ε))
      (x / Real.sqrt (x ^ 2 + ε)) x := by
    convert (by simpa using ((hasDerivAt_id x).pow 2).add_const ε :
      HasDerivAt (fun y : ℝ ↦ y ^ 2 + ε) (2 * x) x).sqrt hden.ne' using 1
    field_simp [hs_pos.ne']
  unfold penalizationPotential1D
  convert ((hd_sqrt.sub_const _).const_mul ((1 + β) / (1 - β) - (1 + ρ) / (1 - ρ))).add
    (((hasDerivAt_const x (1 / Real.sqrt ε)).sub
      ((hasDerivAt_const x (1 : ℝ)).div hd_sqrt hs_pos.ne')).const_mul
      (((1 + ρ) / (1 - ρ)) * ε)) using 1
  rw [Real.sq_sqrt hden.le]; field_simp [hs_pos.ne', hden.ne']; ring

private lemma penalizationPotential1D_coeff_eq {β ρ ε : ℝ} (hβ : β ≠ 1) (hρ : ρ ≠ 1)
    (hε : 0 < ε) (x : ℝ) :
    (1 + β) / (1 - β) - (1 + ρ) / (1 - ρ) + ((1 + ρ) / (1 - ρ)) * (ε / (x ^ 2 + ε)) =
      (2 * (β - ρ) * x ^ 2 + ε * (1 + β) * (1 - ρ)) / ((1 - β) * (1 - ρ) * (x ^ 2 + ε)) := by
  field_simp [sub_ne_zero.mpr hβ.symm, sub_ne_zero.mpr hρ.symm, (by positivity : x ^ 2 + ε ≠ 0)]
  ring

/-- When $\beta \ge \rho$ (with $\beta, \rho \in (0, 1)$ and $\varepsilon > 0$),
`penalizationPotential1D` is nonnegative everywhere on $\mathbb{R}$. -/
theorem penalizationPotential1D_nonneg_of_le {β ρ ε : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) (hle : ρ ≤ β) (x : ℝ) :
    0 ≤ penalizationPotential1D β ρ ε x := by
  have hc1 : 0 ≤ (1 + β) / (1 - β) - (1 + ρ) / (1 - ρ) := by
    change 0 ≤ adamL1PenaltyCoeff β ρ; rw [adamL1PenaltyCoeff_eq hβ.2.ne hρ.2.ne]
    exact div_nonneg (by linarith) (mul_nonneg (sub_nonneg.mpr hβ.2.le) (sub_nonneg.mpr hρ.2.le))
  have hs : Real.sqrt ε ≤ Real.sqrt (x ^ 2 + ε) := Real.sqrt_le_sqrt (by nlinarith)
  unfold penalizationPotential1D
  exact add_nonneg (mul_nonneg hc1 (sub_nonneg.mpr hs)) (mul_nonneg (mul_nonneg
    (div_nonneg (by linarith [hρ.1]) (sub_nonneg.mpr hρ.2.le)) hε.le)
    (sub_nonneg.mpr (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hε) hs)))

/-- Monotonicity and derivative sign of `penalizationPotential1D` when $\rho \le \beta$. -/
theorem penalizationPotential1D_regime_le {β ρ ε : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) (hle : ρ ≤ β) :
    (∀ x > 0, 0 < deriv (penalizationPotential1D β ρ ε) x) ∧
    (∀ x < 0, deriv (penalizationPotential1D β ρ ε) x < 0) ∧
    StrictMonoOn (penalizationPotential1D β ρ ε) (Ici 0) := by
  have hd : ∀ x : ℝ, deriv (penalizationPotential1D β ρ ε) x =
      ((2 * (β - ρ) * x ^ 2 + ε * (1 + β) * (1 - ρ)) / ((1 - β) * (1 - ρ) * (x ^ 2 + ε))) *
        (x / Real.sqrt (x ^ 2 + ε)) := fun x ↦ by
    rw [(hasDerivAt_penalizationPotential1D β ρ hε x).deriv,
      penalizationPotential1D_coeff_eq hβ.2.ne hρ.2.ne hε x]
  have hc : ∀ x : ℝ, 0 < (2 * (β - ρ) * x ^ 2 + ε * (1 + β) * (1 - ρ)) /
      ((1 - β) * (1 - ρ) * (x ^ 2 + ε)) := fun x ↦ div_pos (add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hle)) (sq_nonneg x))
    (mul_pos (mul_pos hε (by linarith [hβ.1])) (sub_pos.mpr hρ.2)))
    (mul_pos (mul_pos (sub_pos.mpr hβ.2) (sub_pos.mpr hρ.2)) (by positivity))
  have hpos : ∀ x > 0, 0 < deriv (penalizationPotential1D β ρ ε) x := fun x hx ↦
    (hd x).symm ▸ mul_pos (hc x) (div_pos hx (Real.sqrt_pos.mpr (by positivity)))
  refine ⟨hpos, fun x hx ↦ (hd x).symm ▸ mul_neg_of_pos_of_neg (hc x) (div_neg_of_neg_of_pos hx
    (Real.sqrt_pos.mpr (by positivity))), strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_penalizationPotential1D β ρ hε x).continuousAt).continuousOn
    fun x hx ↦ by rw [interior_Ici] at hx; exact hpos x hx⟩

/-- Unique positive critical point $x^* = \sqrt{\varepsilon \frac{(1+\beta)(1-\rho)}
{2(\rho-\beta)}}$ of `penalizationPotential1D` when $\rho > \beta$. -/
noncomputable def penalizationCriticalPoint (β ρ ε : ℝ) : ℝ :=
  Real.sqrt (ε * ((1 + β) * (1 - ρ)) / (2 * (ρ - β)))

/-- Definitional unfolding of `penalizationCriticalPoint`. -/
lemma penalizationCriticalPoint_def (β ρ ε : ℝ) :
    penalizationCriticalPoint β ρ ε =
      Real.sqrt (ε * ((1 + β) * (1 - ρ)) / (2 * (ρ - β))) := by rfl

/-- Positivity of `penalizationCriticalPoint` for $\beta, \rho \in (0, 1)$, $\varepsilon > 0$,
and $\beta < \rho$. -/
theorem penalizationCriticalPoint_pos {β ρ ε : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) (hlt : β < ρ) :
    0 < penalizationCriticalPoint β ρ ε :=
  Real.sqrt_pos.mpr (div_pos (mul_pos hε (mul_pos (by linarith [hβ.1]) (sub_pos.mpr hρ.2)))
    (by linarith))

/-- Critical point and bimodal monotonicity of `penalizationPotential1D` when $\beta < \rho$. -/
theorem penalizationPotential1D_regime_gt {β ρ ε : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) (hlt : β < ρ) :
    let xStar := penalizationCriticalPoint β ρ ε
    (∀ x > 0, deriv (penalizationPotential1D β ρ ε) x = 0 ↔ x = xStar) ∧
    (∀ x, 0 < x → x < xStar → 0 < deriv (penalizationPotential1D β ρ ε) x) ∧
    (∀ x, xStar < x → deriv (penalizationPotential1D β ρ ε) x < 0) ∧
    StrictMonoOn (penalizationPotential1D β ρ ε) (Icc 0 xStar) ∧
    StrictAntiOn (penalizationPotential1D β ρ ε) (Ici xStar) := by
  intro xStar
  have hxStar_pos : 0 < xStar := penalizationCriticalPoint_pos hβ hρ hε hlt
  have hxStar_sq : xStar ^ 2 = ε * ((1 + β) * (1 - ρ)) / (2 * (ρ - β)) := Real.sq_sqrt
    (div_nonneg (mul_nonneg hε.le (mul_nonneg (by linarith [hβ.1]) (sub_nonneg.mpr hρ.2.le)))
      (by linarith))
  have hd : ∀ x : ℝ, deriv (penalizationPotential1D β ρ ε) x =
      ((2 * (ρ - β) * (xStar ^ 2 - x ^ 2)) / ((1 - β) * (1 - ρ) * (x ^ 2 + ε))) *
        (x / Real.sqrt (x ^ 2 + ε)) := fun x ↦ by
    rw [(hasDerivAt_penalizationPotential1D β ρ hε x).deriv,
      penalizationPotential1D_coeff_eq hβ.2.ne hρ.2.ne hε x]
    congr 1; rw [hxStar_sq]; field_simp [(by linarith : 2 * (ρ - β) ≠ 0)]; ring
  have hden : ∀ x : ℝ, 0 < (1 - β) * (1 - ρ) * (x ^ 2 + ε) := fun x ↦
    mul_pos (mul_pos (sub_pos.mpr hβ.2) (sub_pos.mpr hρ.2)) (by positivity)
  have hpos : ∀ x, 0 < x → x < xStar → 0 < deriv (penalizationPotential1D β ρ ε) x :=
    fun x hx hlt_x ↦ (hd x).symm ▸ mul_pos (div_pos (mul_pos (by linarith)
      (sub_pos.mpr (sq_lt_sq' (by linarith) hlt_x))) (hden x))
      (div_pos hx (Real.sqrt_pos.mpr (by positivity)))
  have hneg : ∀ x, xStar < x → deriv (penalizationPotential1D β ρ ε) x < 0 := fun x hgt_x ↦
    (hd x).symm ▸ mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith)
      (sub_neg.mpr (sq_lt_sq' (by linarith) hgt_x))) (hden x))
      (div_pos (hxStar_pos.trans hgt_x) (Real.sqrt_pos.mpr (by positivity)))
  have hcont : Continuous (penalizationPotential1D β ρ ε) := continuous_iff_continuousAt.mpr
    fun x ↦ (hasDerivAt_penalizationPotential1D β ρ hε x).continuousAt
  refine ⟨fun x hx ↦ ?_, hpos, hneg,
    strictMonoOn_of_deriv_pos (convex_Icc 0 xStar) hcont.continuousOn
      fun x hx ↦ by rw [interior_Icc] at hx; exact hpos x hx.1 hx.2,
    strictAntiOn_of_deriv_neg (convex_Ici xStar) hcont.continuousOn
      fun x hx ↦ by rw [interior_Ici] at hx; exact hneg x hx⟩
  rw [hd x, mul_eq_zero, or_iff_left (div_pos hx (Real.sqrt_pos.mpr (by positivity))).ne',
    div_eq_zero_iff, or_iff_left (hden x).ne']
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, (by linarith : ρ - β ≠ 0), sub_eq_zero]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by rw [h]⟩

/-! ### 7. 2D Bilinear Model (`sec:illustration`, Figures 2 & 3) -/

/-- The 2D bilinear regression loss $E(\theta_1, \theta_2) =
\frac{1}{2}(y - \theta_1 \theta_2 x)^2$. -/
noncomputable def bilinearLoss (x y : ℝ) (θ : ParamSpace 2) : ℝ :=
  (1 / 2) * (y - θ.ofLp 0 * θ.ofLp 1 * x) ^ 2

/-- Definitional unfolding of `bilinearLoss`. -/
lemma bilinearLoss_def (x y : ℝ) (θ : ParamSpace 2) :
    bilinearLoss x y θ = (1 / 2) * (y - θ.ofLp 0 * θ.ofLp 1 * x) ^ 2 := by rfl

/-- Nonnegativity of the 2D bilinear loss. -/
theorem bilinearLoss_nonneg (x y : ℝ) (θ : ParamSpace 2) : 0 ≤ bilinearLoss x y θ := by
  unfold bilinearLoss; positivity

/-- Characterization of the global minima hyperbola $\theta_1 \theta_2 = y / x$ for $x \neq 0$. -/
theorem bilinearLoss_eq_zero_iff {x y : ℝ} (hx : x ≠ 0) (θ : ParamSpace 2) :
    bilinearLoss x y θ = 0 ↔ θ.ofLp 0 * θ.ofLp 1 = y / x := by
  unfold bilinearLoss
  rw [mul_eq_zero, or_iff_right (by norm_num), sq_eq_zero_iff, sub_eq_zero, eq_comm, eq_div_iff hx]

/-- The 2D bilinear loss satisfies the $C^4$ smoothness assumption. -/
theorem contDiff_bilinearLoss (x y : ℝ) : ContDiff ℝ (4 : ℕ) (bilinearLoss x y) :=
  contDiff_const.mul ((contDiff_const.sub
    (((EuclideanSpace.proj 0 : ParamSpace 2 →L[ℝ] ℝ).contDiff.mul
      (EuclideanSpace.proj 1 : ParamSpace 2 →L[ℝ] ℝ).contDiff).mul contDiff_const)).pow 2)

private lemma hasFDerivAt_bilinearLoss (x y : ℝ) (θ : ParamSpace 2) :
    HasFDerivAt (bilinearLoss x y)
      ((-(x * (y - θ.ofLp 0 * θ.ofLp 1 * x))) •
        (θ.ofLp 1 • (EuclideanSpace.proj 0 : ParamSpace 2 →L[ℝ] ℝ) +
         θ.ofLp 0 • (EuclideanSpace.proj 1 : ParamSpace 2 →L[ℝ] ℝ))) θ := by
  have hres : HasFDerivAt (fun z : ParamSpace 2 ↦ y - z.ofLp 0 * z.ofLp 1 * x)
      (-(x • (θ.ofLp 0 • (EuclideanSpace.proj 1 : ParamSpace 2 →L[ℝ] ℝ) +
        θ.ofLp 1 • (EuclideanSpace.proj 0 : ParamSpace 2 →L[ℝ] ℝ)))) θ :=
    ((hasFDerivAt_const y θ).fun_sub ((((EuclideanSpace.proj 0 :
      ParamSpace 2 →L[ℝ] ℝ).hasFDerivAt).fun_mul
        ((EuclideanSpace.proj 1 : ParamSpace 2 →L[ℝ] ℝ).hasFDerivAt)).mul_const x)).congr_fderiv
      (by ext v; simp [PiLp.proj_apply])
  unfold bilinearLoss; refine ((hres.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v; simp only [smul_apply, neg_apply, add_apply, PiLp.proj_apply, smul_eq_mul]; ring

/-- First partial derivative of `bilinearLoss` with respect to $\theta_1$ (index `0`). -/
theorem partial1_bilinearLoss_zero (x y : ℝ) (θ : ParamSpace 2) :
    partial1 (bilinearLoss x y) 0 θ = -x * θ.ofLp 1 * (y - θ.ofLp 0 * θ.ofLp 1 * x) := by
  rw [partial1_def, coordDeriv_def, (hasFDerivAt_bilinearLoss x y θ).fderiv]
  simp [basisVec_ofLp_apply]; ring

/-- First partial derivative of `bilinearLoss` with respect to $\theta_2$ (index `1`). -/
theorem partial1_bilinearLoss_one (x y : ℝ) (θ : ParamSpace 2) :
    partial1 (bilinearLoss x y) 1 θ = -x * θ.ofLp 0 * (y - θ.ofLp 0 * θ.ofLp 1 * x) := by
  rw [partial1_def, coordDeriv_def, (hasFDerivAt_bilinearLoss x y θ).fderiv]
  simp [basisVec_ofLp_apply]; ring

/-- Exact closed form for $\|\nabla E(\theta)\|_1$ on the 2D bilinear model. -/
theorem oneNorm_gradVec_bilinearLoss (x y : ℝ) (θ : ParamSpace 2) :
    oneNorm (gradVec (bilinearLoss x y) θ) =
      |x| * |y - θ.ofLp 0 * θ.ofLp 1 * x| * (|θ.ofLp 0| + |θ.ofLp 1|) := by
  rw [oneNorm_def, Fin.sum_univ_two, gradVec_ofLp_apply, gradVec_ofLp_apply,
    partial1_bilinearLoss_zero, partial1_bilinearLoss_one]
  simp only [abs_mul, abs_neg]; ring

/-- AM-GM lower bound along any positive hyperbola $\theta_1 \theta_2 = c > 0$. -/
theorem am_gm_coord_sum_ge (θ : ParamSpace 2) {c : ℝ} (hc : 0 < c)
    (hprod : θ.ofLp 0 * θ.ofLp 1 = c) : 2 * Real.sqrt c ≤ |θ.ofLp 0| + |θ.ofLp 1| := by
  have hab : |θ.ofLp 0| * |θ.ofLp 1| = c := by rw [← abs_mul, hprod, abs_of_pos hc]
  have h4c : (2 * Real.sqrt c) ^ 2 ≤ (|θ.ofLp 0| + |θ.ofLp 1|) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc.le]; nlinarith [sq_nonneg (|θ.ofLp 0| - |θ.ofLp 1|), hab]
  nlinarith [abs_nonneg (θ.ofLp 0), abs_nonneg (θ.ofLp 1), Real.sqrt_nonneg c]

/-- Equality case of the AM-GM bound on the positive branch of $\theta_1 \theta_2 = c > 0$. -/
theorem am_gm_coord_sum_eq_iff (θ : ParamSpace 2) {c : ℝ} (hc : 0 < c)
    (h0 : 0 < θ.ofLp 0) (h1 : 0 < θ.ofLp 1) (hprod : θ.ofLp 0 * θ.ofLp 1 = c) :
    |θ.ofLp 0| + |θ.ofLp 1| = 2 * Real.sqrt c ↔
      θ.ofLp 0 = Real.sqrt c ∧ θ.ofLp 1 = Real.sqrt c := by
  rw [abs_of_pos h0, abs_of_pos h1]
  refine ⟨fun heq ↦ ?_, fun ⟨h0eq, h1eq⟩ ↦ by rw [h0eq, h1eq]; ring⟩
  have h01 : θ.ofLp 0 = θ.ofLp 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [Real.sq_sqrt hc.le, hprod, congrArg (· ^ 2) heq]))
  have hs : θ.ofLp 0 = Real.sqrt c := by nlinarith [Real.sqrt_nonneg c, Real.sq_sqrt hc.le]
  exact ⟨hs, h01.symm.trans hs⟩

/-- Minimal gradient one-norm along any level hyperbola $\theta_1 \theta_2 = c > 0$ of the 2D
bilinear model. -/
theorem oneNorm_gradVec_bilinearLoss_min_on_level (x y : ℝ) (θ : ParamSpace 2) {c : ℝ}
    (hc : 0 < c) (hprod : θ.ofLp 0 * θ.ofLp 1 = c) :
    2 * |x| * |y - c * x| * Real.sqrt c ≤ oneNorm (gradVec (bilinearLoss x y) θ) := by
  rw [oneNorm_gradVec_bilinearLoss, hprod]
  exact (mul_le_mul_of_nonneg_left (am_gm_coord_sum_ge θ hc hprod) (by positivity)).trans_eq'
    (by ring)

/-- Uniqueness of the minimal gradient one-norm point $\theta_1 = \theta_2 = \sqrt{c}$ on the
positive branch of a non-minimal level hyperbola. -/
theorem oneNorm_gradVec_bilinearLoss_min_on_level_eq_iff {x y : ℝ} (hx : x ≠ 0)
    (θ : ParamSpace 2) {c : ℝ} (hc : 0 < c) (hne : y - c * x ≠ 0)
    (h0 : 0 < θ.ofLp 0) (h1 : 0 < θ.ofLp 1) (hprod : θ.ofLp 0 * θ.ofLp 1 = c) :
    oneNorm (gradVec (bilinearLoss x y) θ) = 2 * |x| * |y - c * x| * Real.sqrt c ↔
      θ.ofLp 0 = Real.sqrt c ∧ θ.ofLp 1 = Real.sqrt c := by
  rw [oneNorm_gradVec_bilinearLoss, hprod]
  have hpos : |x| * |y - c * x| ≠ 0 := mul_ne_zero (abs_ne_zero.mpr hx) (abs_ne_zero.mpr hne)
  rw [show 2 * |x| * |y - c * x| * Real.sqrt c = (|x| * |y - c * x|) * (2 * Real.sqrt c) by ring,
    mul_left_cancel_iff_of_pos (lt_of_le_of_ne (by positivity) hpos.symm)]
  exact am_gm_coord_sum_eq_iff θ hc h0 h1 hprod

/-- Benchmark point for $x = 2$, $y = 3/2$: minimal gradient one-norm point on $\theta_1 \theta_2
= 3/4$ is $(\sqrt{3}/2, \sqrt{3}/2)$. -/
theorem bilinearLoss_benchmark_min_point :
    let θstar : ParamSpace 2 := WithLp.toLp 2 ![Real.sqrt 3 / 2, Real.sqrt 3 / 2]
    bilinearLoss 2 (3 / 2) θstar = 0 ∧
      θstar.ofLp 0 = Real.sqrt ((3 / 2) / 2) ∧
      θstar.ofLp 1 = Real.sqrt ((3 / 2) / 2) := by
  intro θstar
  have hsqrt : Real.sqrt ((3 / 2 : ℝ) / 2) = Real.sqrt 3 / 2 := by
    rw [show (3 / 2 : ℝ) / 2 = 3 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hprod : θstar.ofLp 0 * θstar.ofLp 1 = (3 / 2 : ℝ) / 2 := by
    simp [θstar]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  refine ⟨(bilinearLoss_eq_zero_iff (by norm_num) θstar).mpr hprod, ?_, ?_⟩ <;> simp [θstar, hsqrt]

end Papers.arxiv_2309_00079
