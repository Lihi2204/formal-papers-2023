module

public import Papers.arxiv_2301_06806.MinibatchSampling
public import Papers.arxiv_2301_06806.MoreauProperties

/-!
# Inexact SGD Analysis of FO-MAML and FO-MuML (`arXiv:2301.06806v1`)

Formalization of Section 3 (*Can we analyze FO-MAML as inexact SGD?*) and its appendix proofs from
Konstantin Mishchenko, Slavomír Hanzely, and Peter Richtárik, *Convergence of First-Order
Algorithms for Meta-Learning with Moreau Envelopes* (`arXiv:2301.06806v1`,
`arxiv.tex`):

1. **Implicit-gradient approximation for anchored inner loops and mismatched inner step sizes**:
   connects `Papers.arxiv_2301_06806.innerGradLoop` and `Papers.arxiv_2301_06806.foMamlIter`
   directly to `Papers.arxiv_2301_06806.moreauEnv` under either convexity
   (`ConvexOn ℝ Set.univ f`) or the nonconvex proximal-regularity regime (`α * L < 1`),
   establishing the `(α * L) ^ (s + 1)` gradient error bound, the `(α * L) ^ s` proximal-oracle
   bound, the `(α * L) ^ 2` bound along `FO-MAML` trajectories, and the mismatched inner
   step-size (`γ ≠ α`) perturbation bound.
2. **Expected squared minibatch gradient bound**: establishes the bias-variance and smoothness
   upper bound for `∫ ω, ‖minibatchMean g (T ω)‖ ^ 2 ∂μ` under relative gradient error `δ`,
   together with its `δ ≤ 1` and `s`-step `FO-MuML` specializations.
3. **Inexact-SGD convergence of general `FO-MuML` and `FO-MAML`**: proves geometric convergence to
   an explicit neighborhood of the meta-optimum `x*` for `inexactProxIter` (with accuracy
   `δ ≤ 1 / (4 * √(L / μ))`), its `s`-step `FO-MuML` specialization (`foMumlIter`), and the weak
   inexact-SGD convergence guarantee for `FO-MAML` (`foMamlIter`), both on arbitrary probability
   spaces `(Ω, μ_prob)` with mutually independent uniform minibatches and on the canonical
   infinite-horizon sample space `MinibatchSampleSpace ι τ` (`minibatchMeasure ι τ`) — with zero
   separability, Borel-space, or finite-dimensionality assumptions on the Hilbert space `H`.
4. **Non-vacuity witnesses**: instantiates the main convergence theorems simultaneously on
   `MinibatchSampleSpace (Fin 2) 2` with two distinct `1`-strongly convex, `1`-smooth tasks on an
   arbitrary nontrivial real Hilbert space `H` with `0 < σ_*^2`.

## Main declarations

* `Papers.arxiv_2301_06806.norm_grad_innerGradLoop_sub_gradient_moreauEnv_le_of_convexOn`,
  `norm_grad_innerGradLoop_sub_gradient_moreauEnv_le_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.norm_inv_smul_sub_innerGradLoop_sub_gradient_moreauEnv_le_of_convexOn`,
  `norm_inv_smul_sub_innerGradLoop_sub_gradient_moreauEnv_le_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.norm_grad_foMamlIter_sub_gradient_moreauEnv_le_of_convexOn`,
  `Papers.arxiv_2301_06806.norm_grad_foMamlIter_sub_gradient_moreauEnv_le_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.inv_mul_norm_innerGradLoop_sub_gradient_moreauEnv_le_of_convexOn`,
  `inv_mul_norm_innerGradLoop_sub_gradient_moreauEnv_le_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.inv_mul_norm_innerGradLoop_one_sub_gradient_moreauEnv_le_of_convexOn`,
  `inv_mul_norm_innerGradLoop_one_sub_gradient_moreauEnv_le_of_hasLipschitzGrad`.
* `Papers.arxiv_2301_06806.maml_approx_grad_le`,
  `Papers.arxiv_2301_06806.maml_approx_grad_le_of_le_one`,
  `Papers.arxiv_2301_06806.maml_approx_grad_innerGradLoop_le`.
* `Papers.arxiv_2301_06806.convergence_of_inexactProxIter`,
  `Papers.arxiv_2301_06806.convergence_of_inexactProxIter_minibatchMeasure`,
  `Papers.arxiv_2301_06806.convergence_of_foMumlIter_weak`,
  `Papers.arxiv_2301_06806.convergence_of_foMumlIter_weak_minibatchMeasure`,
  `Papers.arxiv_2301_06806.convergence_of_foMamlIter_weak`,
  `Papers.arxiv_2301_06806.convergence_of_foMamlIter_weak_minibatchMeasure`.
* `Papers.arxiv_2301_06806.exists_nontrivial_inexactSGD_witness`.

## Source correspondence

* `\label{lem:approx_implicit}` (`arxiv.tex`, lines 391–400,
  proof lines 1040–1074):
  `Papers.arxiv_2301_06806.norm_grad_innerGradLoop_sub_gradient_moreauEnv_le_of_convexOn`,
  `norm_grad_innerGradLoop_sub_gradient_moreauEnv_le_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.norm_inv_smul_sub_innerGradLoop_sub_gradient_moreauEnv_le_of_convexOn`,
  `norm_inv_smul_sub_innerGradLoop_sub_gradient_moreauEnv_le_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.norm_grad_foMamlIter_sub_gradient_moreauEnv_le_of_convexOn`,
  `Papers.arxiv_2301_06806.norm_grad_foMamlIter_sub_gradient_moreauEnv_le_of_hasLipschitzGrad`.
* `\label{lem:locstep_different}` (`\label{eq:locstep_inexact}`, lines 856–862):
  `Papers.arxiv_2301_06806.inv_mul_norm_innerGradLoop_sub_gradient_moreauEnv_le_of_convexOn`,
  `inv_mul_norm_innerGradLoop_sub_gradient_moreauEnv_le_of_hasLipschitzGrad`,
  `Papers.arxiv_2301_06806.inv_mul_norm_innerGradLoop_one_sub_gradient_moreauEnv_le_of_convexOn`,
  `inv_mul_norm_innerGradLoop_one_sub_gradient_moreauEnv_le_of_hasLipschitzGrad`.
* `\label{lem:maml_approx_grad}` (`\label{eq:ave_grad_norm}`, lines 1076–1134):
  `Papers.arxiv_2301_06806.maml_approx_grad_le`,
  `Papers.arxiv_2301_06806.maml_approx_grad_le_of_le_one`,
  `Papers.arxiv_2301_06806.maml_approx_grad_innerGradLoop_le`.
* `\label{th:convergence_of_mamlP}` (lines 425–432, proof lines 1137–1200):
  `Papers.arxiv_2301_06806.convergence_of_inexactProxIter`,
  `Papers.arxiv_2301_06806.convergence_of_inexactProxIter_minibatchMeasure`,
  `Papers.arxiv_2301_06806.convergence_of_foMumlIter_weak`,
  `Papers.arxiv_2301_06806.convergence_of_foMumlIter_weak_minibatchMeasure`.
* `\label{th:fo_maml}` (lines 412–419):
  `Papers.arxiv_2301_06806.convergence_of_foMamlIter_weak`,
  `Papers.arxiv_2301_06806.convergence_of_foMamlIter_weak_minibatchMeasure`.

## Formalization Notes

* In `\label{lem:approx_implicit}` (lines 391–400, proof line 1054), the statement assumes only
  `L`-smoothness of `f_i` and `0 < α`, whereas the proof invokes `\label{eq:implicit}`, which
  requires either convexity of `f_i` or `α * L < 1`;
  both regimes are formalized explicitly (necessity witnessed by
  `Papers.arxiv_2301_06806.errata_lem2_nonconvex_large_alpha` in
  `Papers.arxiv_2301_06806.Errata`).
* In `\label{lem:locstep_different}`, the printed upper bound
  `((γ * L) ^ s + |α - γ| * L) * ‖∇ F_i(x)‖` omits the geometric factor
  `∑ j ∈ Finset.range s, (γ * L) ^ j` multiplying `|α - γ| * L` for `s ≥ 2` (which equals `1` at
  `s = 1`); both the repaired general-`s` bound and the exact `s = 1` specialization are proved.
* In `\label{lem:maml_approx_grad}` (lines 1076–1082), the displayed inequality omits the
  expectation `𝔼[...]` on the left-hand side (which is taken inside the proof at line 1097),
  implicitly assumes convexity of the task losses `f_i` (used at line 1106) and `δ ≤ 1` (used at
  line 1119 and line 1081), and writes `β ≤ 1 / L` where `α * L ≤ 1` is needed for the `s`-step
  simplification. The formalized lemmas include the expectation, explicit convexity, and explicit
  `δ ≤ 1` / `α * L ≤ 1` hypotheses.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2301_06806

/-! ### Lemma 2 and Mismatched-Stepsize Remark: Inner-Loop Implicit-Gradient Approximation -/

section ApproxImplicit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma moreauProx_fixedPoint_of_convexOn {L α : ℝ} {f : H → ℝ} {gf : H → H}
    (hf_conv : ConvexOn ℝ univ f) (hf : TauCeti.HasLipschitzGrad L f gf) (hα : 0 < α) (x : H) :
    moreauProx f α x = x - α • ∇ (moreauEnv f α) x ∧
      gf (moreauProx f α x) = ∇ (moreauEnv f α) x := by
  have hlsc : LowerSemicontinuous f := hf.continuous.lowerSemicontinuous
  refine ⟨?_, (gradient_moreauEnv_eq_grad_moreauProx_of_convexOn hf_conv hf.hasFDerivAt hα x).symm⟩
  rw [gradient_moreauEnv_of_convexOn hf_conv hlsc hα x, smul_smul, mul_one_div_cancel hα.ne',
    one_smul, sub_sub_cancel]

private lemma moreauProx_fixedPoint_of_hasLipschitzGrad {L α : ℝ} {f : H → ℝ} {gf : H → H}
    (hf : TauCeti.HasLipschitzGrad L f gf) (hα : 0 < α) (hαL : α * L < 1) (x : H) :
    moreauProx f α x = x - α • ∇ (moreauEnv f α) x ∧
      gf (moreauProx f α x) = ∇ (moreauEnv f α) x :=
  ⟨moreauProx_eq_sub_smul_gradient_moreauEnv_of_hasLipschitzGrad hf hα hαL x,
    (gradient_moreauEnv_eq_grad_moreauProx_of_hasLipschitzGrad hf hα hαL x).symm⟩

/-- **Implicit-gradient approximation bound (convex case)**: for a convex `L`-smooth loss
`f : H → ℝ` with gradient `gf`, `0 < α`, and any `s : ℕ`, the `s`-step anchored inner-loop iterate
`z_{i,s} = innerGradLoop gf α s x` satisfies
`‖gf z_{i,s} - ∇ (moreauEnv f α) x‖ ≤ (α * L) ^ (s + 1) * ‖∇ (moreauEnv f α) x‖`. -/
theorem norm_grad_innerGradLoop_sub_gradient_moreauEnv_le_of_convexOn {L α : ℝ} {f : H → ℝ}
    {gf : H → H} (hf_conv : ConvexOn ℝ univ f) (hf : TauCeti.HasLipschitzGrad L f gf)
    (hα : 0 < α) (s : ℕ) (x : H) :
    ‖gf (innerGradLoop gf α s x) - ∇ (moreauEnv f α) x‖ ≤
      (α * L) ^ (s + 1) * ‖∇ (moreauEnv f α) x‖ := by
  obtain ⟨hz, hg⟩ := moreauProx_fixedPoint_of_convexOn hf_conv hf hα x
  exact norm_grad_innerGradLoop_sub_le hα.le hf.nonneg hf.lipschitz hz hg s

/-- **Implicit-gradient approximation bound (nonconvex `L`-smooth case)**: for an `L`-smooth loss
`f : H → ℝ` with gradient `gf`, `0 < α`, `α * L < 1`, and any `s : ℕ`,
`‖gf (innerGradLoop gf α s x) - ∇ (moreauEnv f α) x‖ ≤`
`(α * L) ^ (s + 1) * ‖∇ (moreauEnv f α) x‖`. -/
theorem norm_grad_innerGradLoop_sub_gradient_moreauEnv_le_of_hasLipschitzGrad {L α : ℝ}
    {f : H → ℝ} {gf : H → H} (hf : TauCeti.HasLipschitzGrad L f gf) (hα : 0 < α)
    (hαL : α * L < 1) (s : ℕ) (x : H) :
    ‖gf (innerGradLoop gf α s x) - ∇ (moreauEnv f α) x‖ ≤
      (α * L) ^ (s + 1) * ‖∇ (moreauEnv f α) x‖ := by
  obtain ⟨hz, hg⟩ := moreauProx_fixedPoint_of_hasLipschitzGrad hf hα hαL x
  exact norm_grad_innerGradLoop_sub_le hα.le hf.nonneg hf.lipschitz hz hg s

/-- **Inexact proximal-oracle bound for `innerGradLoop` (convex case)**: for a convex `L`-smooth
loss `f : H → ℝ` with gradient `gf`, `0 < α`, and any `s : ℕ`,
`‖α⁻¹ • (x - innerGradLoop gf α s x) - ∇ (moreauEnv f α) x‖ ≤`
`(α * L) ^ s * ‖∇ (moreauEnv f α) x‖`. -/
theorem norm_inv_smul_sub_innerGradLoop_sub_gradient_moreauEnv_le_of_convexOn {L α : ℝ}
    {f : H → ℝ} {gf : H → H} (hf_conv : ConvexOn ℝ univ f) (hf : TauCeti.HasLipschitzGrad L f gf)
    (hα : 0 < α) (s : ℕ) (x : H) :
    ‖α⁻¹ • (x - innerGradLoop gf α s x) - ∇ (moreauEnv f α) x‖ ≤
      (α * L) ^ s * ‖∇ (moreauEnv f α) x‖ := by
  obtain ⟨hz, hg⟩ := moreauProx_fixedPoint_of_convexOn hf_conv hf hα x
  exact inv_mul_norm_sub_innerGradLoop_sub_le hα hf.nonneg hf.lipschitz hz hg s

/-- **Inexact proximal-oracle bound for `innerGradLoop` (nonconvex `L`-smooth case)**: for an
`L`-smooth loss `f : H → ℝ` with gradient `gf`, `0 < α`, `α * L < 1`, and any `s : ℕ`,
`‖α⁻¹ • (x - innerGradLoop gf α s x) - ∇ (moreauEnv f α) x‖ ≤`
`(α * L) ^ s * ‖∇ (moreauEnv f α) x‖`. -/
theorem norm_inv_smul_sub_innerGradLoop_sub_gradient_moreauEnv_le_of_hasLipschitzGrad {L α : ℝ}
    {f : H → ℝ} {gf : H → H} (hf : TauCeti.HasLipschitzGrad L f gf) (hα : 0 < α)
    (hαL : α * L < 1) (s : ℕ) (x : H) :
    ‖α⁻¹ • (x - innerGradLoop gf α s x) - ∇ (moreauEnv f α) x‖ ≤
      (α * L) ^ s * ‖∇ (moreauEnv f α) x‖ := by
  obtain ⟨hz, hg⟩ := moreauProx_fixedPoint_of_hasLipschitzGrad hf hα hαL x
  exact inv_mul_norm_sub_innerGradLoop_sub_le hα hf.nonneg hf.lipschitz hz hg s

/-- **Implicit-gradient approximation along `FO-MAML` trajectories (convex case)**: along
`x^k = foMamlIter gf α β T x₀ k`, for each convex `L`-smooth task `f i` (`0 < α`) and
inner point `z_i^k = x^k - α • gf i x^k`,
`‖gf i z_i^k - ∇ (moreauEnv (f i) α) x^k‖ ≤ (α * L) ^ 2 * ‖∇ (moreauEnv (f i) α) x^k‖`. -/
theorem norm_grad_foMamlIter_sub_gradient_moreauEnv_le_of_convexOn {ι : Type*} {τ : ℕ}
    {L α β : ℝ} {f : ι → H → ℝ} {gf : ι → H → H} (i : ι)
    (hf_conv : ConvexOn ℝ univ (f i)) (hf : TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hα : 0 < α) (b : ℕ → Fin τ → ι) (x₀ : H) (k : ℕ) :
    let xk := foMamlIter gf α β b x₀ k
    ‖gf i (xk - α • gf i xk) - ∇ (moreauEnv (f i) α) xk‖ ≤
      (α * L) ^ 2 * ‖∇ (moreauEnv (f i) α) xk‖ := by
  intro xk
  simpa only [innerGradLoop_one] using
    norm_grad_innerGradLoop_sub_gradient_moreauEnv_le_of_convexOn hf_conv hf hα 1 xk

/-- **Implicit-gradient approximation along `FO-MAML` trajectories (nonconvex `L`-smooth case)**:
along `x^k = foMamlIter gf α β T x₀ k`, for each `L`-smooth task `f i` with `0 < α`
and `α * L < 1`,
`‖gf i (x^k - α • gf i x^k) - ∇ (moreauEnv (f i) α) x^k‖ ≤`
`(α * L) ^ 2 * ‖∇ (moreauEnv (f i) α) x^k‖`. -/
theorem norm_grad_foMamlIter_sub_gradient_moreauEnv_le_of_hasLipschitzGrad {ι : Type*} {τ : ℕ}
    {L α β : ℝ} {f : ι → H → ℝ} {gf : ι → H → H} (i : ι)
    (hf : TauCeti.HasLipschitzGrad L (f i) (gf i)) (hα : 0 < α) (hαL : α * L < 1)
    (b : ℕ → Fin τ → ι) (x₀ : H) (k : ℕ) :
    let xk := foMamlIter gf α β b x₀ k
    ‖gf i (xk - α • gf i xk) - ∇ (moreauEnv (f i) α) xk‖ ≤
      (α * L) ^ 2 * ‖∇ (moreauEnv (f i) α) xk‖ := by
  intro xk
  simpa only [innerGradLoop_one] using
    norm_grad_innerGradLoop_sub_gradient_moreauEnv_le_of_hasLipschitzGrad hf hα hαL 1 xk

/-- **Mismatched inner step-size bound for `moreauEnv` (general `s`, convex case)**: for convex
`L`-smooth `f : H → ℝ` with gradient `gf`, `0 < α`, `0 < γ`, and any `s : ℕ`, running `s` inner
steps with step size `γ` approximates `x - γ • ∇ (moreauEnv f α) x` with error
`(1 / γ) * ‖innerGradLoop gf γ s x - (x - γ • ∇ (moreauEnv f α) x)‖ ≤`
`((γ * L) ^ s + |α - γ| * L * ∑ j ∈ Finset.range s, (γ * L) ^ j) * ‖∇ (moreauEnv f α) x‖`. -/
theorem inv_mul_norm_innerGradLoop_sub_gradient_moreauEnv_le_of_convexOn {L α γ : ℝ} {f : H → ℝ}
    {gf : H → H} (hf_conv : ConvexOn ℝ univ f) (hf : TauCeti.HasLipschitzGrad L f gf)
    (hα : 0 < α) (hγ : 0 < γ) (s : ℕ) (x : H) :
    (1 / γ) * ‖innerGradLoop gf γ s x - (x - γ • ∇ (moreauEnv f α) x)‖ ≤
      ((γ * L) ^ s + |α - γ| * L * ∑ j ∈ Finset.range s, (γ * L) ^ j) *
        ‖∇ (moreauEnv f α) x‖ := by
  obtain ⟨hz, hg⟩ := moreauProx_fixedPoint_of_convexOn hf_conv hf hα x
  simpa only [one_div] using
    inv_mul_norm_innerGradLoop_sub_le_of_step_mismatch hγ hf.nonneg hf.lipschitz
      hz hg s

/-- **Mismatched inner step-size bound for `moreauEnv` (general `s`, nonconvex `L`-smooth case)**:
for `L`-smooth `f : H → ℝ` with gradient `gf`, `0 < α`, `α * L < 1`, `0 < γ`, and any `s : ℕ`,
`(1 / γ) * ‖innerGradLoop gf γ s x - (x - γ • ∇ (moreauEnv f α) x)‖ ≤`
`((γ * L) ^ s + |α - γ| * L * ∑ j ∈ Finset.range s, (γ * L) ^ j) * ‖∇ (moreauEnv f α) x‖`. -/
theorem inv_mul_norm_innerGradLoop_sub_gradient_moreauEnv_le_of_hasLipschitzGrad {L α γ : ℝ}
    {f : H → ℝ} {gf : H → H} (hf : TauCeti.HasLipschitzGrad L f gf) (hα : 0 < α)
    (hαL : α * L < 1) (hγ : 0 < γ) (s : ℕ) (x : H) :
    (1 / γ) * ‖innerGradLoop gf γ s x - (x - γ • ∇ (moreauEnv f α) x)‖ ≤
      ((γ * L) ^ s + |α - γ| * L * ∑ j ∈ Finset.range s, (γ * L) ^ j) *
        ‖∇ (moreauEnv f α) x‖ := by
  obtain ⟨hz, hg⟩ := moreauProx_fixedPoint_of_hasLipschitzGrad hf hα hαL x
  simpa only [one_div] using
    inv_mul_norm_innerGradLoop_sub_le_of_step_mismatch hγ hf.nonneg hf.lipschitz
      hz hg s

/-- Single-step (`s = 1`) specialization of
`inv_mul_norm_innerGradLoop_sub_gradient_moreauEnv_le_of_convexOn`, where the geometric mismatch
factor equals `1`:
`(1 / γ) * ‖innerGradLoop gf γ 1 x - (x - γ • ∇ (moreauEnv f α) x)‖ ≤`
`(γ * L + |α - γ| * L) * ‖∇ (moreauEnv f α) x‖`. -/
theorem inv_mul_norm_innerGradLoop_one_sub_gradient_moreauEnv_le_of_convexOn {L α γ : ℝ}
    {f : H → ℝ} {gf : H → H} (hf_conv : ConvexOn ℝ univ f) (hf : TauCeti.HasLipschitzGrad L f gf)
    (hα : 0 < α) (hγ : 0 < γ) (x : H) :
    (1 / γ) * ‖innerGradLoop gf γ 1 x - (x - γ • ∇ (moreauEnv f α) x)‖ ≤
      (γ * L + |α - γ| * L) * ‖∇ (moreauEnv f α) x‖ := by
  simpa using inv_mul_norm_innerGradLoop_sub_gradient_moreauEnv_le_of_convexOn hf_conv hf hα hγ 1 x

/-- Single-step (`s = 1`) specialization of
`inv_mul_norm_innerGradLoop_sub_gradient_moreauEnv_le_of_hasLipschitzGrad`, where the geometric
mismatch factor equals `1`. -/
theorem inv_mul_norm_innerGradLoop_one_sub_gradient_moreauEnv_le_of_hasLipschitzGrad {L α γ : ℝ}
    {f : H → ℝ} {gf : H → H} (hf : TauCeti.HasLipschitzGrad L f gf) (hα : 0 < α)
    (hαL : α * L < 1) (hγ : 0 < γ) (x : H) :
    (1 / γ) * ‖innerGradLoop gf γ 1 x - (x - γ • ∇ (moreauEnv f α) x)‖ ≤
      (γ * L + |α - γ| * L) * ‖∇ (moreauEnv f α) x‖ := by
  simpa using
    inv_mul_norm_innerGradLoop_sub_gradient_moreauEnv_le_of_hasLipschitzGrad hf hα hαL hγ 1 x

end ApproxImplicit

/-! ### Private Helpers: Smoothness, Relative Proximal Error, and Minibatch Variance -/

section InexactHelpers

variable {ι H : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [Nonempty ι] in
private lemma taskMean_gradient_moreauEnv_eq {L α : ℝ} {f : ι → H → ℝ} {gf : ι → H → H}
    (hf_conv : ∀ i, ConvexOn ℝ univ (f i)) (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hα : 0 < α) (x : H) :
    taskMean (fun i ↦ ∇ (moreauEnv (f i) α) x) = ∇ (metaLoss Finset.univ f α) x := by
  have hd : ∀ i ∈ (Finset.univ : Finset ι), DifferentiableAt ℝ (moreauEnv (f i) α) x := fun i _ ↦
    ((hasLipschitzGrad_le_moreauEnv_of_convexOn_of_hasLipschitzGrad (hf_conv i) (hf_sm i)
      hα).hasFDerivAt x).differentiableAt
  rw [gradient_metaLoss hd, taskMean_def, Finset.card_univ]

private lemma avg_norm_gradient_moreauEnv_sub_sq_le {L α : ℝ} {f : ι → H → ℝ} {gf : ι → H → H}
    (hL : 0 < L) (hf_conv : ∀ i, ConvexOn ℝ univ (f i))
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i)) (hα : 0 < α) {xStar : H}
    (hmin : IsMinOn (metaLoss Finset.univ f α) univ xStar) (x : H) :
    (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, ‖∇ (moreauEnv (f i) α) x - ∇ (moreauEnv (f i) α) xStar‖ ^ 2 ≤
      2 * L * (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar) := by
  have hF_conv : ∀ i : ι, ConvexOn ℝ univ (moreauEnv (f i) α) := fun i ↦
    convexOn_moreauEnv_of_convexOn (hf_conv i) (hf_sm i).continuous.lowerSemicontinuous hα
  have hF_sm : ∀ i : ι,
      TauCeti.HasLipschitzGrad L (moreauEnv (f i) α) (∇ (moreauEnv (f i) α)) := fun i ↦
    hasLipschitzGrad_le_moreauEnv_of_convexOn_of_hasLipschitzGrad (hf_conv i) (hf_sm i) hα
  have hpt : ∀ i : ι,
      ‖∇ (moreauEnv (f i) α) x - ∇ (moreauEnv (f i) α) xStar‖ ^ 2 ≤
        2 * L * (moreauEnv (f i) α x - moreauEnv (f i) α xStar -
          ⟪∇ (moreauEnv (f i) α) xStar, x - xStar⟫) := fun i ↦ by
    have hb := sub_le_bregman_of_hasLipschitzGrad_convex hL (hF_conv i) (hF_sm i) xStar x
    rw [norm_sub_rev (∇ (moreauEnv (f i) α) xStar) (∇ (moreauEnv (f i) α) x),
      show xStar - x = -(x - xStar) by abel, inner_neg_right] at hb
    have hmul := mul_le_mul_of_nonneg_left
      (show 1 / (2 * L) * ‖∇ (moreauEnv (f i) α) x - ∇ (moreauEnv (f i) α) xStar‖ ^ 2 ≤
        moreauEnv (f i) α x - moreauEnv (f i) α xStar -
          ⟪∇ (moreauEnv (f i) α) xStar, x - xStar⟫ by linarith) (by positivity : (0 : ℝ) ≤ 2 * L)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity : (2 * L : ℝ) ≠ 0), one_mul] at hmul
  have hg0 : ∇ (metaLoss Finset.univ f α) xStar = 0 :=
    gradient_metaLoss_eq_zero_of_isMinOn hmin fun i _ ↦
      ((hF_sm i).hasFDerivAt xStar).differentiableAt
  have hsum_g0 : ∑ i : ι, ∇ (moreauEnv (f i) α) xStar = 0 := by
    have htm := taskMean_gradient_moreauEnv_eq hf_conv hf_sm hα xStar
    rw [hg0, taskMean_def] at htm
    have hcard : (Fintype.card ι : ℝ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    exact (smul_eq_zero.1 htm).resolve_left hcard
  have hsum_inner0 : ∑ i : ι, ⟪∇ (moreauEnv (f i) α) xStar, x - xStar⟫ = 0 := by
    rw [← sum_inner, hsum_g0, inner_zero_left]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_inner0, sub_zero]
    at hsum
  have havg := mul_le_mul_of_nonneg_left hsum
    (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card ι)))
  have hmeta_sub :
      (Fintype.card ι : ℝ)⁻¹ *
          ((∑ i : ι, moreauEnv (f i) α x) - ∑ i : ι, moreauEnv (f i) α xStar) =
        metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar := by
    rw [metaLoss_apply, metaLoss_apply, Finset.card_univ, mul_sub]
  have hmul_eq : (Fintype.card ι : ℝ)⁻¹ *
      (2 * L * ((∑ i : ι, moreauEnv (f i) α x) - ∑ i : ι, moreauEnv (f i) α xStar)) =
      2 * L * (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar) := by
    rw [← hmeta_sub]; ring
  exact havg.trans_eq hmul_eq

private lemma avg_norm_gradient_moreauEnv_sq_le {L α : ℝ} {f : ι → H → ℝ} {gf : ι → H → H}
    (hL : 0 < L) (hf_conv : ∀ i, ConvexOn ℝ univ (f i))
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i)) (hα : 0 < α) {xStar : H}
    (hmin : IsMinOn (metaLoss Finset.univ f α) univ xStar) (x : H) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖∇ (moreauEnv (f i) α) x‖ ^ 2 ≤
      4 * L * (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar) +
        2 * gradVarianceAt Finset.univ f α xStar := by
  have hpt : ∀ i : ι, ‖∇ (moreauEnv (f i) α) x‖ ^ 2 ≤
      2 * ‖∇ (moreauEnv (f i) α) x - ∇ (moreauEnv (f i) α) xStar‖ ^ 2 +
        2 * ‖∇ (moreauEnv (f i) α) xStar‖ ^ 2 := fun i ↦ by
    have hsplit : ∇ (moreauEnv (f i) α) x =
        (∇ (moreauEnv (f i) α) x - ∇ (moreauEnv (f i) α) xStar) + ∇ (moreauEnv (f i) α) xStar := by
      abel
    conv_lhs => rw [hsplit]
    exact norm_add_sq_le _ _
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have havg := mul_le_mul_of_nonneg_left hsum
    (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card ι)))
  have hdiff := avg_norm_gradient_moreauEnv_sub_sq_le hL hf_conv hf_sm hα hmin x
  have hvar : gradVarianceAt Finset.univ f α xStar =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖∇ (moreauEnv (f i) α) xStar‖ ^ 2 := by
    rw [gradVarianceAt_apply, Finset.card_univ]
  linarith

omit [Nonempty ι] in
private lemma norm_gradient_metaLoss_sq_le {L α : ℝ} {f : ι → H → ℝ} {gf : ι → H → H}
    (hL : 0 < L) (hf_conv : ∀ i, ConvexOn ℝ univ (f i))
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i)) (hα : 0 < α) {xStar : H}
    (hmin : IsMinOn (metaLoss Finset.univ f α) univ xStar) (x : H) :
    ‖∇ (metaLoss Finset.univ f α) x‖ ^ 2 ≤
      2 * L * (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar) := by
  have hF_conv : ConvexOn ℝ univ (metaLoss Finset.univ f α) :=
    convexOn_metaLoss fun i _ ↦
      convexOn_moreauEnv_of_convexOn (hf_conv i) (hf_sm i).continuous.lowerSemicontinuous hα
  have hF_sm : TauCeti.HasLipschitzGrad L (metaLoss Finset.univ f α)
      (∇ (metaLoss Finset.univ f α)) :=
    hasLipschitzGrad_metaLoss hL.le fun i _ ↦
      hasLipschitzGrad_le_moreauEnv_of_convexOn_of_hasLipschitzGrad (hf_conv i) (hf_sm i) hα
  have hg0 : ∇ (metaLoss Finset.univ f α) xStar = 0 :=
    gradient_metaLoss_eq_zero_of_isMinOn hmin fun i _ ↦
      ((hasLipschitzGrad_le_moreauEnv_of_convexOn_of_hasLipschitzGrad (hf_conv i) (hf_sm i)
        hα).hasFDerivAt xStar).differentiableAt
  have hb := sub_le_bregman_of_hasLipschitzGrad_convex hL hF_conv hF_sm xStar x
  rw [hg0, zero_sub, norm_neg, inner_zero_left, add_zero] at hb
  have hmul := mul_le_mul_of_nonneg_left
    (show 1 / (2 * L) * ‖∇ (metaLoss Finset.univ f α) x‖ ^ 2 ≤
      metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar by linarith)
    (by positivity : (0 : ℝ) ≤ 2 * L)
  rwa [← mul_assoc, mul_one_div_cancel (by positivity : (2 * L : ℝ) ≠ 0), one_mul] at hmul

/-- Deterministic combinatorial average of the squared norm of `minibatchMean g b`
over all `b : Fin τ → ι`: needs zero measure-space structure on `H` and feeds both the fixed-`x`
expected squared gradient bound and the conditional Fubini step in
`convergence_of_inexactProxIter`. -/
private lemma avg_norm_minibatchMean_sq_le {L α δ : ℝ} {f : ι → H → ℝ} {gf : ι → H → H}
    (hL : 0 < L) (hf_conv : ∀ i, ConvexOn ℝ univ (f i))
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i)) (hα : 0 < α) {xStar : H}
    (hmin : IsMinOn (metaLoss Finset.univ f α) univ xStar) {τ : ℕ} (hτ : 0 < τ)
    {x : H} {g : ι → H} (hδ : 0 ≤ δ)
    (hg : ∀ i : ι, ‖g i - ∇ (moreauEnv (f i) α) x‖ ≤ δ * ‖∇ (moreauEnv (f i) α) x‖) :
    (Fintype.card (Fin τ → ι) : ℝ)⁻¹ * ∑ b : Fin τ → ι, ‖minibatchMean g b‖ ^ 2 ≤
      (1 + 2 * δ ^ 2 + 2 / (τ : ℝ)) *
          (4 * L * (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar)) +
        4 * (1 / (τ : ℝ) + δ ^ 2) * gradVarianceAt Finset.univ f α xStar := by
  let gF : ι → H := fun i ↦ ∇ (moreauEnv (f i) α) x
  have hpt : ∀ b : Fin τ → ι,
      ‖minibatchMean g b‖ ^ 2 ≤
        2 * ‖minibatchMean gF b‖ ^ 2 +
          2 * δ ^ 2 * ((τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖gF (b j)‖ ^ 2) := fun b ↦ by
    have hsplit : minibatchMean g b =
        minibatchMean gF b + minibatchMean (fun i ↦ g i - gF i) b := by
      rw [← minibatchMean_add]
      congr 1; ext i; abel
    have h1 := norm_add_sq_le (minibatchMean gF b)
      (minibatchMean (fun i ↦ g i - gF i) b)
    rw [← hsplit] at h1
    have hjensen : ‖minibatchMean (fun i ↦ g i - gF i) b‖ ^ 2 ≤
        (τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖g (b j) - gF (b j)‖ ^ 2 := by
      simpa only [minibatchMean_def, Finset.card_univ, Fintype.card_fin] using
        norm_avg_sq_le (Finset.univ : Finset (Fin τ)) (fun j ↦ g (b j) - gF (b j))
    have herr : ∑ j : Fin τ, ‖g (b j) - gF (b j)‖ ^ 2 ≤
        δ ^ 2 * ∑ j : Fin τ, ‖gF (b j)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hji := hg (b j)
      have hnn : 0 ≤ δ * ‖gF (b j)‖ := mul_nonneg hδ (norm_nonneg _)
      have hsq : ‖g (b j) - gF (b j)‖ ^ 2 ≤ (δ * ‖gF (b j)‖) ^ 2 := by
        nlinarith [norm_nonneg (g (b j) - gF (b j))]
      linarith [mul_pow δ ‖gF (b j)‖ 2]
    have herr' : (τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖g (b j) - gF (b j)‖ ^ 2 ≤
        δ ^ 2 * ((τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖gF (b j)‖ ^ 2) := by
      have h := mul_le_mul_of_nonneg_left herr (by positivity : (0 : ℝ) ≤ (τ : ℝ)⁻¹)
      linarith
    linarith
  have hsum_pt := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hpt b
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_pt
  have havg_pt := mul_le_mul_of_nonneg_left hsum_pt
    (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card (Fin τ → ι))))
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin τ → ι) : ℝ) :=
    Nat.cast_pos.2 Fintype.card_pos
  have hgF_sq : (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
        ∑ b : Fin τ → ι, ‖minibatchMean gF b‖ ^ 2 =
      ‖taskMean gF‖ ^ 2 +
        (τ : ℝ)⁻¹ * ((Fintype.card ι : ℝ)⁻¹ *
          ∑ i : ι, ‖gF i - taskMean gF‖ ^ 2) := by
    have hpt_sq : ∀ b : Fin τ → ι, ‖minibatchMean gF b‖ ^ 2 =
        ‖taskMean gF‖ ^ 2 +
          2 * ⟪taskMean gF,
            minibatchMean gF b - taskMean gF⟫ +
          ‖minibatchMean gF b - taskMean gF‖ ^ 2 := fun b ↦ by
      have hsp : minibatchMean gF b =
          taskMean gF +
            (minibatchMean gF b - taskMean gF) := by abel
      conv_lhs => rw [hsp]
      exact norm_add_sq_real _ _
    rw [Finset.sum_congr rfl fun b _ ↦ hpt_sq b, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum]
    have hcard_ne : (Fintype.card (Fin τ → ι) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have hzero_cross :
        ∑ b : Fin τ → ι, (minibatchMean gF b - taskMean gF) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ]
      have hsum := congr_arg ((Fintype.card (Fin τ → ι) : ℝ) • ·)
        (sum_minibatchMean_eq hτ gF)
      rw [smul_smul, mul_inv_cancel₀ hcard_ne, one_smul] at hsum
      rw [hsum, sub_self]
    rw [hzero_cross, inner_zero_right, mul_zero, add_zero, mul_add,
      inv_mul_cancel_left₀ hcard_ne, sum_norm_minibatchMean_sub_taskMean_sq_eq hτ gF]
  have hscal_avg : (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
        ∑ b : Fin τ → ι, ((τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖gF (b j)‖ ^ 2) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gF i‖ ^ 2 := by
    simpa only [minibatchMean_def, taskMean_def, smul_eq_mul] using
      sum_minibatchMean_eq (E := ℝ) hτ (fun i ↦ ‖gF i‖ ^ 2)
  have hvar_le : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gF i - taskMean gF‖ ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gF i‖ ^ 2 :=
    inv_card_mul_sum_norm_sub_taskMean_sq_le gF
  have htm_eq : taskMean gF = ∇ (metaLoss Finset.univ f α) x :=
    taskMean_gradient_moreauEnv_eq hf_conv hf_sm hα x
  have hgrad_le := norm_gradient_metaLoss_sq_le hL hf_conv hf_sm hα hmin x
  have havg_gF_le := avg_norm_gradient_moreauEnv_sq_le hL hf_conv hf_sm hα hmin x
  have hvar_le' : (τ : ℝ)⁻¹ * ((Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, ‖gF i - taskMean gF‖ ^ 2) ≤
      (τ : ℝ)⁻¹ * (4 * L * (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar) +
        2 * gradVarianceAt Finset.univ f α xStar) :=
    mul_le_mul_of_nonneg_left (hvar_le.trans havg_gF_le) (by positivity)
  have hδ_le : 2 * δ ^ 2 * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gF i‖ ^ 2) ≤
      2 * δ ^ 2 * (4 * L * (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar) +
        2 * gradVarianceAt Finset.univ f α xStar) :=
    mul_le_mul_of_nonneg_left havg_gF_le (by positivity)
  have hcomb : (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
        ∑ b : Fin τ → ι, ‖minibatchMean g b‖ ^ 2 ≤
      2 * (‖taskMean gF‖ ^ 2 +
        (τ : ℝ)⁻¹ * ((Fintype.card ι : ℝ)⁻¹ *
          ∑ i : ι, ‖gF i - taskMean gF‖ ^ 2)) +
        2 * δ ^ 2 * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gF i‖ ^ 2) := by
    calc
      (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
          ∑ b : Fin τ → ι, ‖minibatchMean g b‖ ^ 2
          ≤ (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
            (2 * ∑ b : Fin τ → ι, ‖minibatchMean gF b‖ ^ 2 +
              2 * δ ^ 2 * ∑ b : Fin τ → ι, (τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖gF (b j)‖ ^ 2) := havg_pt
      _ = 2 * ((Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
            ∑ b : Fin τ → ι, ‖minibatchMean gF b‖ ^ 2) +
            2 * δ ^ 2 * ((Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
              ∑ b : Fin τ → ι, (τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖gF (b j)‖ ^ 2) := by ring
      _ = 2 * (‖taskMean gF‖ ^ 2 +
            (τ : ℝ)⁻¹ * ((Fintype.card ι : ℝ)⁻¹ *
              ∑ i : ι, ‖gF i - taskMean gF‖ ^ 2)) +
            2 * δ ^ 2 * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gF i‖ ^ 2) := by
          rw [hgF_sq, hscal_avg]
  have hvar_eq : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gF i - ∇ (metaLoss Finset.univ f α) x‖ ^ 2 =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gF i - taskMean gF‖ ^ 2 := by
    rw [htm_eq]
  rw [htm_eq] at hcomb
  rw [hvar_eq] at hcomb
  have hdiv : (τ : ℝ)⁻¹ = 1 / (τ : ℝ) := (one_div _).symm
  rw [hdiv] at hvar_le' hcomb
  have h_eq : 2 * (2 * L * (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar) +
      1 / (τ : ℝ) * (4 * L * (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar) +
        2 * gradVarianceAt Finset.univ f α xStar)) +
      2 * δ ^ 2 * (4 * L * (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar) +
        2 * gradVarianceAt Finset.univ f α xStar) =
      (1 + 2 * δ ^ 2 + 2 / (τ : ℝ)) *
        (4 * L * (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar)) +
        4 * (1 / (τ : ℝ) + δ ^ 2) * gradVarianceAt Finset.univ f α xStar := by ring
  linarith

private lemma norm_grad_sub_gradient_moreauEnv_of_proxEst {L α δ : ℝ} {f : H → ℝ} {gf : H → H}
    (hf_conv : ConvexOn ℝ univ f) (hf_sm : TauCeti.HasLipschitzGrad L f gf)
    (hα : 0 < α) (hαL : α * L ≤ 1) {x z : H}
    (hz : ‖(1 / α) • (x - z) - ∇ (moreauEnv f α) x‖ ≤ δ * ‖∇ (moreauEnv f α) x‖) :
    ‖gf z - ∇ (moreauEnv f α) x‖ ≤ δ * ‖∇ (moreauEnv f α) x‖ := by
  obtain ⟨hp, hgp⟩ := moreauProx_fixedPoint_of_convexOn hf_conv hf_sm hα x
  have hdiff : z - moreauProx f α x = -(α • ((1 / α) • (x - z) - ∇ (moreauEnv f α) x)) := by
    rw [hp, smul_sub, smul_smul, mul_one_div_cancel hα.ne', one_smul]
    abel
  have hnorm_diff : ‖z - moreauProx f α x‖ = α * ‖(1 / α) • (x - z) - ∇ (moreauEnv f α) x‖ := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hα.le]
  calc
    ‖gf z - ∇ (moreauEnv f α) x‖
        = ‖gf z - gf (moreauProx f α x)‖ := by rw [hgp]
    _ ≤ L * ‖z - moreauProx f α x‖ := hf_sm.lipschitz _ _
    _ = (α * L) * ‖(1 / α) • (x - z) - ∇ (moreauEnv f α) x‖ := by rw [hnorm_diff]; ring
    _ ≤ 1 * ‖(1 / α) • (x - z) - ∇ (moreauEnv f α) x‖ :=
        mul_le_mul_of_nonneg_right hαL (norm_nonneg _)
    _ = ‖(1 / α) • (x - z) - ∇ (moreauEnv f α) x‖ := one_mul _
    _ ≤ δ * ‖∇ (moreauEnv f α) x‖ := hz

end InexactHelpers

/-! ### Lemma 4: Expected Squared Norm of the Inexact Minibatch Gradient -/

section Lemma4

variable {Ω ι H : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
  [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Expected squared norm of the inexact minibatch gradient**: for convex `L`-smooth task losses
`f : ι → H → ℝ` (`0 < L`, `0 < α`), global minimizer `xStar` of `metaLoss Finset.univ f α`, uniform
minibatch `T : Ω → Fin τ → ι` (`0 < τ`), and relative task-gradient approximations `g : ι → H`
satisfying `‖g i - ∇ (moreauEnv (f i) α) x‖ ≤ δ * ‖∇ (moreauEnv (f i) α) x‖` (`0 ≤ δ`),
`∫ ω, ‖minibatchMean g (T ω)‖ ^ 2 ∂μ_prob ≤`
`(1 + 2 * δ ^ 2 + 2 / τ) * (4 * L * (metaLoss univ f α x - metaLoss univ f α xStar)) +`
`4 * (1 / τ + δ ^ 2) * gradVarianceAt univ f α xStar`. -/
theorem maml_approx_grad_le {L α δ : ℝ} {f : ι → H → ℝ} {gf : ι → H → H}
    (hL : 0 < L) (hf_conv : ∀ i, ConvexOn ℝ univ (f i))
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i)) (hα : 0 < α) {xStar : H}
    (hmin : IsMinOn (metaLoss Finset.univ f α) univ xStar) {τ : ℕ} (hτ : 0 < τ)
    {T : Ω → Fin τ → ι} (hT : AEMeasurable T μ_prob)
    (hmap : μ_prob.map T = uniformOn (Set.univ : Set (Fin τ → ι)))
    {x : H} {g : ι → H} (hδ : 0 ≤ δ)
    (hg : ∀ i : ι, ‖g i - ∇ (moreauEnv (f i) α) x‖ ≤ δ * ‖∇ (moreauEnv (f i) α) x‖) :
    ∫ ω, ‖minibatchMean g (T ω)‖ ^ 2 ∂μ_prob ≤
      (1 + 2 * δ ^ 2 + 2 / (τ : ℝ)) *
          (4 * L * (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar)) +
        4 * (1 / (τ : ℝ) + δ ^ 2) * gradVarianceAt Finset.univ f α xStar := by
  let φ : (Fin τ → ι) → ℝ := fun b ↦ ‖minibatchMean g b‖ ^ 2
  have hφ : AEStronglyMeasurable φ (μ_prob.map T) :=
    StronglyMeasurable.of_discrete.aestronglyMeasurable
  rw [show (fun ω ↦ ‖minibatchMean g (T ω)‖ ^ 2) = fun ω ↦ φ (T ω) from rfl,
    ← integral_map hT hφ, hmap, integral_uniformOn_univ_eq, smul_eq_mul]
  exact avg_norm_minibatchMean_sq_le hL hf_conv hf_sm hα hmin hτ hδ hg

/-- **Simplified `δ ≤ 1` expected squared minibatch gradient bound**: when `0 ≤ δ ≤ 1` and `0 < τ`
(so `1 + 2 * δ ^ 2 + 2 / τ ≤ 5`),
`∫ ω, ‖minibatchMean g (T ω)‖ ^ 2 ∂μ_prob ≤`
`20 * L * (metaLoss univ f α x - metaLoss univ f α xStar) +`
`4 * (1 / τ + δ ^ 2) * gradVarianceAt univ f α xStar`. -/
theorem maml_approx_grad_le_of_le_one {L α δ : ℝ} {f : ι → H → ℝ} {gf : ι → H → H}
    (hL : 0 < L) (hf_conv : ∀ i, ConvexOn ℝ univ (f i))
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i)) (hα : 0 < α) {xStar : H}
    (hmin : IsMinOn (metaLoss Finset.univ f α) univ xStar) {τ : ℕ} (hτ : 0 < τ)
    {T : Ω → Fin τ → ι} (hT : AEMeasurable T μ_prob)
    (hmap : μ_prob.map T = uniformOn (Set.univ : Set (Fin τ → ι)))
    {x : H} {g : ι → H} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hg : ∀ i : ι, ‖g i - ∇ (moreauEnv (f i) α) x‖ ≤ δ * ‖∇ (moreauEnv (f i) α) x‖) :
    ∫ ω, ‖minibatchMean g (T ω)‖ ^ 2 ∂μ_prob ≤
      20 * L * (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar) +
        4 * (1 / (τ : ℝ) + δ ^ 2) * gradVarianceAt Finset.univ f α xStar := by
  have hmain := maml_approx_grad_le hL hf_conv hf_sm hα hmin hτ hT hmap hδ hg
  have hsub_nonneg : 0 ≤ metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar :=
    sub_nonneg.2 (hmin (mem_univ x))
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have hdiv_le : 2 / (τ : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (τ : ℝ))]
    linarith
  have hδ_sq : δ ^ 2 ≤ 1 := by nlinarith
  have hcoef : 1 + 2 * δ ^ 2 + 2 / (τ : ℝ) ≤ 5 := by linarith
  have hterm : (1 + 2 * δ ^ 2 + 2 / (τ : ℝ)) *
      (4 * L * (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar)) ≤
      5 * (4 * L * (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar)) :=
    mul_le_mul_of_nonneg_right hcoef (by positivity)
  linarith

/-- **`s`-step `FO-MuML` specialization of `maml_approx_grad_le`**: for convex `L`-smooth task
losses with `0 < α`, `α * L ≤ 1`, and `g i = gf i (innerGradLoop (gf i) α s x)`, the
relative error satisfies `δ = (α * L) ^ s ≤ 1`, yielding both the `(1 + 2 * (α * L) ^ (2 * s) +
2 / τ)` bound and the simplified `20 * L` bound. -/
theorem maml_approx_grad_innerGradLoop_le {L α : ℝ} {f : ι → H → ℝ} {gf : ι → H → H}
    (hL : 0 < L) (hf_conv : ∀ i, ConvexOn ℝ univ (f i))
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i)) (hα : 0 < α) (hαL : α * L ≤ 1)
    {xStar : H} (hmin : IsMinOn (metaLoss Finset.univ f α) univ xStar) {τ : ℕ} (hτ : 0 < τ)
    {T : Ω → Fin τ → ι} (hT : AEMeasurable T μ_prob)
    (hmap : μ_prob.map T = uniformOn (Set.univ : Set (Fin τ → ι))) (s : ℕ) (x : H) :
    let g : ι → H := fun i ↦ gf i (innerGradLoop (gf i) α s x)
    ∫ ω, ‖minibatchMean g (T ω)‖ ^ 2 ∂μ_prob ≤
      (1 + 2 * (α * L) ^ (2 * s) + 2 / (τ : ℝ)) *
          (4 * L * (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar)) +
        4 * (1 / (τ : ℝ) + (α * L) ^ (2 * s)) * gradVarianceAt Finset.univ f α xStar ∧
      ∫ ω, ‖minibatchMean g (T ω)‖ ^ 2 ∂μ_prob ≤
        20 * L * (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar) +
          4 * (1 / (τ : ℝ) + (α * L) ^ (2 * s)) * gradVarianceAt Finset.univ f α xStar := by
  intro g
  have hδ_nonneg : 0 ≤ (α * L) ^ s := by positivity
  have hδ_le_one : (α * L) ^ s ≤ 1 := pow_le_one₀ (by positivity) hαL
  have hg : ∀ i : ι, ‖g i - ∇ (moreauEnv (f i) α) x‖ ≤
      (α * L) ^ s * ‖∇ (moreauEnv (f i) α) x‖ := fun i ↦ by
    have h1 := norm_grad_innerGradLoop_sub_gradient_moreauEnv_le_of_convexOn (hf_conv i)
      (hf_sm i) hα s x
    have hpow : (α * L) ^ (s + 1) ≤ (α * L) ^ s := by
      rw [pow_succ]
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ α * L) s]
    exact h1.trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
  have hpow2 : ((α * L) ^ s) ^ 2 = (α * L) ^ (2 * s) := by
    rw [← pow_mul, mul_comm s 2]
  refine ⟨?_, ?_⟩
  · simpa only [hpow2] using maml_approx_grad_le hL hf_conv hf_sm hα hmin hτ hT hmap hδ_nonneg hg
  · simpa only [hpow2] using
      maml_approx_grad_le_of_le_one hL hf_conv hf_sm hα hmin hτ hT hmap hδ_nonneg hδ_le_one hg

end Lemma4

/-! ### Theorems 4 and 3: Inexact-SGD Convergence of FO-MuML and FO-MAML -/

section ConvergenceHelpers

private lemma linear_recurrence_le {a : ℕ → ℝ} {r c : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hc : 0 ≤ c) (hstep : ∀ k, a (k + 1) ≤ r * a k + c) (k : ℕ) :
    a k ≤ r ^ k * a 0 + c / (1 - r) := by
  have h1mr : 0 < 1 - r := sub_pos.2 hr1
  have hgeom : ∀ k : ℕ, a k ≤ r ^ k * a 0 + c * ((1 - r ^ k) / (1 - r)) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have h1 := hstep m
      have h2 := mul_le_mul_of_nonneg_left ih hr0
      have halg : r * (r ^ m * a 0 + c * ((1 - r ^ m) / (1 - r))) + c =
          r ^ (m + 1) * a 0 + c * ((1 - r ^ (m + 1)) / (1 - r)) := by
        rw [pow_succ']
        field_simp [h1mr.ne']
        ring
      linarith
  have hrk_nonneg : 0 ≤ r ^ k := pow_nonneg hr0 k
  have hfrac : (1 - r ^ k) / (1 - r) ≤ 1 / (1 - r) :=
    div_le_div_of_nonneg_right (by linarith) h1mr.le
  have hmul := mul_le_mul_of_nonneg_left hfrac hc
  have hdiv : c * (1 / (1 - r)) = c / (1 - r) := by ring
  linarith [hgeom k]

variable {ι H : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Deterministic one-step conditional expectation inequality for `inexactProxStep`: averages
`‖inexactProxStep gf prox β b x - xStar‖ ^ 2` uniformly over all `b : Fin τ → ι`, eliminating any
need for `MeasurableSpace H` or `BorelSpace H`. -/
private lemma one_step_avg_inexactProxStep_le {L μ α β δ : ℝ} {f : ι → H → ℝ} {gf : ι → H → H}
    {prox : ι → H → H} (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hf_sc : ∀ i, StrongConvexOn univ μ (f i)) {τ : ℕ} (hτ : 0 < τ)
    (hα : 0 < α) (hαL : α ≤ 1 / L) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (20 * L))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / (4 * Real.sqrt (L / μ)))
    (hprox : ∀ i x, ‖(1 / α) • (x - prox i x) - ∇ (moreauEnv (f i) α) x‖ ≤
      δ * ‖∇ (moreauEnv (f i) α) x‖)
    {xStar : H} (hmin : IsMinOn (metaLoss Finset.univ f α) univ xStar) (x : H) :
    (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
        ∑ b : Fin τ → ι, ‖inexactProxStep gf prox β b x - xStar‖ ^ 2 ≤
      (1 - β * μ / 4) * ‖x - xStar‖ ^ 2 +
        (8 / μ * β * δ ^ 2 + 4 * β ^ 2 * (1 / (τ : ℝ) + δ ^ 2)) *
          gradVarianceAt Finset.univ f α xStar := by
  have hf_conv : ∀ i, ConvexOn ℝ univ (f i) := fun i ↦
    ⟨convex_univ, fun u hu v hv a b ha hb hab ↦ by
      have hsc := (hf_sc i).2 hu hv ha hb hab
      have hnn : 0 ≤ a * b * (μ / 2 * ‖u - v‖ ^ 2) := by positivity
      simp only [smul_eq_mul] at hsc ⊢
      linarith⟩
  have hαL1 : α * L ≤ 1 := (le_div_iff₀ hL).1 hαL
  have hαμ1 : α * μ ≤ 1 := by nlinarith
  have hF_sc : ∀ i, StrongConvexOn univ (μ / 2) (moreauEnv (f i) α) := fun i ↦
    strongConvexOn_half_moreauEnv_of_strongConvexOn hμ.le (hf_sc i)
      (hf_sm i).continuous.lowerSemicontinuous hα hαμ1
  have hF_sm : ∀ i,
      TauCeti.HasLipschitzGrad L (moreauEnv (f i) α) (∇ (moreauEnv (f i) α)) := fun i ↦
    hasLipschitzGrad_le_moreauEnv_of_convexOn_of_hasLipschitzGrad (hf_conv i) (hf_sm i) hα
  let g : ι → H := fun i ↦ gf i (prox i x)
  let gF : ι → H := fun i ↦ ∇ (moreauEnv (f i) α) x
  have hg_err : ∀ i : ι, ‖g i - gF i‖ ≤ δ * ‖gF i‖ := fun i ↦
    norm_grad_sub_gradient_moreauEnv_of_proxEst (hf_conv i) (hf_sm i) hα hαL1 (hprox i x)
  have hsqrt_ge : 1 ≤ Real.sqrt (L / μ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((one_le_div hμ).2 hμL)
  have hδ1 : δ ≤ 1 := by
    have h4 : (1 : ℝ) ≤ 4 * Real.sqrt (L / μ) := by linarith
    exact hδ.trans (div_le_one_of_le₀ h4 (by positivity))
  have hpt : ∀ b : Fin τ → ι,
      ‖inexactProxStep gf prox β b x - xStar‖ ^ 2 ≤
        (1 - β * μ / 4) * ‖x - xStar‖ ^ 2 -
          2 * β * ((τ : ℝ)⁻¹ * ∑ j : Fin τ,
            (moreauEnv (f (b j)) α x - moreauEnv (f (b j)) α xStar)) +
          4 * β * δ ^ 2 / μ * ((τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖gF (b j)‖ ^ 2) +
          β ^ 2 * ‖minibatchMean g b‖ ^ 2 := fun b ↦ by
    have hstep_sub : inexactProxStep gf prox β b x - xStar =
        (x - xStar) - β • minibatchMean g b := by
      rw [inexactProxStep_eq_sub_smul_minibatchMean]
      abel
    have hexp : ‖inexactProxStep gf prox β b x - xStar‖ ^ 2 =
        ‖x - xStar‖ ^ 2 - 2 * β * ⟪minibatchMean g b, x - xStar⟫ +
          β ^ 2 * ‖minibatchMean g b‖ ^ 2 := by
      rw [hstep_sub, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x - xStar),
        norm_smul, Real.norm_of_nonneg hβ0, mul_pow]
      ring
    have hsplit_inner : ⟪minibatchMean g b, x - xStar⟫ =
        (τ : ℝ)⁻¹ * ∑ j : Fin τ, ⟪gF (b j), x - xStar⟫ -
          (τ : ℝ)⁻¹ * ∑ j : Fin τ, ⟪gF (b j) - g (b j), x - xStar⟫ := by
      rw [minibatchMean_def, real_inner_smul_left, sum_inner, ← mul_sub,
        ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sub_left]; ring
    have hsc_term : ∀ j : Fin τ,
        moreauEnv (f (b j)) α x - moreauEnv (f (b j)) α xStar +
          (μ / 2) / 2 * ‖x - xStar‖ ^ 2 ≤ ⟪gF (b j), x - xStar⟫ := fun j ↦ by
      have h := (hF_sc (b j)).add_inner_add_half_le_of_hasFDerivAt
        ((hF_sm (b j)).hasFDerivAt x) xStar
      rw [norm_sub_rev xStar x, show xStar - x = -(x - xStar) by abel, inner_neg_right] at h
      linarith
    have hsc_avg : (τ : ℝ)⁻¹ * ∑ j : Fin τ,
          (moreauEnv (f (b j)) α x - moreauEnv (f (b j)) α xStar) +
          (μ / 4) * ‖x - xStar‖ ^ 2 ≤
        (τ : ℝ)⁻¹ * ∑ j : Fin τ, ⟪gF (b j), x - xStar⟫ := by
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hsc_term j
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (τ : ℝ)⁻¹)
      have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hτ.ne'
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hτ0, one_mul] at hmul
      linarith
    have hyoung_term : ∀ j : Fin τ,
        2 * ⟪gF (b j) - g (b j), x - xStar⟫ ≤
          (4 / μ) * δ ^ 2 * ‖gF (b j)‖ ^ 2 + (μ / 4) * ‖x - xStar‖ ^ 2 := fun j ↦ by
      have hy := young_inner_le (show 0 < 4 / μ by positivity) (gF (b j) - g (b j)) (x - xStar)
      have hinv : (4 / μ)⁻¹ = μ / 4 := by field_simp
      rw [hinv] at hy
      have herr_j := hg_err (b j)
      rw [norm_sub_rev] at herr_j
      have hnn : 0 ≤ δ * ‖gF (b j)‖ := mul_nonneg hδ0 (norm_nonneg _)
      have hsq : ‖gF (b j) - g (b j)‖ ^ 2 ≤ δ ^ 2 * ‖gF (b j)‖ ^ 2 := by
        nlinarith [norm_nonneg (gF (b j) - g (b j))]
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 / μ)
      linarith
    have hyoung_avg : 2 * ((τ : ℝ)⁻¹ * ∑ j : Fin τ, ⟪gF (b j) - g (b j), x - xStar⟫) ≤
        (4 / μ) * δ ^ 2 * ((τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖gF (b j)‖ ^ 2) +
          (μ / 4) * ‖x - xStar‖ ^ 2 := by
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hyoung_term j
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (τ : ℝ)⁻¹)
      have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hτ.ne'
      have hcancel : (τ : ℝ)⁻¹ * ((τ : ℝ) * (μ / 4 * ‖x - xStar‖ ^ 2)) =
          (μ / 4) * ‖x - xStar‖ ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hτ0, one_mul]
      rw [mul_add, hcancel] at hmul
      linarith [show (τ : ℝ)⁻¹ * (2 * ∑ j : Fin τ, ⟪gF (b j) - g (b j), x - xStar⟫) =
          2 * ((τ : ℝ)⁻¹ * ∑ j : Fin τ, ⟪gF (b j) - g (b j), x - xStar⟫) by ring,
        show (τ : ℝ)⁻¹ * (4 / μ * δ ^ 2 * ∑ j : Fin τ, ‖gF (b j)‖ ^ 2) =
          4 / μ * δ ^ 2 * ((τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖gF (b j)‖ ^ 2) by ring]
    have hsc_scaled := mul_le_mul_of_nonneg_left hsc_avg (by positivity : (0 : ℝ) ≤ 2 * β)
    have hy_scaled := mul_le_mul_of_nonneg_left hyoung_avg hβ0
    rw [hexp, hsplit_inner]
    linarith [show β * (4 / μ * δ ^ 2 * ((τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖gF (b j)‖ ^ 2)) =
      4 * β * δ ^ 2 / μ * ((τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖gF (b j)‖ ^ 2) by ring]
  have hcard_ne : (Fintype.card (Fin τ → ι) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have havg_pt : (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
        ∑ b : Fin τ → ι, ‖inexactProxStep gf prox β b x - xStar‖ ^ 2 ≤
      (1 - β * μ / 4) * ‖x - xStar‖ ^ 2 -
        2 * β * ((Fintype.card (Fin τ → ι) : ℝ)⁻¹ * ∑ b : Fin τ → ι, (τ : ℝ)⁻¹ * ∑ j : Fin τ,
          (moreauEnv (f (b j)) α x - moreauEnv (f (b j)) α xStar)) +
        4 * β * δ ^ 2 / μ * ((Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
          ∑ b : Fin τ → ι, (τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖gF (b j)‖ ^ 2) +
        β ^ 2 * ((Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
          ∑ b : Fin τ → ι, ‖minibatchMean g b‖ ^ 2) := by
    have hraw := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hpt b
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hraw
    have hsum_F_pull : ∑ b : Fin τ → ι, 2 * β * ((τ : ℝ)⁻¹ * ∑ j : Fin τ,
        (moreauEnv (f (b j)) α x - moreauEnv (f (b j)) α xStar)) =
        2 * β * ∑ b : Fin τ → ι, (τ : ℝ)⁻¹ * ∑ j : Fin τ,
          (moreauEnv (f (b j)) α x - moreauEnv (f (b j)) α xStar) :=
      (Finset.mul_sum _ _ _).symm
    have hsum_gF_pull : ∑ b : Fin τ → ι, 4 * β * δ ^ 2 / μ * ((τ : ℝ)⁻¹ * ∑ j : Fin τ,
        ‖gF (b j)‖ ^ 2) =
        4 * β * δ ^ 2 / μ * ∑ b : Fin τ → ι, (τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖gF (b j)‖ ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    have hsum_mb_pull : ∑ b : Fin τ → ι, β ^ 2 * ‖minibatchMean g b‖ ^ 2 =
        β ^ 2 * ∑ b : Fin τ → ι, ‖minibatchMean g b‖ ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    rw [hsum_F_pull, hsum_gF_pull, hsum_mb_pull] at hraw
    have hmul := mul_le_mul_of_nonneg_left hraw
      (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card (Fin τ → ι))))
    set cInv : ℝ := (Fintype.card (Fin τ → ι) : ℝ)⁻¹
    set cCard : ℝ := (Fintype.card (Fin τ → ι) : ℝ)
    set S1 : ℝ := ∑ b : Fin τ → ι, (τ : ℝ)⁻¹ * ∑ j : Fin τ,
      (moreauEnv (f (b j)) α x - moreauEnv (f (b j)) α xStar)
    set S2 : ℝ := ∑ b : Fin τ → ι, (τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖gF (b j)‖ ^ 2
    set S3 : ℝ := ∑ b : Fin τ → ι, ‖minibatchMean g b‖ ^ 2
    have hcc : cInv * cCard = 1 := inv_mul_cancel₀ hcard_ne
    have hdist : cInv * (cCard * ((1 - β * μ / 4) * ‖x - xStar‖ ^ 2) - 2 * β * S1 +
        4 * β * δ ^ 2 / μ * S2 + β ^ 2 * S3) =
        (1 - β * μ / 4) * ‖x - xStar‖ ^ 2 - 2 * β * (cInv * S1) +
          4 * β * δ ^ 2 / μ * (cInv * S2) + β ^ 2 * (cInv * S3) := by
      have : cInv * (cCard * ((1 - β * μ / 4) * ‖x - xStar‖ ^ 2)) =
          (1 - β * μ / 4) * ‖x - xStar‖ ^ 2 := by
        rw [← mul_assoc, hcc, one_mul]
      linarith [show cInv * (cCard * ((1 - β * μ / 4) * ‖x - xStar‖ ^ 2) - 2 * β * S1 +
          4 * β * δ ^ 2 / μ * S2 + β ^ 2 * S3) =
        cInv * (cCard * ((1 - β * μ / 4) * ‖x - xStar‖ ^ 2)) - 2 * β * (cInv * S1) +
          4 * β * δ ^ 2 / μ * (cInv * S2) + β ^ 2 * (cInv * S3) by ring]
    exact hmul.trans_eq hdist
  have havg_F : (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
        ∑ b : Fin τ → ι, ((τ : ℝ)⁻¹ * ∑ j : Fin τ,
          (moreauEnv (f (b j)) α x - moreauEnv (f (b j)) α xStar)) =
      metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar := by
    have h := sum_minibatchMean_eq (E := ℝ) hτ
      (fun i ↦ moreauEnv (f i) α x - moreauEnv (f i) α xStar)
    simp only [minibatchMean_def, taskMean_def, smul_eq_mul] at h
    rw [h, Finset.sum_sub_distrib, mul_sub, metaLoss_apply, metaLoss_apply, Finset.card_univ]
  have havg_gF : (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
        ∑ b : Fin τ → ι, ((τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖gF (b j)‖ ^ 2) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gF i‖ ^ 2 := by
    simpa only [minibatchMean_def, taskMean_def, smul_eq_mul] using
      sum_minibatchMean_eq (E := ℝ) hτ (fun i ↦ ‖gF i‖ ^ 2)
  have havg_mb := avg_norm_minibatchMean_sq_le hL hf_conv hf_sm hα hmin hτ hδ0 hg_err
  have hsub_nonneg : 0 ≤ metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar :=
    sub_nonneg.2 (hmin (mem_univ x))
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have hdiv_le : 2 / (τ : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (τ : ℝ))]
    linarith
  have hδ_sq_le_one : δ ^ 2 ≤ 1 := by nlinarith
  have havg_mb20 : (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
        ∑ b : Fin τ → ι, ‖minibatchMean g b‖ ^ 2 ≤
      20 * L * (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar) +
        4 * (1 / (τ : ℝ) + δ ^ 2) * gradVarianceAt Finset.univ f α xStar := by
    have hcoef : 1 + 2 * δ ^ 2 + 2 / (τ : ℝ) ≤ 5 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef
      (by positivity : 0 ≤ 4 * L * (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar))
    linarith
  have havg_gF_le := avg_norm_gradient_moreauEnv_sq_le hL hf_conv hf_sm hα hmin x
  have hmb_scaled := mul_le_mul_of_nonneg_left havg_mb20 (sq_nonneg β)
  have hgF_scaled := mul_le_mul_of_nonneg_left havg_gF_le
    (by positivity : (0 : ℝ) ≤ 4 * β * δ ^ 2 / μ)
  have h10βL : 10 * β * L ≤ 1 / 2 := by
    have hβ' : β * (20 * L) ≤ 1 := (le_div_iff₀ (by positivity)).1 hβ
    linarith
  have h8δ : 8 * L / μ * δ ^ 2 ≤ 1 / 2 := by
    have hsq_pos : 0 < 4 * Real.sqrt (L / μ) := by positivity
    have hδ' : δ * (4 * Real.sqrt (L / μ)) ≤ 1 := (le_div_iff₀ hsq_pos).1 hδ
    have hsq : (δ * (4 * Real.sqrt (L / μ))) ^ 2 ≤ 1 ^ 2 := by
      have hnn : 0 ≤ δ * (4 * Real.sqrt (L / μ)) := mul_nonneg hδ0 hsq_pos.le
      nlinarith
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hL.le hμ.le), one_pow] at hsq
    have halg : 8 * L / μ * δ ^ 2 = (1 / 2) * (δ ^ 2 * (4 ^ 2 * (L / μ))) := by ring
    linarith
  have hnonpos : 2 * β * (10 * β * L + 8 * L / μ * δ ^ 2 - 1) *
      (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar) ≤ 0 := by
    have hfactor : 10 * β * L + 8 * L / μ * δ ^ 2 - 1 ≤ 0 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hfactor) hsub_nonneg
  rw [havg_F, havg_gF] at havg_pt
  have halg_comb :
      (1 - β * μ / 4) * ‖x - xStar‖ ^ 2 -
        2 * β * (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar) +
        4 * β * δ ^ 2 / μ *
          (4 * L * (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar) +
            2 * gradVarianceAt Finset.univ f α xStar) +
        β ^ 2 * (20 * L * (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar) +
          4 * (1 / (τ : ℝ) + δ ^ 2) * gradVarianceAt Finset.univ f α xStar) =
      (1 - β * μ / 4) * ‖x - xStar‖ ^ 2 +
        2 * β * (10 * β * L + 8 * L / μ * δ ^ 2 - 1) *
          (metaLoss Finset.univ f α x - metaLoss Finset.univ f α xStar) +
        (8 / μ * β * δ ^ 2 + 4 * β ^ 2 * (1 / (τ : ℝ) + δ ^ 2)) *
          gradVarianceAt Finset.univ f α xStar := by ring
  linarith

end ConvergenceHelpers

section ConvergenceTheorems

variable {Ω ι H : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
  [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Inexact-SGD convergence of general inexact-proximal meta-learning**:
let `f : ι → H → ℝ` be a finite nonempty family of `L`-smooth, `μ`-strongly convex task losses
(`0 < L`, `0 < μ`) on a real Hilbert space `H` (requiring zero separability, Borel-space, or
finite-dimensionality assumptions on `H`). Suppose `0 < τ`, `0 < α ≤ 1 / L`, `0 ≤ β ≤ 1 / (20 * L)`,
`0 ≤ δ ≤ 1 / (4 * √(L / μ))`, `proxEst` satisfies the relative proximal accuracy bound with
parameter `δ`, `xStar` minimizes `metaLoss Finset.univ f α`, and `T : ℕ → Ω → Fin τ → ι` is a
mutually independent sequence of measurable uniform minibatches on a probability space
`(Ω, μ_prob)`. Then for every `k : ℕ`,
`∫ ω, ‖inexactProxIter gf proxEst β (fun m ↦ T m ω) x₀ k - xStar‖ ^ 2 ∂μ_prob ≤`
`(1 - β * μ / 4) ^ k * ‖x₀ - xStar‖ ^ 2 +`
`(16 / μ) * (2 * δ ^ 2 / μ + β / τ + β * δ ^ 2) * gradVarianceAt Finset.univ f α xStar`. -/
theorem convergence_of_inexactProxIter [IsProbabilityMeasure μ_prob] {L μ α β δ : ℝ}
    {f : ι → H → ℝ} {gf : ι → H → H} (proxEst : ℕ → ι → H → H)
    (hL : 0 < L) (hμ : 0 < μ)
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hf_sc : ∀ i, StrongConvexOn univ μ (f i))
    {τ : ℕ} (hτ : 0 < τ)
    (hα : 0 < α) (hαL : α ≤ 1 / L) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (20 * L))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / (4 * Real.sqrt (L / μ)))
    (hprox : ∀ m i x, ‖(1 / α) • (x - proxEst m i x) - ∇ (moreauEnv (f i) α) x‖ ≤
      δ * ‖∇ (moreauEnv (f i) α) x‖)
    {xStar : H} (hmin : IsMinOn (metaLoss Finset.univ f α) univ xStar)
    {T : ℕ → Ω → Fin τ → ι} (hT_meas : ∀ m, Measurable (T m)) (hT_indep : iIndepFun T μ_prob)
    (hT_map : ∀ m, μ_prob.map (T m) = uniformOn (Set.univ : Set (Fin τ → ι)))
    (x₀ : H) (k : ℕ) :
    ∫ ω, ‖inexactProxIter gf proxEst β (fun m ↦ T m ω) x₀ k - xStar‖ ^ 2 ∂μ_prob ≤
      (1 - β * μ / 4) ^ k * ‖x₀ - xStar‖ ^ 2 +
        (16 / μ) * (2 * δ ^ 2 / μ + β / (τ : ℝ) + β * δ ^ 2) *
          gradVarianceAt Finset.univ f α xStar := by
  by_cases hsub : Subsingleton H
  · have hiter0 : ∀ ω,
        ‖inexactProxIter gf proxEst β (fun m ↦ T m ω) x₀ k - xStar‖ ^ 2 = 0 :=
      fun ω ↦ by
        rw [Subsingleton.elim (inexactProxIter gf proxEst β (fun m ↦ T m ω) x₀ k)
          xStar, sub_self, norm_zero, zero_pow two_ne_zero]
    have hx0 : ‖x₀ - xStar‖ ^ 2 = 0 := by
      rw [Subsingleton.elim x₀ xStar, sub_self, norm_zero, zero_pow two_ne_zero]
    have hvar0 : gradVarianceAt Finset.univ f α xStar = 0 := by
      rw [gradVarianceAt_apply]
      have hg0 : ∀ i : ι, ‖∇ (moreauEnv (f i) α) xStar‖ ^ 2 = 0 := fun i ↦ by
        rw [Subsingleton.elim (∇ (moreauEnv (f i) α) xStar) 0, norm_zero, zero_pow two_ne_zero]
      simp [hg0]
    simp_rw [hiter0, hx0, hvar0]
    simp
  · have hnt : Nontrivial H := not_subsingleton_iff_nontrivial.1 hsub
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hμL : μ ≤ L := (hf_sc i₀).le_of_hasLipschitzGrad (hf_sm i₀)
    let a : ℕ → ℝ := fun m ↦
      ∫ ω, ‖inexactProxIter gf proxEst β (fun j ↦ T j ω) x₀ m - xStar‖ ^ 2 ∂μ_prob
    have ha0 : a 0 = ‖x₀ - xStar‖ ^ 2 := by
      simp [a]
    rcases hβ0.eq_or_lt with rfl | hβ_pos
    · have hconst : ∀ m ω,
          inexactProxIter gf proxEst 0 (fun j ↦ T j ω) x₀ m = x₀ := by
        intro m ω
        induction m with
        | zero => rfl
        | succ n ih =>
          rw [inexactProxIter_succ, ih, inexactProxStep_def, zero_div,
            zero_smul, sub_zero]
      have hlhs : a k = ‖x₀ - xStar‖ ^ 2 := by
        simp [a, hconst k]
      change a k ≤ _
      rw [hlhs]
      have hvar_nonneg : 0 ≤ gradVarianceAt Finset.univ f α xStar :=
        gradVarianceAt_nonneg Finset.univ f α xStar
      simp only [zero_mul, zero_div, sub_zero, one_pow, one_mul, add_zero]
      have hrhs_nonneg : 0 ≤ (16 / μ) * (2 * δ ^ 2 / μ) * gradVarianceAt Finset.univ f α xStar :=
        by positivity
      linarith
    · have hr0 : 0 ≤ 1 - β * μ / 4 := by
        have hβL : β * L ≤ 1 / 20 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 20 * L)).1 hβ
          linarith
        have hβμ : β * μ ≤ 1 / 20 := by nlinarith
        linarith
      have hr1 : 1 - β * μ / 4 < 1 := by linarith [mul_pos hβ_pos hμ]
      let c : ℝ :=
        (8 / μ * β * δ ^ 2 + 4 * β ^ 2 * (1 / (τ : ℝ) + δ ^ 2)) *
          gradVarianceAt Finset.univ f α xStar
      have hc0 : 0 ≤ c :=
        mul_nonneg (by positivity) (gradVarianceAt_nonneg Finset.univ f α xStar)
      have hrec : ∀ m : ℕ, a (m + 1) ≤ (1 - β * μ / 4) * a m + c := fun m ↦ by
        let φ : (Fin τ → ι) × (Fin m → Fin τ → ι) → ℝ := fun p ↦
          ‖inexactProxStep gf (proxEst m) β p.1
              (inexactProxPrefixMap gf proxEst β x₀ m p.2) - xStar‖ ^ 2
        have hstep_eq : (fun ω ↦
              ‖inexactProxIter gf proxEst β (fun j ↦ T j ω) x₀ (m + 1) - xStar‖ ^ 2) =
            fun ω ↦ φ (T m ω, minibatchPrefix T m ω) := by
          ext ω
          simp only [φ, inexactProxIter_succ,
            inexactProxIter_eq_prefixMap]
        have hφ_meas : ∀ b : Fin τ → ι, Measurable (fun p ↦ φ (b, p)) := fun b ↦
          Measurable.of_discrete
        have hφ_int : ∀ b : Fin τ → ι,
            Integrable (fun ω ↦ φ (b, minibatchPrefix T m ω)) μ_prob := fun b ↦ by
          have heq : (fun ω ↦ φ (b, minibatchPrefix T m ω)) =
              fun ω ↦ ‖inexactProxStep gf (proxEst m) β b
                (inexactProxIter gf proxEst β (fun j ↦ T j ω) x₀ m) - xStar‖ ^ 2 := by
            ext ω
            simp only [φ, inexactProxIter_eq_prefixMap]
          rw [heq]
          exact integrable_comp_inexactProxIter gf proxEst β hT_meas x₀ m
            (fun y ↦ ‖inexactProxStep gf (proxEst m) β b y - xStar‖ ^ 2)
        have hcond : a (m + 1) =
            ∫ ω, ((Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
              ∑ b : Fin τ → ι, φ (b, minibatchPrefix T m ω)) ∂μ_prob := by
          dsimp only [a]
          rw [hstep_eq,
            integral_comp_indepFun_uniformOn_eq (hT_meas m)
              (indepFun_minibatchPrefix hT_meas hT_indep m) (hT_map m)
              hφ_meas hφ_int]
          simp only [smul_eq_mul]
        have hpoint : ∀ ω : Ω,
            (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
                ∑ b : Fin τ → ι, φ (b, minibatchPrefix T m ω) ≤
              (1 - β * μ / 4) *
                  ‖inexactProxIter gf proxEst β (fun j ↦ T j ω) x₀ m - xStar‖ ^ 2 +
                c := fun ω ↦ by
          have h := one_step_avg_inexactProxStep_le hL hμ hμL hf_sm hf_sc hτ hα hαL hβ0 hβ hδ0 hδ
            (hprox m) hmin (inexactProxIter gf proxEst β (fun j ↦ T j ω) x₀ m)
          simpa only [φ, inexactProxIter_eq_prefixMap, c] using h
        have hint_lhs : Integrable (fun ω ↦ (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
            ∑ b : Fin τ → ι, φ (b, minibatchPrefix T m ω)) μ_prob :=
          (integrable_finsetSum Finset.univ fun b _ ↦ hφ_int b).const_mul _
        have hint_a : Integrable (fun ω ↦
            ‖inexactProxIter gf proxEst β (fun j ↦ T j ω) x₀ m - xStar‖ ^ 2) μ_prob :=
          integrable_comp_inexactProxIter gf proxEst β hT_meas x₀ m
            (fun y ↦ ‖y - xStar‖ ^ 2)
        have hint_rhs : Integrable (fun ω ↦
            (1 - β * μ / 4) *
              ‖inexactProxIter gf proxEst β (fun j ↦ T j ω) x₀ m - xStar‖ ^ 2 +
            c) μ_prob :=
          (hint_a.const_mul _).add (integrable_const c)
        rw [hcond]
        calc
          ∫ ω, ((Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
              ∑ b : Fin τ → ι, φ (b, minibatchPrefix T m ω)) ∂μ_prob
              ≤ ∫ ω, ((1 - β * μ / 4) *
                  ‖inexactProxIter gf proxEst β (fun j ↦ T j ω) x₀ m - xStar‖ ^ 2 +
                c) ∂μ_prob := integral_mono hint_lhs hint_rhs hpoint
          _ = (1 - β * μ / 4) * a m + c := by
              rw [integral_add (hint_a.const_mul _) (integrable_const c), integral_const_mul,
                integral_const, probReal_univ, one_smul]
      have hlin := linear_recurrence_le hr0 hr1 hc0 hrec k
      rw [ha0] at hlin
      have hdiv_eq : c / (1 - (1 - β * μ / 4)) =
          (16 / μ) * (2 * δ ^ 2 / μ + β / (τ : ℝ) + β * δ ^ 2) *
            gradVarianceAt Finset.univ f α xStar := by
        dsimp only [c]
        have hβne : β ≠ 0 := hβ_pos.ne'
        have hμne : μ ≠ 0 := hμ.ne'
        have hτne : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hτ.ne'
        field_simp [hβne, hμne, hτne]
        ring
      simpa only [a, hdiv_eq] using hlin

/-- Concrete instantiation of `convergence_of_inexactProxIter` on the canonical infinite-horizon
minibatch probability space `(MinibatchSampleSpace ι τ,
minibatchMeasure ι τ)`. -/
theorem convergence_of_inexactProxIter_minibatchMeasure {L μ α β δ : ℝ}
    {f : ι → H → ℝ} {gf : ι → H → H} (proxEst : ℕ → ι → H → H)
    (hL : 0 < L) (hμ : 0 < μ)
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hf_sc : ∀ i, StrongConvexOn univ μ (f i))
    {τ : ℕ} (hτ : 0 < τ)
    (hα : 0 < α) (hαL : α ≤ 1 / L) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (20 * L))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / (4 * Real.sqrt (L / μ)))
    (hprox : ∀ m i x, ‖(1 / α) • (x - proxEst m i x) - ∇ (moreauEnv (f i) α) x‖ ≤
      δ * ‖∇ (moreauEnv (f i) α) x‖)
    {xStar : H} (hmin : IsMinOn (metaLoss Finset.univ f α) univ xStar)
    (x₀ : H) (k : ℕ) :
    ∫ ω, ‖inexactProxIter gf proxEst β ω x₀ k - xStar‖ ^ 2
        ∂(minibatchMeasure ι τ) ≤
      (1 - β * μ / 4) ^ k * ‖x₀ - xStar‖ ^ 2 +
        (16 / μ) * (2 * δ ^ 2 / μ + β / (τ : ℝ) + β * δ ^ 2) *
          gradVarianceAt Finset.univ f α xStar :=
  convergence_of_inexactProxIter proxEst hL hμ hf_sm hf_sc hτ hα hαL hβ0 hβ hδ0 hδ hprox hmin
    measurable_minibatchCoord (iIndepFun_minibatchCoord ι τ)
    (map_minibatchCoord ι τ) x₀ k

/-- **Inexact-SGD convergence of `s`-step `FO-MuML`**: specializing `convergence_of_inexactProxIter`
to `s` inner gradient steps with accuracy `δ = (α * L) ^ s ≤ 1 / (4 * √(L / μ))` yields geometric
convergence of `foMumlIter`. -/
theorem convergence_of_foMumlIter_weak [IsProbabilityMeasure μ_prob] {L μ α β : ℝ}
    {f : ι → H → ℝ} {gf : ι → H → H}
    (hL : 0 < L) (hμ : 0 < μ)
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hf_sc : ∀ i, StrongConvexOn univ μ (f i))
    {τ : ℕ} (hτ : 0 < τ) (s : ℕ)
    (hα : 0 < α) (hαL : α ≤ 1 / L) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (20 * L))
    (hs : (α * L) ^ s ≤ 1 / (4 * Real.sqrt (L / μ)))
    {xStar : H} (hmin : IsMinOn (metaLoss Finset.univ f α) univ xStar)
    {T : ℕ → Ω → Fin τ → ι} (hT_meas : ∀ m, Measurable (T m)) (hT_indep : iIndepFun T μ_prob)
    (hT_map : ∀ m, μ_prob.map (T m) = uniformOn (Set.univ : Set (Fin τ → ι)))
    (x₀ : H) (k : ℕ) :
    ∫ ω, ‖foMumlIter gf α β s (fun m ↦ T m ω) x₀ k - xStar‖ ^ 2 ∂μ_prob ≤
      (1 - β * μ / 4) ^ k * ‖x₀ - xStar‖ ^ 2 +
        (16 / μ) * (2 * ((α * L) ^ s) ^ 2 / μ + β / (τ : ℝ) + β * ((α * L) ^ s) ^ 2) *
          gradVarianceAt Finset.univ f α xStar := by
  have hf_conv : ∀ i, ConvexOn ℝ univ (f i) := fun i ↦
    ⟨convex_univ, fun u hu v hv a b ha hb hab ↦ by
      have hsc := (hf_sc i).2 hu hv ha hb hab
      have hnn : 0 ≤ a * b * (μ / 2 * ‖u - v‖ ^ 2) := by positivity
      simp only [smul_eq_mul] at hsc ⊢
      linarith⟩
  simp_rw [foMumlIter_eq_inexactProxIter]
  exact convergence_of_inexactProxIter (fun _ i y ↦ innerGradLoop (gf i) α s y)
    hL hμ hf_sm hf_sc hτ hα hαL hβ0 hβ (by positivity) hs
    (fun _ i x ↦ by
      simpa only [one_div] using
        norm_inv_smul_sub_innerGradLoop_sub_gradient_moreauEnv_le_of_convexOn (hf_conv i)
          (hf_sm i) hα s x)
    hmin hT_meas hT_indep hT_map x₀ k

/-- Concrete instantiation of `convergence_of_foMumlIter_weak` on
`(MinibatchSampleSpace ι τ, minibatchMeasure ι τ)`. -/
theorem convergence_of_foMumlIter_weak_minibatchMeasure {L μ α β : ℝ}
    {f : ι → H → ℝ} {gf : ι → H → H}
    (hL : 0 < L) (hμ : 0 < μ)
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hf_sc : ∀ i, StrongConvexOn univ μ (f i))
    {τ : ℕ} (hτ : 0 < τ) (s : ℕ)
    (hα : 0 < α) (hαL : α ≤ 1 / L) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (20 * L))
    (hs : (α * L) ^ s ≤ 1 / (4 * Real.sqrt (L / μ)))
    {xStar : H} (hmin : IsMinOn (metaLoss Finset.univ f α) univ xStar)
    (x₀ : H) (k : ℕ) :
    ∫ ω, ‖foMumlIter gf α β s ω x₀ k - xStar‖ ^ 2
        ∂(minibatchMeasure ι τ) ≤
      (1 - β * μ / 4) ^ k * ‖x₀ - xStar‖ ^ 2 +
        (16 / μ) * (2 * ((α * L) ^ s) ^ 2 / μ + β / (τ : ℝ) + β * ((α * L) ^ s) ^ 2) *
          gradVarianceAt Finset.univ f α xStar :=
  convergence_of_foMumlIter_weak hL hμ hf_sm hf_sc hτ s hα hαL hβ0 hβ hs hmin
    measurable_minibatchCoord (iIndepFun_minibatchCoord ι τ)
    (map_minibatchCoord ι τ) x₀ k

/-- **Weak inexact-SGD convergence of `FO-MAML`**:
let `f : ι → H → ℝ` be `L`-smooth and `μ`-strongly convex (`0 < L`, `0 < μ`) on a real Hilbert
space `H`, with `0 < τ`, `0 < α ≤ 1 / (4 * √(L / μ) * L)`, `0 ≤ β ≤ 1 / (20 * L)`, meta-optimum
`xStar`, and mutually independent uniform minibatches `T : ℕ → Ω → Fin τ → ι` on `(Ω, μ_prob)`.
Then for every `k : ℕ`,
`∫ ω, ‖foMamlIter gf α β (fun m ↦ T m ω) x₀ k - xStar‖ ^ 2 ∂μ_prob ≤`
`(1 - β * μ / 4) ^ k * ‖x₀ - xStar‖ ^ 2 +`
`(16 / μ) * (2 * α ^ 2 * L ^ 2 / μ + β / τ + β) * gradVarianceAt Finset.univ f α xStar`. -/
theorem convergence_of_foMamlIter_weak [IsProbabilityMeasure μ_prob] {L μ α β : ℝ}
    {f : ι → H → ℝ} {gf : ι → H → H}
    (hL : 0 < L) (hμ : 0 < μ)
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hf_sc : ∀ i, StrongConvexOn univ μ (f i))
    {τ : ℕ} (hτ : 0 < τ)
    (hα : 0 < α) (hαL : α ≤ 1 / (4 * Real.sqrt (L / μ) * L))
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (20 * L))
    {xStar : H} (hmin : IsMinOn (metaLoss Finset.univ f α) univ xStar)
    {T : ℕ → Ω → Fin τ → ι} (hT_meas : ∀ m, Measurable (T m)) (hT_indep : iIndepFun T μ_prob)
    (hT_map : ∀ m, μ_prob.map (T m) = uniformOn (Set.univ : Set (Fin τ → ι)))
    (x₀ : H) (k : ℕ) :
    ∫ ω, ‖foMamlIter gf α β (fun m ↦ T m ω) x₀ k - xStar‖ ^ 2 ∂μ_prob ≤
      (1 - β * μ / 4) ^ k * ‖x₀ - xStar‖ ^ 2 +
        (16 / μ) * (2 * α ^ 2 * L ^ 2 / μ + β / (τ : ℝ) + β) *
          gradVarianceAt Finset.univ f α xStar := by
  by_cases hsub : Subsingleton H
  · have hiter0 : ∀ ω, ‖foMamlIter gf α β (fun m ↦ T m ω) x₀ k - xStar‖ ^ 2 = 0 :=
      fun ω ↦ by
        rw [Subsingleton.elim (foMamlIter gf α β (fun m ↦ T m ω) x₀ k) xStar,
          sub_self, norm_zero, zero_pow two_ne_zero]
    have hx0 : ‖x₀ - xStar‖ ^ 2 = 0 := by
      rw [Subsingleton.elim x₀ xStar, sub_self, norm_zero, zero_pow two_ne_zero]
    have hvar0 : gradVarianceAt Finset.univ f α xStar = 0 := by
      rw [gradVarianceAt_apply]
      have hg0 : ∀ i : ι, ‖∇ (moreauEnv (f i) α) xStar‖ ^ 2 = 0 := fun i ↦ by
        rw [Subsingleton.elim (∇ (moreauEnv (f i) α) xStar) 0, norm_zero, zero_pow two_ne_zero]
      simp [hg0]
    simp_rw [hiter0, hx0, hvar0]
    simp
  · have hnt : Nontrivial H := not_subsingleton_iff_nontrivial.1 hsub
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hμL : μ ≤ L := (hf_sc i₀).le_of_hasLipschitzGrad (hf_sm i₀)
    have hsqrt_ge : 1 ≤ Real.sqrt (L / μ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((one_le_div hμ).2 hμL)
    have hαL_δ : α * L ≤ 1 / (4 * Real.sqrt (L / μ)) := by
      have h1 : α * (4 * Real.sqrt (L / μ) * L) ≤ 1 :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.sqrt (L / μ) * L)).1 hαL
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.sqrt (L / μ))]
      linarith
    have hαL_le1 : α ≤ 1 / L := by
      rw [le_div_iff₀ hL]
      have h4 : (1 : ℝ) ≤ 4 * Real.sqrt (L / μ) := by linarith
      exact hαL_δ.trans (div_le_one_of_le₀ h4 (by positivity))
    have hδ_sq_le1 : (α * L) ^ 2 ≤ 1 := by
      have h1 : α * L ≤ 1 := (le_div_iff₀ hL).1 hαL_le1
      nlinarith [mul_pos hα hL]
    have hfo := convergence_of_foMumlIter_weak hL hμ hf_sm hf_sc hτ 1 hα hαL_le1 hβ0 hβ
      (by simpa only [pow_one] using hαL_δ) hmin hT_meas hT_indep hT_map x₀ k
    simp_rw [← foMamlIter_eq_foMumlIter_one] at hfo
    have hpow : ((α * L) ^ 1) ^ 2 = α ^ 2 * L ^ 2 := by ring
    rw [hpow] at hfo
    have hvar_nonneg : 0 ≤ gradVarianceAt Finset.univ f α xStar :=
      gradVarianceAt_nonneg Finset.univ f α xStar
    have hstep : β * (α ^ 2 * L ^ 2) ≤ β := by
      have h : α ^ 2 * L ^ 2 ≤ 1 := by linarith [show α ^ 2 * L ^ 2 = (α * L) ^ 2 by ring]
      nlinarith
    have hmono : (16 / μ) * (2 * (α ^ 2 * L ^ 2) / μ + β / (τ : ℝ) + β * (α ^ 2 * L ^ 2)) *
        gradVarianceAt Finset.univ f α xStar ≤
        (16 / μ) * (2 * α ^ 2 * L ^ 2 / μ + β / (τ : ℝ) + β) *
          gradVarianceAt Finset.univ f α xStar := by
      refine mul_le_mul_of_nonneg_right ?_ hvar_nonneg
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [show 2 * (α ^ 2 * L ^ 2) / μ = 2 * α ^ 2 * L ^ 2 / μ by ring]
    linarith

/-- Concrete instantiation of `convergence_of_foMamlIter_weak` on
`(MinibatchSampleSpace ι τ, minibatchMeasure ι τ)`. -/
theorem convergence_of_foMamlIter_weak_minibatchMeasure {L μ α β : ℝ}
    {f : ι → H → ℝ} {gf : ι → H → H}
    (hL : 0 < L) (hμ : 0 < μ)
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hf_sc : ∀ i, StrongConvexOn univ μ (f i))
    {τ : ℕ} (hτ : 0 < τ)
    (hα : 0 < α) (hαL : α ≤ 1 / (4 * Real.sqrt (L / μ) * L))
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (20 * L))
    {xStar : H} (hmin : IsMinOn (metaLoss Finset.univ f α) univ xStar)
    (x₀ : H) (k : ℕ) :
    ∫ ω, ‖foMamlIter gf α β ω x₀ k - xStar‖ ^ 2
        ∂(minibatchMeasure ι τ) ≤
      (1 - β * μ / 4) ^ k * ‖x₀ - xStar‖ ^ 2 +
        (16 / μ) * (2 * α ^ 2 * L ^ 2 / μ + β / (τ : ℝ) + β) *
          gradVarianceAt Finset.univ f α xStar :=
  convergence_of_foMamlIter_weak hL hμ hf_sm hf_sc hτ hα hαL hβ0 hβ hmin
    measurable_minibatchCoord (iIndepFun_minibatchCoord ι τ)
    (map_minibatchCoord ι τ) x₀ k

end ConvergenceTheorems

/-! ### Non-Vacuity Witness on `MinibatchSampleSpace (Fin 2) 2` -/

section NonVacuityWitness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Concrete intended-domain non-vacuity witness** simultaneously instantiating
`convergence_of_foMamlIter_weak_minibatchMeasure` and
`convergence_of_inexactProxIter_minibatchMeasure` on `MinibatchSampleSpace (Fin 2) 2`
with two distinct `1`-strongly convex, `1`-smooth task losses on any nontrivial real Hilbert space
`H`, parameters `α = 1 / 4`, `β = 1 / 20`, `δ = 1 / 4`, strictly positive optimal gradient variance
`0 < gradVarianceAt Finset.univ f (1 / 4) xStar`, and concrete convergence bounds for every
`x₀ : H` and `k : ℕ`. -/
theorem exists_nontrivial_inexactSGD_witness [Nontrivial H] :
    ∃ (f : Fin 2 → H → ℝ) (gf : Fin 2 → H → H) (xStar : H),
      (∀ i, StrongConvexOn univ 1 (f i)) ∧
      (∀ i, TauCeti.HasLipschitzGrad 1 (f i) (gf i)) ∧
      IsMinOn (metaLoss Finset.univ f (1 / 4)) univ xStar ∧
      0 < gradVarianceAt Finset.univ f (1 / 4) xStar ∧
      (∀ (x₀ : H) (k : ℕ),
        ∫ ω, ‖foMamlIter gf (1 / 4) (1 / 20) ω x₀ k - xStar‖ ^ 2
            ∂(minibatchMeasure (Fin 2) 2) ≤
          (1 - (1 / 20 : ℝ) * 1 / 4) ^ k * ‖x₀ - xStar‖ ^ 2 +
            (16 / 1) * (2 * (1 / 4 : ℝ) ^ 2 * 1 ^ 2 / 1 + (1 / 20 : ℝ) / (2 : ℕ) + (1 / 20)) *
              gradVarianceAt Finset.univ f (1 / 4) xStar) ∧
      (∀ (x₀ : H) (k : ℕ),
        ∫ ω, ‖inexactProxIter gf
              (fun _ i y ↦ innerGradLoop (gf i) (1 / 4) 1 y) (1 / 20) ω x₀ k -
              xStar‖ ^ 2 ∂(minibatchMeasure (Fin 2) 2) ≤
          (1 - (1 / 20 : ℝ) * 1 / 4) ^ k * ‖x₀ - xStar‖ ^ 2 +
            (16 / 1) * (2 * (1 / 4 : ℝ) ^ 2 / 1 + (1 / 20 : ℝ) / (2 : ℕ) +
              (1 / 20 : ℝ) * (1 / 4 : ℝ) ^ 2) *
              gradVarianceAt Finset.univ f (1 / 4) xStar) := by
  obtain ⟨f, gf, xStar, hsc, hsm, hmin, -, hvar_pos⟩ :=
    exists_nontrivial_metaLoss_witness (H := H) (α := 1 / 4) (by norm_num)
  have hf_conv : ∀ i, ConvexOn ℝ univ (f i) := fun i ↦
    ⟨convex_univ, fun u hu v hv a b ha hb hab ↦ by
      have h := (hsc i).2 hu hv ha hb hab
      have hnn : 0 ≤ a * b * (1 / 2 * ‖u - v‖ ^ 2) := by positivity
      simp only [smul_eq_mul] at h ⊢
      linarith⟩
  refine ⟨f, gf, xStar, hsc, hsm, hmin, hvar_pos, ?_, ?_⟩
  · intro x₀ k
    exact convergence_of_foMamlIter_weak_minibatchMeasure (L := 1) (μ := 1) (α := 1 / 4)
      (β := 1 / 20) (τ := 2) zero_lt_one zero_lt_one hsm hsc (by decide) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hmin x₀ k
  · intro x₀ k
    exact convergence_of_inexactProxIter_minibatchMeasure
      (L := 1) (μ := 1) (α := 1 / 4) (β := 1 / 20) (δ := 1 / 4) (τ := 2)
      (fun _ i y ↦ innerGradLoop (gf i) (1 / 4) 1 y)
      zero_lt_one zero_lt_one hsm hsc (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (fun _ i x ↦ by
        simpa only [one_div, mul_one, pow_one] using
          norm_inv_smul_sub_innerGradLoop_sub_gradient_moreauEnv_le_of_convexOn (hf_conv i)
            (hsm i) (by norm_num : (0 : ℝ) < 1 / 4) 1 x)
      hmin x₀ k

end NonVacuityWitness

end Papers.arxiv_2301_06806

end
