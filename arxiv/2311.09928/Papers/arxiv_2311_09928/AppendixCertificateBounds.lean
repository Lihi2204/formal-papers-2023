module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarice Poon, Gabriel Peyré,
   "Super-resolved Lasso", arXiv:2311.09928v1, https://arxiv.org/abs/2311.09928v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09928.AppendixCoeffBounds

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Appendix Precertificate and Dual Certificate Bounds

Quantitative bounds on the super-resolved Lasso dual precertificate `f_0(x) = ‖γ̄(x) p_0‖²` via
the scalar potential `η`: derivative approximation (`lem:approx_kernel`), support-point gradient
bound (`lem:close`), Hessian comparison (`lem:hessian`), cluster-far bound (`lem:far`), and the
global far-from-all-spikes bound.

## Main declarations

- `etaFn`, `etaFn_eq_inner`, `dualCertificateFn_eq_etaFn`, `etaFn_approx_deriv`,
  `etaFn_and_deriv_at_grid`, `iteratedDeriv_two_etaFn_at_grid`: Lemma `lem:approx_kernel` and
  exact interpolation identities.
- `deriv_dualCertificateFn_at_grid`, `abs_deriv_dualCertificateFn_at_grid_le`: Lemma `lem:close`.
- `hessianErrConst`, `abs_iteratedDeriv_two_dualCertificateFn_sub_le`,
  `iteratedDeriv_two_dualCertificateFn_le`: Lemma `lem:hessian`.
- `abs_dualCertificateFn_sub_approxCertFn_le`, `dualCertificateFn_le_far`,
  `dualCertificateFn_le_of_forall_dist_ge`: Lemma `lem:far` and global far-from-all-spikes bound.

## Source correspondence

- `arXiv:2311.09928`, Section 5 (`sections/trans-inv-kernels.tex`: `eq:eta`).
- `arXiv:2311.09928`, Appendix A (`sections/appendix-bound-coefs.tex`: Lemmas `lem:approx_kernel`,
  `lem:close`, `lem:hessian`, `lem:far`).

## Formalization notes

- Lemma `lem:close` omits the `|κ''(0)|^{1/2}` and `|κ''(0)|^{-1}` rescaling factors in its
  displayed statement while carrying them correctly in its proof; both exact and bounded forms
  here carry the true `|κ''(0)|` factors.
  See `Papers/arxiv-2311.09928/README.md#formalization-notes`.
-/

namespace Papers.arxiv_2311_09928

open scoped RealInnerProductSpace

public section

section PreCertificateAndAppendixBounds

variable {ι : Type*}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Scalar certificate potential `η(x) = ∑_{j ∈ I} (u_j κ(x - x_j) - τ v_j κ̃_1(x - x_j))`. -/
noncomputable def etaFn (κ : ℝ → ℝ) (τ : ℝ) {I : Finset ι} (xGrid : ι → ℝ)
    (u v : I → ℝ) (x : ℝ) : ℝ :=
  ∑ j : I, (u j * κ (x - xGrid j.1) - τ * v j * normKernel κ 1 (x - xGrid j.1))

lemma etaFn_def (κ : ℝ → ℝ) (τ : ℝ) {I : Finset ι} (xGrid : ι → ℝ)
    (u v : I → ℝ) (x : ℝ) :
    etaFn κ τ xGrid u v x =
      ∑ j : I, (u j * κ (x - xGrid j.1) - τ * v j * normKernel κ 1 (x - xGrid j.1)) := by
  rfl

omit [CompleteSpace H] in
/-- Representation of `⟪φ(x), Γ_I w⟫` as `etaFn κ τ xGrid u v x`. -/
theorem etaFn_eq_inner {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ2 : ContDiff ℝ 2 φ)
    (hκ2 : ContDiff ℝ 2 κ) (hκ2neg : iteratedDeriv 2 κ 0 < 0)
    (xGrid : ι → ℝ) (τ : ℝ) (I : Finset ι)
    (w : GroupSubspace (fun _ : ι ↦ 2) I) (x : ℝ) :
    ⟪φ x, groupOpRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w⟫ =
      etaFn κ τ xGrid (fun j ↦ w j 0) (fun j ↦ w j 1) x := by
  have hφ' := (isTranslationInvariantKernel_iff φ κ).mp hφ
  rw [groupOpRestrict_apply, inner_sum, etaFn_def]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [discretizedGamma_apply, discretizedBlockOp_apply, Fin.sum_univ_two,
    srAtoms_zero, srAtoms_one, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, hφ' x (xGrid j.1),
    inner_normalizedDeriv_right hφ hφ2 hκ2 hκ2neg x (xGrid j.1)]
  ring

omit [CompleteSpace H] in
/-- Relation `⟪ψ(x), Γ_I w⟫ = |κ''(0)|^{-1/2} η'(x)` for `p = Γ_I w`. -/
theorem inner_normalizedDeriv_eq_deriv_etaFn {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ2 : ContDiff ℝ 2 φ)
    (hκ2 : ContDiff ℝ 2 κ) (hκ2neg : iteratedDeriv 2 κ 0 < 0)
    (xGrid : ι → ℝ) (τ : ℝ) (I : Finset ι)
    (w : GroupSubspace (fun _ : ι ↦ 2) I) (x : ℝ) :
    ⟪normalizedDeriv φ x, groupOpRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w⟫ =
      (Real.sqrt |iteratedDeriv 2 κ 0|)⁻¹ *
        deriv (etaFn κ τ xGrid (fun j ↦ w j 0) (fun j ↦ w j 1)) x := by
  have hφd : Differentiable ℝ φ := hφ2.differentiable (by decide)
  set p := groupOpRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w
  have heq : etaFn κ τ xGrid (fun j ↦ w j 0) (fun j ↦ w j 1) = fun t ↦ ⟪φ t, p⟫ := by
    ext t; exact (etaFn_eq_inner hφ hφ2 hκ2 hκ2neg xGrid τ I w t).symm
  have hd : deriv (fun t ↦ ⟪φ t, p⟫) x = ⟪deriv φ x, p⟫ := by
    simpa [inner_zero_right] using ((hφd x).hasDerivAt.inner ℝ (hasDerivAt_const x p)).deriv
  rw [heq, hd, normalizedDeriv_def, inner_smul_left, conj_trivial,
    norm_deriv_of_isTranslationInvariantKernel hφ hφ2 hκ2 hκ2neg x]

/-- Continuous dual certificate formula `f_0(x) = η(x)² + τ² |κ''(0)|⁻¹ η'(x)²`. -/
theorem dualCertificateFn_eq_etaFn {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ2 : ContDiff ℝ 2 φ)
    (hκ2 : ContDiff ℝ 2 κ) (hκ2neg : iteratedDeriv 2 κ 0 < 0)
    (xGrid : ι → ℝ) (τ : ℝ) (I : Finset ι)
    (w : GroupSubspace (fun _ : ι ↦ 2) I) (x : ℝ) :
    dualCertificateFn (srAtoms φ τ)
        (groupOpRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w) x =
      etaFn κ τ xGrid (fun j ↦ w j 0) (fun j ↦ w j 1) x ^ 2 +
        τ ^ 2 * |iteratedDeriv 2 κ 0|⁻¹ *
          deriv (etaFn κ τ xGrid (fun j ↦ w j 0) (fun j ↦ w j 1)) x ^ 2 := by
  have hc : 0 < |iteratedDeriv 2 κ 0| := abs_pos.mpr (ne_of_lt hκ2neg)
  rw [dualCertificateFn_eq_sum, Fin.sum_univ_two, srAtoms_zero, srAtoms_one,
    etaFn_eq_inner hφ hφ2 hκ2 hκ2neg xGrid τ I w x, inner_smul_left, conj_trivial,
    inner_normalizedDeriv_eq_deriv_etaFn hφ hφ2 hκ2 hκ2neg xGrid τ I w x]
  have hsq : ((Real.sqrt |iteratedDeriv 2 κ 0|)⁻¹) ^ 2 = |iteratedDeriv 2 κ 0|⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (le_of_lt hc)]
  calc
    _ = etaFn κ τ xGrid (fun j ↦ w j 0) (fun j ↦ w j 1) x ^ 2 +
          τ ^ 2 * ((Real.sqrt |iteratedDeriv 2 κ 0|)⁻¹) ^ 2 *
            deriv (etaFn κ τ xGrid (fun j ↦ w j 0) (fun j ↦ w j 1)) x ^ 2 := by ring
    _ = _ := by rw [hsq]

/-- Smoothness of `etaFn`: if `κ` is `C^{k+1}`, then `etaFn` is `C^k`. -/
theorem contDiff_etaFn {κ : ℝ → ℝ} {k : ℕ} (hκ : ContDiff ℝ (k + 1) κ)
    (τ : ℝ) {I : Finset ι} (xGrid : ι → ℝ) (u v : I → ℝ) :
    ContDiff ℝ k (etaFn κ τ xGrid u v) := by
  rw [show etaFn κ τ xGrid u v = fun x ↦ ∑ j : I,
      (u j * κ (x - xGrid j.1) - τ * v j * normKernel κ 1 (x - xGrid j.1)) from
      funext (etaFn_def κ τ xGrid u v)]
  refine ContDiff.sum (fun j _ ↦ ?_)
  have hsub : ContDiff ℝ k (fun x : ℝ ↦ x - xGrid j.1) := contDiff_id.sub contDiff_const
  exact (contDiff_const.mul ((hκ.of_le (by exact_mod_cast Nat.le_succ k)).comp hsub)).sub
    (contDiff_const.mul ((contDiff_normKernel (m := k) (j := 1) hκ).comp hsub))

/-- `k`-th derivative of `etaFn`:
`η^{(k)}(x) = |κ''(0)|^{k/2} ∑_{j ∈ I} (u_j κ̃_k(x - x_j) - τ v_j κ̃_{k+1}(x - x_j))`. -/
theorem iteratedDeriv_etaFn {κ : ℝ → ℝ} {k : ℕ} (hκ : ContDiff ℝ (k + 1) κ)
    (hκ2 : iteratedDeriv 2 κ 0 < 0) (τ : ℝ) {I : Finset ι} (xGrid : ι → ℝ)
    (u v : I → ℝ) (x : ℝ) :
    iteratedDeriv k (etaFn κ τ xGrid u v) x =
      |iteratedDeriv 2 κ 0| ^ ((k : ℝ) / 2) *
        ∑ j : I, (u j * normKernel κ k (x - xGrid j.1) -
          τ * v j * normKernel κ (k + 1) (x - xGrid j.1)) := by
  have hnk1 : ContDiff ℝ k (normKernel κ 1) := contDiff_normKernel (m := k) (j := 1) hκ
  have hκk : ContDiff ℝ k κ := hκ.of_le (by exact_mod_cast Nat.le_succ k)
  rw [show etaFn κ τ xGrid u v = fun t ↦ ∑ j : I,
      (u j * κ (t - xGrid j.1) - τ * v j * normKernel κ 1 (t - xGrid j.1)) from
      funext (etaFn_def κ τ xGrid u v), iteratedDeriv_fun_sum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    have hsub : ContDiff ℝ k (fun t : ℝ ↦ t - xGrid j.1) := contDiff_id.sub contDiff_const
    have h1 : ContDiffAt ℝ k (fun t ↦ u j * κ (t - xGrid j.1)) x :=
      (contDiff_const.mul (hκk.comp hsub)).contDiffAt
    have h2 : ContDiffAt ℝ k (fun t ↦ τ * v j * normKernel κ 1 (t - xGrid j.1)) x :=
      (contDiff_const.mul (hnk1.comp hsub)).contDiffAt
    rw [iteratedDeriv_fun_sub h1 h2, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const, iteratedDeriv_comp_sub_const]
    dsimp only
    have hk0 := iteratedDeriv_normKernel hκ2 k 0 (x - xGrid j.1)
    rw [show normKernel κ 0 = κ from funext (normKernel_zero κ), zero_add] at hk0
    have hk1 := iteratedDeriv_normKernel hκ2 k 1 (x - xGrid j.1)
    rw [hk0, hk1, add_comm 1 k]; ring
  · intro j _
    have hsub : ContDiff ℝ k (fun t : ℝ ↦ t - xGrid j.1) := contDiff_id.sub contDiff_const
    exact ((contDiff_const.mul (hκk.comp hsub)).sub
      (contDiff_const.mul (hnk1.comp hsub))).contDiffAt

/-- Exact interpolation at every grid point `x_{i₀}` when `Υ_I w = s`:
`η(x_{i₀}) = (s_a)_{i₀}` and `η'(x_{i₀}) = √|κ''(0)| / τ * (s_b)_{i₀}`. -/
theorem etaFn_and_deriv_at_grid {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ2 : ContDiff ℝ 2 φ)
    (hκ2 : ContDiff ℝ 2 κ) (hκ2neg : iteratedDeriv 2 κ 0 < 0)
    {τ : ℝ} (hτ : τ ≠ 0) {I : Finset ι} (xGrid : ι → ℝ)
    {w s : GroupSubspace (fun _ : ι ↦ 2) I}
    (hws : gramRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w = s) (i₀ : I) :
    etaFn κ τ xGrid (fun j ↦ w j 0) (fun j ↦ w j 1) (xGrid i₀.1) = s i₀ 0 ∧
    deriv (etaFn κ τ xGrid (fun j ↦ w j 0) (fun j ↦ w j 1)) (xGrid i₀.1) =
      Real.sqrt |iteratedDeriv 2 κ 0| / τ * s i₀ 1 := by
  have hc : 0 < |iteratedDeriv 2 κ 0| := abs_pos.mpr (ne_of_lt hκ2neg)
  have hsqrt : Real.sqrt |iteratedDeriv 2 κ 0| ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  have h0 : gramRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w i₀ 0 = s i₀ 0 := by rw [hws]
  have h1 : gramRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w i₀ 1 = s i₀ 1 := by rw [hws]
  constructor
  · rw [← etaFn_eq_inner hφ hφ2 hκ2 hκ2neg xGrid τ I w (xGrid i₀.1)]
    rwa [gramRestrict_apply, groupOpRestrict_adjoint_apply, discretizedGamma_apply,
      discretizedBlockOp_adjoint_apply, srAtoms_zero] at h0
  · have h1' : τ * ⟪normalizedDeriv φ (xGrid i₀.1),
        groupOpRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w⟫ = s i₀ 1 := by
      rwa [gramRestrict_apply, groupOpRestrict_adjoint_apply, discretizedGamma_apply,
        discretizedBlockOp_adjoint_apply, srAtoms_one, inner_smul_left, conj_trivial] at h1
    rw [inner_normalizedDeriv_eq_deriv_etaFn hφ hφ2 hκ2 hκ2neg xGrid τ I w (xGrid i₀.1)] at h1'
    have hmul : deriv (etaFn κ τ xGrid (fun j ↦ w j 0) (fun j ↦ w j 1)) (xGrid i₀.1) =
        Real.sqrt |iteratedDeriv 2 κ 0| / τ *
          (τ * ((Real.sqrt |iteratedDeriv 2 κ 0|)⁻¹ *
            deriv (etaFn κ τ xGrid (fun j ↦ w j 0) (fun j ↦ w j 1)) (xGrid i₀.1))) := by
      field_simp [hτ, hsqrt]
    rw [hmul, h1']

private lemma tail_sum_bound {κ : ℝ → ℝ} {Δmin δmin τ : ℝ}
    (hdec : IsKernelDecayBound κ Δmin δmin) (hΔ : 0 ≤ Δmin) (hτ : 0 < τ)
    {I : Finset ι} {xGrid : ι → ℝ}
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Δmin ≤ |xGrid i - xGrid j|)
    {u v : I → ℝ} {k : ℕ} (hk : k ≤ 3) {S : Finset I} {x : ℝ}
    (hx : ∀ j ∈ S, Δmin / 2 ≤ |x - xGrid j.1|) :
    |∑ j ∈ S, (u j * normKernel κ k (x - xGrid j.1) -
        τ * v j * normKernel κ (k + 1) (x - xGrid j.1))| ≤ (‖u‖ + τ * ‖v‖) * δmin := by
  have hterm : ∀ j ∈ S, |u j * normKernel κ k (x - xGrid j.1) -
      τ * v j * normKernel κ (k + 1) (x - xGrid j.1)| ≤
      ‖u‖ * |normKernel κ k (x - xGrid j.1)| +
        τ * ‖v‖ * |normKernel κ (k + 1) (x - xGrid j.1)| := by
    intro j _
    have hu : |u j| ≤ ‖u‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm u j
    have hv : |v j| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v j
    have h1 := abs_sub (u j * normKernel κ k (x - xGrid j.1))
      (τ * v j * normKernel κ (k + 1) (x - xGrid j.1))
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hτ] at h1
    exact h1.trans (by gcongr)
  have h1 := sum_normKernel_le_of_decay hdec hΔ hsep (by omega : k ≤ 4) hx
  have h2 := sum_normKernel_le_of_decay hdec hΔ hsep (by omega : k + 1 ≤ 4) hx
  calc
    |∑ j ∈ S, _| ≤ ∑ j ∈ S, |u j * normKernel κ k (x - xGrid j.1) -
        τ * v j * normKernel κ (k + 1) (x - xGrid j.1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ S, (‖u‖ * |normKernel κ k (x - xGrid j.1)| +
          τ * ‖v‖ * |normKernel κ (k + 1) (x - xGrid j.1)|) := Finset.sum_le_sum hterm
    _ = ‖u‖ * (∑ j ∈ S, |normKernel κ k (x - xGrid j.1)|) +
          τ * ‖v‖ * (∑ j ∈ S, |normKernel κ (k + 1) (x - xGrid j.1)|) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ‖u‖ * δmin + τ * ‖v‖ * δmin := by gcongr
    _ = (‖u‖ + τ * ‖v‖) * δmin := by ring

/-- Lemma `lem:approx_kernel` (derivative approximation for `k ≤ 3`):
`|η^{(k)}(x) - g_{i₀}^{(k)}(x - x_{i₀})| ≤ (2 B + 1) (δ_min / (1 - 2 δ_min)) |κ''(0)|^{k/2} C_s`.
-/
theorem etaFn_approx_deriv {κ : ℝ → ℝ} (hκ : ContDiff ℝ 4 κ)
    (hκ2 : iteratedDeriv 2 κ 0 < 0)
    {τ Δmin δmin B : ℝ} (hτ : 0 < τ) (hΔ : 0 ≤ Δmin)
    (hdec : IsKernelDecayBound κ Δmin δmin) (hδ : δmin < 1 / 2)
    (hB : ∀ m : ℕ, m ≤ 4 → ∀ y : ℝ, |normKernel κ m y| ≤ B)
    {I : Finset ι} {xGrid : ι → ℝ}
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Δmin ≤ |xGrid i - xGrid j|)
    {u v sa sb : I → ℝ}
    (hu : ‖u - sa‖ ≤ (δmin / (1 - 2 * δmin)) * (‖sa‖ + τ⁻¹ * ‖sb‖))
    (hv : ‖v - τ⁻¹ ^ 2 • sb‖ ≤ (δmin / (1 - 2 * δmin)) * (τ⁻¹ ^ 2 * ‖sb‖ + τ⁻¹ * ‖sa‖))
    (i₀ : I) {x : ℝ} (hx : ∀ j : I, j ≠ i₀ → Δmin / 2 ≤ |x - xGrid j.1|)
    {k : ℕ} (hk : k ≤ 3) :
    |iteratedDeriv k (etaFn κ τ xGrid u v) x -
        iteratedDeriv k (approxAtomFn κ τ (sa i₀) (sb i₀)) (x - xGrid i₀.1)| ≤
      (2 * B + 1) * (δmin / (1 - 2 * δmin)) *
        |iteratedDeriv 2 κ 0| ^ ((k : ℝ) / 2) * (‖sa‖ + τ⁻¹ * ‖sb‖) := by
  classical
  have hdec' := (isKernelDecayBound_iff κ Δmin δmin).mp hdec
  have hδ0 : 0 ≤ δmin := hdec'.1
  have hc : 0 < |iteratedDeriv 2 κ 0| := abs_pos.mpr (ne_of_lt hκ2)
  have hκk1 : ContDiff ℝ (k + 1) κ := hκ.of_le (by exact_mod_cast (by omega : k + 1 ≤ 4))
  rw [iteratedDeriv_etaFn hκk1 hκ2 τ xGrid u v x,
    iteratedDeriv_approxAtomFn hκk1 hκ2 τ (sa i₀) (sb i₀) (x - xGrid i₀.1),
    ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hc _),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  set Cs := ‖sa‖ + τ⁻¹ * ‖sb‖
  set pδ := (δmin / (1 - 2 * δmin)) * Cs
  have hτne : τ ≠ 0 := ne_of_gt hτ
  have hu_i₀ : |u i₀ - sa i₀| ≤ pδ := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (u - sa) i₀).trans hu
  have hv_i₀ : τ * |v i₀ - τ⁻¹ ^ 2 * sb i₀| ≤ pδ := by
    have h1 : |v i₀ - τ⁻¹ ^ 2 * sb i₀| ≤ ‖v - τ⁻¹ ^ 2 • sb‖ := by
      have : |v i₀ - τ⁻¹ ^ 2 * sb i₀| = ‖(v - τ⁻¹ ^ 2 • sb) i₀‖ := by simp [Real.norm_eq_abs]
      rw [this]; exact norm_le_pi_norm _ i₀
    have h2 : τ * (τ⁻¹ ^ 2 * ‖sb‖ + τ⁻¹ * ‖sa‖) = Cs := by
      dsimp only [Cs]; field_simp [hτne]; ring
    calc
      τ * |v i₀ - τ⁻¹ ^ 2 * sb i₀|
          ≤ τ * ((δmin / (1 - 2 * δmin)) * (τ⁻¹ ^ 2 * ‖sb‖ + τ⁻¹ * ‖sa‖)) :=
        mul_le_mul_of_nonneg_left (h1.trans hv) (le_of_lt hτ)
      _ = pδ := by dsimp only [pδ]; rw [← h2]; ring
  have hpδ : 0 ≤ pδ := by
    have : 0 ≤ δmin / (1 - 2 * δmin) := div_nonneg hδ0 (by linarith)
    have : 0 ≤ Cs :=
      add_nonneg (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (le_of_lt hτ)) (norm_nonneg _))
    exact mul_nonneg ‹_› ‹_›
  have hmain : |(u i₀ * normKernel κ k (x - xGrid i₀.1) -
        τ * v i₀ * normKernel κ (k + 1) (x - xGrid i₀.1)) -
      (sa i₀ * normKernel κ k (x - xGrid i₀.1) -
        sb i₀ * τ⁻¹ * normKernel κ (k + 1) (x - xGrid i₀.1))| ≤ 2 * B * pδ := by
    have hrew : (u i₀ * normKernel κ k (x - xGrid i₀.1) -
        τ * v i₀ * normKernel κ (k + 1) (x - xGrid i₀.1)) -
        (sa i₀ * normKernel κ k (x - xGrid i₀.1) -
          sb i₀ * τ⁻¹ * normKernel κ (k + 1) (x - xGrid i₀.1)) =
        (u i₀ - sa i₀) * normKernel κ k (x - xGrid i₀.1) -
          τ * (v i₀ - τ⁻¹ ^ 2 * sb i₀) * normKernel κ (k + 1) (x - xGrid i₀.1) := by
      field_simp [hτne]; ring
    rw [hrew]
    have hBk := hB k (by omega) (x - xGrid i₀.1)
    have hBk1 := hB (k + 1) (by omega) (x - xGrid i₀.1)
    have hab := abs_sub ((u i₀ - sa i₀) * normKernel κ k (x - xGrid i₀.1))
      (τ * (v i₀ - τ⁻¹ ^ 2 * sb i₀) * normKernel κ (k + 1) (x - xGrid i₀.1))
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hτ] at hab
    calc
      _ ≤ _ := hab
      _ ≤ pδ * B + pδ * B := by gcongr
      _ = 2 * B * pδ := by ring
  have htail : |∑ j ∈ Finset.univ.erase i₀, (u j * normKernel κ k (x - xGrid j.1) -
      τ * v j * normKernel κ (k + 1) (x - xGrid j.1))| ≤ pδ := by
    have h1 := tail_sum_bound hdec hΔ hτ hsep (u := u) (v := v) hk
      (S := Finset.univ.erase i₀) (x := x) (fun j hj ↦ hx j (Finset.mem_erase.mp hj).1)
    have h2 := norm_u_add_tau_norm_v_le hτ hδ0 hδ hu hv
    calc
      _ ≤ (‖u‖ + τ * ‖v‖) * δmin := h1
      _ ≤ ((1 / (1 - 2 * δmin)) * Cs) * δmin := mul_le_mul_of_nonneg_right h2 hδ0
      _ = pδ := by dsimp only [pδ]; ring
  have htri : |u i₀ * normKernel κ k (x - xGrid i₀.1) -
        τ * v i₀ * normKernel κ (k + 1) (x - xGrid i₀.1) +
      (∑ j ∈ Finset.univ.erase i₀, (u j * normKernel κ k (x - xGrid j.1) -
        τ * v j * normKernel κ (k + 1) (x - xGrid j.1))) -
      (sa i₀ * normKernel κ k (x - xGrid i₀.1) -
        sb i₀ * τ⁻¹ * normKernel κ (k + 1) (x - xGrid i₀.1))| ≤ (2 * B + 1) * pδ := by
    have hre : u i₀ * normKernel κ k (x - xGrid i₀.1) -
        τ * v i₀ * normKernel κ (k + 1) (x - xGrid i₀.1) +
      (∑ j ∈ Finset.univ.erase i₀, (u j * normKernel κ k (x - xGrid j.1) -
        τ * v j * normKernel κ (k + 1) (x - xGrid j.1))) -
      (sa i₀ * normKernel κ k (x - xGrid i₀.1) -
        sb i₀ * τ⁻¹ * normKernel κ (k + 1) (x - xGrid i₀.1)) =
      ((u i₀ * normKernel κ k (x - xGrid i₀.1) -
        τ * v i₀ * normKernel κ (k + 1) (x - xGrid i₀.1)) -
      (sa i₀ * normKernel κ k (x - xGrid i₀.1) -
        sb i₀ * τ⁻¹ * normKernel κ (k + 1) (x - xGrid i₀.1))) +
      ∑ j ∈ Finset.univ.erase i₀, (u j * normKernel κ k (x - xGrid j.1) -
        τ * v j * normKernel κ (k + 1) (x - xGrid j.1)) := by ring
    rw [hre]
    linarith [abs_add_le
      ((u i₀ * normKernel κ k (x - xGrid i₀.1) -
        τ * v i₀ * normKernel κ (k + 1) (x - xGrid i₀.1)) -
      (sa i₀ * normKernel κ k (x - xGrid i₀.1) -
        sb i₀ * τ⁻¹ * normKernel κ (k + 1) (x - xGrid i₀.1)))
      (∑ j ∈ Finset.univ.erase i₀, (u j * normKernel κ k (x - xGrid j.1) -
        τ * v j * normKernel κ (k + 1) (x - xGrid j.1)))]
  calc
    |iteratedDeriv 2 κ 0| ^ ((k : ℝ) / 2) * _ ≤
        |iteratedDeriv 2 κ 0| ^ ((k : ℝ) / 2) * ((2 * B + 1) * pδ) :=
      mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (le_of_lt hc) _)
    _ = (2 * B + 1) * (δmin / (1 - 2 * δmin)) *
        |iteratedDeriv 2 κ 0| ^ ((k : ℝ) / 2) * Cs := by dsimp only [pδ]; ring

/-- Lemma `lem:approx_kernel` (second derivative at grid point `x_{i₀}`):
`||κ''(0)|⁻¹ η''(x_{i₀}) + (s_a)_{i₀}| ≤ (2 δ_min / (1 - 2 δ_min)) C_s`. -/
theorem iteratedDeriv_two_etaFn_at_grid {κ : ℝ → ℝ} (hκ : ContDiff ℝ 4 κ)
    (heven : ∀ x, κ (-x) = κ x) (hκ2 : iteratedDeriv 2 κ 0 < 0)
    {τ Δmin δmin : ℝ} (hτ : 0 < τ) (hΔ : 0 ≤ Δmin)
    (hdec : IsKernelDecayBound κ Δmin δmin) (hδ : δmin < 1 / 2)
    {I : Finset ι} {xGrid : ι → ℝ}
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Δmin ≤ |xGrid i - xGrid j|)
    {u v sa sb : I → ℝ}
    (hu : ‖u - sa‖ ≤ (δmin / (1 - 2 * δmin)) * (‖sa‖ + τ⁻¹ * ‖sb‖))
    (hv : ‖v - τ⁻¹ ^ 2 • sb‖ ≤ (δmin / (1 - 2 * δmin)) * (τ⁻¹ ^ 2 * ‖sb‖ + τ⁻¹ * ‖sa‖))
    (i₀ : I) :
    |(|iteratedDeriv 2 κ 0|⁻¹ * iteratedDeriv 2 (etaFn κ τ xGrid u v) (xGrid i₀.1)) + sa i₀| ≤
      (2 * δmin / (1 - 2 * δmin)) * (‖sa‖ + τ⁻¹ * ‖sb‖) := by
  classical
  have hdec' := (isKernelDecayBound_iff κ Δmin δmin).mp hdec
  have hδ0 : 0 ≤ δmin := hdec'.1
  have hc : 0 < |iteratedDeriv 2 κ 0| := abs_pos.mpr (ne_of_lt hκ2)
  rw [iteratedDeriv_etaFn (hκ.of_le (by decide)) hκ2 τ xGrid u v (xGrid i₀.1)]
  have hpow : |iteratedDeriv 2 κ 0| ^ ((2 : ℝ) / 2) = |iteratedDeriv 2 κ 0| := by norm_num
  rw [Nat.cast_ofNat, hpow, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc), one_mul,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), sub_self,
    normKernel_two_zero hκ2, normKernel_three_zero heven]
  set Cs := ‖sa‖ + τ⁻¹ * ‖sb‖
  have hu_i₀ : |sa i₀ - u i₀| ≤ (δmin / (1 - 2 * δmin)) * Cs := by
    simpa [abs_sub_comm, Real.norm_eq_abs] using (norm_le_pi_norm (u - sa) i₀).trans hu
  have htail : |∑ j ∈ Finset.univ.erase i₀,
      (u j * normKernel κ 2 (xGrid i₀.1 - xGrid j.1) -
        τ * v j * normKernel κ 3 (xGrid i₀.1 - xGrid j.1))| ≤
      (δmin / (1 - 2 * δmin)) * Cs := by
    have h1 := tail_sum_bound hdec hΔ hτ hsep (u := u) (v := v) (k := 2) (by decide)
      (S := Finset.univ.erase i₀) (x := xGrid i₀.1) (fun j hj ↦ by
        have hne : i₀.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h.symm)
        linarith [hsep i₀.1 i₀.2 j.1 j.2 hne])
    have h2 := norm_u_add_tau_norm_v_le hτ hδ0 hδ hu hv
    calc
      _ ≤ (‖u‖ + τ * ‖v‖) * δmin := h1
      _ ≤ ((1 / (1 - 2 * δmin)) * Cs) * δmin := mul_le_mul_of_nonneg_right h2 hδ0
      _ = (δmin / (1 - 2 * δmin)) * Cs := by ring
  have hrew : u i₀ * (-1) - τ * v i₀ * 0 +
      (∑ j ∈ Finset.univ.erase i₀,
        (u j * normKernel κ 2 (xGrid i₀.1 - xGrid j.1) -
          τ * v j * normKernel κ 3 (xGrid i₀.1 - xGrid j.1))) + sa i₀ =
      (sa i₀ - u i₀) + ∑ j ∈ Finset.univ.erase i₀,
        (u j * normKernel κ 2 (xGrid i₀.1 - xGrid j.1) -
          τ * v j * normKernel κ 3 (xGrid i₀.1 - xGrid j.1)) := by ring
  have hsum : (δmin / (1 - 2 * δmin)) * Cs + (δmin / (1 - 2 * δmin)) * Cs =
      (2 * δmin / (1 - 2 * δmin)) * Cs := by ring
  rw [hrew]
  linarith [abs_add_le (sa i₀ - u i₀) (∑ j ∈ Finset.univ.erase i₀,
    (u j * normKernel κ 2 (xGrid i₀.1 - xGrid j.1) -
      τ * v j * normKernel κ 3 (xGrid i₀.1 - xGrid j.1)))]

/-- Lemma `lem:close`, exact gradient identity at a support point `x_{i₀}`:
`f_0'(x_{i₀}) = 2 ((s_b)_{i₀} √|κ''(0)| / τ) ((s_a)_{i₀} + (τ² / |κ''(0)|) η''(x_{i₀}))`. -/
theorem deriv_dualCertificateFn_at_grid {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ2 : ContDiff ℝ 2 φ)
    (hκ : ContDiff ℝ 4 κ) (hκ2 : iteratedDeriv 2 κ 0 < 0)
    {τ : ℝ} (hτ : τ ≠ 0) {I : Finset ι} (xGrid : ι → ℝ)
    {w s : GroupSubspace (fun _ : ι ↦ 2) I}
    (hws : gramRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w = s) (i₀ : I) :
    deriv (dualCertificateFn (srAtoms φ τ)
        (groupOpRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w)) (xGrid i₀.1) =
      2 * (s i₀ 1 * Real.sqrt |iteratedDeriv 2 κ 0| / τ) *
        (s i₀ 0 + τ ^ 2 * |iteratedDeriv 2 κ 0|⁻¹ *
          iteratedDeriv 2 (etaFn κ τ xGrid (fun j ↦ w j 0) (fun j ↦ w j 1)) (xGrid i₀.1)) := by
  have hκ2c : ContDiff ℝ 2 κ := hκ.of_le (by decide)
  set u : I → ℝ := fun j ↦ w j 0
  set v : I → ℝ := fun j ↦ w j 1
  have heta2 : ContDiff ℝ 2 (etaFn κ τ xGrid u v) :=
    contDiff_etaFn (hκ.of_le (by decide)) τ xGrid u v
  have hetad : Differentiable ℝ (etaFn κ τ xGrid u v) := heta2.differentiable (by decide)
  have heta'd : Differentiable ℝ (deriv (etaFn κ τ xGrid u v)) := by
    have h := heta2.differentiable_iteratedDeriv' 1; rwa [iteratedDeriv_one] at h
  have hfun : dualCertificateFn (srAtoms φ τ)
        (groupOpRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w) =
      fun x ↦ etaFn κ τ xGrid u v x ^ 2 +
        τ ^ 2 * |iteratedDeriv 2 κ 0|⁻¹ * deriv (etaFn κ τ xGrid u v) x ^ 2 :=
    funext (dualCertificateFn_eq_etaFn hφ hφ2 hκ2c hκ2 xGrid τ I w)
  have hd : HasDerivAt (dualCertificateFn (srAtoms φ τ)
        (groupOpRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w))
      (2 * etaFn κ τ xGrid u v (xGrid i₀.1) * deriv (etaFn κ τ xGrid u v) (xGrid i₀.1) +
        τ ^ 2 * |iteratedDeriv 2 κ 0|⁻¹ * (2 * deriv (etaFn κ τ xGrid u v) (xGrid i₀.1) *
          deriv (deriv (etaFn κ τ xGrid u v)) (xGrid i₀.1))) (xGrid i₀.1) := by
    rw [hfun]
    have hsq1 : HasDerivAt (fun x ↦ etaFn κ τ xGrid u v x ^ 2)
        (2 * etaFn κ τ xGrid u v (xGrid i₀.1) *
          deriv (etaFn κ τ xGrid u v) (xGrid i₀.1)) (xGrid i₀.1) := by
      have h := ((hetad (xGrid i₀.1)).hasDerivAt).mul ((hetad (xGrid i₀.1)).hasDerivAt)
      convert h using 1
      · funext x; simp only [Pi.mul_apply, sq]
      · ring
    have hsq2 : HasDerivAt (fun x ↦ deriv (etaFn κ τ xGrid u v) x ^ 2)
        (2 * deriv (etaFn κ τ xGrid u v) (xGrid i₀.1) *
          deriv (deriv (etaFn κ τ xGrid u v)) (xGrid i₀.1)) (xGrid i₀.1) := by
      have h := ((heta'd (xGrid i₀.1)).hasDerivAt).mul ((heta'd (xGrid i₀.1)).hasDerivAt)
      convert h using 1
      · funext x; simp only [Pi.mul_apply, sq]
      · ring
    exact hsq1.add (hsq2.const_mul _)
  rw [hd.deriv]
  obtain ⟨h0, h1⟩ := etaFn_and_deriv_at_grid hφ hφ2 hκ2c hκ2 hτ xGrid hws i₀
  rw [h0, h1, ← iteratedDeriv_one (f := etaFn κ τ xGrid u v), ← iteratedDeriv_succ]
  ring

/-- Lemma `lem:close`, gradient upper bound at `x_{i₀}` (carrying the true `√|κ''(0)|` factor):
`|f_0'(x_{i₀})| ≤ (2 |(s_b)_{i₀}| √|κ''(0)| / τ) (|1 - τ²| |(s_a)_{i₀}| + ... )`. -/
theorem abs_deriv_dualCertificateFn_at_grid_le {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ2 : ContDiff ℝ 2 φ)
    (hκ : ContDiff ℝ 4 κ) (heven : ∀ x, κ (-x) = κ x) (hκ0 : κ 0 = 1)
    (hκ2 : iteratedDeriv 2 κ 0 < 0)
    {τ Δmin δmin : ℝ} (hτ : 0 < τ) (hΔ : 0 ≤ Δmin)
    (hdec : IsKernelDecayBound κ Δmin δmin) (hδ : δmin < 1 / 2)
    {I : Finset ι} {xGrid : ι → ℝ}
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Δmin ≤ |xGrid i - xGrid j|)
    {w s : GroupSubspace (fun _ : ι ↦ 2) I}
    (hws : gramRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w = s) (i₀ : I) :
    |deriv (dualCertificateFn (srAtoms φ τ)
        (groupOpRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w)) (xGrid i₀.1)| ≤
      (2 * |s i₀ 1| * Real.sqrt |iteratedDeriv 2 κ 0| / τ) *
        (|1 - τ ^ 2| * |s i₀ 0| + (2 * τ ^ 2 * δmin / (1 - 2 * δmin)) *
          (‖(fun j : I ↦ s j 0)‖ + τ⁻¹ * ‖(fun j : I ↦ s j 1)‖)) := by
  obtain ⟨_, hbounds⟩ := gramRestrict_srAtoms_bijective_and_bounds hφ hφ2 (hκ.of_le (by decide))
    heven hκ0 hκ2 hτ hΔ hdec hδ hsep
  obtain ⟨hu, hv⟩ := hbounds w s hws
  rw [deriv_dualCertificateFn_at_grid hφ hφ2 hκ hκ2 (ne_of_gt hτ) xGrid hws i₀]
  have h2 := iteratedDeriv_two_etaFn_at_grid hκ heven hκ2 hτ hΔ hdec hδ hsep hu hv i₀
  have hsplit : s i₀ 0 + τ ^ 2 * |iteratedDeriv 2 κ 0|⁻¹ *
      iteratedDeriv 2 (etaFn κ τ xGrid (fun j ↦ w j 0) (fun j ↦ w j 1)) (xGrid i₀.1) =
      (1 - τ ^ 2) * s i₀ 0 + τ ^ 2 * (|iteratedDeriv 2 κ 0|⁻¹ *
        iteratedDeriv 2 (etaFn κ τ xGrid (fun j ↦ w j 0) (fun j ↦ w j 1)) (xGrid i₀.1) +
        s i₀ 0) := by ring
  have hfac : |2 * (s i₀ 1 * Real.sqrt |iteratedDeriv 2 κ 0| / τ)| =
      2 * |s i₀ 1| * Real.sqrt |iteratedDeriv 2 κ 0| / τ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hτ]
    ring
  rw [hsplit, abs_mul, hfac]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have htri := abs_add_le ((1 - τ ^ 2) * s i₀ 0) (τ ^ 2 * (|iteratedDeriv 2 κ 0|⁻¹ *
    iteratedDeriv 2 (etaFn κ τ xGrid (fun j ↦ w j 0) (fun j ↦ w j 1)) (xGrid i₀.1) + s i₀ 0))
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg τ)] at htri
  calc
    _ ≤ _ := htri
    _ ≤ |1 - τ ^ 2| * |s i₀ 0| + τ ^ 2 * ((2 * δmin / (1 - 2 * δmin)) *
          (‖(fun j : I ↦ s j 0)‖ + τ⁻¹ * ‖(fun j : I ↦ s j 1)‖)) := by gcongr
    _ = |1 - τ ^ 2| * |s i₀ 0| + (2 * τ ^ 2 * δmin / (1 - 2 * δmin)) *
          (‖(fun j : I ↦ s j 0)‖ + τ⁻¹ * ‖(fun j : I ↦ s j 1)‖) := by ring

/-- Explicit Hessian error constant `W` from Lemma `lem:hessian`. -/
noncomputable def hessianErrConst (τ δmin B Cs : ℝ) : ℝ :=
  (2 / (1 - 2 * δmin)) * Cs * (1 + τ ^ 2) * (1 + 2 * B) *
    ((1 + 2 * B) * Cs * (δmin / (1 - 2 * δmin)) + 2 * B * Cs)

lemma hessianErrConst_def (τ δmin B Cs : ℝ) :
    hessianErrConst τ δmin B Cs =
      (2 / (1 - 2 * δmin)) * Cs * (1 + τ ^ 2) * (1 + 2 * B) *
        ((1 + 2 * B) * Cs * (δmin / (1 - 2 * δmin)) + 2 * B * Cs) := by
  rfl

private lemma abs_mul_sub_mul_le {a b a' b' M₁ M₂ D₁ D₂ : ℝ}
    (ha : |a'| ≤ M₁) (hb : |b'| ≤ M₂) (hda : |a - a'| ≤ D₁) (hdb : |b - b'| ≤ D₂) :
    |a * b - a' * b'| ≤ D₁ * D₂ + M₁ * D₂ + M₂ * D₁ := by
  have hM1 : 0 ≤ M₁ := le_trans (abs_nonneg _) ha
  have hD1 : 0 ≤ D₁ := le_trans (abs_nonneg _) hda
  have h1 := abs_add_le ((a - a') * (b - b') + a' * (b - b')) ((a - a') * b')
  have h2 := abs_add_le ((a - a') * (b - b')) (a' * (b - b'))
  rw [abs_mul] at h1
  rw [abs_mul, abs_mul] at h2
  rw [show a * b - a' * b' = (a - a') * (b - b') + a' * (b - b') + (a - a') * b' from by ring]
  have htri : |(a - a') * (b - b') + a' * (b - b') + (a - a') * b'| ≤
      |a - a'| * |b - b'| + |a'| * |b - b'| + |a - a'| * |b'| := by linarith
  exact htri.trans (by
    nlinarith [mul_le_mul ha hdb (abs_nonneg _) hM1,
      mul_le_mul hda hb (abs_nonneg _) hD1, mul_le_mul hda hdb (abs_nonneg _) hD1])

private lemma iteratedDeriv_two_quad_cert {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (c : ℝ) (x : ℝ) :
    iteratedDeriv 2 (fun t ↦ f t ^ 2 + c * deriv f t ^ 2) x =
      2 * (deriv f x ^ 2 + f x * iteratedDeriv 2 f x +
        c * (iteratedDeriv 2 f x ^ 2 + deriv f x * iteratedDeriv 3 f x)) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by decide)
  have hf'2 : ContDiff ℝ 2 (deriv f) := by
    simpa [iteratedDeriv_eq_iterate] using hf.iterate_deriv' 2 1
  rw [iteratedDeriv_fun_add (hf2.pow 2).contDiffAt (contDiff_const.mul (hf'2.pow 2)).contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_two_sq hf2, iteratedDeriv_two_sq hf'2,
    show deriv (deriv f) x = iteratedDeriv 2 f x by rw [iteratedDeriv_succ, iteratedDeriv_one],
    show iteratedDeriv 2 (deriv f) x = iteratedDeriv 3 f x by rw [← iteratedDeriv_succ']]
  ring

private lemma abs_iteratedDeriv_approxAtomFn_le {κ : ℝ → ℝ} (hκ : ContDiff ℝ 4 κ)
    (hκ2 : iteratedDeriv 2 κ 0 < 0) {τ B : ℝ} (hτ : 0 < τ)
    (hB : ∀ m : ℕ, m ≤ 4 → ∀ y : ℝ, |normKernel κ m y| ≤ B)
    {I : Finset ι} (sa sb : I → ℝ) (i₀ : I) {k : ℕ} (hk : k ≤ 3) (y : ℝ) :
    |iteratedDeriv k (approxAtomFn κ τ (sa i₀) (sb i₀)) y| ≤
      B * |iteratedDeriv 2 κ 0| ^ ((k : ℝ) / 2) * (‖sa‖ + τ⁻¹ * ‖sb‖) := by
  have hc : 0 < |iteratedDeriv 2 κ 0| := abs_pos.mpr (ne_of_lt hκ2)
  rw [iteratedDeriv_approxAtomFn (hκ.of_le (by exact_mod_cast (by omega : k + 1 ≤ 4))) hκ2 τ
      (sa i₀) (sb i₀) y, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hc _)]
  have hsa : |sa i₀| ≤ ‖sa‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm sa i₀
  have hsb : |sb i₀| ≤ ‖sb‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm sb i₀
  have hBk := hB k (by omega) y; have hBk1 := hB (k + 1) (by omega) y
  have hab := abs_sub (sa i₀ * normKernel κ k y) (sb i₀ * τ⁻¹ * normKernel κ (k + 1) y)
  rw [abs_mul, abs_mul, abs_mul, abs_inv, abs_of_pos hτ] at hab
  have hinner : |sa i₀ * normKernel κ k y - sb i₀ * τ⁻¹ * normKernel κ (k + 1) y| ≤
      B * (‖sa‖ + τ⁻¹ * ‖sb‖) := by
    calc
      _ ≤ _ := hab
      _ ≤ ‖sa‖ * B + ‖sb‖ * τ⁻¹ * B := by gcongr
      _ = B * (‖sa‖ + τ⁻¹ * ‖sb‖) := by ring
  calc
    _ ≤ |iteratedDeriv 2 κ 0| ^ ((k : ℝ) / 2) * (B * (‖sa‖ + τ⁻¹ * ‖sb‖)) :=
      mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg (le_of_lt hc) _)
    _ = B * |iteratedDeriv 2 κ 0| ^ ((k : ℝ) / 2) * (‖sa‖ + τ⁻¹ * ‖sb‖) := by ring

private lemma hessian_quad_terms_bound {c2 B Cs pδ : ℝ} (hc : 0 < c2) (η g : ℝ → ℝ) (x y : ℝ)
    (hd0 : |η x - g y| ≤ (2 * B + 1) * c2 ^ ((0 : ℝ) / 2) * pδ)
    (hd1 : |deriv η x - deriv g y| ≤ (2 * B + 1) * c2 ^ ((1 : ℝ) / 2) * pδ)
    (hd2 : |iteratedDeriv 2 η x - iteratedDeriv 2 g y| ≤
      (2 * B + 1) * c2 ^ ((2 : ℝ) / 2) * pδ)
    (hd3 : |iteratedDeriv 3 η x - iteratedDeriv 3 g y| ≤
      (2 * B + 1) * c2 ^ ((3 : ℝ) / 2) * pδ)
    (hm0 : |g y| ≤ B * c2 ^ ((0 : ℝ) / 2) * Cs) (hm1 : |deriv g y| ≤ B * c2 ^ ((1 : ℝ) / 2) * Cs)
    (hm2 : |iteratedDeriv 2 g y| ≤ B * c2 ^ ((2 : ℝ) / 2) * Cs)
    (hm3 : |iteratedDeriv 3 g y| ≤ B * c2 ^ ((3 : ℝ) / 2) * Cs) :
    let E := (2 * B + 1) ^ 2 * pδ ^ 2 + 2 * B * Cs * (2 * B + 1) * pδ
    |deriv η x ^ 2 - deriv g y ^ 2| ≤ c2 * E ∧
    |η x * iteratedDeriv 2 η x - g y * iteratedDeriv 2 g y| ≤ c2 * E ∧
    |iteratedDeriv 2 η x ^ 2 - iteratedDeriv 2 g y ^ 2| ≤ c2 ^ 2 * E ∧
    |deriv η x * iteratedDeriv 3 η x - deriv g y * iteratedDeriv 3 g y| ≤ c2 ^ 2 * E := by
  intro E
  have hc11 : c2 ^ ((1 : ℝ) / 2) * c2 ^ ((1 : ℝ) / 2) = c2 := by rw [← Real.rpow_add hc]; norm_num
  have hc02 : c2 ^ ((0 : ℝ) / 2) * c2 ^ ((2 : ℝ) / 2) = c2 := by rw [← Real.rpow_add hc]; norm_num
  have hc22 : c2 ^ ((2 : ℝ) / 2) * c2 ^ ((2 : ℝ) / 2) = c2 ^ 2 := by
    rw [← Real.rpow_add hc]; norm_num
  have hc13 : c2 ^ ((1 : ℝ) / 2) * c2 ^ ((3 : ℝ) / 2) = c2 ^ 2 := by
    rw [← Real.rpow_add hc]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sq, sq]; exact (abs_mul_sub_mul_le hm1 hm1 hd1 hd1).trans_eq (by
      calc _ = (c2 ^ ((1 : ℝ) / 2) * c2 ^ ((1 : ℝ) / 2)) * E := by dsimp only [E]; ring
        _ = c2 * E := by rw [hc11])
  · exact (abs_mul_sub_mul_le hm0 hm2 hd0 hd2).trans_eq (by
      calc _ = (c2 ^ ((0 : ℝ) / 2) * c2 ^ ((2 : ℝ) / 2)) * E := by dsimp only [E]; ring
        _ = c2 * E := by rw [hc02])
  · rw [sq, sq]; exact (abs_mul_sub_mul_le hm2 hm2 hd2 hd2).trans_eq (by
      calc _ = (c2 ^ ((2 : ℝ) / 2) * c2 ^ ((2 : ℝ) / 2)) * E := by dsimp only [E]; ring
        _ = c2 ^ 2 * E := by rw [hc22])
  · exact (abs_mul_sub_mul_le hm1 hm3 hd1 hd3).trans_eq (by
      calc _ = (c2 ^ ((1 : ℝ) / 2) * c2 ^ ((3 : ℝ) / 2)) * E := by dsimp only [E]; ring
        _ = c2 ^ 2 * E := by rw [hc13])

private lemma hessian_combine_bound {c2 τ E : ℝ} (hc : 0 < c2) (a1 a2 a3 a4 b1 b2 b3 b4 : ℝ)
    (h1 : |a1 - b1| ≤ c2 * E) (h2 : |a2 - b2| ≤ c2 * E)
    (h3 : |a3 - b3| ≤ c2 ^ 2 * E) (h4 : |a4 - b4| ≤ c2 ^ 2 * E) :
    |2 * (a1 + a2 + τ ^ 2 * c2⁻¹ * (a3 + a4)) -
      2 * (b1 + b2 + τ ^ 2 * c2⁻¹ * (b3 + b4))| ≤ 4 * (1 + τ ^ 2) * c2 * E := by
  rw [show 2 * (a1 + a2 + τ ^ 2 * c2⁻¹ * (a3 + a4)) -
      2 * (b1 + b2 + τ ^ 2 * c2⁻¹ * (b3 + b4)) =
      2 * ((a1 - b1) + (a2 - b2) + τ ^ 2 * c2⁻¹ * ((a3 - b3) + (a4 - b4))) from by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcoeff : 0 ≤ τ ^ 2 * c2⁻¹ := mul_nonneg (sq_nonneg τ) (inv_nonneg.mpr (le_of_lt hc))
  have h12 := abs_add_le (a1 - b1) (a2 - b2)
  have h34 := abs_add_le (a3 - b3) (a4 - b4)
  have htot := abs_add_le ((a1 - b1) + (a2 - b2)) (τ ^ 2 * c2⁻¹ * ((a3 - b3) + (a4 - b4)))
  rw [abs_mul, abs_of_nonneg hcoeff] at htot
  have hinner : |(a1 - b1) + (a2 - b2) + τ ^ 2 * c2⁻¹ * ((a3 - b3) + (a4 - b4))| ≤
      2 * (1 + τ ^ 2) * c2 * E := by
    calc
      _ ≤ |a1 - b1| + |a2 - b2| + τ ^ 2 * c2⁻¹ * (|a3 - b3| + |a4 - b4|) := by
        linarith [mul_le_mul_of_nonneg_left h34 hcoeff]
      _ ≤ c2 * E + c2 * E + τ ^ 2 * c2⁻¹ * (c2 ^ 2 * E + c2 ^ 2 * E) := by gcongr
      _ = 2 * (1 + τ ^ 2) * c2 * E := by field_simp [ne_of_gt hc]; ring
  linarith

/-- Lemma `lem:hessian` (two-sided bound on the second derivative of `f_0`):
`|f_0''(x) - G_{i₀}''(x - x_{i₀})| ≤ 2 |κ''(0)| W δ_min`. -/
theorem abs_iteratedDeriv_two_dualCertificateFn_sub_approxCertFn_le {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ2 : ContDiff ℝ 2 φ)
    (hκ : ContDiff ℝ 4 κ) (heven : ∀ x, κ (-x) = κ x) (hκ0 : κ 0 = 1)
    (hκ2 : iteratedDeriv 2 κ 0 < 0)
    {τ Δmin δmin B : ℝ} (hτ : 0 < τ) (hΔ : 0 ≤ Δmin)
    (hdec : IsKernelDecayBound κ Δmin δmin) (hδ : δmin < 1 / 2)
    (hB : ∀ m : ℕ, m ≤ 4 → ∀ y : ℝ, |normKernel κ m y| ≤ B)
    {I : Finset ι} {xGrid : ι → ℝ}
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Δmin ≤ |xGrid i - xGrid j|)
    {w s : GroupSubspace (fun _ : ι ↦ 2) I}
    (hws : gramRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w = s)
    (i₀ : I) {x : ℝ} (hx : ∀ j : I, j ≠ i₀ → Δmin / 2 ≤ |x - xGrid j.1|) :
    |iteratedDeriv 2 (dualCertificateFn (srAtoms φ τ)
        (groupOpRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w)) x -
      iteratedDeriv 2 (approxCertFn κ τ (s i₀ 0) (s i₀ 1)) (x - xGrid i₀.1)| ≤
      2 * |iteratedDeriv 2 κ 0| *
        hessianErrConst τ δmin B (‖(fun j : I ↦ s j 0)‖ + τ⁻¹ * ‖(fun j : I ↦ s j 1)‖) *
        δmin := by
  have hκ2c : ContDiff ℝ 2 κ := hκ.of_le (by decide)
  have hκ3 : ContDiff ℝ 3 κ := hκ.of_le (by decide)
  have hc : 0 < |iteratedDeriv 2 κ 0| := abs_pos.mpr (ne_of_lt hκ2)
  have h1m2δ : 0 < 1 - 2 * δmin := by linarith
  obtain ⟨_, hbounds⟩ := gramRestrict_srAtoms_bijective_and_bounds hφ hφ2 hκ2c heven hκ0 hκ2
    hτ hΔ hdec hδ hsep
  obtain ⟨hu, hv⟩ := hbounds w s hws
  set u : I → ℝ := fun j ↦ w j 0; set v : I → ℝ := fun j ↦ w j 1
  set sa : I → ℝ := fun j ↦ s j 0; set sb : I → ℝ := fun j ↦ s j 1
  set Cs := ‖sa‖ + τ⁻¹ * ‖sb‖; set pδ := (δmin / (1 - 2 * δmin)) * Cs
  set c2 := |iteratedDeriv 2 κ 0|
  set η := etaFn κ τ xGrid u v; set g := approxAtomFn κ τ (sa i₀) (sb i₀)
  set y := x - xGrid i₀.1
  have hη3 : ContDiff ℝ 3 η := contDiff_etaFn hκ τ xGrid u v
  have hg3 : ContDiff ℝ 3 g := by
    rw [show g = fun t ↦ sa i₀ * κ t - sb i₀ * τ⁻¹ * normKernel κ 1 t from
      funext (approxAtomFn_def κ τ (sa i₀) (sb i₀))]
    exact (contDiff_const.mul hκ3).sub (contDiff_const.mul (contDiff_normKernel (m := 3) hκ))
  rw [show dualCertificateFn (srAtoms φ τ)
      (groupOpRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w) =
      fun t ↦ η t ^ 2 + τ ^ 2 * c2⁻¹ * deriv η t ^ 2 from
      funext (dualCertificateFn_eq_etaFn hφ hφ2 hκ2c hκ2 xGrid τ I w),
    show approxCertFn κ τ (sa i₀) (sb i₀) = fun t ↦ g t ^ 2 + τ ^ 2 * c2⁻¹ * deriv g t ^ 2 from
      funext (approxCertFn_def κ τ (sa i₀) (sb i₀)),
    iteratedDeriv_two_quad_cert hη3 (τ ^ 2 * c2⁻¹) x,
    iteratedDeriv_two_quad_cert hg3 (τ ^ 2 * c2⁻¹) y]
  have hdiff : ∀ k : ℕ, k ≤ 3 →
      |iteratedDeriv k η x - iteratedDeriv k g y| ≤ (2 * B + 1) * c2 ^ ((k : ℝ) / 2) * pδ :=
    fun k hk ↦ by
      simpa [pδ, mul_assoc, mul_left_comm, mul_comm] using
        etaFn_approx_deriv hκ hκ2 hτ hΔ hdec hδ hB hsep hu hv i₀ hx hk
  have hg_bd : ∀ k : ℕ, k ≤ 3 → |iteratedDeriv k g y| ≤ B * c2 ^ ((k : ℝ) / 2) * Cs :=
    fun k hk ↦ abs_iteratedDeriv_approxAtomFn_le hκ hκ2 hτ hB sa sb i₀ hk y
  have hd0 := hdiff 0 (by decide); have hd1 := hdiff 1 (by decide)
  have hd2 := hdiff 2 (by decide); have hd3 := hdiff 3 (by decide)
  have hm0 := hg_bd 0 (by decide); have hm1 := hg_bd 1 (by decide)
  have hm2 := hg_bd 2 (by decide); have hm3 := hg_bd 3 (by decide)
  simp only [iteratedDeriv_zero, iteratedDeriv_one, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at hd0 hd1 hd2 hd3 hm0 hm1 hm2 hm3
  obtain ⟨hT1, hT2, hT3, hT4⟩ := hessian_quad_terms_bound hc η g x y
    hd0 hd1 hd2 hd3 hm0 hm1 hm2 hm3
  have hcomb := hessian_combine_bound (τ := τ) hc
    (deriv η x ^ 2) (η x * iteratedDeriv 2 η x)
    (iteratedDeriv 2 η x ^ 2) (deriv η x * iteratedDeriv 3 η x)
    (deriv g y ^ 2) (g y * iteratedDeriv 2 g y)
    (iteratedDeriv 2 g y ^ 2) (deriv g y * iteratedDeriv 3 g y) hT1 hT2 hT3 hT4
  have hrhs : 4 * (1 + τ ^ 2) * c2 *
      ((2 * B + 1) ^ 2 * pδ ^ 2 + 2 * B * Cs * (2 * B + 1) * pδ) =
      2 * c2 * hessianErrConst τ δmin B Cs * δmin := by
    rw [hessianErrConst_def]; dsimp only [pδ]; field_simp [ne_of_gt h1m2δ]; ring
  exact hcomb.trans_eq hrhs

/-- Lemma `lem:hessian` (one-sided upper bound):
`f_0''(x) ≤ G_{i₀}''(x - x_{i₀}) + 2 |κ''(0)| W δ_min`. -/
theorem iteratedDeriv_two_dualCertificateFn_le {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ2 : ContDiff ℝ 2 φ)
    (hκ : ContDiff ℝ 4 κ) (heven : ∀ x, κ (-x) = κ x) (hκ0 : κ 0 = 1)
    (hκ2 : iteratedDeriv 2 κ 0 < 0)
    {τ Δmin δmin B : ℝ} (hτ : 0 < τ) (hΔ : 0 ≤ Δmin)
    (hdec : IsKernelDecayBound κ Δmin δmin) (hδ : δmin < 1 / 2)
    (hB : ∀ m : ℕ, m ≤ 4 → ∀ y : ℝ, |normKernel κ m y| ≤ B)
    {I : Finset ι} {xGrid : ι → ℝ}
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Δmin ≤ |xGrid i - xGrid j|)
    {w s : GroupSubspace (fun _ : ι ↦ 2) I}
    (hws : gramRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w = s)
    (i₀ : I) {x : ℝ} (hx : ∀ j : I, j ≠ i₀ → Δmin / 2 ≤ |x - xGrid j.1|) :
    iteratedDeriv 2 (dualCertificateFn (srAtoms φ τ)
        (groupOpRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w)) x ≤
      iteratedDeriv 2 (approxCertFn κ τ (s i₀ 0) (s i₀ 1)) (x - xGrid i₀.1) +
        2 * |iteratedDeriv 2 κ 0| *
          hessianErrConst τ δmin B (‖(fun j : I ↦ s j 0)‖ + τ⁻¹ * ‖(fun j : I ↦ s j 1)‖) *
          δmin := by
  have h := abs_iteratedDeriv_two_dualCertificateFn_sub_approxCertFn_le hφ hφ2 hκ heven hκ0 hκ2
    hτ hΔ hdec hδ hB hsep hws i₀ hx
  linarith [(abs_le.mp h).2]

/-- Quantitative certificate approximation bound near cluster `i₀`:
`|f_0(x) - G_{i₀}(x - x_{i₀})| ≤ (1 + τ²) ((2 B + 1)² p_δ² + 2 B C_s (2 B + 1) p_δ)`. -/
theorem abs_dualCertificateFn_sub_approxCertFn_le {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ2 : ContDiff ℝ 2 φ)
    (hκ : ContDiff ℝ 4 κ) (heven : ∀ x, κ (-x) = κ x) (hκ0 : κ 0 = 1)
    (hκ2 : iteratedDeriv 2 κ 0 < 0)
    {τ Δmin δmin B : ℝ} (hτ : 0 < τ) (hΔ : 0 ≤ Δmin)
    (hdec : IsKernelDecayBound κ Δmin δmin) (hδ : δmin < 1 / 2)
    (hB : ∀ m : ℕ, m ≤ 4 → ∀ y : ℝ, |normKernel κ m y| ≤ B)
    {I : Finset ι} {xGrid : ι → ℝ}
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Δmin ≤ |xGrid i - xGrid j|)
    {w s : GroupSubspace (fun _ : ι ↦ 2) I}
    (hws : gramRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w = s)
    (i₀ : I) {x : ℝ} (hx : ∀ j : I, j ≠ i₀ → Δmin / 2 ≤ |x - xGrid j.1|) :
    let Cs := ‖(fun j : I ↦ s j 0)‖ + τ⁻¹ * ‖(fun j : I ↦ s j 1)‖
    let pδ := (δmin / (1 - 2 * δmin)) * Cs
    |dualCertificateFn (srAtoms φ τ)
        (groupOpRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w) x -
      approxCertFn κ τ (s i₀ 0) (s i₀ 1) (x - xGrid i₀.1)| ≤
      (1 + τ ^ 2) * ((2 * B + 1) ^ 2 * pδ ^ 2 + 2 * B * Cs * (2 * B + 1) * pδ) := by
  dsimp only
  have hc : 0 < |iteratedDeriv 2 κ 0| := abs_pos.mpr (ne_of_lt hκ2)
  obtain ⟨_, hbounds⟩ := gramRestrict_srAtoms_bijective_and_bounds hφ hφ2 (hκ.of_le (by decide))
    heven hκ0 hκ2 hτ hΔ hdec hδ hsep
  obtain ⟨hu, hv⟩ := hbounds w s hws
  set u : I → ℝ := fun j ↦ w j 0; set v : I → ℝ := fun j ↦ w j 1
  set sa : I → ℝ := fun j ↦ s j 0; set sb : I → ℝ := fun j ↦ s j 1
  set Cs := ‖sa‖ + τ⁻¹ * ‖sb‖; set pδ := (δmin / (1 - 2 * δmin)) * Cs
  set c2 := |iteratedDeriv 2 κ 0|
  set η := etaFn κ τ xGrid u v; set g := approxAtomFn κ τ (sa i₀) (sb i₀)
  set y := x - xGrid i₀.1
  set E := (2 * B + 1) ^ 2 * pδ ^ 2 + 2 * B * Cs * (2 * B + 1) * pδ
  rw [dualCertificateFn_eq_etaFn hφ hφ2 (hκ.of_le (by decide)) hκ2 xGrid τ I w x,
    approxCertFn_def]
  have hd0 : |η x - g y| ≤ (2 * B + 1) * pδ := by
    simpa [η, g, y, pδ, Cs, mul_assoc, mul_left_comm, mul_comm] using
      etaFn_approx_deriv hκ hκ2 hτ hΔ hdec hδ hB hsep hu hv i₀ hx (k := 0) (by decide)
  have hd1 : |deriv η x - deriv g y| ≤ (2 * B + 1) * c2 ^ ((1 : ℝ) / 2) * pδ := by
    simpa [η, g, y, c2, pδ, Cs, mul_assoc, mul_left_comm, mul_comm] using
      etaFn_approx_deriv hκ hκ2 hτ hΔ hdec hδ hB hsep hu hv i₀ hx (k := 1) (by decide)
  have hm0 : |g y| ≤ B * Cs := by
    simpa [g, y, Cs] using abs_iteratedDeriv_approxAtomFn_le hκ hκ2 hτ hB sa sb i₀ (k := 0)
      (by decide) y
  have hm1 : |deriv g y| ≤ B * c2 ^ ((1 : ℝ) / 2) * Cs := by
    simpa [g, y, c2, Cs] using abs_iteratedDeriv_approxAtomFn_le hκ hκ2 hτ hB sa sb i₀ (k := 1)
      (by decide) y
  have hT0 : |η x ^ 2 - g y ^ 2| ≤ E := by
    rw [sq, sq]; exact (abs_mul_sub_mul_le hm0 hm0 hd0 hd0).trans_eq (by dsimp only [E]; ring)
  have hT1 : |deriv η x ^ 2 - deriv g y ^ 2| ≤ c2 * E := by
    have hc11 : c2 ^ ((1 : ℝ) / 2) * c2 ^ ((1 : ℝ) / 2) = c2 := by
      rw [← Real.rpow_add hc]; norm_num
    rw [sq, sq]
    calc
      _ ≤ _ := abs_mul_sub_mul_le hm1 hm1 hd1 hd1
      _ = (c2 ^ ((1 : ℝ) / 2) * c2 ^ ((1 : ℝ) / 2)) * E := by dsimp only [E]; ring
      _ = c2 * E := by rw [hc11]
  have hcoeff : 0 ≤ τ ^ 2 * c2⁻¹ := mul_nonneg (sq_nonneg τ) (inv_nonneg.mpr (le_of_lt hc))
  rw [show (η x ^ 2 + τ ^ 2 * c2⁻¹ * deriv η x ^ 2) -
      (g y ^ 2 + τ ^ 2 * c2⁻¹ * deriv g y ^ 2) =
      (η x ^ 2 - g y ^ 2) + τ ^ 2 * c2⁻¹ * (deriv η x ^ 2 - deriv g y ^ 2) from by ring]
  calc
    _ ≤ |η x ^ 2 - g y ^ 2| + |τ ^ 2 * c2⁻¹ * (deriv η x ^ 2 - deriv g y ^ 2)| := abs_add_le _ _
    _ = |η x ^ 2 - g y ^ 2| + τ ^ 2 * c2⁻¹ * |deriv η x ^ 2 - deriv g y ^ 2| := by
      rw [abs_mul, abs_of_nonneg hcoeff]
    _ ≤ E + τ ^ 2 * c2⁻¹ * (c2 * E) := by gcongr
    _ = (1 + τ ^ 2) * E := by field_simp [ne_of_gt hc]

/-- Lemma `lem:far` (cluster-far bound): if `|G_{i₀}(x - x_{i₀})| ≤ 1 - μ` and the separation
tail error satisfies `(1 + τ²) ((2 B + 1)² p_δ² + 2 B C_s (2 B + 1) p_δ) ≤ μ / 2`, then
`f_0(x) ≤ 1 - μ / 2`. -/
theorem dualCertificateFn_le_far {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ2 : ContDiff ℝ 2 φ)
    (hκ : ContDiff ℝ 4 κ) (heven : ∀ x, κ (-x) = κ x) (hκ0 : κ 0 = 1)
    (hκ2 : iteratedDeriv 2 κ 0 < 0)
    {τ Δmin δmin B μ : ℝ} (hτ : 0 < τ) (hΔ : 0 ≤ Δmin)
    (hdec : IsKernelDecayBound κ Δmin δmin) (hδ : δmin < 1 / 2)
    (hB : ∀ m : ℕ, m ≤ 4 → ∀ y : ℝ, |normKernel κ m y| ≤ B)
    {I : Finset ι} {xGrid : ι → ℝ}
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Δmin ≤ |xGrid i - xGrid j|)
    {w s : GroupSubspace (fun _ : ι ↦ 2) I}
    (hws : gramRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w = s)
    (i₀ : I) {x : ℝ} (hx : ∀ j : I, j ≠ i₀ → Δmin / 2 ≤ |x - xGrid j.1|)
    (hG : |approxCertFn κ τ (s i₀ 0) (s i₀ 1) (x - xGrid i₀.1)| ≤ 1 - μ)
    (herr :
      let Cs := ‖(fun j : I ↦ s j 0)‖ + τ⁻¹ * ‖(fun j : I ↦ s j 1)‖
      let pδ := (δmin / (1 - 2 * δmin)) * Cs
      (1 + τ ^ 2) * ((2 * B + 1) ^ 2 * pδ ^ 2 + 2 * B * Cs * (2 * B + 1) * pδ) ≤ μ / 2) :
    dualCertificateFn (srAtoms φ τ)
      (groupOpRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w) x ≤ 1 - μ / 2 := by
  have habs := abs_dualCertificateFn_sub_approxCertFn_le hφ hφ2 hκ heven hκ0 hκ2
    hτ hΔ hdec hδ hB hsep hws i₀ hx
  linarith [(abs_le.mp habs).2, (abs_le.mp hG).2]

/-- Global far-from-all-spikes bound: if `|x - x_j| ≥ Δmin / 2` for every `j ∈ I`, then
`f_0(x) ≤ (1 + τ²) ((δ_min / (1 - 2 δ_min)) C_s)²`. -/
theorem dualCertificateFn_le_of_forall_dist_ge {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ2 : ContDiff ℝ 2 φ)
    (hκ : ContDiff ℝ 2 κ) (heven : ∀ x, κ (-x) = κ x) (hκ0 : κ 0 = 1)
    (hκ2 : iteratedDeriv 2 κ 0 < 0)
    {τ Δmin δmin : ℝ} (hτ : 0 < τ) (hΔ : 0 ≤ Δmin)
    (hdec : IsKernelDecayBound κ Δmin δmin) (hδ : δmin < 1 / 2)
    {I : Finset ι} {xGrid : ι → ℝ}
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Δmin ≤ |xGrid i - xGrid j|)
    {w s : GroupSubspace (fun _ : ι ↦ 2) I}
    (hws : gramRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w = s)
    {x : ℝ} (hx : ∀ j : I, Δmin / 2 ≤ |x - xGrid j.1|) :
    let Cs := ‖(fun j : I ↦ s j 0)‖ + τ⁻¹ * ‖(fun j : I ↦ s j 1)‖
    dualCertificateFn (srAtoms φ τ)
      (groupOpRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w) x ≤
      (1 + τ ^ 2) * ((δmin / (1 - 2 * δmin)) * Cs) ^ 2 := by
  dsimp only
  have hdec' := (isKernelDecayBound_iff κ Δmin δmin).mp hdec
  have hc : 0 < |iteratedDeriv 2 κ 0| := abs_pos.mpr (ne_of_lt hκ2)
  have hδ0 : 0 ≤ δmin := hdec'.1
  obtain ⟨_, hbounds⟩ := gramRestrict_srAtoms_bijective_and_bounds hφ hφ2 hκ heven hκ0 hκ2
    hτ hΔ hdec hδ hsep
  obtain ⟨hu, hv⟩ := hbounds w s hws
  set u : I → ℝ := fun j ↦ w j 0; set v : I → ℝ := fun j ↦ w j 1
  set Cs := ‖(fun j : I ↦ s j 0)‖ + τ⁻¹ * ‖(fun j : I ↦ s j 1)‖
  set pδ := (δmin / (1 - 2 * δmin)) * Cs
  have huv := norm_u_add_tau_norm_v_le hτ hδ0 hδ hu hv
  have hpδ_bd : (‖u‖ + τ * ‖v‖) * δmin ≤ pδ := by
    calc
      _ ≤ ((1 / (1 - 2 * δmin)) * Cs) * δmin := mul_le_mul_of_nonneg_right huv hδ0
      _ = pδ := by dsimp only [pδ]; ring
  rw [dualCertificateFn_eq_etaFn hφ hφ2 hκ hκ2 xGrid τ I w x]
  have hη0 : |etaFn κ τ xGrid u v x| ≤ pδ := by
    have h := tail_sum_bound hdec hΔ hτ hsep (u := u) (v := v) (k := 0) (by decide)
      (S := Finset.univ) (x := x) (fun j _ ↦ hx j)
    rw [show etaFn κ τ xGrid u v x = ∑ j : I, (u j * normKernel κ 0 (x - xGrid j.1) -
      τ * v j * normKernel κ 1 (x - xGrid j.1)) from by
      rw [etaFn_def]; refine Finset.sum_congr rfl (fun j _ ↦ by simp [normKernel_zero])]
    exact h.trans hpδ_bd
  have hη1 : |deriv (etaFn κ τ xGrid u v) x| ≤ |iteratedDeriv 2 κ 0| ^ ((1 : ℝ) / 2) * pδ := by
    have h1 := iteratedDeriv_etaFn hκ hκ2 τ xGrid u v x (k := 1)
    rw [iteratedDeriv_one] at h1
    rw [h1, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hc _)]
    have h2 := tail_sum_bound hdec hΔ hτ hsep (u := u) (v := v) (k := 1) (by decide)
      (S := Finset.univ) (x := x) (fun j _ ↦ hx j)
    simpa [Nat.cast_one] using
      mul_le_mul_of_nonneg_left (h2.trans hpδ_bd) (Real.rpow_nonneg (le_of_lt hc) _)
  have hsq0 : etaFn κ τ xGrid u v x ^ 2 ≤ pδ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hη0 2
  have hsq1 : deriv (etaFn κ τ xGrid u v) x ^ 2 ≤ |iteratedDeriv 2 κ 0| * pδ ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hη1 2
    rw [sq_abs, mul_pow] at h
    have hhalf : (|iteratedDeriv 2 κ 0| ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = |iteratedDeriv 2 κ 0| := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hc)]; norm_num
    rwa [hhalf] at h
  calc
    etaFn κ τ xGrid u v x ^ 2 +
        τ ^ 2 * |iteratedDeriv 2 κ 0|⁻¹ * deriv (etaFn κ τ xGrid u v) x ^ 2
        ≤ pδ ^ 2 + τ ^ 2 * |iteratedDeriv 2 κ 0|⁻¹ * (|iteratedDeriv 2 κ 0| * pδ ^ 2) := by
      gcongr
    _ = (1 + τ ^ 2) * pδ ^ 2 := by field_simp [ne_of_gt hc]

end PreCertificateAndAppendixBounds

end

end Papers.arxiv_2311_09928
