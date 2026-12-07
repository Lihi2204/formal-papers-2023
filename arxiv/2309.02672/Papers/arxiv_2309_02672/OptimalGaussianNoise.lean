module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanshen Xiao, Jun Wan, Srinivas Devadas,
   "Geometry of Sensitivity: Twice Sampling and Hybrid Clipping in Differential Privacy with
   Optimal Gaussian Noise and Application to Deep Learning", arXiv:2309.02672 (v2),
   https://arxiv.org/abs/2309.02672v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Perm.Fin

/-!
# Sensitivity Geometry and Optimal Gaussian Noise

This module formalizes Section 4 (Theorems 4.3, 4.5, Corollary 4.4) and Appendices B and C of
*Geometry of Sensitivity: Twice Sampling and Hybrid Clipping in Differential Privacy with Optimal
Gaussian Noise and Application to Deep Learning* (`arXiv:2309.02672v2`) under standard Lean axioms.
Theorem 4.6 (hybrid subspace clipping, Appendix D) is formalized in
`Papers.arxiv_2309_02672.HybridClippingNoise`.

Given a deterministic query processing function with sensitivity set $\mathsf{S} \subseteq
\mathbb{R}^d$, adding multivariate Gaussian noise
$\bm{e} \sim \mathcal{N}(\bm{0}, U \mathrm{Diag}(\sigma_1^2, \dots, \sigma_d^2) U^T)$ achieves
$(\alpha, \varepsilon)$-Rényi differential privacy (RDP) if and only if
$\frac{\alpha}{2} \mathcal{L}(U, \bm{\sigma}, \mathsf{S}) \le \varepsilon$, where
$\mathcal{L}(U, \bm{\sigma}, \mathsf{S}) =
\sup_{\bm{s} \in \mathsf{S}} \sum_{i=1}^d (\langle \bm{s}, \bm{u}_i \rangle / \sigma_i)^2$.
Minimizing $\mathbb{E}[\|\bm{e}\|_2^2] = \sum_{i=1}^d \sigma_i^2$ under the
$(\alpha, \varepsilon)$-RDP constraint reduces by homogeneity to the min-max problem
$\inf_{U, \bm{\sigma}} \mathcal{L}(U, \bm{\sigma}, \mathsf{S})$ subject to
$\sum_{i=1}^d \sigma_i^2 = 1$.

## Main declarations

- `Papers.arxiv_2309_02672.gaussianPointLoss` and `Papers.arxiv_2309_02672.gaussianSetLoss`:
  pointwise and worst-case Gaussian privacy loss objectives $\mathcal{L}(U, \bm{\sigma}, \bm{s})$
  and $\mathcal{L}(U, \bm{\sigma}, \mathsf{S})$.
- `Papers.arxiv_2309_02672.signPermTransform`, `Papers.arxiv_2309_02672.IsSignInvariant`, and
  `Papers.arxiv_2309_02672.IsPermInvariant`: coordinate sign-flip and permutation symmetry
  actions and invariance predicates on $\mathbb{R}^d$.
- `Papers.arxiv_2309_02672.le_gaussianSetLoss_of_sign_perm_invariant` and
  `Papers.arxiv_2309_02672.gaussianSetLoss_isotropic_eq`: optimality of isotropic Gaussian noise
  $\sigma_1 = \dots = \sigma_d = 1 / \sqrt{d}$ and unitary-basis invariance for sign- and
  permutation-invariant sensitivity sets.
- `Papers.arxiv_2309_02672.lpQuasiNorm`, `Papers.arxiv_2309_02672.lpMixtureSet`, and
  `Papers.arxiv_2309_02672.optimal_gaussian_variance_lpMixtureSet`: mixture $\ell_p$-clipping
  sensitivity sets and optimality of isotropic Gaussian noise scaled by the worst-case
  $\ell_2$-radius.
- `Papers.arxiv_2309_02672.mem_doublyStochastic_inner_sq`,
  `Papers.arxiv_2309_02672.sum_concave_mul_ge_of_doublyStochastic`, and
  `Papers.arxiv_2309_02672.sum_abs_le_sum_sqrt_mul_of_doublyStochastic`: concave majorization
  inequality $\sum_{i=1}^d f(\sum_{j=1}^d a_j M_{ij}) \ge \sum_{i=1}^d f(a_i)$ for matrices
  $M \in \mathrm{doublyStochastic}\;\mathbb{R}\;(\mathrm{Fin}\;d)$.
- `Papers.arxiv_2309_02672.hypercubeSet`,
  `Papers.arxiv_2309_02672.sq_sum_le_gaussianSetLoss_hypercubeSet`,
  `Papers.arxiv_2309_02672.gaussianSetLoss_hypercubeSet_optimal`, and
  `Papers.arxiv_2309_02672.optimal_gaussian_variance_hypercubeSet`: hypercube sensitivity sets
  and optimal directional Gaussian noise $\sigma_l \propto \sqrt{V_l}$.

## Source correspondence

- Equations: `gaussianPointLoss`,
  `gaussianSetLoss`, `gaussianPointLoss_smul_sigma`, `gaussianSetLoss_smul_sigma`.
- Definitions:
  `IsSignInvariant`, `IsPermInvariant`.
- Equations and
  Theorem: `signPermTransform`, `sum_signTransform_inner_sq`,
  `sigma_ne_zero_of_sign_perm_invariant_of_ne_zero`, `le_gaussianSetLoss_of_sign_perm_invariant`,
  `mul_sSup_norm_sq_le_gaussianSetLoss`, `gaussianSetLoss_isotropic_eq`.
- Corollary: `lpMixtureSet`, `sSup_norm_sq_lpMixtureSet_pos`,
  `optimal_gaussian_variance_lpMixtureSet`.
- Lemma: `mem_doublyStochastic_inner_sq`,
  `sum_concave_mul_ge_of_doublyStochastic`, `sum_abs_le_sum_sqrt_mul_of_doublyStochastic`.
- Equation and Theorem: `hypercubeSet`,
  `mem_hypercubeSet_iff_exists_repr`, `sq_sum_le_gaussianSetLoss_hypercubeSet`,
  `gaussianSetLoss_hypercubeSet_optimal`, `optimal_gaussian_variance_hypercubeSet`.
-/

public section

open scoped RealInnerProductSpace BigOperators Pointwise

namespace Papers.arxiv_2309_02672

/-! ### Section 1: Gaussian Privacy Loss Objective -/

/-- Pointwise Gaussian privacy loss $\mathcal{L}(U, \bm{\sigma}, \bm{s}) =
\sum_{i=1}^d (\langle \bm{s}, \bm{u}_i \rangle / \sigma_i)^2$ for an orthonormal basis $U$ of
$\mathbb{R}^d$, coordinate standard deviations $\bm{\sigma}$, and sensitivity vector $\bm{s}$. -/
noncomputable def gaussianPointLoss {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i : Fin d, (⟪s, U i⟫ / σ i) ^ 2
theorem gaussianPointLoss_def {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    gaussianPointLoss U σ s = ∑ i : Fin d, (⟪s, U i⟫ / σ i) ^ 2 := by rfl

/-- Worst-case Gaussian privacy loss
$\mathcal{L}(U, \bm{\sigma}, \mathsf{S}) =
\sup_{\bm{s} \in \mathsf{S}} \mathcal{L}(U, \bm{\sigma}, \bm{s})$ over $\mathsf{S} \subseteq
\mathbb{R}^d$. -/
noncomputable def gaussianSetLoss {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : ℝ := sSup (gaussianPointLoss U σ '' S)
theorem gaussianSetLoss_def {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    gaussianSetLoss U σ S = sSup (gaussianPointLoss U σ '' S) := by rfl
@[simp, grind =]
theorem gaussianPointLoss_zero {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ) :
    gaussianPointLoss U σ 0 = 0 := by simp [gaussianPointLoss]
@[simp, grind =]
theorem gaussianPointLoss_neg {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    gaussianPointLoss U σ (-s) = gaussianPointLoss U σ s := by simp [gaussianPointLoss, neg_div]
theorem gaussianPointLoss_smul {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    (c : ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    gaussianPointLoss U σ (c • s) = c ^ 2 * gaussianPointLoss U σ s := by
  unfold gaussianPointLoss; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left]; ring
theorem gaussianPointLoss_nonneg {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) : 0 ≤ gaussianPointLoss U σ s :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Uniform quadratic upper bound on the pointwise Gaussian privacy loss in terms of
$\|\bm{s}\|_2^2$. -/
theorem gaussianPointLoss_le_sum_inv_sq_mul_norm_sq {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    gaussianPointLoss U σ s ≤ (∑ i : Fin d, 1 / (σ i) ^ 2) * ‖s‖ ^ 2 := by
  unfold gaussianPointLoss; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have h_cs : |⟪s, U i⟫| ≤ ‖s‖ * ‖U i‖ := abs_real_inner_le_norm s (U i)
  rw [U.orthonormal.1 i, mul_one] at h_cs
  have h_sq : ⟪s, U i⟫ ^ 2 ≤ ‖s‖ ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq' (by linarith [norm_nonneg s, abs_nonneg ⟪s, U i⟫]) h_cs
  rw [div_pow, div_eq_mul_inv, one_div, mul_comm ((σ i ^ 2)⁻¹)]
  exact mul_le_mul_of_nonneg_right h_sq (inv_nonneg.mpr (sq_nonneg (σ i)))

/-- The image of a bounded sensitivity set under `gaussianPointLoss` is bounded above. -/
theorem bddAbove_image_gaussianPointLoss_of_isBounded {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S) :
    BddAbove (gaussianPointLoss U σ '' S) := by
  rcases hS.subset_closedBall 0 with ⟨R, hR⟩
  refine ⟨(∑ i : Fin d, 1 / (σ i) ^ 2) * (max R 0) ^ 2, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have h1 : ‖s‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hs
  have hs_sq : ‖s‖ ^ 2 ≤ (max R 0) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg s, le_max_right R 0]) (h1.trans (le_max_left R 0))
  have h_coeff : 0 ≤ ∑ i : Fin d, 1 / (σ i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ one_div_nonneg.mpr (sq_nonneg (σ i))
  exact (gaussianPointLoss_le_sum_inv_sq_mul_norm_sq U σ s).trans
    (mul_le_mul_of_nonneg_left hs_sq h_coeff)

/-- The image of a bounded sensitivity set under `s ↦ ‖s‖ ^ 2` is bounded above. -/
theorem bddAbove_image_norm_sq_of_isBounded {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S) :
    BddAbove ((fun s ↦ ‖s‖ ^ 2) '' S) := by
  rcases hS.subset_closedBall 0 with ⟨R, hR⟩
  refine ⟨(max R 0) ^ 2, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have h1 : ‖s‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hs
  exact sq_le_sq' (by linarith [norm_nonneg s, le_max_right R 0]) (h1.trans (le_max_left R 0))

/-- Every element of a bounded sensitivity set has pointwise loss at most the set loss. -/
theorem le_gaussianSetLoss_of_mem {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S)
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ∈ S) : gaussianPointLoss U σ s ≤ gaussianSetLoss U σ S :=
  le_csSup (bddAbove_image_gaussianPointLoss_of_isBounded U σ hS) ⟨s, hs, rfl⟩

/-- For a nonempty bounded sensitivity set, the worst-case Gaussian privacy loss is nonnegative. -/
theorem gaussianSetLoss_nonneg {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hne : S.Nonempty) (hS : Bornology.IsBounded S) :
    0 ≤ gaussianSetLoss U σ S := by
  rcases hne with ⟨s, hs⟩
  exact (gaussianPointLoss_nonneg U σ s).trans (le_gaussianSetLoss_of_mem U σ hS hs)

/-- Characterization of upper bounds on the worst-case Gaussian privacy loss over a nonempty
bounded sensitivity set. -/
theorem gaussianSetLoss_le_iff {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hne : S.Nonempty) (hS : Bornology.IsBounded S) {c : ℝ} :
    gaussianSetLoss U σ S ≤ c ↔ ∀ s ∈ S, gaussianPointLoss U σ s ≤ c := by
  rw [gaussianSetLoss, csSup_le_iff (bddAbove_image_gaussianPointLoss_of_isBounded U σ hS)
    (hne.image _)]
  simp

/-- Scaling all coordinate standard deviations by $c$ scales the pointwise privacy loss by
$c^{-2}$. -/
theorem gaussianPointLoss_smul_sigma {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    (c : ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    gaussianPointLoss U (fun i ↦ c * σ i) s = (c ^ 2)⁻¹ * gaussianPointLoss U σ s := by
  unfold gaussianPointLoss; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Scaling all coordinate standard deviations by $c$ scales the worst-case privacy loss by
$c^{-2}$. -/
theorem gaussianSetLoss_smul_sigma {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    (c : ℝ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    gaussianSetLoss U (fun i ↦ c * σ i) S = (c ^ 2)⁻¹ * gaussianSetLoss U σ S := by
  unfold gaussianSetLoss
  have h_img : gaussianPointLoss U (fun i ↦ c * σ i) '' S =
      (c ^ 2)⁻¹ • (gaussianPointLoss U σ '' S) := by
    ext y; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, exists_exists_and_eq_and,
      gaussianPointLoss_smul_sigma]
  rw [h_img, Real.sSup_smul_of_nonneg (inv_nonneg.mpr (sq_nonneg c)), smul_eq_mul]

/-- Parseval identity for isotropic Gaussian noise: when $\sigma_i = \sigma_0$ for all $i$,
$\mathcal{L}(U, \bm{\sigma}, \bm{s}) = \|\bm{s}\|_2^2 / \sigma_0^2$ for every orthonormal basis
$U$. -/
theorem gaussianPointLoss_const {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ₀ : ℝ)
    (s : EuclideanSpace ℝ (Fin d)) : gaussianPointLoss U (fun _ ↦ σ₀) s = ‖s‖ ^ 2 / σ₀ ^ 2 := by
  unfold gaussianPointLoss
  have h_sum : ∑ i : Fin d, (⟪s, U i⟫ / σ₀) ^ 2 = (∑ i : Fin d, ⟪s, U i⟫ ^ 2) / σ₀ ^ 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ div_pow _ _ _
  rw [h_sum]; congr 1
  have h_parseval := U.sum_inner_mul_inner s s
  simpa [sq, real_inner_comm s, real_inner_self_eq_norm_sq] using h_parseval

/-- Under isotropic Gaussian noise $\sigma_i = \sigma_0$, the worst-case privacy loss over
$\mathsf{S}$ equals $\sigma_0^{-2} \sup_{\bm{s} \in \mathsf{S}} \|\bm{s}\|_2^2$, independent of
$U$. -/
theorem gaussianSetLoss_const {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ₀ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    gaussianSetLoss U (fun _ ↦ σ₀) S = (σ₀ ^ 2)⁻¹ * sSup ((fun s ↦ ‖s‖ ^ 2) '' S) := by
  unfold gaussianSetLoss
  have h_img : gaussianPointLoss U (fun _ ↦ σ₀) '' S = (σ₀ ^ 2)⁻¹ • ((fun s ↦ ‖s‖ ^ 2) '' S) := by
    ext y; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, exists_exists_and_eq_and,
      gaussianPointLoss_const U σ₀, div_eq_inv_mul]
  rw [h_img, Real.sSup_smul_of_nonneg (inv_nonneg.mpr (sq_nonneg σ₀)), smul_eq_mul]

/-- Under unit-trace isotropic Gaussian noise $\sigma_i = 1 / \sqrt{d}$ ($d > 0$), the pointwise
privacy loss is $d \|\bm{s}\|_2^2$ for every orthonormal basis $U$. -/
theorem gaussianPointLoss_isotropic {d : ℕ} (hd : 0 < d)
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (s : EuclideanSpace ℝ (Fin d)) :
    gaussianPointLoss U (fun _ ↦ 1 / Real.sqrt (d : ℝ)) s = (d : ℝ) * ‖s‖ ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [gaussianPointLoss_const U (1 / Real.sqrt (d : ℝ)) s, div_pow, one_pow,
    div_div_eq_mul_div, div_one, Real.sq_sqrt (le_of_lt hd_pos), mul_comm]

/-- Homogeneity reduction from unit-trace privacy-loss lower bounds to total-variance lower bounds
under an $(\alpha, \varepsilon)$-RDP constraint
$\frac{\alpha}{2} \mathcal{L}(W, \bm{\sigma}, \mathsf{S}) \le \varepsilon$, allowing singular
$\bm{\sigma}$ whose zero-variance directions are orthogonal to $\mathsf{S}$. -/
theorem variance_ge_of_unit_trace_lower_bound {d : ℕ}
    (W : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {S : Set (EuclideanSpace ℝ (Fin d))} {L α ε : ℝ}
    (hL : ∀ σ_u : Fin d → ℝ,
      (∀ s ∈ S, ∀ i : Fin d, σ_u i = 0 → ⟪s, W i⟫ = 0) →
      (∑ i : Fin d, (σ_u i) ^ 2 = 1) → L ≤ gaussianSetLoss W σ_u S)
    (hL_zero : (∀ s ∈ S, s = 0) → L ≤ 0) (hα : 1 < α) (hε : 0 < ε)
    {σ : Fin d → ℝ} (hσ : ∀ s ∈ S, ∀ i : Fin d, σ i = 0 → ⟪s, W i⟫ = 0)
    (h_rdp : (α / 2) * gaussianSetLoss W σ S ≤ ε) :
    (Real.sqrt (α / (2 * ε))) ^ 2 * L ≤ ∑ i : Fin d, (σ i) ^ 2 := by
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  rw [Real.sq_sqrt (div_nonneg (le_of_lt hα_pos) (by linarith))]
  have h_sum_nn : 0 ≤ ∑ i : Fin d, (σ i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (σ i)
  rcases h_sum_nn.lt_or_eq with h_sum_pos | h_sum_zero
  · let τ : ℝ := Real.sqrt (∑ i : Fin d, (σ i) ^ 2)
    have hτ_ne : τ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h_sum_pos)
    have hτ_sq : τ ^ 2 = ∑ i : Fin d, (σ i) ^ 2 := Real.sq_sqrt (le_of_lt h_sum_pos)
    let σ_u : Fin d → ℝ := fun i ↦ σ i / τ
    have h_u_orth : ∀ s ∈ S, ∀ i : Fin d, σ_u i = 0 → ⟪s, W i⟫ = 0 := fun s hs i hi ↦
      hσ s hs i ((div_eq_zero_iff.mp hi).resolve_right hτ_ne)
    have h_u_sum : ∑ i : Fin d, (σ_u i) ^ 2 = 1 := by
      simp only [σ_u, div_pow]; rw [← Finset.sum_div, hτ_sq, div_self (ne_of_gt h_sum_pos)]
    have h_scale : σ = fun i ↦ τ * σ_u i := by ext i; exact (mul_div_cancel₀ (σ i) hτ_ne).symm
    have h_loss_scale : gaussianSetLoss W σ S = (τ ^ 2)⁻¹ * gaussianSetLoss W σ_u S := by
      conv_lhs => rw [h_scale]
      exact gaussianSetLoss_smul_sigma W σ_u τ S
    rw [h_loss_scale] at h_rdp
    have h1 : (α / 2) * ((τ ^ 2)⁻¹ * L) ≤ ε := (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hL σ_u h_u_orth h_u_sum) (inv_nonneg.mpr (sq_nonneg τ)))
        (by linarith)).trans h_rdp
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg τ)
    have h_lhs : (α / 2) * ((τ ^ 2)⁻¹ * L) * τ ^ 2 = (α / 2) * L := by
      have hτ2_ne : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ_ne
      calc (α / 2) * ((τ ^ 2)⁻¹ * L) * τ ^ 2
        _ = (α / 2) * L * ((τ ^ 2)⁻¹ * τ ^ 2) := by ring
        _ = (α / 2) * L := by rw [inv_mul_cancel₀ hτ2_ne, mul_one]
    rw [h_lhs] at h2
    have h_eq : (α / (2 * ε)) * L = ((α / 2) * L) / ε := by ring
    rw [← hτ_sq, h_eq, div_le_iff₀ hε]; linarith
  · have hσ_zero : ∀ i : Fin d, σ i = 0 := fun i ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (σ j)).mp
        h_sum_zero.symm i (Finset.mem_univ i))
    have hS_zero : ∀ s ∈ S, s = 0 := fun s hs ↦ by
      have h_norm_sq : ‖s‖ ^ 2 = 0 := by
        have hp := W.sum_inner_mul_inner s s
        have h1 : ‖s‖ ^ 2 = ∑ i : Fin d, ⟪s, W i⟫ ^ 2 := by
          simpa [sq, real_inner_comm s, real_inner_self_eq_norm_sq] using hp.symm
        rw [h1]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [hσ s hs i (hσ_zero i), zero_pow two_ne_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h_norm_sq)
    rw [← h_sum_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (le_of_lt hα_pos) (by linarith))
      (hL_zero hS_zero)

/-! ### Section 2: Sign and Permutation Symmetry & Isotropic Optimality -/

/-- Combined sign-flip and coordinate-permutation transformation
$t(\bm{s}, \bm{z}, \pi) = (z_1 s_{\pi(1)}, \dots, z_d s_{\pi(d)})$ on $\mathbb{R}^d$. -/
def signPermTransform {d : ℕ} (z : Fin d → Bool) (π : Equiv.Perm (Fin d))
    (s : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ (if z j then (1 : ℝ) else -1) * s (π j))
theorem signPermTransform_def {d : ℕ} (z : Fin d → Bool) (π : Equiv.Perm (Fin d))
    (s : EuclideanSpace ℝ (Fin d)) : signPermTransform z π s =
      WithLp.toLp 2 (fun j : Fin d ↦ (if z j then (1 : ℝ) else -1) * s (π j)) := by rfl
@[simp, grind =]
theorem signPermTransform_apply {d : ℕ} (z : Fin d → Bool) (π : Equiv.Perm (Fin d))
    (s : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    signPermTransform z π s j = (if z j then (1 : ℝ) else -1) * s (π j) := by rfl

/-- Coordinate sign-flip transformation $(z_1 s_1, \dots, z_d s_d)$ on $\mathbb{R}^d$. -/
def signTransform {d : ℕ} (z : Fin d → Bool)
    (s : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  signPermTransform z (Equiv.refl (Fin d)) s
theorem signTransform_def {d : ℕ} (z : Fin d → Bool) (s : EuclideanSpace ℝ (Fin d)) :
    signTransform z s = signPermTransform z (Equiv.refl (Fin d)) s := by rfl
@[simp, grind =]
theorem signTransform_apply {d : ℕ} (z : Fin d → Bool) (s : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    signTransform z s j = (if z j then (1 : ℝ) else -1) * s j := by rfl

/-- Coordinate permutation transformation $(s_{\pi(1)}, \dots, s_{\pi(d)})$ on $\mathbb{R}^d$. -/
def permTransform {d : ℕ} (π : Equiv.Perm (Fin d))
    (s : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  signPermTransform (fun _ ↦ true) π s
theorem permTransform_def {d : ℕ} (π : Equiv.Perm (Fin d)) (s : EuclideanSpace ℝ (Fin d)) :
    permTransform π s = signPermTransform (fun _ ↦ true) π s := by rfl
@[simp, grind =]
theorem permTransform_apply {d : ℕ} (π : Equiv.Perm (Fin d))
    (s : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    permTransform π s j = s (π j) := by simp [permTransform]
theorem signPermTransform_eq_signTransform_permTransform {d : ℕ}
    (z : Fin d → Bool) (π : Equiv.Perm (Fin d)) (s : EuclideanSpace ℝ (Fin d)) :
    signPermTransform z π s = signTransform z (permTransform π s) := by ext j; simp
private theorem norm_sq_eq_sum_sq {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) :
    ‖s‖ ^ 2 = ∑ j : Fin d, (s j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [sq]
private theorem sign_sq (b : Bool) : (if b then (1 : ℝ) else -1) ^ 2 = 1 := by
  cases b <;> norm_num
private theorem abs_sign (b : Bool) : |if b then (1 : ℝ) else -1| = 1 := by
  cases b <;> norm_num
@[simp, grind =]
theorem norm_signPermTransform {d : ℕ} (z : Fin d → Bool) (π : Equiv.Perm (Fin d))
    (s : EuclideanSpace ℝ (Fin d)) : ‖signPermTransform z π s‖ = ‖s‖ := by
  have h_sq : ‖signPermTransform z π s‖ ^ 2 = ‖s‖ ^ 2 := by
    rw [norm_sq_eq_sum_sq, norm_sq_eq_sum_sq]
    have h1 : ∑ j : Fin d, (signPermTransform z π s j) ^ 2 = ∑ j : Fin d, (s (π j)) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [signPermTransform_apply, mul_pow, sign_sq, one_mul]
    rw [h1]; exact Equiv.sum_comp π (fun j : Fin d ↦ (s j) ^ 2)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h_sq
@[simp, grind =]
theorem norm_signTransform {d : ℕ} (z : Fin d → Bool) (s : EuclideanSpace ℝ (Fin d)) :
    ‖signTransform z s‖ = ‖s‖ := norm_signPermTransform z (Equiv.refl (Fin d)) s
@[simp, grind =]
theorem norm_permTransform {d : ℕ} (π : Equiv.Perm (Fin d)) (s : EuclideanSpace ℝ (Fin d)) :
    ‖permTransform π s‖ = ‖s‖ := norm_signPermTransform (fun _ ↦ true) π s

/-- A sensitivity set $\mathsf{S} \subseteq \mathbb{R}^d$ satisfies sign invariance if flipping the
signs of arbitrary coordinates of any $\bm{s} \in \mathsf{S}$ keeps the vector in $\mathsf{S}$. -/
def IsSignInvariant {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ s ∈ S, ∀ z : Fin d → Bool, signTransform z s ∈ S
theorem isSignInvariant_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsSignInvariant S = (∀ s ∈ S, ∀ z : Fin d → Bool, signTransform z s ∈ S) := by rfl
@[simp, grind =]
theorem isSignInvariant_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsSignInvariant S ↔ ∀ s ∈ S, ∀ z : Fin d → Bool, signTransform z s ∈ S := by rfl

/-- A sensitivity set $\mathsf{S} \subseteq \mathbb{R}^d$ satisfies permutation invariance if
permuting the coordinates of any $\bm{s} \in \mathsf{S}$ keeps the vector in $\mathsf{S}$. -/
def IsPermInvariant {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ s ∈ S, ∀ π : Equiv.Perm (Fin d), permTransform π s ∈ S
theorem isPermInvariant_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsPermInvariant S = (∀ s ∈ S, ∀ π : Equiv.Perm (Fin d), permTransform π s ∈ S) := by rfl
@[simp, grind =]
theorem isPermInvariant_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsPermInvariant S ↔ ∀ s ∈ S, ∀ π : Equiv.Perm (Fin d), permTransform π s ∈ S := by rfl

/-- Any sensitivity set that is both sign-invariant and permutation-invariant is closed under
`signPermTransform`. -/
theorem signPermTransform_mem_of_sign_perm_invariant {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSign : IsSignInvariant S) (hPerm : IsPermInvariant S)
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ∈ S) (z : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    signPermTransform z π s ∈ S := by
  rw [signPermTransform_eq_signTransform_permTransform]
  exact hSign (permTransform π s) (hPerm s hs π) z

/-- Involutive equivalence on `Fin d → Bool` that negates the $j$-th coordinate. -/
private def flipSignAt {d : ℕ} (j : Fin d) : (Fin d → Bool) ≃ (Fin d → Bool) where
  toFun z := Function.update z j (!z j)
  invFun z := Function.update z j (!z j)
  left_inv z := by
    ext l; by_cases h : l = j
    · subst h; simp
    · simp [h]
  right_inv z := by
    ext l; by_cases h : l = j
    · subst h; simp
    · simp [h]

/-- Orthogonality of coordinate sign characters over `Fin d → Bool`:
$\sum_{\bm{z} \in \{-1, 1\}^d} z_j z_k = 2^d \delta_{jk}$. -/
private theorem sum_sign_mul_sign {d : ℕ} (j k : Fin d) : (∑ z : Fin d → Bool,
      (if z j then (1 : ℝ) else -1) * (if z k then (1 : ℝ) else -1)) =
    if j = k then (2 : ℝ) ^ d else 0 := by
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
    have h_one : ∀ z : Fin d → Bool,
        (if z j then (1 : ℝ) else -1) * (if z j then (1 : ℝ) else -1) = 1 := fun z ↦ by
      cases z j <;> norm_num
    simp [h_one]
  · simp only [hjk, ↓reduceIte]
    set S := ∑ z : Fin d → Bool, (if z j then (1 : ℝ) else -1) * (if z k then (1 : ℝ) else -1)
    have h_flip : S = -S := by
      calc S
        _ = ∑ z : Fin d → Bool, (if (flipSignAt j z) j then (1 : ℝ) else -1) *
              (if (flipSignAt j z) k then (1 : ℝ) else -1) := ((flipSignAt j).sum_comp
            (fun z : Fin d → Bool ↦
              (if z j then (1 : ℝ) else -1) * (if z k then (1 : ℝ) else -1))).symm
        _ = ∑ z : Fin d → Bool,
            -((if z j then (1 : ℝ) else -1) * (if z k then (1 : ℝ) else -1)) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          have hj : flipSignAt j z j = !z j := by simp [flipSignAt]
          have hk : flipSignAt j z k = z k := by simp [flipSignAt, Ne.symm hjk]
          rw [hj, hk]; cases z j <;> cases z k <;> norm_num
        _ = -S := by rw [Finset.sum_neg_distrib]
    linarith

/-- Sign-averaging identity for quadratic forms:
$\sum_{\bm{z} \in \{-1, 1\}^d} (\sum_{j=1}^d z_j a_j)^2 = 2^d \sum_{j=1}^d a_j^2$. -/
theorem sum_sign_linear_sq {d : ℕ} (a : Fin d → ℝ) :
    (∑ z : Fin d → Bool, (∑ j : Fin d, (if z j then (1 : ℝ) else -1) * a j) ^ 2) =
      (2 : ℝ) ^ d * ∑ j : Fin d, (a j) ^ 2 := by
  have h_expand : ∀ z : Fin d → Bool,
      (∑ j : Fin d, (if z j then (1 : ℝ) else -1) * a j) ^ 2 = ∑ j : Fin d, ∑ k : Fin d,
          ((if z j then (1 : ℝ) else -1) * (if z k then (1 : ℝ) else -1)) * (a j * a k) := by
    intro z; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [h_expand]; rw [Finset.sum_comm]
  calc (∑ j : Fin d, ∑ z : Fin d → Bool, ∑ k : Fin d,
        ((if z j then (1 : ℝ) else -1) * (if z k then (1 : ℝ) else -1)) * (a j * a k))
    _ = ∑ j : Fin d, ∑ k : Fin d, (∑ z : Fin d → Bool,
          (if z j then (1 : ℝ) else -1) * (if z k then (1 : ℝ) else -1)) * (a j * a k) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j : Fin d, (2 : ℝ) ^ d * (a j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [sum_sign_mul_sign j]; simp [sq]
    _ = (2 : ℝ) ^ d * ∑ j : Fin d, (a j) ^ 2 := (Finset.mul_sum _ _ _).symm

/-- Averaging $\langle \mathrm{signTransform}(\bm{z}, \bm{x}), \bm{u} \rangle^2$ over all $2^d$
sign vectors $\bm{z} \in \{-1, 1\}^d$ yields $2^d \sum_{j=1}^d (x_j u_j)^2$. -/
theorem sum_signTransform_inner_sq {d : ℕ} (x u : EuclideanSpace ℝ (Fin d)) :
    (∑ z : Fin d → Bool, ⟪signTransform z x, u⟫ ^ 2) =
      (2 : ℝ) ^ d * ∑ j : Fin d, (x j * u j) ^ 2 := by
  have h_inner : ∀ z : Fin d → Bool,
      ⟪signTransform z x, u⟫ = ∑ j : Fin d, (if z j then (1 : ℝ) else -1) * (x j * u j) := by
    intro z; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change u j * ((if z j then (1 : ℝ) else -1) * x j) = (if z j then (1 : ℝ) else -1) * (x j * u j)
    ring
  simp_rw [h_inner]; exact sum_sign_linear_sq (fun j ↦ x j * u j)

/-- Averaging $\langle \sum_{j=1}^d z_j v_j \bm{u}_j, \bm{w} \rangle^2$ over all $2^d$ sign vectors
$\bm{z} \in \{-1, 1\}^d$ along an orthonormal basis $U$ yields
$2^d \sum_{j=1}^d v_j^2 \langle \bm{w}, \bm{u}_j \rangle^2$. -/
theorem sum_signBasis_inner_sq {d : ℕ} (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (v : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d)) : (∑ z : Fin d → Bool,
      ⟪∑ j : Fin d, ((if z j then (1 : ℝ) else -1) * v j) • U j, w⟫ ^ 2) =
      (2 : ℝ) ^ d * ∑ j : Fin d, (v j) ^ 2 * ⟪w, U j⟫ ^ 2 := by
  have h_inner : ∀ z : Fin d → Bool, ⟪∑ j : Fin d, ((if z j then (1 : ℝ) else -1) * v j) • U j, w⟫ =
        ∑ j : Fin d, (if z j then (1 : ℝ) else -1) * (v j * ⟪w, U j⟫) := by
    intro z; rw [sum_inner]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_comm (U j) w, mul_assoc]
  simp_rw [h_inner, sum_sign_linear_sq]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Permutation-averaging identity: for any $j \in \{1, \dots, d\}$, summing $s_{\pi(j)}^2$ over
all permutations $\pi \in S_d$ satisfies $d \sum_{\pi \in S_d} s_{\pi(j)}^2 = d! \|\bm{s}\|_2^2$. -/
theorem mul_sum_perm_coord_sq {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (d : ℝ) * (∑ π : Equiv.Perm (Fin d), (s (π j)) ^ 2) =
      (Fintype.card (Equiv.Perm (Fin d)) : ℝ) * ‖s‖ ^ 2 := by
  have h_eq : ∀ k : Fin d, (∑ π : Equiv.Perm (Fin d), (s (π j)) ^ 2) =
        ∑ π : Equiv.Perm (Fin d), (s (π k)) ^ 2 := fun k ↦ by
    have h_comp := Equiv.sum_comp (Equiv.mulRight (Equiv.swap j k))
      (fun π : Equiv.Perm (Fin d) ↦ (s (π k)) ^ 2)
    simpa [Equiv.Perm.mul_apply] using h_comp
  calc (d : ℝ) * (∑ π : Equiv.Perm (Fin d), (s (π j)) ^ 2)
    _ = ∑ k : Fin d, ∑ π : Equiv.Perm (Fin d), (s (π k)) ^ 2 := by
      trans (∑ k : Fin d, ∑ π : Equiv.Perm (Fin d), (s (π j)) ^ 2)
      · simp
      · exact Finset.sum_congr rfl fun k _ ↦ h_eq k
    _ = ∑ π : Equiv.Perm (Fin d), ∑ k : Fin d, (s (π k)) ^ 2 := Finset.sum_comm
    _ = ∑ π : Equiv.Perm (Fin d), ‖s‖ ^ 2 := Finset.sum_congr rfl fun π _ ↦ by
      rw [norm_sq_eq_sum_sq]; exact Equiv.sum_comp π (fun k : Fin d ↦ (s k) ^ 2)
    _ = (Fintype.card (Equiv.Perm (Fin d)) : ℝ) * ‖s‖ ^ 2 := by simp

/-- Factorial form of the permutation-averaging identity: for $d > 0$ and any coordinate $j$,
$\sum_{\pi \in S_d} s_{\pi(j)}^2 = (d - 1)! \|\bm{s}\|_2^2$. -/
theorem sum_perm_coord_sq {d : ℕ} (hd : 0 < d) (s : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ π : Equiv.Perm (Fin d), (s (π j)) ^ 2) = (Nat.factorial (d - 1) : ℝ) * ‖s‖ ^ 2 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have h_mul := mul_sum_perm_coord_sq s j
  have h_card : (Fintype.card (Equiv.Perm (Fin d)) : ℝ) =
      (d : ℝ) * (Nat.factorial (d - 1) : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    cases d with
    | zero => contradiction
    | succ n => push_cast [Nat.factorial_succ]; ring
  rw [h_card, mul_assoc] at h_mul
  exact mul_left_cancel₀ hd_ne h_mul

/-- Cauchy–Schwarz / Hölder lower bound on inverse variances: if $\sigma_i \ne 0$ for all $i$ and
$\sum_{i=1}^d \sigma_i^2 = 1$, then $\sum_{i=1}^d \sigma_i^{-2} \ge d^2$. -/
theorem sq_card_le_sum_inv_sq_of_sum_sq_eq_one {d : ℕ}
    {σ : Fin d → ℝ} (hσ_ne : ∀ i : Fin d, σ i ≠ 0) (hσ_sum : ∑ i : Fin d, (σ i) ^ 2 = 1) :
    (d : ℝ) ^ 2 ≤ ∑ i : Fin d, 1 / (σ i) ^ 2 := by
  have h_cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ σ (fun i : Fin d ↦ (σ i)⁻¹)
  have h_lhs : (∑ i : Fin d, σ i * (σ i)⁻¹) = (d : ℝ) := by
    have h1 : ∀ i : Fin d, σ i * (σ i)⁻¹ = 1 := fun i ↦ mul_inv_cancel₀ (hσ_ne i)
    simp [h1]
  have h_rhs : (∑ i : Fin d, ((σ i)⁻¹) ^ 2) = ∑ i : Fin d, 1 / (σ i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [inv_pow, one_div]
  rw [h_lhs, hσ_sum, one_mul, h_rhs] at h_cs; exact h_cs

/-- If a sign- and permutation-invariant sensitivity set $\mathsf{S}$ contains a nonzero vector,
then no coordinate direction $\bm{w}_i$ with $\sigma_i = 0$ can be orthogonal to $\mathsf{S}$, so
$\sigma_i \ne 0$ for every $i$. -/
theorem sigma_ne_zero_of_sign_perm_invariant_of_ne_zero {d : ℕ}
    (W : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hSign : IsSignInvariant S) (hPerm : IsPermInvariant S)
    (h_ne_zero : ∃ s ∈ S, s ≠ 0) {σ : Fin d → ℝ}
    (hσ : ∀ s ∈ S, ∀ i : Fin d, σ i = 0 → ⟪s, W i⟫ = 0) :
    ∀ i : Fin d, σ i ≠ 0 := by
  intro i hσi
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) i.2
  rcases h_ne_zero with ⟨s, hs, hs_ne⟩
  have h_zero : (∑ π : Equiv.Perm (Fin d), ∑ z : Fin d → Bool,
      ⟪signPermTransform z π s, W i⟫ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun π _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
    rw [hσ _ (signPermTransform_mem_of_sign_perm_invariant hSign hPerm hs z π) i hσi,
      zero_pow two_ne_zero]
  have h_eval : (∑ π : Equiv.Perm (Fin d), ∑ z : Fin d → Bool,
      ⟪signPermTransform z π s, W i⟫ ^ 2) =
      (2 : ℝ) ^ d * (Nat.factorial (d - 1) : ℝ) * ‖s‖ ^ 2 := by
    have h_z : ∀ π : Equiv.Perm (Fin d), (∑ z : Fin d → Bool,
        ⟪signPermTransform z π s, W i⟫ ^ 2) =
        (2 : ℝ) ^ d * ∑ j : Fin d, (s (π j)) ^ 2 * (W i j) ^ 2 := fun π ↦ by
      simp_rw [signPermTransform_eq_signTransform_permTransform]
      rw [sum_signTransform_inner_sq (permTransform π s) (W i)]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [permTransform_apply, mul_pow]
    simp_rw [h_z]; rw [← Finset.mul_sum, Finset.sum_comm]
    have h_j : (∑ j : Fin d, ∑ π : Equiv.Perm (Fin d), (s (π j)) ^ 2 * (W i j) ^ 2) =
        (Nat.factorial (d - 1) : ℝ) * ‖s‖ ^ 2 * ∑ j : Fin d, (W i j) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, sum_perm_coord_sq hd s j]
    have h_w_norm : ∑ j : Fin d, (W i j) ^ 2 = 1 := by
      rw [← norm_sq_eq_sum_sq (W i), W.orthonormal.1 i, one_pow]
    rw [h_j, h_w_norm, mul_one, mul_assoc]
  have h_pos : 0 < (2 : ℝ) ^ d * (Nat.factorial (d - 1) : ℝ) * ‖s‖ ^ 2 :=
    mul_pos (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos (d - 1))))
      (sq_pos_of_pos (norm_pos_iff.mpr hs_ne))
  linarith

/-- For a sign- and permutation-invariant bounded sensitivity set
$\mathsf{S} \subseteq \mathbb{R}^d$ ($d > 0$) and any unit-trace noise standard deviation vector
$\bm{\sigma}$ ($\sum_i \sigma_i^2 = 1$) whose zero-variance directions are orthogonal to
$\mathsf{S}$, every $\bm{s} \in \mathsf{S}$ satisfies
$d \|\bm{s}\|_2^2 \le \frac{\|\bm{s}\|_2^2}{d} \sum_{i=1}^d \sigma_i^{-2} \le
\mathcal{L}(U, \bm{\sigma}, \mathsf{S})$. -/
theorem le_gaussianSetLoss_of_sign_perm_invariant {d : ℕ} (hd : 0 < d)
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {σ : Fin d → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hσ : ∀ s' ∈ S, ∀ i : Fin d, σ i = 0 → ⟪s', U i⟫ = 0)
    (hσ_sum : ∑ i : Fin d, (σ i) ^ 2 = 1) (hS_bdd : Bornology.IsBounded S)
    (hSign : IsSignInvariant S) (hPerm : IsPermInvariant S)
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ∈ S) :
    (d : ℝ) * ‖s‖ ^ 2 ≤ (‖s‖ ^ 2 / (d : ℝ)) * (∑ i : Fin d, 1 / (σ i) ^ 2) ∧
      (‖s‖ ^ 2 / (d : ℝ)) * (∑ i : Fin d, 1 / (σ i) ^ 2) ≤ gaussianSetLoss U σ S := by
  by_cases hs0 : s = 0
  · subst hs0
    simpa using gaussianSetLoss_nonneg U σ ⟨0, hs⟩ hS_bdd
  have hσ_ne : ∀ i : Fin d, σ i ≠ 0 :=
    sigma_ne_zero_of_sign_perm_invariant_of_ne_zero U hSign hPerm ⟨s, hs, hs0⟩ hσ
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  constructor
  · have h_holder := sq_card_le_sum_inv_sq_of_sum_sq_eq_one hσ_ne hσ_sum
    have h_div : (d : ℝ) ≤ (1 / (d : ℝ)) * ∑ i : Fin d, 1 / (σ i) ^ 2 := by
      rw [one_div_mul_eq_div, le_div_iff₀ hd_pos, ← sq]; exact h_holder
    calc (d : ℝ) * ‖s‖ ^ 2
      _ = ‖s‖ ^ 2 * (d : ℝ) := mul_comm _ _
      _ ≤ ‖s‖ ^ 2 * ((1 / (d : ℝ)) * ∑ i : Fin d, 1 / (σ i) ^ 2) :=
        mul_le_mul_of_nonneg_left h_div (sq_nonneg ‖s‖)
      _ = (‖s‖ ^ 2 / (d : ℝ)) * ∑ i : Fin d, 1 / (σ i) ^ 2 := by ring
  · have h_mem : ∀ (π : Equiv.Perm (Fin d)) (z : Fin d → Bool),
        gaussianPointLoss U σ (signPermTransform z π s) ≤ gaussianSetLoss U σ S := fun π z ↦
      le_gaussianSetLoss_of_mem U σ hS_bdd
        (signPermTransform_mem_of_sign_perm_invariant hSign hPerm hs z π)
    have h_sum_z : ∀ π : Equiv.Perm (Fin d),
        (∑ z : Fin d → Bool, gaussianPointLoss U σ (signPermTransform z π s)) = (2 : ℝ) ^ d *
            ∑ i : Fin d, (1 / (σ i) ^ 2) * ∑ j : Fin d, (s (π j)) ^ 2 * (U i j) ^ 2 := by
      intro π; unfold gaussianPointLoss; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h_i : (∑ z : Fin d → Bool, (⟪signPermTransform z π s, U i⟫ / σ i) ^ 2) =
          (1 / (σ i) ^ 2) * ∑ z : Fin d → Bool, ⟪signTransform z (permTransform π s), U i⟫ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [signPermTransform_eq_signTransform_permTransform]; ring
      rw [h_i, sum_signTransform_inner_sq (permTransform π s) (U i)]
      simp only [permTransform_apply, mul_pow]; ring
    have h_sum_all : (∑ π : Equiv.Perm (Fin d), ∑ z : Fin d → Bool,
          gaussianPointLoss U σ (signPermTransform z π s)) =
          (2 : ℝ) ^ d * (Nat.factorial (d - 1) : ℝ) * ‖s‖ ^ 2 * ∑ i : Fin d, 1 / (σ i) ^ 2 := by
      simp_rw [h_sum_z]; rw [← Finset.mul_sum, Finset.sum_comm]
      have h_inner_sum : (∑ i : Fin d, ∑ π : Equiv.Perm (Fin d),
            (1 / (σ i) ^ 2) * ∑ j : Fin d, (s (π j)) ^ 2 * (U i j) ^ 2) =
            (Nat.factorial (d - 1) : ℝ) * ‖s‖ ^ 2 * ∑ i : Fin d, 1 / (σ i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        have h_j : (∑ j : Fin d, ∑ π : Equiv.Perm (Fin d), (s (π j)) ^ 2 * (U i j) ^ 2) =
            (Nat.factorial (d - 1) : ℝ) * ‖s‖ ^ 2 * ∑ j : Fin d, (U i j) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul, sum_perm_coord_sq hd s j]
        have h_u_norm : ∑ j : Fin d, (U i j) ^ 2 = 1 := by
          rw [← norm_sq_eq_sum_sq (U i), U.orthonormal.1 i, one_pow]
        rw [h_j, h_u_norm, mul_one]; ring
      rw [h_inner_sum]; ring
    have h_le_sum : (∑ π : Equiv.Perm (Fin d), ∑ z : Fin d → Bool,
          gaussianPointLoss U σ (signPermTransform z π s)) ≤
          (Fintype.card (Equiv.Perm (Fin d)) : ℝ) * (2 : ℝ) ^ d * gaussianSetLoss U σ S := by
      have h1 : (∑ π : Equiv.Perm (Fin d), ∑ z : Fin d → Bool,
          gaussianPointLoss U σ (signPermTransform z π s)) ≤
          ∑ _π : Equiv.Perm (Fin d), ∑ _z : Fin d → Bool, gaussianSetLoss U σ S :=
        Finset.sum_le_sum fun π _ ↦ Finset.sum_le_sum fun z _ ↦ h_mem π z
      simpa [mul_assoc] using h1
    rw [h_sum_all] at h_le_sum
    have h_card : (Fintype.card (Equiv.Perm (Fin d)) : ℝ) =
        (d : ℝ) * (Nat.factorial (d - 1) : ℝ) := by
      rw [Fintype.card_perm, Fintype.card_fin]
      cases d with
      | zero => contradiction
      | succ n => push_cast [Nat.factorial_succ]; ring
    rw [h_card] at h_le_sum
    have h_pos_factor : 0 < (2 : ℝ) ^ d * (Nat.factorial (d - 1) : ℝ) :=
      mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos (d - 1)))
    have h_cancel : ‖s‖ ^ 2 * (∑ i : Fin d, 1 / (σ i) ^ 2) ≤ (d : ℝ) * gaussianSetLoss U σ S :=
      le_of_mul_le_mul_left (by linarith) h_pos_factor
    rw [div_mul_eq_mul_div, div_le_iff₀ hd_pos, mul_comm (gaussianSetLoss U σ S)]; exact h_cancel

/-- For any nonempty bounded sign- and permutation-invariant sensitivity set
$\mathsf{S} \subseteq \mathbb{R}^d$ ($d > 0$) and any unit-trace noise vector $\bm{\sigma}$ whose
zero-variance directions are orthogonal to $\mathsf{S}$,
$d \sup_{\bm{s} \in \mathsf{S}} \|\bm{s}\|_2^2 \le \mathcal{L}(U, \bm{\sigma}, \mathsf{S})$. -/
theorem mul_sSup_norm_sq_le_gaussianSetLoss {d : ℕ} (hd : 0 < d)
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {σ : Fin d → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hσ : ∀ s ∈ S, ∀ i : Fin d, σ i = 0 → ⟪s, U i⟫ = 0)
    (hσ_sum : ∑ i : Fin d, (σ i) ^ 2 = 1)
    (hne : S.Nonempty) (hS_bdd : Bornology.IsBounded S)
    (hSign : IsSignInvariant S) (hPerm : IsPermInvariant S) :
    (d : ℝ) * sSup ((fun s ↦ ‖s‖ ^ 2) '' S) ≤ gaussianSetLoss U σ S := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [← le_div_iff₀' hd_pos]; refine csSup_le (hne.image _) ?_
  rintro _ ⟨s, hs, rfl⟩; rw [le_div_iff₀' hd_pos]
  have h := le_gaussianSetLoss_of_sign_perm_invariant hd U hσ hσ_sum hS_bdd hSign hPerm hs
  exact h.1.trans h.2

/-- Optimality of unit-trace isotropic Gaussian noise $\sigma_1 = \dots = \sigma_d = 1 / \sqrt{d}$
for sign- and permutation-invariant sensitivity sets, and invariance with respect to the
orthonormal basis $U$. -/
theorem gaussianSetLoss_isotropic_eq {d : ℕ} (hd : 0 < d)
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (S : Set (EuclideanSpace ℝ (Fin d))) : (∑ _i : Fin d, (1 / Real.sqrt (d : ℝ)) ^ 2 = 1) ∧
      gaussianSetLoss U (fun _ ↦ 1 / Real.sqrt (d : ℝ)) S =
        (d : ℝ) * sSup ((fun s ↦ ‖s‖ ^ 2) '' S) ∧
      (S.Nonempty → Bornology.IsBounded S → IsSignInvariant S → IsPermInvariant S →
        ∀ (W : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ),
          (∀ s ∈ S, ∀ i : Fin d, σ i = 0 → ⟪s, W i⟫ = 0) → (∑ i : Fin d, (σ i) ^ 2 = 1) →
          gaussianSetLoss U (fun _ ↦ 1 / Real.sqrt (d : ℝ)) S ≤ gaussianSetLoss W σ S) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have h_sq : (1 / Real.sqrt (d : ℝ)) ^ 2 = 1 / (d : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hd_pos)]
  refine ⟨by rw [h_sq]; simp [hd_ne], ?_, ?_⟩
  · rw [gaussianSetLoss_const U (1 / Real.sqrt (d : ℝ)) S, h_sq, one_div, inv_inv]
  · intro hne hS_bdd hSign hPerm W σ hσ hσ_sum
    rw [gaussianSetLoss_const U (1 / Real.sqrt (d : ℝ)) S, h_sq, one_div, inv_inv]
    exact mul_sSup_norm_sq_le_gaussianSetLoss hd W hσ hσ_sum hne hS_bdd hSign hPerm

/-! ### Corollary 4.4: Optimal Gaussian Noise for Mixture $\ell_p$-Norm Clipping -/

/-- The $\ell_p$ quasi-norm $\|\bm{s}\|_p = (\sum_{i=1}^d |s_i|^p)^{1/p}$ on $\mathbb{R}^d$. -/
noncomputable def lpQuasiNorm {d : ℕ} (p : ℝ) (s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin d, |s i| ^ p) ^ (1 / p)
theorem lpQuasiNorm_def {d : ℕ} (p : ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    lpQuasiNorm p s = (∑ i : Fin d, |s i| ^ p) ^ (1 / p) := by rfl

/-- Mixture $\ell_p$-clipping sensitivity set
$\mathsf{S} = \bigcap_{j=1}^m \{\bm{s} \in \mathbb{R}^d \mid \|\bm{s}\|_{p_j} \le c_j\}$. -/
def lpMixtureSet {d m : ℕ} (p c : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  { s | ∀ j : Fin m, lpQuasiNorm (p j) s ≤ c j }
theorem lpMixtureSet_def {d m : ℕ} (p c : Fin m → ℝ) :
    lpMixtureSet (d := d) p c = { s | ∀ j : Fin m, lpQuasiNorm (p j) s ≤ c j } := by rfl
@[simp, grind =]
theorem mem_lpMixtureSet_iff {d m : ℕ} {p c : Fin m → ℝ} {s : EuclideanSpace ℝ (Fin d)} :
    s ∈ lpMixtureSet p c ↔ ∀ j : Fin m, lpQuasiNorm (p j) s ≤ c j := by rfl
@[simp, grind =]
theorem lpQuasiNorm_signPermTransform {d : ℕ} (p : ℝ)
    (z : Fin d → Bool) (π : Equiv.Perm (Fin d)) (s : EuclideanSpace ℝ (Fin d)) :
    lpQuasiNorm p (signPermTransform z π s) = lpQuasiNorm p s := by
  unfold lpQuasiNorm; congr 1
  have h1 : ∑ i : Fin d, |signPermTransform z π s i| ^ p = ∑ i : Fin d, |s (π i)| ^ p :=
    Finset.sum_congr rfl fun i _ ↦ by rw [signPermTransform_apply, abs_mul, abs_sign, one_mul]
  rw [h1]; exact Equiv.sum_comp π (fun i : Fin d ↦ |s i| ^ p)
@[simp, grind =]
theorem lpQuasiNorm_signTransform {d : ℕ} (p : ℝ)
    (z : Fin d → Bool) (s : EuclideanSpace ℝ (Fin d)) :
    lpQuasiNorm p (signTransform z s) = lpQuasiNorm p s :=
  lpQuasiNorm_signPermTransform p z (Equiv.refl (Fin d)) s
@[simp, grind =]
theorem lpQuasiNorm_permTransform {d : ℕ} (p : ℝ)
    (π : Equiv.Perm (Fin d)) (s : EuclideanSpace ℝ (Fin d)) :
    lpQuasiNorm p (permTransform π s) = lpQuasiNorm p s :=
  lpQuasiNorm_signPermTransform p (fun _ ↦ true) π s

/-- Every mixture $\ell_p$-clipping sensitivity set is sign-invariant. -/
theorem isSignInvariant_lpMixtureSet {d m : ℕ} (p c : Fin m → ℝ) :
    IsSignInvariant (lpMixtureSet (d := d) p c) := by
  intro s hs z j; rw [lpQuasiNorm_signTransform]; exact hs j

/-- Every mixture $\ell_p$-clipping sensitivity set is permutation-invariant. -/
theorem isPermInvariant_lpMixtureSet {d m : ℕ} (p c : Fin m → ℝ) :
    IsPermInvariant (lpMixtureSet (d := d) p c) := by
  intro s hs π j; rw [lpQuasiNorm_permTransform]; exact hs j

/-- When $p_j > 0$ and $c_j \ge 0$ for all $j$, the origin belongs to `lpMixtureSet p c`. -/
theorem zero_mem_lpMixtureSet {d m : ℕ} {p c : Fin m → ℝ}
    (hp : ∀ j : Fin m, 0 < p j) (hc : ∀ j : Fin m, 0 ≤ c j) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ lpMixtureSet p c := by
  intro j
  have hp_ne : p j ≠ 0 := ne_of_gt (hp j)
  have h_inv_ne : (p j)⁻¹ ≠ 0 := inv_ne_zero hp_ne
  unfold lpQuasiNorm
  simp only [PiLp.zero_apply, abs_zero, Real.zero_rpow hp_ne, Finset.sum_const_zero, one_div,
    Real.zero_rpow h_inv_ne]
  exact hc j
theorem nonempty_lpMixtureSet {d m : ℕ} {p c : Fin m → ℝ}
    (hp : ∀ j : Fin m, 0 < p j) (hc : ∀ j : Fin m, 0 ≤ c j) :
    (lpMixtureSet (d := d) p c).Nonempty := ⟨0, zero_mem_lpMixtureSet hp hc⟩

/-- Every coordinate $|s_i|$ of a vector $\bm{s}$ is bounded by its $\ell_p$ quasi-norm when $p >
0$. -/
theorem abs_apply_le_lpQuasiNorm {d : ℕ} {p : ℝ} (hp : 0 < p)
    (s : EuclideanSpace ℝ (Fin d)) (i : Fin d) : |s i| ≤ lpQuasiNorm p s := by
  unfold lpQuasiNorm
  have h_le_sum : |s i| ^ p ≤ ∑ k : Fin d, |s k| ^ p :=
    Finset.single_le_sum (fun k _ ↦ Real.rpow_nonneg (abs_nonneg (s k)) p) (Finset.mem_univ i)
  have h_rpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg (s i)) p) h_le_sum
    (one_div_nonneg.mpr (le_of_lt hp))
  rwa [← Real.rpow_mul (abs_nonneg (s i)), mul_one_div_cancel (ne_of_gt hp),
    Real.rpow_one] at h_rpow

/-- For $m > 0$ and $p_j > 0$, `lpMixtureSet p c` is bounded in $\mathbb{R}^d$. -/
theorem isBounded_lpMixtureSet {d m : ℕ} (hm : 0 < m) {p c : Fin m → ℝ}
    (hp : ∀ j : Fin m, 0 < p j) : Bornology.IsBounded (lpMixtureSet (d := d) p c) := by
  let j₀ : Fin m := ⟨0, hm⟩
  rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨Real.sqrt (d : ℝ) * max (c j₀) 0, ?_⟩
  intro s hs; rw [Metric.mem_closedBall, dist_zero_right]
  have h_coord : ∀ i : Fin d, |s i| ≤ max (c j₀) 0 := fun i ↦
    ((abs_apply_le_lpQuasiNorm (hp j₀) s i).trans (hs j₀)).trans (le_max_left _ _)
  have h_sq : ‖s‖ ^ 2 ≤ (Real.sqrt (d : ℝ) * max (c j₀) 0) ^ 2 := by
    rw [norm_sq_eq_sum_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, (s i) ^ 2
      _ ≤ ∑ _i : Fin d, (max (c j₀) 0) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs (s i)]
        exact sq_le_sq' (by linarith [abs_nonneg (s i), le_max_right (c j₀) 0]) (h_coord i)
      _ = (d : ℝ) * (max (c j₀) 0) ^ 2 := by simp
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _))).mp h_sq

/-- For $d > 0$, $m > 0$, $p_j > 0$, and $c_j > 0$, the mixture $\ell_p$-clipping sensitivity set
contains a nonzero vector and has strictly positive squared $\ell_2$-radius
$\sup_{\bm{s} \in \mathsf{S}} \|\bm{s}\|_2^2 > 0$. -/
theorem sSup_norm_sq_lpMixtureSet_pos {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {p c : Fin m → ℝ} (hp : ∀ j : Fin m, 0 < p j) (hc : ∀ j : Fin m, 0 < c j) :
    0 < sSup ((fun s ↦ ‖s‖ ^ 2) '' lpMixtureSet (d := d) p c) := by
  let r : ℝ := Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ c
  have hr_pos : 0 < r := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hc j
  let i₀ : Fin d := ⟨0, hd⟩
  let s₀ : EuclideanSpace ℝ (Fin d) := r • EuclideanSpace.single i₀ (1 : ℝ)
  have hs₀_mem : s₀ ∈ lpMixtureSet (d := d) p c := fun j ↦ by
    have h_sum : ∑ i : Fin d, |s₀ i| ^ p j = r ^ p j := by
      have hterm : ∀ i : Fin d, |s₀ i| ^ p j = if i = i₀ then r ^ p j else 0 := fun i ↦ by
        by_cases h : i = i₀
        · subst h; simp [s₀, abs_of_pos hr_pos]
        · simp [s₀, h, Real.zero_rpow (hp j).ne']
      simp [hterm]
    rw [lpQuasiNorm_def, h_sum, ← Real.rpow_mul hr_pos.le, mul_one_div_cancel (hp j).ne',
      Real.rpow_one]
    exact Finset.inf'_le c (Finset.mem_univ j)
  have hnorm : ‖s₀‖ ^ 2 = r ^ 2 := by
    have h1 : ‖EuclideanSpace.single i₀ (1 : ℝ)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp
    dsimp [s₀]; rw [norm_smul, Real.norm_of_nonneg hr_pos.le, h1, mul_one]
  exact lt_of_lt_of_le (sq_pos_of_pos hr_pos)
    (hnorm ▸ le_csSup (bddAbove_image_norm_sq_of_isBounded (isBounded_lpMixtureSet hm hp))
      ⟨s₀, hs₀_mem, rfl⟩)

/-- Optimal Gaussian noise for mixture $\ell_p$-norm clipping under $(\alpha, \varepsilon)$-RDP:
with $p_j > 0$, $c_j > 0$, $b_0 = \sqrt{\alpha / (2 \varepsilon)}$, and
$\sigma_0 = b_0 \sqrt{\sup_{\bm{s} \in \mathsf{S}} \|\bm{s}\|_2^2} > 0$, any Gaussian noise
$(U, \bm{\sigma})$ whose zero-variance directions are orthogonal to $\mathsf{S}$ and which
satisfies $\frac{\alpha}{2} \mathcal{L}(U, \bm{\sigma}, \mathsf{S}) \le \varepsilon$ has total
variance $\sum_{i=1}^d \sigma_i^2 \ge d \sigma_0^2$, and isotropic noise $\sigma_i = \sigma_0$
achieves exact $(\alpha, \varepsilon)$-RDP and minimum total variance $d \sigma_0^2$. -/
theorem optimal_gaussian_variance_lpMixtureSet {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {p c : Fin m → ℝ} (hp : ∀ j : Fin m, 0 < p j) (hc : ∀ j : Fin m, 0 < c j)
    {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    let b₀ := Real.sqrt (α / (2 * ε))
    let σ₀ := b₀ * Real.sqrt (sSup ((fun s ↦ ‖s‖ ^ 2) '' lpMixtureSet (d := d) p c))
    (∀ (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ),
      (∀ s ∈ lpMixtureSet (d := d) p c, ∀ i : Fin d, σ i = 0 → ⟪s, U i⟫ = 0) →
      (α / 2) * gaussianSetLoss U σ (lpMixtureSet p c) ≤ ε →
      (d : ℝ) * σ₀ ^ 2 ≤ ∑ i : Fin d, (σ i) ^ 2) ∧
    (∀ U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      (α / 2) * gaussianSetLoss U (fun _ ↦ σ₀) (lpMixtureSet p c) = ε ∧
      (∑ _i : Fin d, σ₀ ^ 2) = (d : ℝ) * σ₀ ^ 2) := by
  intro b₀ σ₀
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have hc_nn : ∀ j : Fin m, 0 ≤ c j := fun j ↦ (hc j).le
  have hne : (lpMixtureSet (d := d) p c).Nonempty := nonempty_lpMixtureSet hp hc_nn
  have hbdd : Bornology.IsBounded (lpMixtureSet (d := d) p c) := isBounded_lpMixtureSet hm hp
  have hSup_pos : 0 < sSup ((fun s ↦ ‖s‖ ^ 2) '' lpMixtureSet (d := d) p c) :=
    sSup_norm_sq_lpMixtureSet_pos hd hm hp hc
  have hσ₀_sq : σ₀ ^ 2 = b₀ ^ 2 * sSup ((fun s ↦ ‖s‖ ^ 2) '' lpMixtureSet (d := d) p c) := by
    dsimp [σ₀]; rw [mul_pow, Real.sq_sqrt hSup_pos.le]
  constructor
  · intro U σ hσ h_rdp
    have h_var : b₀ ^ 2 * ((d : ℝ) * sSup ((fun s ↦ ‖s‖ ^ 2) '' lpMixtureSet p c)) ≤
        ∑ i : Fin d, (σ i) ^ 2 := variance_ge_of_unit_trace_lower_bound U
        (fun σ_u h_u_orth h_u_sum ↦ mul_sSup_norm_sq_le_gaussianSetLoss hd U h_u_orth h_u_sum hne
          hbdd (isSignInvariant_lpMixtureSet p c) (isPermInvariant_lpMixtureSet p c))
        (fun hzero ↦ by
          have hle : sSup ((fun s ↦ ‖s‖ ^ 2) '' lpMixtureSet (d := d) p c) ≤ 0 :=
            csSup_le (hne.image _) (by rintro _ ⟨s, hs, rfl⟩; simp [hzero s hs])
          linarith) hα hε hσ h_rdp
    rw [hσ₀_sq]; linarith [h_var]
  · intro U
    have hb₀_sq : b₀ ^ 2 = α / (2 * ε) := Real.sq_sqrt (div_nonneg (le_of_lt hα_pos) (by linarith))
    refine ⟨?_, by simp⟩
    rw [gaussianSetLoss_const U σ₀ (lpMixtureSet p c), hσ₀_sq, hb₀_sq]
    have h_sup_ne : sSup ((fun s ↦ ‖s‖ ^ 2) '' lpMixtureSet (d := d) p c) ≠ 0 := hSup_pos.ne'
    have hα_ne : α ≠ 0 := hα_pos.ne'
    have hε_ne : ε ≠ 0 := hε.ne'
    field_simp

/-! ### Section 3: Doubly Stochastic Matrices & Hypercube Sensitivity Set -/

/-- For any two orthonormal bases $W$ and $U$ of $\mathbb{R}^d$, the squared inner-product matrix
$M_{ij} = \langle \bm{w}_i, \bm{u}_j \rangle^2$ belongs to `doublyStochastic ℝ (Fin d)`. -/
theorem mem_doublyStochastic_inner_sq {d : ℕ}
    (W U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    (Matrix.of fun i j : Fin d ↦ ⟪W i, U j⟫ ^ 2) ∈ doublyStochastic ℝ (Fin d) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ sq_nonneg _, fun i ↦ ?_, fun j ↦ ?_⟩
  · have h := U.sum_inner_mul_inner (W i) (W i)
    simpa [sq, real_inner_comm (W i), real_inner_self_eq_norm_sq, W.orthonormal.1 i] using h
  · have h := W.sum_inner_mul_inner (U j) (U j)
    simpa [sq, real_inner_comm (U j), real_inner_self_eq_norm_sq, U.orthonormal.1 j] using h

/-- For any doubly stochastic matrix `M ∈ doublyStochastic ℝ (Fin d)`
and any concave function $f$ on $s \subseteq \mathbb{R}$ with $a_j \in s$,
$\sum_{i=1}^d f(a_i) \le \sum_{i=1}^d f(\sum_{j=1}^d a_j M_{ij})$. -/
theorem sum_concave_mul_ge_of_doublyStochastic {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ doublyStochastic ℝ (Fin d))
    {s : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ s f) {a : Fin d → ℝ} (ha : ∀ j, a j ∈ s) :
    ∑ i, f (a i) ≤ ∑ i, f (∑ j, a j * M i j) := by
  rw [mem_doublyStochastic_iff_sum] at hM
  have h_row : ∀ i : Fin d,
      ∑ j : Fin d, M i j * f (a j) ≤ f (∑ j : Fin d, a j * M i j) := fun i ↦ by
    have h_jensen := hf.le_map_sum (t := Finset.univ) (w := fun j ↦ M i j) (p := a)
      (fun j _ ↦ hM.1 i j) (hM.2.1 i) (fun j _ ↦ ha j)
    simpa [smul_eq_mul, mul_comm] using h_jensen
  calc ∑ j : Fin d, f (a j)
    _ = ∑ j : Fin d, (∑ i : Fin d, M i j) * f (a j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hM.2.2 j, one_mul]
    _ = ∑ i : Fin d, ∑ j : Fin d, M i j * f (a j) := by
      simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    _ ≤ ∑ i : Fin d, f (∑ j : Fin d, a j * M i j) := Finset.sum_le_sum fun i _ ↦ h_row i

/-- The square root function $\sqrt{\cdot}$ is concave on $[0, \infty)$. -/
theorem concaveOn_Ici_sqrt : ConcaveOn ℝ (Set.Ici (0 : ℝ)) Real.sqrt := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab; rw [Set.mem_Ici] at hx hy; simp only [smul_eq_mul]
  have h_diff : 0 ≤ (a * x + b * y) - (a * Real.sqrt x + b * Real.sqrt y) ^ 2 := by
    have h_eq : (a * x + b * y) - (a * Real.sqrt x + b * Real.sqrt y) ^ 2 =
        a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by
      calc (a * x + b * y) - (a * Real.sqrt x + b * Real.sqrt y) ^ 2
        _ = (a + b) * (a * (Real.sqrt x) ^ 2 + b * (Real.sqrt y) ^ 2) -
            (a * Real.sqrt x + b * Real.sqrt y) ^ 2 := by
          rw [hab, one_mul, Real.sq_sqrt hx, Real.sq_sqrt hy]
        _ = a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by ring
    rw [h_eq]; exact mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Specialization of the doubly-stochastic concave inequality to $f(x) = \sqrt{x}$ and
$a_j = s_j^2$: $\sum_{i=1}^d |s_i| \le \sum_{i=1}^d \sqrt{\sum_{j=1}^d s_j^2 M_{ij}}$. -/
theorem sum_abs_le_sum_sqrt_mul_of_doublyStochastic {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ doublyStochastic ℝ (Fin d)) (s : Fin d → ℝ) :
    ∑ i, |s i| ≤ ∑ i, Real.sqrt (∑ j, s j ^ 2 * M i j) := by
  have h := sum_concave_mul_ge_of_doublyStochastic hM concaveOn_Ici_sqrt
    (a := fun j ↦ (s j) ^ 2) (fun j ↦ sq_nonneg (s j))
  simpa [Real.sqrt_sq_eq_abs] using h

/-- Hypercube sensitivity set
$\mathsf{S} = \{\bm{s} = \sum_{l=1}^d v_l \bm{u}_l \mid v_l \in [-V_l, V_l]\}$ aligned with an
orthonormal basis $U = (\bm{u}_1, \dots, \bm{u}_d)$ and half-side lengths $V_1, \dots, V_d$. -/
def hypercubeSet {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (V : Fin d → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := { s | ∀ l : Fin d, |⟪s, U l⟫| ≤ V l }
theorem hypercubeSet_def {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (V : Fin d → ℝ) :
    hypercubeSet U V = { s | ∀ l : Fin d, |⟪s, U l⟫| ≤ V l } := by rfl
@[simp, grind =]
theorem mem_hypercubeSet_iff {d : ℕ} {U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))}
    {V : Fin d → ℝ} {s : EuclideanSpace ℝ (Fin d)} :
    s ∈ hypercubeSet U V ↔ ∀ l : Fin d, |⟪s, U l⟫| ≤ V l := by rfl

/-- Equivalence between the projection definition of `hypercubeSet` and the basis expansion
$\bm{s} = \sum_{l=1}^d v_l \bm{u}_l$ with $v_l \in [-V_l, V_l]$. -/
theorem mem_hypercubeSet_iff_exists_repr {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (V : Fin d → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) : s ∈ hypercubeSet U V ↔
      ∃ v : Fin d → ℝ, (∀ l : Fin d, v l ∈ Set.Icc (-V l) (V l)) ∧ s = ∑ l : Fin d, v l • U l := by
  constructor
  · intro hs
    refine ⟨fun l ↦ ⟪s, U l⟫, fun l ↦ abs_le.mp (hs l), ?_⟩
    simpa [real_inner_comm] using (U.sum_repr' s).symm
  · rintro ⟨v, hv, rfl⟩ l
    have h_inner : ⟪∑ k : Fin d, v k • U k, U l⟫ = v l := by
      rw [sum_inner]
      have h_term : ∀ k : Fin d, ⟪v k • U k, U l⟫ = if k = l then v l else 0 := fun k ↦ by
        rw [real_inner_smul_left, orthonormal_iff_ite.mp U.orthonormal k l]
        split_ifs with h
        · subst h; ring
        · ring
      simp [h_term]
    rw [h_inner]; exact abs_le.mpr (hv l)
theorem zero_mem_hypercubeSet {d : ℕ} (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {V : Fin d → ℝ} (hV : ∀ l : Fin d, 0 ≤ V l) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ hypercubeSet U V := fun l ↦ by simp [hV l]
theorem nonempty_hypercubeSet {d : ℕ} (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {V : Fin d → ℝ} (hV : ∀ l : Fin d, 0 ≤ V l) :
    (hypercubeSet U V).Nonempty := ⟨0, zero_mem_hypercubeSet U hV⟩

/-- Every hypercube sensitivity set `hypercubeSet U V` is bounded in $\mathbb{R}^d$. -/
theorem isBounded_hypercubeSet {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (V : Fin d → ℝ) :
    Bornology.IsBounded (hypercubeSet U V) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt (∑ l : Fin d, (max (V l) 0) ^ 2), ?_⟩
  intro s hs; rw [Metric.mem_closedBall, dist_zero_right]
  have h_parseval : ‖s‖ ^ 2 = ∑ l : Fin d, ⟪s, U l⟫ ^ 2 := by
    have h := U.sum_inner_mul_inner s s
    simpa [sq, real_inner_comm s, real_inner_self_eq_norm_sq] using h.symm
  have h_le : ‖s‖ ^ 2 ≤ ∑ l : Fin d, (max (V l) 0) ^ 2 := by
    rw [h_parseval]; refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg ⟪s, U l⟫, le_max_right (V l) 0])
      ((hs l).trans (le_max_left (V l) 0))
  exact Real.le_sqrt_of_sq_le h_le

private theorem smul_basis_mem_hypercubeSet {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {V : Fin d → ℝ} (hV : ∀ l : Fin d, 0 ≤ V l) (j : Fin d) :
    V j • U j ∈ hypercubeSet U V := fun l ↦ by
  rw [real_inner_smul_left, orthonormal_iff_ite.mp U.orthonormal j l]
  by_cases h : j = l
  · subst h; simp [abs_of_nonneg (hV j)]
  · simp [h, hV l]

/-- Universal lower bound on the Gaussian privacy loss over a hypercube sensitivity set: for any
orthonormal bases $U, W$, half-side lengths $V_l \ge 0$, and unit-trace standard deviation vector
$\bm{\sigma}$ whose zero-variance directions are orthogonal to `hypercubeSet U V`,
$(\sum_{l=1}^d V_l)^2 \le \mathcal{L}(W, \bm{\sigma}, \mathrm{hypercubeSet}(U, V))$. -/
theorem sq_sum_le_gaussianSetLoss_hypercubeSet {d : ℕ}
    (U W : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {V : Fin d → ℝ} (hV : ∀ l : Fin d, 0 ≤ V l)
    {σ : Fin d → ℝ} (hσ : ∀ s ∈ hypercubeSet U V, ∀ i : Fin d, σ i = 0 → ⟪s, W i⟫ = 0)
    (hσ_sum : ∑ i : Fin d, (σ i) ^ 2 = 1) :
    (∑ l : Fin d, V l) ^ 2 ≤ gaussianSetLoss W σ (hypercubeSet U V) := by
  let corner (z : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
    ∑ j : Fin d, ((if z j then (1 : ℝ) else -1) * V j) • U j
  have h_corner_mem : ∀ z : Fin d → Bool, corner z ∈ hypercubeSet U V := fun z ↦ by
    rw [mem_hypercubeSet_iff_exists_repr]
    refine ⟨fun j ↦ (if z j then (1 : ℝ) else -1) * V j, fun j ↦ ?_, rfl⟩
    rw [Set.mem_Icc, ← abs_le, abs_mul, abs_sign, one_mul, abs_of_nonneg (hV j)]
  have h_avg : (∑ z : Fin d → Bool, gaussianPointLoss W σ (corner z)) = (2 : ℝ) ^ d *
          ∑ i : Fin d, (∑ j : Fin d, (V j) ^ 2 * ⟪W i, U j⟫ ^ 2) / (σ i) ^ 2 := by
    unfold gaussianPointLoss; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h_i : (∑ z : Fin d → Bool, (⟪corner z, W i⟫ / σ i) ^ 2) =
        (∑ z : Fin d → Bool, ⟪corner z, W i⟫ ^ 2) / (σ i) ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun z _ ↦ div_pow _ _ _
    rw [h_i, sum_signBasis_inner_sq U V (W i), mul_div_assoc]
  have h_sum_le : (∑ z : Fin d → Bool, gaussianPointLoss W σ (corner z)) ≤
        (2 : ℝ) ^ d * gaussianSetLoss W σ (hypercubeSet U V) := by
    have h1 : (∑ z : Fin d → Bool, gaussianPointLoss W σ (corner z)) ≤
        ∑ _z : Fin d → Bool, gaussianSetLoss W σ (hypercubeSet U V) := Finset.sum_le_sum fun z _ ↦
        le_gaussianSetLoss_of_mem W σ (isBounded_hypercubeSet U V) (h_corner_mem z)
    simpa using h1
  rw [h_avg] at h_sum_le
  have h_step1 : (∑ i : Fin d, (∑ j : Fin d, (V j) ^ 2 * ⟪W i, U j⟫ ^ 2) / (σ i) ^ 2) ≤
        gaussianSetLoss W σ (hypercubeSet U V) := le_of_mul_le_mul_left h_sum_le (by positivity)
  let A (i : Fin d) : ℝ := ∑ j : Fin d, (V j) ^ 2 * ⟪W i, U j⟫ ^ 2
  have hA_nonneg : ∀ i : Fin d, 0 ≤ A i := fun i ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hA_zero : ∀ i : Fin d, σ i = 0 → A i = 0 := fun i hσi ↦ by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := hσ (V j • U j) (smul_basis_mem_hypercubeSet U hV j) i hσi
    rw [real_inner_smul_left, real_inner_comm] at hj
    have : (V j * ⟪W i, U j⟫) ^ 2 = 0 := by rw [hj, zero_pow two_ne_zero]
    linarith [mul_pow (V j) ⟪W i, U j⟫ 2]
  have h_cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin d ↦ Real.sqrt (A i) / |σ i|) (fun i : Fin d ↦ |σ i|)
  have h_cs_lhs : (∑ i : Fin d, (Real.sqrt (A i) / |σ i|) * |σ i|) =
      ∑ i : Fin d, Real.sqrt (A i) := Finset.sum_congr rfl fun i _ ↦ by
    by_cases hi : σ i = 0
    · simp [hA_zero i hi]
    · exact div_mul_cancel₀ _ (abs_ne_zero.mpr hi)
  have h_cs_rhs1 : (∑ i : Fin d, (Real.sqrt (A i) / |σ i|) ^ 2) = ∑ i : Fin d, A i / (σ i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [div_pow, Real.sq_sqrt (hA_nonneg i), sq_abs]
  have h_cs_rhs2 : (∑ i : Fin d, |σ i| ^ 2) = 1 := by simpa [sq_abs] using hσ_sum
  rw [h_cs_lhs, h_cs_rhs1, h_cs_rhs2, mul_one] at h_cs
  have h_stoch := sum_abs_le_sum_sqrt_mul_of_doublyStochastic (mem_doublyStochastic_inner_sq W U) V
  have h_abs_V : (∑ i : Fin d, |V i|) = ∑ i : Fin d, V i :=
    Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hV i)
  rw [h_abs_V] at h_stoch
  simp only [Matrix.of_apply] at h_stoch
  have h_sq_stoch : (∑ i : Fin d, V i) ^ 2 ≤ (∑ i : Fin d, Real.sqrt (A i)) ^ 2 := sq_le_sq' (by
      have hV_sum : 0 ≤ ∑ i : Fin d, V i := Finset.sum_nonneg fun i _ ↦ hV i
      linarith [h_stoch]) h_stoch
  exact (h_sq_stoch.trans h_cs).trans h_step1

/-- Optimal unit-trace Gaussian noise for `hypercubeSet U V` ($V_l \ge 0$ with some $V_l > 0$):
choosing basis $U$ and $\sigma_l = \sqrt{V_l / \sum_{j=1}^d V_j}$ keeps zero-variance directions
orthogonal to `hypercubeSet U V`, satisfies $\sum_{l=1}^d \sigma_l^2 = 1$, and achieves the
global minimum worst-case privacy loss $(\sum_{l=1}^d V_l)^2$. -/
theorem gaussianSetLoss_hypercubeSet_optimal {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {V : Fin d → ℝ} (hV : ∀ l : Fin d, 0 ≤ V l) (hV_pos : ∃ l : Fin d, 0 < V l) :
    let σ_opt : Fin d → ℝ := fun l ↦ Real.sqrt (V l / ∑ j : Fin d, V j)
    (∀ s ∈ hypercubeSet U V, ∀ l : Fin d, σ_opt l = 0 → ⟪s, U l⟫ = 0) ∧
      (∑ l : Fin d, (σ_opt l) ^ 2 = 1) ∧
      gaussianSetLoss U σ_opt (hypercubeSet U V) = (∑ l : Fin d, V l) ^ 2 ∧
      (∀ (W : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ),
        (∀ s ∈ hypercubeSet U V, ∀ i : Fin d, σ i = 0 → ⟪s, W i⟫ = 0) →
        (∑ i : Fin d, (σ i) ^ 2 = 1) →
        gaussianSetLoss U σ_opt (hypercubeSet U V) ≤ gaussianSetLoss W σ (hypercubeSet U V)) := by
  intro σ_opt
  have hV_sum_pos : 0 < ∑ j : Fin d, V j := by
    rcases hV_pos with ⟨l₀, hl₀⟩
    exact lt_of_lt_of_le hl₀ (Finset.single_le_sum (fun j _ ↦ hV j) (Finset.mem_univ l₀))
  have h_sq : ∀ l : Fin d, (σ_opt l) ^ 2 = V l / ∑ j : Fin d, V j := fun l ↦
    Real.sq_sqrt (div_nonneg (hV l) hV_sum_pos.le)
  have h_orth : ∀ s ∈ hypercubeSet U V, ∀ l : Fin d, σ_opt l = 0 → ⟪s, U l⟫ = 0 := by
    intro s hs l hl
    have hdiv0 : V l / ∑ j : Fin d, V j = 0 := by rw [← h_sq l, hl, zero_pow two_ne_zero]
    have hVl : V l = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right hV_sum_pos.ne'
    exact abs_eq_zero.mp (le_antisymm (hVl ▸ hs l) (abs_nonneg _))
  have h_sum : ∑ l : Fin d, (σ_opt l) ^ 2 = 1 := by
    simp_rw [h_sq, ← Finset.sum_div, div_self hV_sum_pos.ne']
  have h_loss_eq : gaussianSetLoss U σ_opt (hypercubeSet U V) = (∑ l : Fin d, V l) ^ 2 := by
    apply le_antisymm
    · rw [gaussianSetLoss_le_iff U σ_opt (nonempty_hypercubeSet U hV) (isBounded_hypercubeSet U V)]
      intro s hs; unfold gaussianPointLoss
      have h_term : ∀ l : Fin d, (⟪s, U l⟫ / σ_opt l) ^ 2 ≤ V l * (∑ j : Fin d, V j) := fun l ↦ by
        by_cases hVl : V l = 0
        · have h_in0 : ⟪s, U l⟫ = 0 := abs_eq_zero.mp (le_antisymm (hVl ▸ hs l) (abs_nonneg _))
          simp [h_in0, hVl]
        · rw [div_pow, h_sq l, div_div_eq_mul_div]
          have h_inner_sq : ⟪s, U l⟫ ^ 2 ≤ (V l) ^ 2 := by
            rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg ⟪s, U l⟫, hV l]) (hs l)
          have h_div := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right h_inner_sq hV_sum_pos.le) (hV l)
          have h_cancel : (V l) ^ 2 * (∑ j : Fin d, V j) / V l = V l * (∑ j : Fin d, V j) := by
            rw [sq, mul_assoc, mul_div_cancel_left₀ _ hVl]
          rwa [h_cancel] at h_div
      calc ∑ l : Fin d, (⟪s, U l⟫ / σ_opt l) ^ 2
        _ ≤ ∑ l : Fin d, V l * (∑ j : Fin d, V j) := Finset.sum_le_sum fun l _ ↦ h_term l
        _ = (∑ l : Fin d, V l) ^ 2 := by rw [← Finset.sum_mul, sq]
    · exact sq_sum_le_gaussianSetLoss_hypercubeSet U U hV h_orth h_sum
  refine ⟨h_orth, h_sum, h_loss_eq, fun W σ hσ hσ_sum ↦ ?_⟩
  rw [h_loss_eq]; exact sq_sum_le_gaussianSetLoss_hypercubeSet U W hV hσ hσ_sum

private theorem mul_sqrt_div {x c : ℝ} (hc : 0 < c) :
    c * Real.sqrt (x / c) = Real.sqrt (x * c) := by
  have h_eq : x * c = c ^ 2 * (x / c) := by have hc_ne : c ≠ 0 := ne_of_gt hc; field_simp
  rw [h_eq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq (le_of_lt hc)]

/-- Optimal $(\alpha, \varepsilon)$-RDP Gaussian noise variance for `hypercubeSet U V`
($V_l \ge 0$): with $b_0 = \sqrt{\alpha / (2 \varepsilon)}$ and
$\sigma_l = b_0 \sqrt{V_l \sum_{j=1}^d V_j}$, zero-variance directions are orthogonal to the
hypercube, the noise satisfies $(\alpha, \varepsilon)$-RDP (with equality whenever some $V_l > 0$),
and it minimizes total variance $\sum_{l=1}^d \sigma_l^2 = b_0^2 (\sum_{l=1}^d V_l)^2$. -/
theorem optimal_gaussian_variance_hypercubeSet {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {V : Fin d → ℝ} (hV : ∀ l : Fin d, 0 ≤ V l) {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    let b₀ := Real.sqrt (α / (2 * ε))
    let σ_opt : Fin d → ℝ := fun l ↦ b₀ * Real.sqrt (V l * ∑ j : Fin d, V j)
    (∀ s ∈ hypercubeSet U V, ∀ l : Fin d, σ_opt l = 0 → ⟪s, U l⟫ = 0) ∧
      (α / 2) * gaussianSetLoss U σ_opt (hypercubeSet U V) ≤ ε ∧
      ((∃ l : Fin d, 0 < V l) → (α / 2) * gaussianSetLoss U σ_opt (hypercubeSet U V) = ε) ∧
      (∑ l : Fin d, (σ_opt l) ^ 2 = b₀ ^ 2 * (∑ l : Fin d, V l) ^ 2) ∧
      (∀ (W : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ),
        (∀ s ∈ hypercubeSet U V, ∀ i : Fin d, σ i = 0 → ⟪s, W i⟫ = 0) →
        (α / 2) * gaussianSetLoss W σ (hypercubeSet U V) ≤ ε →
        ∑ l : Fin d, (σ_opt l) ^ 2 ≤ ∑ i : Fin d, (σ i) ^ 2) := by
  intro b₀ σ_opt
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have hb₀_pos : 0 < b₀ := Real.sqrt_pos.mpr (div_pos hα_pos (by linarith))
  have hV_sum_nn : 0 ≤ ∑ j : Fin d, V j := Finset.sum_nonneg fun j _ ↦ hV j
  have hb₀_sq : b₀ ^ 2 = α / (2 * ε) := Real.sq_sqrt (div_nonneg (le_of_lt hα_pos) (by linarith))
  have h_orth : ∀ s ∈ hypercubeSet U V, ∀ l : Fin d, σ_opt l = 0 → ⟪s, U l⟫ = 0 := by
    intro s hs l hl
    have hsqrt0 : Real.sqrt (V l * ∑ j : Fin d, V j) = 0 :=
      (mul_eq_zero.mp hl).resolve_left hb₀_pos.ne'
    have hmul0 : V l * ∑ j : Fin d, V j = 0 := by
      rw [← Real.sq_sqrt (mul_nonneg (hV l) hV_sum_nn), hsqrt0, zero_pow two_ne_zero]
    have hVl : V l = 0 := (mul_eq_zero.mp hmul0).elim id fun hsum0 ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hV j).mp hsum0 l (Finset.mem_univ l)
    exact abs_eq_zero.mp (le_antisymm (hVl ▸ hs l) (abs_nonneg _))
  have h_eq : (∃ l : Fin d, 0 < V l) →
      (α / 2) * gaussianSetLoss U σ_opt (hypercubeSet U V) = ε := fun hV_pos ↦ by
    have hV_sum_pos : 0 < ∑ j : Fin d, V j := by
      rcases hV_pos with ⟨l₀, hl₀⟩
      exact lt_of_lt_of_le hl₀ (Finset.single_le_sum (fun j _ ↦ hV j) (Finset.mem_univ l₀))
    let σ_cube : Fin d → ℝ := fun l ↦ Real.sqrt (V l / ∑ j : Fin d, V j)
    have h_scale : σ_opt = fun l ↦ (b₀ * ∑ j : Fin d, V j) * σ_cube l := by
      ext l; dsimp [σ_opt, σ_cube]; rw [mul_assoc, mul_sqrt_div hV_sum_pos]
    rw [h_scale, gaussianSetLoss_smul_sigma,
      (gaussianSetLoss_hypercubeSet_optimal U hV hV_pos).2.2.1]
    have h_ne : (∑ j : Fin d, V j) ≠ 0 := hV_sum_pos.ne'
    have hα_ne : α ≠ 0 := hα_pos.ne'
    have hε_ne : ε ≠ 0 := hε.ne'
    rw [mul_pow, hb₀_sq]; field_simp
  have h_le : (α / 2) * gaussianSetLoss U σ_opt (hypercubeSet U V) ≤ ε := by
    by_cases hV_pos : ∃ l : Fin d, 0 < V l
    · exact le_of_eq (h_eq hV_pos)
    · have hV0 : ∀ l : Fin d, V l = 0 := fun l ↦
        le_antisymm (not_lt.mp fun h ↦ hV_pos ⟨l, h⟩) (hV l)
      have hloss0 : gaussianSetLoss U σ_opt (hypercubeSet U V) ≤ 0 := by
        rw [gaussianSetLoss_le_iff U σ_opt (nonempty_hypercubeSet U hV)
          (isBounded_hypercubeSet U V)]
        intro s hs; unfold gaussianPointLoss
        exact Finset.sum_nonpos fun l _ ↦ by
          have hin0 : ⟪s, U l⟫ = 0 := abs_eq_zero.mp (le_antisymm (hV0 l ▸ hs l) (abs_nonneg _))
          simp [hin0]
      nlinarith
  have h_opt_sum : ∑ l : Fin d, (σ_opt l) ^ 2 = b₀ ^ 2 * (∑ l : Fin d, V l) ^ 2 := by
    calc ∑ l : Fin d, (σ_opt l) ^ 2
      _ = ∑ l : Fin d, b₀ ^ 2 * (V l * ∑ j : Fin d, V j) := Finset.sum_congr rfl fun l _ ↦ by
        dsimp [σ_opt]; rw [mul_pow, Real.sq_sqrt (mul_nonneg (hV l) hV_sum_nn)]
      _ = b₀ ^ 2 * (∑ l : Fin d, V l) ^ 2 := by rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  refine ⟨h_orth, h_le, h_eq, h_opt_sum, fun W σ hσ h_rdp ↦ ?_⟩
  rw [h_opt_sum]
  exact variance_ge_of_unit_trace_lower_bound W
    (fun σ_u h_u_orth h_u_sum ↦ sq_sum_le_gaussianSetLoss_hypercubeSet U W hV h_u_orth h_u_sum)
    (fun hzero ↦ by
      have hV0 : ∀ l : Fin d, V l = 0 := fun l ↦ by
        have h1 := hzero (V l • U l) (smul_basis_mem_hypercubeSet U hV l)
        exact (smul_eq_zero.mp h1).resolve_right
          (norm_ne_zero_iff.mp (by rw [U.orthonormal.1 l]; norm_num))
      simp [hV0]) hα hε hσ h_rdp

end Papers.arxiv_2309_02672
