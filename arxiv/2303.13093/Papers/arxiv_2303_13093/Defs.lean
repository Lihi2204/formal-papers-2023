module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Ziyin, Botao Li, Tomer Galanti,
   Masahito Ueda, "Type-II Saddles and Probabilistic Stability of Stochastic Gradient Descent",
   arXiv:2303.13093 (v4), https://arxiv.org/abs/2303.13093. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Ergodic.ExtendedSubadditive
public import PaperLib.Probability.Ergodic.LyapunovExponent
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.Order.LocalExtr
public import TauCeti.Probability.Process.PathLaw.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Core Definitions: Type-II Saddles, Linearized SGD, and Stability Notions

This module formalizes the foundational definitions and structural bridges of Ziyin, Li, Galanti,
and Ueda, *Type-II Saddles and Probabilistic Stability of Stochastic Gradient Descent*
(`arXiv:2303.13093v4`, Sections 3 and 4):

- **Type-II saddle points (`IsTypeIISaddle`, Definition 1)**: a parameter vector $\theta$ is a
  Type-II saddle of a per-sample loss $\ell(\theta, x)$ with respect to a projection $P$ onto the
  non-positive eigenspace of the expected Hessian $H(\theta)$ of $L(\theta) =
  \mathbb{E}_{x \sim \mu}[\ell(\theta, x)]$ (`IsNonposEigenspaceProj H P`) if $\ell$ is locally
  integrable, $L$ is locally differentiable and stationary at $\theta$ ($\nabla L(\theta) = 0$),
  (1) $\ell(\cdot, x)$ is differentiable at $\theta$ with $P \nabla_\theta \ell(\theta, x) = 0$
  for every sample $x$, and (2) $\theta$ is not a local minimum of $L$.
- **Linearized and projected SGD dynamics (`linearizedSGDIterate`, `projectedSGDIterate`,
  `clmCocycle`, Eqs. (3)–(4))**: the stochastic linear recursion
  $\theta_{t+1} - \theta^* = (I - \lambda \hat{H}_t)(\theta_t - \theta^*)$ and its
  subspace-projected form
  $P\theta_{t+1} = P\theta_t - \lambda P^\top \hat{H}_t P(\theta_t - \theta^*)$, together with
  equivalence on the image of $P$ and matrix-product representations for general (possibly singular)
  step operators.
- **Probabilistic stability (`IsProbabilisticallyStable`, Definition 2)**: convergence in
  probability $\theta_t \to_p \theta^*$ formalized via `MeasureTheory.TendstoInMeasure`.
- **$L_p$-norm stability (`IsLpStable`, Definition 3)**: convergence of the $p$-th
  absolute moment $\lim_{t \to \infty} \mathbb{E}[\|\theta_t - \theta^*\|^p] = 0$ formalized via
  the extended Lebesgue integral `∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P` (avoiding Bochner-integral
  totalization of infinite moments), together with its Bochner equivalence `isLpStable_iff_bochner`,
  exact finite-dimensional coordinate $\ell_p$-norm equivalence `isLpStable_iff_coord_lp`, and the
  general implication `IsLpStable.isProbabilisticallyStable` (Markov's inequality).
- **Maximal Lyapunov exponent (`maximalLyapunovExponent`, Eq. (9))**: the asymptotic top Lyapunov
  exponent $\Lambda \in [-\infty, \infty)$ of the i.i.d. random (possibly singular) operator
  cocycle $F_t = \prod_{j=0}^{t-1}(I - \lambda \hat{H}_j)$ and its domination of every
  directional exponential growth rate.
- **Canonical equiprobable Bernoulli space (`uniformBoolMeasure`, `bernoulliProductMeasure`)**:
  shared probability space for two-point witnesses across `MomentInstability` and `BilinearPhases`.

## Main declarations

- `Papers.arxiv_2303_13093.IsNonposEigenspaceProj`, `exists_isNonposEigenspaceProj`,
  `unique_isNonposEigenspaceProj`: orthogonal projection onto the non-positive eigenspace of a
  self-adjoint expected Hessian.
- `Papers.arxiv_2303_13093.IsTypeIISaddle`: Definition 1 (Type-II saddle point).
- `Papers.arxiv_2303_13093.linearizedSGDIterate`: linearized SGD sequence (Eq. (3)).
- `Papers.arxiv_2303_13093.clmCocycle`: forward product cocycle for general continuous linear maps.
- `Papers.arxiv_2303_13093.projectedSGDIterate`: projected linearized SGD sequence (Eq. (4)).
- `Papers.arxiv_2303_13093.IsProbabilisticallyStable`: probabilistic stability (Definition 2).
- `Papers.arxiv_2303_13093.IsLpStable`: $L_p$-norm stability (Definition 3).
- `Papers.arxiv_2303_13093.isLpStable_iff_bochner`, `isLpStable_iff_coord_lp`: Bochner and
  coordinate $\ell_p$-norm characterizations of `IsLpStable`.
- `Papers.arxiv_2303_13093.IsLpStable.isProbabilisticallyStable`: moment stability implies
  probabilistic stability.
- `Papers.arxiv_2303_13093.maximalLyapunovExponent`: maximal Lyapunov exponent $\Lambda \in
  [-\infty, \infty)$ for general step operators (Eq. (9)).
- `Papers.arxiv_2303_13093.uniformBoolMeasure`, `bernoulliProductMeasure`: shared equiprobable
  Bernoulli product space.

## Source correspondence

Corresponds to `version5_arxiv.tex` (`arXiv:2303.13093v4`):
- Definition 1 (`lines 160–163`): `IsNonposEigenspaceProj`, `exists_isNonposEigenspaceProj`,
  `unique_isNonposEigenspaceProj`, `IsTypeIISaddle`, `isTypeIISaddle_def`, `isTypeIISaddle_iff`,
  `isTypeIISaddle_id_iff`.
- Eq. (3) (`line 158`) & Eq. (4) (`line 169`): `linearizedSGDIterate`, `linearizedSGDIterate_zero`,
  `linearizedSGDIterate_succ`, `clmCocycle`, `linearizedSGDIterate_sub_eq_clmCocycle`,
  `linearizedSGDIterate_sub_eq_operatorCocycle`, `projectedSGDIterate`, `projectedSGDIterate_zero`,
  `projectedSGDIterate_succ`, `projectedSGDIterate_eq_linearized`.
- Definition 2 (`lines 191–195`): `IsProbabilisticallyStable`, `isProbabilisticallyStable_def`,
  `isProbabilisticallyStable_iff`, `isProbabilisticallyStable_iff_measureReal_norm`,
  `isProbabilisticallyStable_iff_measureReal_lt`.
- Definition 3 (`lines 197–200`) & moment-to-probability implication (`line 254`):
  `IsLpStable`, `isLpStable_def`, `isLpStable_iff`, `isLpStable_iff_bochner`,
  `isLpStable_iff_coord_lp`, `IsLpStable.isProbabilisticallyStable`.
- Eq. (9) (`line 278`): `maximalLyapunovExponent`, `maximalLyapunovExponent_def`,
  `integral_log_norm_cocycle_apply_div_le`.

## Formalization Notes

- Definition 3 (`version5_arxiv.tex:199`) writes the coordinate $\ell_p$ norm $\|\cdot\|_p^p$ while
  Appendix B.2 (`line 736`) uses the ambient normed-space norm $\|\cdot\|^p$;
  `isLpStable_iff_coord_lp` proves exact equivalence on `EuclideanSpace ℝ (Fin d)` for all
  `p > 0`.
-/

public section

namespace Papers.arxiv_2303_13093

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Type-II Saddle Points (Definition 1) -/

section NonposEigenspaceProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Characterization of the orthogonal projection `P : E →L[ℝ] E` onto the non-positive
eigenspace of an expected Hessian operator `H : E →L[ℝ] E`:
1. `P` is idempotent (`P ∘ P = P`),
2. `P` is self-adjoint (`⟪P u, v⟫ = ⟪u, P v⟫`),
3. `P` commutes with `H` (`P (H v) = H (P v)`),
4. `H` is negative semidefinite on the image of `P` (`⟪P v, H (P v)⟫ ≤ 0`),
5. `H` is strictly positive definite on the kernel of `P` (`P v = 0 → v ≠ 0 → 0 < ⟪v, H v⟫`). -/
@[expose] def IsNonposEigenspaceProj (H P : E →L[ℝ] E) : Prop :=
  IsIdempotentElem P ∧
    (∀ u v : E, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ) ∧
    (∀ v : E, P (H v) = H (P v)) ∧
    (∀ v : E, ⟪P v, H (P v)⟫_ℝ ≤ 0) ∧
    (∀ v : E, P v = 0 → v ≠ 0 → 0 < ⟪v, H v⟫_ℝ)

/-- Definitional expansion of `IsNonposEigenspaceProj`. -/
lemma isNonposEigenspaceProj_def (H P : E →L[ℝ] E) :
    IsNonposEigenspaceProj H P =
      (IsIdempotentElem P ∧
        (∀ u v : E, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ) ∧
        (∀ v : E, P (H v) = H (P v)) ∧
        (∀ v : E, ⟪P v, H (P v)⟫_ℝ ≤ 0) ∧
        (∀ v : E, P v = 0 → v ≠ 0 → 0 < ⟪v, H v⟫_ℝ)) := rfl

/-- Characterization of `IsNonposEigenspaceProj`. -/
lemma isNonposEigenspaceProj_iff {H P : E →L[ℝ] E} :
    IsNonposEigenspaceProj H P ↔
      IsIdempotentElem P ∧
        (∀ u v : E, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ) ∧
        (∀ v : E, P (H v) = H (P v)) ∧
        (∀ v : E, ⟪P v, H (P v)⟫_ℝ ≤ 0) ∧
        (∀ v : E, P v = 0 → v ≠ 0 → 0 < ⟪v, H v⟫_ℝ) := Iff.rfl

/-- `ContinuousLinearMap.id ℝ E` is the non-positive eigenspace projection of `H` iff `H` is
negative semidefinite everywhere. -/
theorem isNonposEigenspaceProj_id_iff {H : E →L[ℝ] E} :
    IsNonposEigenspaceProj H (ContinuousLinearMap.id ℝ E) ↔
      ∀ v : E, ⟪v, H v⟫_ℝ ≤ 0 := by
  have hidem : IsIdempotentElem (ContinuousLinearMap.id ℝ E) := by
    change ContinuousLinearMap.id ℝ E * ContinuousLinearMap.id ℝ E = ContinuousLinearMap.id ℝ E
    exact ContinuousLinearMap.comp_id _
  simp [isNonposEigenspaceProj_iff, hidem]

/-- **Existence of the non-positive eigenspace projection**: on any finite-dimensional real inner
product space `E`, every self-adjoint operator `H : E →L[ℝ] E` admits an orthogonal projection `P`
satisfying `IsNonposEigenspaceProj H P`. -/
theorem exists_isNonposEigenspaceProj [FiniteDimensional ℝ E] {H : E →L[ℝ] E}
    (hH : ∀ u v : E, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ) :
    ∃ P : E →L[ℝ] E, IsNonposEigenspaceProj H P := by
  classical
  have hT : (H : E →ₗ[ℝ] E).IsSymmetric := hH
  let b := hT.eigenvectorBasis rfl
  let μ := hT.eigenvalues rfl
  let P_lin : E →ₗ[ℝ] E :=
    { toFun := fun v ↦ ∑ i : Fin (Module.finrank ℝ E), if μ i ≤ 0 then ⟪b i, v⟫_ℝ • b i else 0
      map_add' := fun u v ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp [inner_add_right, add_smul]
      map_smul' := fun c v ↦ by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp [inner_smul_right, smul_smul] }
  let P : E →L[ℝ] E := LinearMap.toContinuousLinearMap P_lin
  have hP_apply : ∀ v, P v =
      ∑ i : Fin (Module.finrank ℝ E), if μ i ≤ 0 then ⟪b i, v⟫_ℝ • b i else 0 := fun _ ↦ rfl
  have hbb : ∀ i j, ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := orthonormal_iff_ite.mp b.orthonormal
  have hinner_bP : ∀ j v, ⟪b j, P v⟫_ℝ = if μ j ≤ 0 then ⟪b j, v⟫_ℝ else 0 := by
    intro j v
    rw [hP_apply, inner_sum]
    simp only [apply_ite (fun x ↦ ⟪b j, x⟫_ℝ), inner_zero_right, inner_smul_right]
    rw [Finset.sum_eq_single j]
    · rw [hbb j j]; simp
    · intro i _ hij
      split_ifs <;> simp [hbb, hij.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hHb : ∀ i, H (b i) = μ i • b i := fun i ↦ hT.apply_eigenvectorBasis rfl i
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · ext v
    change P (P v) = P v
    conv_lhs => rw [hP_apply]
    conv_rhs => rw [hP_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hinner_bP]
    split_ifs <;> simp
  · intro u v
    rw [hP_apply, hP_apply, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [real_inner_comm (b i) u, real_inner_comm v (b i), mul_comm]
    · simp
  · intro v
    rw [hP_apply, hP_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · simp only [map_smul, hHb, smul_smul]
      rw [← hH (b i) v, hHb, inner_smul_left, RCLike.conj_to_real, mul_comm (μ i)]
    · simp
  · intro v
    have hHPv : H (P v) =
        ∑ i : Fin (Module.finrank ℝ E), if μ i ≤ 0 then (μ i * ⟪b i, v⟫_ℝ) • b i else 0 := by
      rw [hP_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · simp [map_smul, hHb, smul_smul, mul_comm]
      · simp
    rw [hHPv]
    nth_rw 1 [hP_apply]
    rw [sum_inner]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    split_ifs with hi
    · rw [inner_sum, Finset.sum_eq_single i]
      · simp only [ite_eq_left hi, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          hbb i i, ↓reduceIte, mul_one]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hi (sq_nonneg ⟪b i, v⟫_ℝ)]
      · intro j _ hji
        split_ifs <;> simp [inner_smul_left, inner_smul_right, hbb, hji.symm]
      · intro hi'
        exact absurd (Finset.mem_univ i) hi'
    · simp
  · intro v hPv hv_ne
    have hzero_le : ∀ i, μ i ≤ 0 → ⟪b i, v⟫_ℝ = 0 := by
      intro i hi
      have h := hinner_bP i v
      rw [hPv, inner_zero_right, ite_eq_left hi] at h
      exact h.symm
    have hv_exp : v = ∑ i : Fin (Module.finrank ℝ E), ⟪b i, v⟫_ℝ • b i :=
      (b.sum_repr' v).symm
    have hHv_exp : H v = ∑ i : Fin (Module.finrank ℝ E), (μ i * ⟪b i, v⟫_ℝ) • b i := by
      nth_rw 1 [hv_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hHb, smul_smul, mul_comm]
    have hinner_eq : ⟪v, H v⟫_ℝ = ∑ i : Fin (Module.finrank ℝ E), μ i * ⟪b i, v⟫_ℝ ^ 2 := by
      rw [hHv_exp]
      nth_rw 1 [hv_exp]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hbb i i, ↓reduceIte,
          mul_one]
        ring
      · intro j _ hji
        simp [inner_smul_left, inner_smul_right, hbb, hji.symm]
      · intro hi'
        exact absurd (Finset.mem_univ i) hi'
    have hex : ∃ i₀ : Fin (Module.finrank ℝ E), ⟪b i₀, v⟫_ℝ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv_ne
      rw [hv_exp]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, zero_smul]
    rcases hex with ⟨i₀, hi₀⟩
    have hμ₀ : 0 < μ i₀ := by
      by_contra hle
      exact hi₀ (hzero_le i₀ (not_lt.mp hle))
    have hterm_nonneg : ∀ i, 0 ≤ μ i * ⟪b i, v⟫_ℝ ^ 2 := by
      intro i
      by_cases hi : μ i ≤ 0
      · rw [hzero_le i hi]; simp
      · exact mul_nonneg (not_le.mp hi).le (sq_nonneg _)
    have hterm_pos : 0 < μ i₀ * ⟪b i₀, v⟫_ℝ ^ 2 :=
      mul_pos hμ₀ (sq_pos_of_ne_zero hi₀)
    rw [hinner_eq]
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun i _ ↦ hterm_nonneg i) (Finset.mem_univ i₀))

/-- **Uniqueness of the non-positive eigenspace projection**: on a finite-dimensional real inner
product space `E`, a self-adjoint operator `H : E →L[ℝ] E` has at most one projection `P`
satisfying `IsNonposEigenspaceProj H P`. -/
theorem unique_isNonposEigenspaceProj [FiniteDimensional ℝ E] {H P₁ P₂ : E →L[ℝ] E}
    (hH : ∀ u v : E, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ)
    (hP₁ : IsNonposEigenspaceProj H P₁) (hP₂ : IsNonposEigenspaceProj H P₂) :
    P₁ = P₂ := by
  have hT : (H : E →ₗ[ℝ] E).IsSymmetric := hH
  let b := hT.eigenvectorBasis rfl
  let μ := hT.eigenvalues rfl
  have hPe : ∀ {P : E →L[ℝ] E}, IsNonposEigenspaceProj H P →
      ∀ i, P (b i) = if μ i ≤ 0 then b i else 0 := by
    intro P ⟨hIdem, _, hComm, hLe, hGt⟩ i
    have hP_apply : ∀ x, P (P x) = P x := fun x ↦ congrFun (congrArg DFunLike.coe hIdem) x
    have hHb : H (b i) = μ i • b i := hT.apply_eigenvectorBasis rfl i
    have hHP : H (P (b i)) = μ i • P (b i) := by
      rw [← hComm, hHb, map_smul]
    by_cases hi : μ i ≤ 0
    · rw [ite_eq_left hi]
      have hker : P (b i - P (b i)) = 0 := by rw [map_sub, hP_apply, sub_self]
      have hHv : H (b i - P (b i)) = μ i • (b i - P (b i)) := by
        rw [map_sub, hHb, hHP, smul_sub]
      by_contra hne
      have hsub_ne : b i - P (b i) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hpos := hGt (b i - P (b i)) hker hsub_ne
      rw [hHv, inner_smul_right] at hpos
      have hnonpos : μ i * ‖b i - P (b i)‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hi (sq_nonneg _)
      rw [real_inner_self_eq_norm_sq] at hpos
      linarith
    · rw [ite_eq_right hi]
      have hμ_pos : 0 < μ i := not_le.mp hi
      have hnonpos := hLe (b i)
      rw [hHP, inner_smul_right, real_inner_self_eq_norm_sq] at hnonpos
      have hnorm0 : ‖P (b i)‖ = 0 := by
        by_contra hne
        have hpos : 0 < μ i * ‖P (b i)‖ ^ 2 := mul_pos hμ_pos (sq_pos_of_ne_zero hne)
        linarith
      exact norm_eq_zero.mp hnorm0
  ext v
  rw [(b.sum_repr' v).symm, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_smul, hPe hP₁ i, hPe hP₂ i]

end NonposEigenspaceProj

section TypeIISaddle

variable {E χ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace χ]

/-- If `L : E → ℝ` is twice continuously differentiable at `θ`, then `fderiv ℝ (gradient L) θ`
is the Hessian of `L` at `θ` and is self-adjoint. -/
theorem hasFDerivAt_and_isSelfAdjoint_gradient_of_contDiffAt {L : E → ℝ} {θ : E}
    (hL : ContDiffAt ℝ 2 L θ) :
    HasFDerivAt (gradient L) (fderiv ℝ (gradient L) θ) θ ∧
      ∀ u v : E, ⟪fderiv ℝ (gradient L) θ u, v⟫_ℝ = ⟪u, fderiv ℝ (gradient L) θ v⟫_ℝ := by
  have hgrad_eq : gradient L = fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ L x) := rfl
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ L) θ :=
    (hL.fderiv_right (m := 1) (by rw [show (1 : WithTop ℕ∞) + 1 = 2 from rfl])).differentiableAt
      one_ne_zero
  let toDualSymm : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  have hgrad_has : HasFDerivAt (gradient L) (toDualSymm.comp (fderiv ℝ (fderiv ℝ L) θ)) θ := by
    rw [hgrad_eq]
    exact toDualSymm.hasFDerivAt.comp θ hfderiv_diff.hasFDerivAt
  refine ⟨hgrad_has.fderiv ▸ hgrad_has, fun u v ↦ ?_⟩
  have hsymm := hL.isSymmSndFDerivAt (n := 2) (by simp)
  rw [hgrad_has.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ L) θ u), v⟫_ℝ =
    ⟪u, (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ L) θ v)⟫_ℝ
  rw [InnerProductSpace.toDual_symm_apply]
  conv_rhs => rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  exact hsymm.eq u v

omit [CompleteSpace E] in
/-- If `L : E → ℝ` is twice continuously differentiable at `θ`, then `L` is differentiable on a
neighborhood of `θ`. -/
theorem eventually_differentiableAt_of_contDiffAt {L : E → ℝ} {θ : E}
    (hL : ContDiffAt ℝ 2 L θ) :
    ∀ᶠ θ' in 𝓝 θ, DifferentiableAt ℝ L θ' :=
  (hL.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp)

/-- **Definition 1 (Type-II saddle point).** Given a per-sample loss `ℓ : E → χ → ℝ`, a data
distribution `μ : Measure χ`, a projection `P : E →L[ℝ] E`, and a parameter `θ : E`, `θ` is a
*Type-II saddle* with respect to `P` if:
0. `ℓ θ'` is `μ`-integrable and `L θ' := ∫ x, ℓ θ' x ∂μ` is differentiable on a neighborhood of
   `θ`, `θ` is a stationary point of `L` (`gradient L θ = 0`, `version5_arxiv.tex:149`), and `P`
   is the orthogonal projection onto the non-positive eigenspace of the expected Hessian
   `H(θ) = Hess L θ` (`IsNonposEigenspaceProj H P`),
1. for every `x : χ`, `θ' ↦ ℓ θ' x` is differentiable at `θ` and
   `P (gradient (fun θ' ↦ ℓ θ' x) θ) = 0` (zero projected gradient noise at `θ`),
2. `¬ IsLocalMin (fun θ' ↦ ∫ x, ℓ θ' x ∂μ) θ` (`θ` is not a local minimum of the expected loss). -/
@[expose] def IsTypeIISaddle (ℓ : E → χ → ℝ) (μ : Measure χ) (P : E →L[ℝ] E) (θ : E) : Prop :=
  (∀ᶠ θ' in 𝓝 θ, Integrable (ℓ θ') μ) ∧
  (∀ᶠ θ' in 𝓝 θ, DifferentiableAt ℝ (fun θ'' ↦ ∫ x, ℓ θ'' x ∂μ) θ') ∧
  gradient (fun θ' ↦ ∫ x, ℓ θ' x ∂μ) θ = 0 ∧
  (∃ H : E →L[ℝ] E,
    HasFDerivAt (gradient (fun θ' ↦ ∫ x, ℓ θ' x ∂μ)) H θ ∧
    IsNonposEigenspaceProj H P) ∧
  (∀ x : χ, DifferentiableAt ℝ (fun θ' ↦ ℓ θ' x) θ ∧
    P (gradient (fun θ' ↦ ℓ θ' x) θ) = 0) ∧
  ¬ IsLocalMin (fun θ' ↦ ∫ x, ℓ θ' x ∂μ) θ

/-- Definitional expansion of `IsTypeIISaddle`. -/
lemma isTypeIISaddle_def (ℓ : E → χ → ℝ) (μ : Measure χ) (P : E →L[ℝ] E) (θ : E) :
    IsTypeIISaddle ℓ μ P θ =
      ((∀ᶠ θ' in 𝓝 θ, Integrable (ℓ θ') μ) ∧
      (∀ᶠ θ' in 𝓝 θ, DifferentiableAt ℝ (fun θ'' ↦ ∫ x, ℓ θ'' x ∂μ) θ') ∧
      gradient (fun θ' ↦ ∫ x, ℓ θ' x ∂μ) θ = 0 ∧
      (∃ H : E →L[ℝ] E,
        HasFDerivAt (gradient (fun θ' ↦ ∫ x, ℓ θ' x ∂μ)) H θ ∧
        IsNonposEigenspaceProj H P) ∧
      (∀ x : χ, DifferentiableAt ℝ (fun θ' ↦ ℓ θ' x) θ ∧
        P (gradient (fun θ' ↦ ℓ θ' x) θ) = 0) ∧
      ¬ IsLocalMin (fun θ' ↦ ∫ x, ℓ θ' x ∂μ) θ) := rfl

/-- Characterization of `IsTypeIISaddle`. -/
lemma isTypeIISaddle_iff {ℓ : E → χ → ℝ} {μ : Measure χ} {P : E →L[ℝ] E} {θ : E} :
    IsTypeIISaddle ℓ μ P θ ↔
      (∀ᶠ θ' in 𝓝 θ, Integrable (ℓ θ') μ) ∧
      (∀ᶠ θ' in 𝓝 θ, DifferentiableAt ℝ (fun θ'' ↦ ∫ x, ℓ θ'' x ∂μ) θ') ∧
      gradient (fun θ' ↦ ∫ x, ℓ θ' x ∂μ) θ = 0 ∧
      (∃ H : E →L[ℝ] E,
        HasFDerivAt (gradient (fun θ' ↦ ∫ x, ℓ θ' x ∂μ)) H θ ∧
        IsNonposEigenspaceProj H P) ∧
      (∀ x : χ, DifferentiableAt ℝ (fun θ' ↦ ℓ θ' x) θ ∧
        P (gradient (fun θ' ↦ ℓ θ' x) θ) = 0) ∧
      ¬ IsLocalMin (fun θ' ↦ ∫ x, ℓ θ' x ∂μ) θ := Iff.rfl

/-- Full-space Type-II saddle characterization (`P = id`, recovering Eq. (3)): `θ` is a Type-II
saddle with respect to `ContinuousLinearMap.id ℝ E` iff `ℓ` is locally integrable, the expected
loss is locally differentiable and stationary at `θ` with negative semidefinite Hessian `H`, every
sample loss is differentiable at `θ` with `gradient (fun θ' ↦ ℓ θ' x) θ = 0`, and `θ` is not a
local minimum of the expected loss. -/
theorem isTypeIISaddle_id_iff {ℓ : E → χ → ℝ} {μ : Measure χ} {θ : E} :
    IsTypeIISaddle ℓ μ (ContinuousLinearMap.id ℝ E) θ ↔
      (∀ᶠ θ' in 𝓝 θ, Integrable (ℓ θ') μ) ∧
      (∀ᶠ θ' in 𝓝 θ, DifferentiableAt ℝ (fun θ'' ↦ ∫ x, ℓ θ'' x ∂μ) θ') ∧
      gradient (fun θ' ↦ ∫ x, ℓ θ' x ∂μ) θ = 0 ∧
      (∃ H : E →L[ℝ] E,
        HasFDerivAt (gradient (fun θ' ↦ ∫ x, ℓ θ' x ∂μ)) H θ ∧ ∀ v : E, ⟪v, H v⟫_ℝ ≤ 0) ∧
      (∀ x : χ, DifferentiableAt ℝ (fun θ' ↦ ℓ θ' x) θ ∧
        gradient (fun θ' ↦ ℓ θ' x) θ = 0) ∧
      ¬ IsLocalMin (fun θ' ↦ ∫ x, ℓ θ' x ∂μ) θ := by
  simp [isTypeIISaddle_iff, isNonposEigenspaceProj_id_iff]

end TypeIISaddle

/-! ### 2. Linearized and Projected SGD Dynamics (Eqs. (3)–(4)) -/

section LinearizedSGD

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Linearized SGD dynamics around a stationary point `θ_star` (Eq. (3)).** Given a learning
rate `λ : ℝ`, a sequence of random step Hessians `H_hat : ℕ → Ω → E →L[ℝ] E`, and an initial
parameter `θ₀ : E`, the linearized SGD sequence `θ_t` satisfies `θ₀(ω) = θ₀` and
`θ_{t+1}(ω) = θ_t(ω) - λ • H_hat t ω (θ_t(ω) - θ_star)`. -/
@[expose] def linearizedSGDIterate (lam : ℝ) (H_hat : ℕ → Ω → E →L[ℝ] E) (θ_star θ₀ : E) :
    ℕ → Ω → E
  | 0, _ => θ₀
  | t + 1, ω =>
      let prev := linearizedSGDIterate lam H_hat θ_star θ₀ t ω
      prev - lam • H_hat t ω (prev - θ_star)

/-- At `t = 0`, `linearizedSGDIterate` equals the initial parameter `θ₀`. -/
@[simp, grind =]
lemma linearizedSGDIterate_zero (lam : ℝ) (H_hat : ℕ → Ω → E →L[ℝ] E) (θ_star θ₀ : E) (ω : Ω) :
    linearizedSGDIterate lam H_hat θ_star θ₀ 0 ω = θ₀ := rfl

/-- One-step recursion for `linearizedSGDIterate`. -/
@[simp, grind =]
lemma linearizedSGDIterate_succ (lam : ℝ) (H_hat : ℕ → Ω → E →L[ℝ] E) (θ_star θ₀ : E)
    (t : ℕ) (ω : Ω) :
    linearizedSGDIterate lam H_hat θ_star θ₀ (t + 1) ω =
      linearizedSGDIterate lam H_hat θ_star θ₀ t ω -
        lam • H_hat t ω (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) := rfl

/-- Centered one-step multiplicative recursion
`θ_{t+1} - θ_star = (I - λ H_hat t) (θ_t - θ_star)`. -/
theorem linearizedSGDIterate_sub_succ (lam : ℝ) (H_hat : ℕ → Ω → E →L[ℝ] E) (θ_star θ₀ : E)
    (t : ℕ) (ω : Ω) :
    linearizedSGDIterate lam H_hat θ_star θ₀ (t + 1) ω - θ_star =
      (ContinuousLinearMap.id ℝ E - lam • H_hat t ω)
        (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) := by
  simp only [linearizedSGDIterate_succ, sub_apply, ContinuousLinearMap.id_apply, smul_apply]
  abel

/-- Forward product cocycle `B_{t-1} ∘ ... ∘ B_0` for a sequence of general (possibly singular)
continuous linear operators `B : ℕ → Ω → E →L[ℝ] E`. -/
@[expose] def clmCocycle (B : ℕ → Ω → E →L[ℝ] E) : ℕ → Ω → E →L[ℝ] E
  | 0, _ => ContinuousLinearMap.id ℝ E
  | t + 1, ω => (B t ω).comp (clmCocycle B t ω)

/-- At `t = 0`, `clmCocycle` equals `ContinuousLinearMap.id ℝ E`. -/
@[simp, grind =]
lemma clmCocycle_zero (B : ℕ → Ω → E →L[ℝ] E) (ω : Ω) :
    clmCocycle B 0 ω = ContinuousLinearMap.id ℝ E := rfl

/-- One-step recursion for `clmCocycle`. -/
@[simp, grind =]
lemma clmCocycle_succ (B : ℕ → Ω → E →L[ℝ] E) (t : ℕ) (ω : Ω) :
    clmCocycle B (t + 1) ω = (B t ω).comp (clmCocycle B t ω) := rfl

/-- Cocycle multiplicativity for `clmCocycle`:
`clmCocycle B (m + n) ω = (clmCocycle (fun k ω' ↦ B (k + m) ω') n ω).comp (clmCocycle B m ω)`. -/
theorem clmCocycle_add (B : ℕ → Ω → E →L[ℝ] E) (m n : ℕ) (ω : Ω) :
    clmCocycle B (m + n) ω =
      (clmCocycle (fun k ω' ↦ B (k + m) ω') n ω).comp (clmCocycle B m ω) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, clmCocycle_succ, ih, clmCocycle_succ, ContinuousLinearMap.comp_assoc,
      Nat.add_comm k m]

/-- **General cocycle product representation (Eq. (8))**: for any (possibly singular) step
Hessians `H_hat`, the centered deviation `θ_t(ω) - θ_star` equals
`clmCocycle (fun k ω' ↦ ContinuousLinearMap.id ℝ E - lam • H_hat k ω') t ω (θ₀ - θ_star)`. -/
theorem linearizedSGDIterate_sub_eq_clmCocycle (lam : ℝ) (H_hat : ℕ → Ω → E →L[ℝ] E)
    (θ_star θ₀ : E) (t : ℕ) (ω : Ω) :
    linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star =
      clmCocycle (fun k ω' ↦ ContinuousLinearMap.id ℝ E - lam • H_hat k ω') t ω
        (θ₀ - θ_star) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [linearizedSGDIterate_sub_succ, ih, clmCocycle_succ, ContinuousLinearMap.comp_apply]

/-- **Cocycle product representation (Eq. (8))**: when the step operators `I - λ H_hat t` are
given by an invertible operator sequence `A : Ω → E ≃L[ℝ] E` along a shift `T : Ω → Ω` with
`(A (T^[t] ω) : E →L[ℝ] E) = I - λ H_hat t ω`, the deviation `θ_t(ω) - θ_star` equals
`operatorCocycle T A t ω (θ₀ - θ_star)`. -/
theorem linearizedSGDIterate_sub_eq_operatorCocycle {T : Ω → Ω} (A : Ω → E ≃L[ℝ] E)
    (lam : ℝ) (H_hat : ℕ → Ω → E →L[ℝ] E)
    (hstep : ∀ t ω, (A (T^[t] ω) : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - lam • H_hat t ω)
    (θ_star θ₀ : E) (t : ℕ) (ω : Ω) :
    linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star =
      operatorCocycle T A t ω (θ₀ - θ_star) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [linearizedSGDIterate_sub_succ, ih, operatorCocycle_succ, ContinuousLinearMap.comp_apply,
      hstep k ω]

/-- **Projected linearized SGD dynamics (Eq. (4)).** Given an orthogonal projection `P : E →L[ℝ] E`,
`Pθ_{t+1} = Pθ_t - λ • P (H_hat t (P (θ_t - θ_star)))`, modeling the low-rank subspace dynamics
induced by parameter symmetries (`P = P^T`). -/
@[expose] def projectedSGDIterate (P : E →L[ℝ] E) (lam : ℝ) (H_hat : ℕ → Ω → E →L[ℝ] E)
    (θ_star θ₀ : E) : ℕ → Ω → E
  | 0, _ => P θ₀
  | t + 1, ω =>
      let prev := projectedSGDIterate P lam H_hat θ_star θ₀ t ω
      prev - lam • P (H_hat t ω (prev - P θ_star))

/-- At `t = 0`, `projectedSGDIterate` equals `P θ₀`. -/
@[simp, grind =]
lemma projectedSGDIterate_zero (P : E →L[ℝ] E) (lam : ℝ) (H_hat : ℕ → Ω → E →L[ℝ] E)
    (θ_star θ₀ : E) (ω : Ω) :
    projectedSGDIterate P lam H_hat θ_star θ₀ 0 ω = P θ₀ := rfl

/-- One-step recursion for `projectedSGDIterate`. -/
@[simp, grind =]
lemma projectedSGDIterate_succ (P : E →L[ℝ] E) (lam : ℝ) (H_hat : ℕ → Ω → E →L[ℝ] E)
    (θ_star θ₀ : E) (t : ℕ) (ω : Ω) :
    projectedSGDIterate P lam H_hat θ_star θ₀ (t + 1) ω =
      projectedSGDIterate P lam H_hat θ_star θ₀ t ω -
        lam • P (H_hat t ω (projectedSGDIterate P lam H_hat θ_star θ₀ t ω - P θ_star)) := rfl

/-- **Reduction of Eq. (4) to Eq. (3)**: `projectedSGDIterate P lam H_hat θ_star θ₀` coincides
at every step with `linearizedSGDIterate` initialized at `P θ₀` around `P θ_star` with projected
Hessian `fun t ω ↦ P.comp ((H_hat t ω).comp P)`. -/
theorem projectedSGDIterate_eq_linearized (P : E →L[ℝ] E) (hP : IsIdempotentElem P)
    (lam : ℝ) (H_hat : ℕ → Ω → E →L[ℝ] E) (θ_star θ₀ : E) (t : ℕ) (ω : Ω) :
    projectedSGDIterate P lam H_hat θ_star θ₀ t ω =
      linearizedSGDIterate lam (fun k ω' ↦ P.comp ((H_hat k ω').comp P))
        (P θ_star) (P θ₀) t ω := by
  have hP_apply : ∀ x, P (P x) = P x := fun x ↦ congrFun (congrArg DFunLike.coe hP) x
  have hmem : ∀ k, P (projectedSGDIterate P lam H_hat θ_star θ₀ k ω) =
      projectedSGDIterate P lam H_hat θ_star θ₀ k ω := by
    intro k
    induction k with
    | zero => exact hP_apply θ₀
    | succ m ih_m =>
      simp only [projectedSGDIterate_succ, map_sub, map_smul, hP_apply, ih_m]
  induction t with
  | zero => rfl
  | succ k ih =>
    simp only [projectedSGDIterate_succ, linearizedSGDIterate_succ,
      ContinuousLinearMap.comp_apply, map_sub, hP_apply]
    rw [← ih, hmem k]

end LinearizedSGD

/-! ### 3. Probabilistic Stability and $L_p$-Norm Stability (Definitions 2 & 3) -/

section StabilityDefinitions

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]

/-- **Definition 2 (Probabilistic stability).** A sequence of random parameters `θ : ℕ → Ω → E`
is *probabilistically stable* at a deterministic vector `θ_star : E` under `P : Measure Ω` if
`θ_t →_p θ_star` as `t → ∞`, formalized via `MeasureTheory.TendstoInMeasure`. -/
@[expose] def IsProbabilisticallyStable (P : Measure Ω) (θ : ℕ → Ω → E) (θ_star : E) : Prop :=
  TendstoInMeasure P θ atTop (fun _ ↦ θ_star)

/-- Definitional expansion of `IsProbabilisticallyStable`. -/
lemma isProbabilisticallyStable_def (P : Measure Ω) (θ : ℕ → Ω → E) (θ_star : E) :
    IsProbabilisticallyStable P θ θ_star = TendstoInMeasure P θ atTop (fun _ ↦ θ_star) := rfl

/-- Characterization of `IsProbabilisticallyStable` via tail probabilities
`P {ω | ε ≤ ‖θ t ω - θ_star‖} → 0` for every `ε > 0`. -/
@[simp, grind =]
lemma isProbabilisticallyStable_iff {P : Measure Ω} {θ : ℕ → Ω → E} {θ_star : E} :
    IsProbabilisticallyStable P θ θ_star ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun t ↦ P {ω | ε ≤ ‖θ t ω - θ_star‖}) atTop (𝓝 0) :=
  tendstoInMeasure_iff_norm

/-- On a finite measure space (in particular a probability space), `IsProbabilisticallyStable`
holds iff `P.real {ω | ε ≤ ‖θ t ω - θ_star‖} → 0` for all `ε > 0`. -/
theorem isProbabilisticallyStable_iff_measureReal_norm {P : Measure Ω} [IsFiniteMeasure P]
    {θ : ℕ → Ω → E} {θ_star : E} :
    IsProbabilisticallyStable P θ θ_star ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun t ↦ P.real {ω | ε ≤ ‖θ t ω - θ_star‖}) atTop (𝓝 0) :=
  tendstoInMeasure_iff_measureReal_norm

/-- Strict-inequality tail probability form matching `lim_{t→∞} P(‖θ_t - θ^*‖ > ε) = 0`: on a
probability space, `IsProbabilisticallyStable P θ θ_star` holds iff
`P.real {ω | ε < ‖θ t ω - θ_star‖} → 0` for every `ε > 0`. -/
theorem isProbabilisticallyStable_iff_measureReal_lt {P : Measure Ω} [IsFiniteMeasure P]
    {θ : ℕ → Ω → E} {θ_star : E} :
    IsProbabilisticallyStable P θ θ_star ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun t ↦ P.real {ω | ε < ‖θ t ω - θ_star‖}) atTop (𝓝 0) := by
  rw [isProbabilisticallyStable_iff_measureReal_norm]
  constructor
  · intro h ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun t ↦ ?_) (h ε hε)
    exact measureReal_mono fun _ (hx : ε < ‖θ t _ - θ_star‖) ↦ hx.le
  · intro h ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun t ↦ ?_) (h (ε / 2) (half_pos hε))
    exact measureReal_mono fun _ (hx : ε ≤ ‖θ t _ - θ_star‖) ↦ lt_of_lt_of_le (half_lt_self hε) hx

/-- **Definition 3 ($L_p$-norm stability).** For `p : ℝ`, a sequence of random
parameters `θ : ℕ → Ω → E` is *$L_p$-norm stable* at `θ_star : E` under `P : Measure Ω` if
`lim_{t → ∞} E[‖θ_t - θ_star‖^p] = 0`, formalized with the extended Lebesgue integral `lintegral`
so that non-integrable (infinite-$p$-th-moment) iterates are never totalized to `0`. -/
@[expose] def IsLpStable (P : Measure Ω) (p : ℝ) (θ : ℕ → Ω → E) (θ_star : E) : Prop :=
  Tendsto (fun t ↦ ∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P) atTop (𝓝 0)

/-- Definitional expansion of `IsLpStable`. -/
lemma isLpStable_def (P : Measure Ω) (p : ℝ) (θ : ℕ → Ω → E) (θ_star : E) :
    IsLpStable P p θ θ_star =
      Tendsto (fun t ↦ ∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P) atTop (𝓝 0) := rfl

/-- Characterization of `IsLpStable`. -/
@[simp, grind =]
lemma isLpStable_iff {P : Measure Ω} {p : ℝ} {θ : ℕ → Ω → E} {θ_star : E} :
    IsLpStable P p θ θ_star ↔
      Tendsto (fun t ↦ ∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P) atTop (𝓝 0) := Iff.rfl

/-- **Bochner-integral characterization of `IsLpStable`**: for `p > 0` and strongly measurable
iterates, `IsLpStable P p θ θ_star` holds if and only if `‖θ t - θ_star‖ ^ p` is eventually
`P`-integrable and its Bochner integral converges to `0`. -/
theorem isLpStable_iff_bochner {P : Measure Ω} {p : ℝ} (hp : 0 < p)
    {θ : ℕ → Ω → E} {θ_star : E} (hmeas : ∀ t, AEStronglyMeasurable (θ t) P) :
    IsLpStable P p θ θ_star ↔
      (∀ᶠ t in atTop, Integrable (fun ω ↦ ‖θ t ω - θ_star‖ ^ p) P) ∧
        Tendsto (fun t ↦ ∫ ω, ‖θ t ω - θ_star‖ ^ p ∂P) atTop (𝓝 0) := by
  have hnorm_meas : ∀ t, AEStronglyMeasurable (fun ω ↦ ‖θ t ω - θ_star‖ ^ p) P := fun t ↦
    (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable
      ((hmeas t).sub aestronglyMeasurable_const).norm
  have hlint_eq : ∀ t,
      (∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P) = ∫⁻ ω, ENNReal.ofReal (‖θ t ω - θ_star‖ ^ p) ∂P := by
    intro t
    refine lintegral_congr fun ω ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  have henorm_eq : ∀ t ω, ‖‖θ t ω - θ_star‖ ^ p‖ₑ = ‖θ t ω - θ_star‖ₑ ^ p := fun t ω ↦ by
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) p),
      ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  constructor
  · intro hLp
    have hfin : ∀ᶠ t in atTop, ∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P < ⊤ :=
      hLp.eventually (Iio_mem_nhds ENNReal.zero_lt_top)
    have hint : ∀ᶠ t in atTop, Integrable (fun ω ↦ ‖θ t ω - θ_star‖ ^ p) P := by
      filter_upwards [hfin] with t ht
      refine ⟨hnorm_meas t, ?_⟩
      change ∫⁻ ω, ‖‖θ t ω - θ_star‖ ^ p‖ₑ ∂P < ⊤
      simpa only [henorm_eq] using ht
    refine ⟨hint, ?_⟩
    have htoReal : Tendsto (fun t ↦ (∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLp
    refine htoReal.congr' ?_
    filter_upwards [hint] with t ht
    rw [hlint_eq t, ← ofReal_integral_eq_lintegral_ofReal ht
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) p),
      ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  · rintro ⟨hint, hboch⟩
    rw [isLpStable_iff]
    have hofReal :
        Tendsto (fun t ↦ ENNReal.ofReal (∫ ω, ‖θ t ω - θ_star‖ ^ p ∂P)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hboch
    refine hofReal.congr' ?_
    filter_upwards [hint] with t ht
    rw [ofReal_integral_eq_lintegral_ofReal ht
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) p), hlint_eq t]

/-- **Equivalence with the coordinate $\ell_p$ norm (Definition 3, `version5_arxiv.tex:199`)**:
on `EuclideanSpace ℝ (Fin d)` and for every `p > 0`, `IsLpStable P p θ θ_star` (defined via the
ambient Euclidean norm as in Appendix B.2) holds if and only if the expected coordinate $\ell_p$
moment `∫⁻ ω, ∑ i : Fin d, ‖(θ t ω - θ_star) i‖ₑ ^ p ∂P` converges to `0`. -/
theorem isLpStable_iff_coord_lp {P : Measure Ω} {d : ℕ} {p : ℝ} (hp : 0 < p)
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {θ_star : EuclideanSpace ℝ (Fin d)} :
    IsLpStable P p θ θ_star ↔
      Tendsto (fun t ↦ ∫⁻ ω, ∑ i : Fin d, ‖(θ t ω - θ_star) i‖ₑ ^ p ∂P) atTop (𝓝 0) := by
  by_cases hd : d = 0
  · subst hd
    have hzero : ∀ v : EuclideanSpace ℝ (Fin 0), v = 0 := fun v ↦ Subsingleton.elim v 0
    simp [IsLpStable, hzero, ENNReal.zero_rpow_of_pos hp]
  · have hdn : (Finset.univ : Finset (Fin d)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd))
    let c₁ : ℝ≥0∞ := (d : ℝ≥0∞)
    let c₂ : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt d) ^ p
    have hc₁_pos : c₁ ≠ 0 := by simp [c₁, hd]
    have hc₁_ne_top : c₁ ≠ ⊤ := by simp [c₁]
    have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))
    have hc₂_pos : c₂ ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hsqrt_pos) ENNReal.ofReal_ne_top).ne'
    have hc₂_ne_top : c₂ ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
    have hpt_upper : ∀ v : EuclideanSpace ℝ (Fin d),
        ∑ i : Fin d, ‖v i‖ₑ ^ p ≤ c₁ * ‖v‖ₑ ^ p := by
      intro v
      have hterm : ∀ i : Fin d, ‖v i‖ₑ ^ p ≤ ‖v‖ₑ ^ p := by
        intro i
        refine ENNReal.rpow_le_rpow ?_ hp.le
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le v i)
      calc ∑ i : Fin d, ‖v i‖ₑ ^ p
          ≤ ∑ _i : Fin d, ‖v‖ₑ ^ p := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = c₁ * ‖v‖ₑ ^ p := by simp [c₁]
    have hpt_lower : ∀ v : EuclideanSpace ℝ (Fin d),
        ‖v‖ₑ ^ p ≤ c₂ * ∑ i : Fin d, ‖v i‖ₑ ^ p := by
      intro v
      rcases Finset.exists_max_image Finset.univ (fun i : Fin d ↦ ‖v i‖) hdn with
        ⟨i₀, _, hi₀_max⟩
      have hnorm_sq : ‖v‖ ^ 2 ≤ (Real.sqrt d * ‖v i₀‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin d, ‖v i‖ ^ 2
            ≤ ∑ _i : Fin d, ‖v i₀‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              simpa [Real.norm_eq_abs, sq_abs] using sq_le_sq'
                (by linarith [norm_nonneg (v i), hi₀_max i (Finset.mem_univ i)])
                (hi₀_max i (Finset.mem_univ i))
          _ = (d : ℝ) * ‖v i₀‖ ^ 2 := by simp
          _ = (Real.sqrt d * ‖v i₀‖) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      have hnorm_le : ‖v‖ ≤ Real.sqrt d * ‖v i₀‖ := by
        nlinarith [norm_nonneg v, mul_nonneg hsqrt_pos.le (norm_nonneg (v i₀))]
      have henorm_le : ‖v‖ₑ ^ p ≤ c₂ * ‖v i₀‖ₑ ^ p := by
        calc ‖v‖ₑ ^ p
            ≤ (ENNReal.ofReal (Real.sqrt d) * ‖v i₀‖ₑ) ^ p := by
              refine ENNReal.rpow_le_rpow ?_ hp.le
              rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hsqrt_pos.le]
              exact ENNReal.ofReal_le_ofReal hnorm_le
          _ = c₂ * ‖v i₀‖ₑ ^ p := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      exact henorm_le.trans (by
        gcongr
        exact Finset.single_le_sum (f := fun i : Fin d ↦ ‖v i‖ₑ ^ p)
          (fun _ _ ↦ zero_le) (Finset.mem_univ i₀))
    rw [isLpStable_iff]
    constructor
    · intro hLp
      have hbound : ∀ t,
          ∫⁻ ω, ∑ i : Fin d, ‖(θ t ω - θ_star) i‖ₑ ^ p ∂P ≤
            c₁ * ∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P := fun t ↦ by
        rw [← lintegral_const_mul' _ _ hc₁_ne_top]
        exact lintegral_mono fun ω ↦ hpt_upper (θ t ω - θ_star)
      have htend : Tendsto (fun t ↦ c₁ * ∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P) atTop (𝓝 0) := by
        simpa [mul_zero] using ENNReal.Tendsto.const_mul hLp (Or.inr hc₁_ne_top)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
        (fun _ ↦ zero_le) hbound
    · intro hcoord
      have hbound : ∀ t,
          ∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P ≤
            c₂ * ∫⁻ ω, ∑ i : Fin d, ‖(θ t ω - θ_star) i‖ₑ ^ p ∂P := fun t ↦ by
        rw [← lintegral_const_mul' _ _ hc₂_ne_top]
        exact lintegral_mono fun ω ↦ hpt_lower (θ t ω - θ_star)
      have htend :
          Tendsto (fun t ↦ c₂ * ∫⁻ ω, ∑ i : Fin d, ‖(θ t ω - θ_star) i‖ₑ ^ p ∂P)
            atTop (𝓝 0) := by
        simpa [mul_zero] using ENNReal.Tendsto.const_mul hcoord (Or.inr hc₂_ne_top)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
        (fun _ ↦ zero_le) hbound

/-- **Moment stability implies probabilistic stability (Section 4.3, line 254).** For any `p > 0`
and strongly measurable iterates `θ t`, `IsLpStable P p θ θ_star` implies
`IsProbabilisticallyStable P θ θ_star` by Markov's inequality, without any extraneous
integrability guard. -/
theorem IsLpStable.isProbabilisticallyStable {P : Measure Ω} {p : ℝ} (hp : 0 < p)
    {θ : ℕ → Ω → E} {θ_star : E}
    (hmeas : ∀ t, AEStronglyMeasurable (θ t) P)
    (hLp : IsLpStable P p θ θ_star) :
    IsProbabilisticallyStable P θ θ_star := by
  rw [isProbabilisticallyStable_iff]
  intro ε hε
  let c : ℝ≥0∞ := ENNReal.ofReal ε ^ p
  have hc_pos : 0 < c := ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hε) ENNReal.ofReal_ne_top
  have hc_ne_top : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  have hbound : ∀ t,
      P {ω | ε ≤ ‖θ t ω - θ_star‖} ≤ (∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P) / c := by
    intro t
    have hsub : {ω | ε ≤ ‖θ t ω - θ_star‖} ⊆ {ω | c ≤ ‖θ t ω - θ_star‖ₑ ^ p} := by
      intro ω hω
      change ENNReal.ofReal ε ^ p ≤ ‖θ t ω - θ_star‖ₑ ^ p
      rw [← ofReal_norm]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hω) hp.le
    have hae : AEMeasurable (fun ω ↦ ‖θ t ω - θ_star‖ₑ ^ p) P :=
      ((hmeas t).sub aestronglyMeasurable_const).eNorm.pow_const p
    have hmarkov : c * P {ω | c ≤ ‖θ t ω - θ_star‖ₑ ^ p} ≤ ∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P :=
      mul_meas_ge_le_lintegral₀ hae c
    have hle_div : P {ω | c ≤ ‖θ t ω - θ_star‖ₑ ^ p} ≤ (∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P) / c :=
      (ENNReal.le_div_iff_mul_le (Or.inl hc_pos.ne') (Or.inl hc_ne_top)).mpr (by
        rwa [mul_comm])
    exact (measure_mono hsub).trans hle_div
  have htend : Tendsto (fun t ↦ (∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P) / c) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) / c = 0 := ENNReal.zero_div
    rw [← h0]
    exact ENNReal.Tendsto.div_const hLp (Or.inr hc_pos.ne')
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend (fun _ ↦ zero_le) hbound

end StabilityDefinitions

/-! ### 4. Maximal Lyapunov Exponent of Linearized SGD (Eq. (9)) -/

section MaximalLyapunovExponent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  {mCLM : MeasurableSpace (E →L[ℝ] E)}

/-- **Maximal Lyapunov exponent $\Lambda$ (Eq. (9)).** Given a probability distribution `Q` on
general (possibly singular) step operators `E →L[ℝ] E` (representing $B_t = I - \lambda \hat{H}_t$),
the maximal Lyapunov exponent $\Lambda \in [-\infty, \infty)$ of the i.i.d. random product cocycle
over the canonical Bernoulli shift is the almost-everywhere constant extended subadditive limit of
`fun n y ↦ erealLog ‖clmCocycle (fun t z ↦ z t) n y‖` under `Measure.infinitePi (fun _ ↦ Q)`. -/
@[expose] noncomputable def maximalLyapunovExponent (Q : Measure (E →L[ℝ] E)) : EReal :=
  sInf {c : EReal |
    (Measure.infinitePi fun _ : ℕ ↦ Q)
      {x : ℕ → E →L[ℝ] E |
        extendedSubadditiveLimit (TauCeti.Probability.shift (E →L[ℝ] E))
          (fun n y ↦ erealLog ‖clmCocycle (fun t z ↦ z t) n y‖)
          (Measure.infinitePi fun _ : ℕ ↦ Q) x ≤ c} = 1}

omit [Nontrivial E] in
/-- Definitional expansion of `maximalLyapunovExponent`. -/
lemma maximalLyapunovExponent_def (Q : Measure (E →L[ℝ] E)) :
    maximalLyapunovExponent Q =
      sInf {c : EReal |
        (Measure.infinitePi fun _ : ℕ ↦ Q)
          {x : ℕ → E →L[ℝ] E |
            extendedSubadditiveLimit (TauCeti.Probability.shift (E →L[ℝ] E))
              (fun n y ↦ erealLog ‖clmCocycle (fun t z ↦ z t) n y‖)
              (Measure.infinitePi fun _ : ℕ ↦ Q) x ≤ c} = 1} := rfl

omit mCLM in
/-- Directional log-growth along any nonzero initial displacement `w₀ = θ₀ - θ_star ≠ 0` is
bounded above at every horizon `t ≥ 1` by the normalized expected log operator norm
`(∫ x, logOperatorCocycle shift (fun y ↦ y 0) t x ∂P) / t`. -/
theorem integral_log_norm_cocycle_apply_div_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → Ω} {A : Ω → E ≃L[ℝ] E}
    (hint_log : ∀ t, Integrable (logOperatorCocycle T A t) P)
    {w₀ : E} (hw₀ : w₀ ≠ 0) {t : ℕ}
    (hint_dir : Integrable (fun ω ↦ Real.log (‖operatorCocycle T A t ω w₀‖ / ‖w₀‖)) P) :
    (∫ ω, Real.log (‖operatorCocycle T A t ω w₀‖ / ‖w₀‖) ∂P) / (t : ℝ) ≤
      (∫ ω, logOperatorCocycle T A t ω ∂P) / (t : ℝ) := by
  by_cases ht : t = 0
  · subst ht; simp
  · have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
    refine div_le_div_of_nonneg_right ?_ ht_pos.le
    refine integral_mono hint_dir (hint_log t) fun ω ↦ ?_
    have hnorm_pos : 0 < ‖operatorCocycle T A t ω w₀‖ :=
      (linearEquivCocycle T A t ω).map_ne_zero_iff.mpr hw₀ |> norm_pos_iff.mpr
    have hdiv_pos : 0 < ‖operatorCocycle T A t ω w₀‖ / ‖w₀‖ :=
      div_pos hnorm_pos (norm_pos_iff.mpr hw₀)
    have hle : ‖operatorCocycle T A t ω w₀‖ / ‖w₀‖ ≤ ‖operatorCocycle T A t ω‖ :=
      (div_le_iff₀ (norm_pos_iff.mpr hw₀)).mpr
        ((operatorCocycle T A t ω).le_opNorm w₀)
    exact Real.log_le_log hdiv_pos hle

end MaximalLyapunovExponent

/-! ### 5. Shared Equiprobable Bernoulli Probability Space -/

section BernoulliSpace

/-- Equiprobable probability measure on `Bool`, assigning mass `1 / 2` to `true` and `false`. -/
@[expose] noncomputable def uniformBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Definitional expansion of `uniformBoolMeasure`. -/
lemma uniformBoolMeasure_def :
    uniformBoolMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := rfl

@[simp, grind =]
lemma uniformBoolMeasure_singleton_true : uniformBoolMeasure {true} = 1 / 2 := by
  simp [uniformBoolMeasure_def]

@[simp, grind =]
lemma uniformBoolMeasure_singleton_false : uniformBoolMeasure {false} = 1 / 2 := by
  simp [uniformBoolMeasure_def]

instance instIsProbabilityMeasureUniformBoolMeasure : IsProbabilityMeasure uniformBoolMeasure where
  measure_univ := by
    simp [uniformBoolMeasure_def, ENNReal.inv_two_add_inv_two]

/-- Expectation under `uniformBoolMeasure` equals `(1 / 2) * (f true + f false)`. -/
@[simp, grind =]
lemma integral_uniformBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂uniformBoolMeasure = (1 / 2) * (f true + f false) := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [uniformBoolMeasure_def, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_div]
  ring

/-- Independent equiprobable Bernoulli product measure on `ℕ → Bool`. -/
@[expose] noncomputable def bernoulliProductMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformBoolMeasure

/-- Definitional expansion of `bernoulliProductMeasure`. -/
lemma bernoulliProductMeasure_def :
    bernoulliProductMeasure = Measure.infinitePi fun _ : ℕ ↦ uniformBoolMeasure := rfl

instance instIsProbabilityMeasureBernoulliProductMeasure :
    IsProbabilityMeasure bernoulliProductMeasure := by
  unfold bernoulliProductMeasure
  infer_instance

end BernoulliSpace

end Papers.arxiv_2303_13093
